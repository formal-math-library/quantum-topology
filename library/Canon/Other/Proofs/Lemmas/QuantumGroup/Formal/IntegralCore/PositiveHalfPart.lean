import Canon.Other.Proofs.Lemmas.KnotPolynomial.Kashaev.RootSums
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.HighestVector.Basic
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.BraidedExpansion
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.BraidedWeights
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.EvenLattice
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralDual.Halves
import Canon.Other.Proofs.Lemmas.QuantumInvariant.HabiroRing.Limit

/-!
# The graded positive half in the lattice of the integral core

The part of weight `μ` of the span of the `(q; q)_n E^(n)` multiplies by the weights, and in the
lattice of the integral core it is divisible by a symbol `(q; q)_j` whose index grows with `μ`:
the square root of `(q ^ d; q ^ d)_m` is divisible by `(q; q)_{m / 2}`.

See more: Habiro and Lê, unified invariants of homology spheres for simple Lie algebras,
Sections 5.12 and 7.2.

## Main definitions

* `Canon.FormalQuantumGroup.positiveHalfPart`: the part of a weight.
* `Canon.FormalQuantumGroup.termIndex`: the index of the symbol.

## Main results

* `Canon.FormalQuantumGroup.exists_qFactorialRoot_eq`: divisibility of the square roots.
* `Canon.FormalQuantumGroup.mul_mem_positiveHalfPart`: the grading.
* `Canon.FormalQuantumGroup.exists_rootLeg_scale_smul_evenMonomial_eq`,
  `exists_rootLeg_eq_rootPochhammer_smul`: divisibility of scaled monomials and of the part.
-/

noncomputable section

open scoped LaurentPolynomial
open LaurentPolynomial (T)

namespace Canon.FormalQuantumGroup

open NegativeHalf (halfScale)

/-- The square root of `(q ^ d; q ^ d)_m` is `(q; q)_{m / 2}` times an element of the ring. -/
theorem exists_qFactorialRoot_eq (d m : ℕ) :
    ∃ c ∈ rootCyclotomicRing, qFactorialRoot d m = rootPochhammer ℂ (m / 2) * c := by
  set j := m / 2 with hj
  have hdvd : qPochhammer (T 2 : ℤ[T;T⁻¹]) j ^ 2 ∣ qPochhammer (T (2 * d : ℤ)) m := by
    refine Dvd.dvd.trans (b := qPochhammer (T 2 : ℤ[T;T⁻¹]) (2 * j))
      ⟨MelvinMorton.gaussian (T 2 : ℤ[T;T⁻¹]) (2 * j) j, ?_⟩
      ((qPochhammer_dvd_qPochhammer (T 2) (show 2 * j ≤ m by omega)).trans ?_)
    · rw [← Kashaev.gaussian_mul_qPochhammer _ (2 * j) j (by omega),
        show 2 * j - j = j by omega]
      ring
    · rw [show (T (2 * d : ℤ) : ℤ[T;T⁻¹]) = T 2 ^ d by
        rw [LaurentPolynomial.T_pow]; congr 1; ring]
      exact qPochhammer_dvd_qPochhammer_pow _ _ _
  obtain ⟨g, hg⟩ := hdvd
  have hsq : qFactorialRoot d m ^ 2 = rootPochhammer ℂ j ^ 2 * parameterHom g := by
    rw [qFactorialRoot_sq, hg, map_mul, map_pow, ← rootPochhammer_eq_parameterHom]
  obtain ⟨c, hc⟩ := (IsIntegrallyClosed.pow_dvd_pow_iff two_ne_zero).1 ⟨_, hsq⟩
  refine ⟨c, ?_, hc⟩
  have h0 : rootPochhammer ℂ j ≠ 0 := by
    obtain ⟨u, hu⟩ := exists_unit_qFactorialRoot one_ne_zero j
    rw [rootPochhammer_eq_parameterHom,
      show (T 2 : ℤ[T;T⁻¹]) = T (2 * ((1 : ℕ) : ℤ)) by simp, ← qFactorialRoot_sq, hu]
    exact pow_ne_zero 2 (mul_ne_zero (pow_ne_zero _ PowerSeries.X_ne_zero) u.ne_zero)
  refine mem_of_sq_mem_rootCyclotomicRing ?_
  rw [show c ^ 2 = parameterHom g from mul_left_cancel₀ (pow_ne_zero 2 h0)
    (by rw [← mul_pow, ← hc, hsq])]
  exact parameterHom_mem g

/-- `(q; q)_j` is a multiple in `ℤ[v, v⁻¹]` of the symbols of smaller index. -/
theorem exists_rootPochhammer_eq {i j : ℕ} (h : i ≤ j) :
    ∃ c ∈ rootCyclotomicRing, rootPochhammer ℂ j = rootPochhammer ℂ i * c := by
  obtain ⟨g, hg⟩ := qPochhammer_dvd_qPochhammer (T 2 : ℤ[T;T⁻¹]) h
  exact ⟨parameterHom g, parameterHom_mem g, by
    rw [rootPochhammer_eq_parameterHom, rootPochhammer_eq_parameterHom, hg, map_mul]⟩

variable {I : Type*} [Fintype I] [DecidableEq I] (D : CartanDatum I) (d : I → ℂˣ) (w : List I)

/-- The part of weight `μ` of the half spanned by the `(q; q)_n E^(n)`. -/
def positiveHalfPart (μ : I →₀ ℤ) :
    Submodule ↥formalParameterHom.range (FormalQuantumGroup D.a d) :=
  Submodule.span _ (Set.range fun n : {n : Fin w.length → ℕ // ∑ r, n r • D.wordRoot w r = μ} =>
    formalParameterHom (halfScale D n.1) • pbwMonomial D d w 0 0 n.1)

/-- The total exponent divided by twice the sum of the heights of the roots of the word. -/
def termIndex (n : Fin w.length → ℕ) : ℕ :=
  (∑ r, n r) / (∑ r, ∑ i, (D.wordRoot w r i).natAbs) / 2

variable {D d w}

/-- The generators of the parts. -/
theorem smul_pbwMonomial_mem_positiveHalfPart (n : Fin w.length → ℕ) :
    formalParameterHom (halfScale D n) • pbwMonomial D d w 0 0 n ∈
      positiveHalfPart D d w (∑ r, n r • D.wordRoot w r) :=
  Submodule.subset_span ⟨⟨n, rfl⟩, rfl⟩

/-- The unit has weight zero. -/
theorem one_mem_positiveHalfPart : (1 : FormalQuantumGroup D.a d) ∈ positiveHalfPart D d w 0 := by
  simpa [formalParameterHom_halfScale_zero, pbwMonomial_zero] using
    smul_pbwMonomial_mem_positiveHalfPart (D := D) (d := d) (w := w) 0

/-- The weights add along products. -/
theorem mul_mem_positiveHalfPart (h : IsStandardData D d w) {μ ν : I →₀ ℤ}
    {x y : FormalQuantumGroup D.a d} (hx : x ∈ positiveHalfPart D d w μ)
    (hy : y ∈ positiveHalfPart D d w ν) : x * y ∈ positiveHalfPart D d w (μ + ν) := by
  refine Submodule.span_induction₂ (p := fun x y _ _ => x * y ∈ positiveHalfPart D d w (μ + ν)) ?_
    (fun y _ => by simp) (fun x _ => by simp) (fun x y z _ _ _ hx hy => by
      rw [add_mul]; exact add_mem hx hy) (fun x y z _ _ _ hx hy => by
      rw [mul_add]; exact add_mem hx hy) (fun r x y _ _ hxy => by
      rw [Subring.smul_def, smul_mul_assoc]; exact Submodule.smul_mem _ r hxy)
    (fun r x y _ _ hxy => by
      rw [Subring.smul_def, mul_smul_comm]; exact Submodule.smul_mem _ r hxy) hx hy
  rintro _ _ ⟨⟨a, rfl⟩, rfl⟩ ⟨⟨b, rfl⟩, rfl⟩
  obtain ⟨c, hc, hdeg, he⟩ :=
    QuantumGroup.exists_pbwScaledE_mul h.isFiniteType h.isLongestWord a b
  obtain ⟨z, hz, ez⟩ := exists_toLaurent_eq h.coe_scaling (positiveHalfPart D d w
      (∑ r, a r • D.wordRoot w r + ∑ r, b r • D.wordRoot w r)) c hc
    (QuantumGroup.pbwScaledE D) fun l hl => ⟨_, Submodule.subset_span ⟨⟨l, by
      rw [hdeg l hl, ← Finset.sum_add_distrib]; simp only [add_smul]⟩, rfl⟩,
      genericHom_pbwScaledE h.coe_scaling l⟩
  convert hz using 1
  apply h.toLaurent_injective
  rw [← ez, ← he, map_mul, map_mul, genericHom_pbwScaledE, genericHom_pbwScaledE]

/-- The part of weight `μ` lies in the integral span of the even monomials. -/
theorem mem_integralSpan_of_mem_positiveHalfPart {μ : I →₀ ℤ} {x : FormalQuantumGroup D.a d}
    (hx : x ∈ positiveHalfPart D d w μ) : x ∈ integralSpan D d (evenMonomial D d w) := by
  refine (Submodule.span_le.2 ?_) hx
  rintro _ ⟨n, rfl⟩
  simp only [← evenMonomial_cartan_zero]
  exact Submodule.smul_mem _ (⟨_, halfScale D n.1, rfl⟩ : ↥formalParameterHom.range)
    (Submodule.subset_span ⟨_, rfl⟩)

/-- Its elements have weight `μ`. -/
theorem isRootWeight_of_mem_positiveHalfPart (h : IsStandardData D d w) {μ : I →₀ ℤ}
    {x : FormalQuantumGroup D.a d} (hx : x ∈ positiveHalfPart D d w μ) :
    IsRootWeight D d μ (rootLeg D.a d (0 : Fin 1) x) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨n, rfl⟩ := hx
    rw [rootLeg_smul, ← evenMonomial_cartan_zero]
    have := (isRootWeight_evenMonomial h (0, 0, n.1)).smul
      (HAdic.squareParameter (k := ℂ) (formalParameterHom (halfScale D n.1)))
    simpa [pbwWeight, n.2] using this
  | zero => intro i; simp
  | add x y _ _ hx hy => rw [map_add]; exact hx.add hy
  | smul r x _ hx => rw [Subring.smul_def, rootLeg_smul]; exact hx.smul _

omit [DecidableEq I] in
/-- With the roots of positive height, an exponent vector of the same weight has an entry at least
the total exponent over the sum of the heights. -/
theorem termIndex_le_of_sum_eq (h : IsStandardData D d w) {n l : Fin w.length → ℕ}
    (hnl : ∑ r, l r • D.wordRoot w r = ∑ r, n r • D.wordRoot w r) :
    termIndex D w n = 0 ∨ ∃ r, termIndex D w n ≤ l r / 2 := by
  classical
  set N : Fin w.length → ℕ := fun r ↦ ∑ i, (D.wordRoot w r i).natAbs
  have hN : ∀ m : Fin w.length → ℕ,
      ((∑ r, m r * N r : ℕ) : ℤ) = ∑ i, (∑ r, m r • D.wordRoot w r) i := fun m ↦ by
    simp only [N, Finsupp.finsetSum_apply, Finsupp.smul_apply, nsmul_eq_mul, Nat.cast_sum,
      Nat.cast_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Int.natAbs_of_nonneg (h.isLongestWord.1.wordRoot_nonneg h.isFiniteType r i)]
  have hpos : ∀ r, 1 ≤ N r := fun r ↦ by
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 (CartanDatum.wordRoot_ne_zero (D := D) w r)
    exact le_trans (Int.natAbs_pos.2 hi) (Finset.single_le_sum
      (f := fun i ↦ (D.wordRoot w r i).natAbs) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
  have heq : ∑ r, l r * N r = ∑ r, n r * N r := by exact_mod_cast (by rw [hN, hN, hnl] :
    ((∑ r, l r * N r : ℕ) : ℤ) = ((∑ r, n r * N r : ℕ) : ℤ))
  rcases isEmpty_or_nonempty (Fin w.length) with _ | _
  · left; simp [termIndex]
  · obtain ⟨r, -, hr⟩ := Finset.exists_max_image Finset.univ l Finset.univ_nonempty
    refine Or.inr ⟨r, Nat.div_le_div_right (Nat.div_le_of_le_mul ?_)⟩
    calc ∑ s, n s ≤ ∑ s, n s * N s :=
          Finset.sum_le_sum fun s _ ↦ Nat.le_mul_of_pos_right _ (hpos s)
      _ = ∑ s, l s * N s := heq.symm
      _ ≤ (∑ s, N s) * l r := by
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun s hs ↦ by
            rw [mul_comm (N s)]; exact Nat.mul_le_mul_right _ (hr s hs)

omit [DecidableEq I] in
/-- The exponent vectors of bounded index are finitely many. -/
theorem finite_termIndex_le (j : ℕ) : {n | termIndex D w n ≤ j}.Finite := by
  set N := ∑ r, ∑ i, (D.wordRoot w r i).natAbs with hN
  refine (Set.Finite.pi fun _ ↦ Set.finite_Iio (2 * (j + 1) * N)).subset fun n hn r _ ↦ ?_
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 (CartanDatum.wordRoot_ne_zero (D := D) w r)
  have hN0 : 0 < N := lt_of_lt_of_le (Int.natAbs_pos.2 hi)
    ((Finset.single_le_sum (f := fun i ↦ (D.wordRoot w r i).natAbs) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ i)).trans (Finset.single_le_sum
        (f := fun r ↦ ∑ i, (D.wordRoot w r i).natAbs) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ r)))
  have hn' : (∑ r, n r) / N < 2 * (j + 1) := by
    have : (∑ r, n r) / N / 2 ≤ j := hn
    omega
  exact lt_of_le_of_lt (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r))
    ((Nat.div_lt_iff_lt_mul hN0).1 hn')

omit [DecidableEq I] in
/-- The square root of the factor of an exponent vector of the weight of `n` is a multiple of
`(q; q)` of the index of `n`. -/
theorem exists_prod_qFactorialRoot_eq (h : IsStandardData D d w) {n l : Fin w.length → ℕ}
    (hl : ∑ r, l r • D.wordRoot w r = ∑ r, n r • D.wordRoot w r) :
    ∃ c ∈ rootCyclotomicRing, ∏ r, qFactorialRoot (D.d (w.get r)) (l r) =
      rootPochhammer ℂ (termIndex D w n) * c := by
  classical
  rcases termIndex_le_of_sum_eq h hl with h0 | ⟨r, hr⟩
  · exact ⟨_, prod_mem fun _ _ ↦ qFactorialRoot_mem _ _, by rw [h0, rootPochhammer_zero, one_mul]⟩
  obtain ⟨a, ha, ea⟩ := exists_qFactorialRoot_eq (D.d (w.get r)) (l r)
  obtain ⟨b, hb, eb⟩ := exists_rootPochhammer_eq hr
  refine ⟨b * a * ∏ s ∈ Finset.univ.erase r, qFactorialRoot (D.d (w.get s)) (l s),
    mul_mem (mul_mem hb ha) (prod_mem fun _ _ ↦ qFactorialRoot_mem _ _), ?_⟩
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r), ea, eb]
  ring

/-- A scaled monomial is `(q; q)_j` times an element of the lattice of its weight when `(q; q)_j`
divides the square root of its factor. -/
theorem exists_rootLeg_scale_smul_evenMonomial_eq {J : PBWIndex w} {j : ℕ}
    (hJ : ∃ c ∈ rootCyclotomicRing, pbwScaleRoot D J = rootPochhammer ℂ j * c) :
    ∃ y ∈ weightLattice (evenMonomial D d w) (pbwWeight D) (pbwScaleRoot D) (pbwWeight D J),
      rootLeg D.a d (0 : Fin 1) (formalParameterHom (pbwScale D J) • evenMonomial D d w J) =
        rootPochhammer ℂ j • y := by
  obtain ⟨c, hc, hroot⟩ := hJ
  refine ⟨c • (pbwScaleRoot D J • rootLeg D.a d (0 : Fin 1) (evenMonomial D d w J)),
    Submodule.smul_mem _ (⟨c, hc⟩ : ↥rootCyclotomicRing) (Submodule.subset_span
      ⟨⟨J, rfl⟩, rfl⟩), ?_⟩
  rw [smul_smul, smul_smul, ← hroot, ← sq, pbwScaleRoot_sq, rootLeg_smul]
  rfl

/-- In the lattice of the integral core an element of weight `∑ n_r γ_r` of the half is `(q; q)`
of the index of `n` times an element of that weight. -/
theorem exists_rootLeg_eq_rootPochhammer_smul (h : IsStandardData D d w)
    (n : Fin w.length → ℕ) {x : FormalQuantumGroup D.a d}
    (hx : x ∈ positiveHalfPart D d w (∑ r, n r • D.wordRoot w r)) :
    ∃ y ∈ weightLattice (evenMonomial D d w) (pbwWeight D) (pbwScaleRoot D)
        (∑ r, n r • D.wordRoot w r),
      rootLeg D.a d (0 : Fin 1) x = rootPochhammer ℂ (termIndex D w n) • y := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨l, hl⟩, rfl⟩ := hx
    have h1 : ∀ e, qFactorialRoot e 0 = 1 := fun e ↦ Finset.prod_range_zero _
    obtain ⟨c, hc, ec⟩ := exists_prod_qFactorialRoot_eq h hl
    obtain ⟨y, hy, ey⟩ := exists_rootLeg_scale_smul_evenMonomial_eq (D := D) (d := d)
      (J := ((0, 0, l) : PBWIndex w)) ⟨c, hc, by simpa [pbwScaleRoot, h1] using ec⟩
    rw [evenMonomial_cartan_zero, show pbwScale D ((0, 0, l) : PBWIndex w) = halfScale D l by
      simp [pbwScale, halfScale, qPochhammer]] at ey
    exact ⟨y, by simpa [pbwWeight, hl] using hy, ey⟩
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, ea⟩ := hx
    obtain ⟨b, hb, eb⟩ := hy
    exact ⟨a + b, add_mem ha hb, by rw [map_add, ea, eb, smul_add]⟩
  | smul r x _ hx =>
    obtain ⟨_, g, rfl⟩ := r
    obtain ⟨a, ha, ea⟩ := hx
    refine ⟨parameterHom g • a,
      Submodule.smul_mem _ (⟨_, parameterHom_mem g⟩ : ↥rootCyclotomicRing) ha, ?_⟩
    rw [Subring.smul_def, rootLeg_smul, ea, smul_comm]
    rfl

end Canon.FormalQuantumGroup

end
