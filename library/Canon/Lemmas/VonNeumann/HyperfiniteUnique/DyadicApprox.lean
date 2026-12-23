import Canon.Lemmas.Subfactor.OrthonormalBasis
import Canon.Lemmas.VonNeumann.HyperfiniteUnique.Amplify
import Canon.Lemmas.VonNeumann.HyperfiniteUnique.ChainDense
import Canon.Lemmas.VonNeumann.HyperfiniteUnique.DyadicNear
import Canon.Lemmas.VonNeumann.HyperfiniteUnique.FiniteDimUnits
import Canon.Lemmas.VonNeumann.HyperfiniteUnique.Projections

/-!
# Dyadic matrix units almost containing a finite-dimensional subalgebra

Part of the proof that two hyperfinite factors of type II₁ are isomorphic. Let `M` be a factor
of type II₁ with a trace vector `Ξ`.

## Main statements

* `VonNeumannAlgebra.IsIIOneFactor.exists_orthogonal_family`: a projection of trace `N * c` is
  the sum of `N` pairwise orthogonal projections of trace `c`.
* `VonNeumannAlgebra.IsMatrixUnitsOf.of_partialIsometries`: partial isometries `v i` with a common
  initial projection and pairwise orthogonal final projections give the matrix units
  `v i * (v j)⋆`.
* `VonNeumannAlgebra.IsIIOneFactor.exists_dyadic_units_of_finiteDimensional`: for a
  finite-dimensional star-subalgebra `A` of `M` there are a projection `R ∈ M` of arbitrarily small
  trace commuting with `A` and a system of `2 ^ k × 2 ^ k` matrix units of `M` with sum `1` whose
  span contains `(1 - R) * a` for every `a ∈ A`.
* `VonNeumannAlgebra.IsIIOneFactor.exists_dyadic_units_near`: in a hyperfinite factor of type
  II₁, finitely many elements are approximated in trace norm from the span of one such system.

## Implementation notes

With generalised matrix units `e` of `A` and `c = 2 ^ (-K)`, the diagonal unit of one chosen index
`ρ j` in every block is cut into as many projections of trace `c` as fit, these are carried to
the other diagonal units of the block by the units `e j (ρ j)`, and the rest `R` of trace less than
`n * c` is cut into projections of trace `c` as well. All `2 ^ K` pieces are equivalent to one
fixed projection of trace `c`; the partial isometries are chosen on the pieces below `e (ρ j) (ρ j)`
and carried along by `e j (ρ j)`, so that the resulting matrix units span `(1 - R) * e j l`.
-/

open scoped InnerProductSpace

namespace VonNeumannAlgebra

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : VonNeumannAlgebra H} {Ξ : lp (fun _ : ℕ => H) 2}

/-- An operator whose square modulus `w⋆ w` is a projection is a partial isometry:
`w w⋆ w = w`. -/
theorem mul_star_mul_self_of_star_mul_self {w q : H →L[ℂ] H} (hq : IsStarProjection q)
    (hw : star w * w = q) : w * star w * w = w := by
  rw [mul_assoc, hw, mul_eq_self_of_star_mul_self_eq hq hw]

/-- A projection of `M` of trace zero vanishes. -/
theorem IsTraceSeq.eq_zero_of_vecSum_eq_zero (hΞ : M.IsTraceSeq Ξ) {p : H →L[ℂ] H}
    (hp : p ∈ M) (hpp : IsStarProjection p) (h : vecSum Ξ p = 0) : p = 0 := by
  rw [vecSum_eq_norm_sq_of_isStarProjection Ξ hpp] at h
  have h2 : ‖ampApply Ξ p‖ ^ 2 = 0 := by exact_mod_cast h
  exact hΞ.faithful p hp (norm_eq_zero.mp (by simpa using h2))

/-- A finite sum of pairwise orthogonal projections is a projection. -/
theorem isStarProjection_sum {ι : Type*} (s : Finset ι) {g : ι → H →L[ℂ] H}
    (hg : ∀ i ∈ s, IsStarProjection (g i)) (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → g i * g j = 0) :
    IsStarProjection (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (hg a (Finset.mem_insert_self a s)).add
      (ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))
        fun i hi j hj => ho i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj)) ?_
    rw [Finset.mul_sum]
    exact Finset.sum_eq_zero fun i hi => ho a (Finset.mem_insert_self a s) i
      (Finset.mem_insert_of_mem hi) fun h => ha (h ▸ hi)

/-- Partial isometries with a common initial projection and pairwise orthogonal final projections
give a system of matrix units. -/
theorem IsMatrixUnitsOf.of_partialIsometries {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : ι → H →L[ℂ] H} {q p : H →L[ℂ] H} (hq : IsStarProjection q)
    (hv : ∀ i, star (v i) * v i = q)
    (ho : ∀ i j, i ≠ j → v i * star (v i) * (v j * star (v j)) = 0)
    (hsum : ∑ i, v i * star (v i) = p) :
    IsMatrixUnitsOf (fun i j => v i * star (v j)) p := by
  have h1 : ∀ i, v i * q = v i := fun i => mul_eq_self_of_star_mul_self_eq hq (hv i)
  have h2 : ∀ i, v i * star (v i) * v i = v i := fun i =>
    mul_star_mul_self_of_star_mul_self hq (hv i)
  have h3 : ∀ i, star (v i) * (v i * star (v i)) = star (v i) := fun i => by
    have := congrArg star (h2 i)
    simpa [star_mul, mul_assoc] using this
  have h4 : ∀ i j, i ≠ j → star (v i) * v j = 0 := fun i j hij => by
    calc star (v i) * v j = star (v i) * (v i * star (v i)) * (v j * star (v j) * v j) := by
          rw [h3, h2]
      _ = star (v i) * (v i * star (v i) * (v j * star (v j))) * v j := by
          simp only [mul_assoc]
      _ = 0 := by rw [ho i j hij, mul_zero, zero_mul]
  refine ⟨fun i j k l => ?_, fun i j => by simp, hsum⟩
  by_cases hjk : j = k
  · subst hjk
    rw [if_pos rfl]
    calc v i * star (v j) * (v j * star (v l)) = v i * (star (v j) * v j) * star (v l) := by
          simp only [mul_assoc]
      _ = v i * star (v l) := by rw [hv, h1]
  · rw [if_neg hjk]
    calc v i * star (v j) * (v k * star (v l)) = v i * (star (v j) * v k) * star (v l) := by
          simp only [mul_assoc]
      _ = 0 := by rw [h4 j k hjk, mul_zero, zero_mul]

/-- A projection of trace `N * c` in a factor of type II₁ is the sum of `N` pairwise orthogonal
projections of trace `c`. -/
theorem IsIIOneFactor.exists_orthogonal_family (hM : M.IsIIOneFactor) (hΞ : M.IsTraceSeq Ξ)
    {c : ℝ} (hc : 0 ≤ c) (N : ℕ) {p : H →L[ℂ] H} (hp : p ∈ M) (hpp : IsStarProjection p)
    (htr : vecSum Ξ p = ((N * c : ℝ) : ℂ)) :
    ∃ f : Fin N → H →L[ℂ] H, (∀ s, f s ∈ M) ∧ (∀ s, IsStarProjection (f s)) ∧
      (∀ s, p * f s = f s) ∧ (∀ s t, s ≠ t → f s * f t = 0) ∧
      (∀ s, vecSum Ξ (f s) = (c : ℂ)) ∧ ∑ s, f s = p := by
  induction N generalizing p with
  | zero =>
    refine ⟨fun s => s.elim0, fun s => s.elim0, fun s => s.elim0, fun s => s.elim0,
      fun s => s.elim0, fun s => s.elim0, ?_⟩
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    exact (hΞ.eq_zero_of_vecSum_eq_zero hp hpp (by simpa using htr)).symm
  | succ N ih =>
    have hle : c ≤ (vecSum Ξ p).re := by
      rw [htr, Complex.ofReal_re]
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) N]
    obtain ⟨q, hqM, hqq, hpq, hqt⟩ := hM.exists_isStarProjection_vecSum_eq hΞ hp hpp hc hle
    have hqp : q * p = q := by
      have := congrArg star hpq
      simpa [star_mul, hqq.isSelfAdjoint.star_eq, hpp.isSelfAdjoint.star_eq] using this
    have hpq' : IsStarProjection (p - q) := hqq.sub_of_mul_eq_left hpp hqp
    have htr' : vecSum Ξ (p - q) = ((N * c : ℝ) : ℂ) := by
      rw [vecSum_sub, htr, hqt]
      push_cast
      ring
    obtain ⟨f, hfM, hfp, hfle, hfo, hft, hfs⟩ := ih (sub_mem hp hqM) hpq' htr'
    have hqf : ∀ s, q * f s = 0 := fun s => by
      rw [← hfle s, ← mul_assoc, mul_sub, hqp, hqq.isIdempotentElem.eq, sub_self, zero_mul]
    have hfq : ∀ s, f s * q = 0 := fun s => by
      have := congrArg star (hqf s)
      simpa [star_mul, hqq.isSelfAdjoint.star_eq, (hfp s).isSelfAdjoint.star_eq] using this
    refine ⟨Fin.cons q f, fun s => ?_, fun s => ?_, fun s => ?_, fun s t hst => ?_, fun s => ?_,
      ?_⟩
    · refine Fin.cases ?_ (fun s => ?_) s
      · simpa using hqM
      · simpa using hfM s
    · refine Fin.cases ?_ (fun s => ?_) s
      · simpa using hqq
      · simpa using hfp s
    · refine Fin.cases ?_ (fun s => ?_) s
      · simpa using hpq
      · rw [Fin.cons_succ, ← hfle s, ← mul_assoc, mul_sub, hpp.isIdempotentElem.eq, hpq]
    · induction s using Fin.cases with
      | zero =>
        induction t using Fin.cases with
        | zero => exact absurd rfl hst
        | succ t => simpa using hqf t
      | succ s =>
        induction t using Fin.cases with
        | zero => simpa using hfq s
        | succ t =>
          simpa using hfo s t fun h => hst (by rw [h])
    · refine Fin.cases ?_ (fun s => ?_) s
      · simpa using hqt
      · simpa using hft s
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [hfs]
      abel

/-- The algebraic step. Let `e` be generalised matrix units (`r` = "same block", `ρ j` a chosen
index of the block of `j`), and for every index `i` let `w i s` be partial isometries with initial
projection `q` and pairwise orthogonal final projections below `e i i`. Then the operators
`v (j, s) = e j (ρ j) * w (ρ j) s` are partial isometries with initial projection `q` and pairwise
orthogonal final projections, whose sum commutes with the units `e j l` and carries them into the
span of the `v x * (v y)⋆`. -/
theorem cut_units {n : ℕ} {r : Fin n → Fin n → Prop} {e : Fin n → Fin n → H →L[ℂ] H}
    (hr : Equivalence r) (hzero : ∀ i j, ¬ r i j → e i j = 0)
    (hmul : ∀ i j l, r i j → r j l → e i j * e j l = e i l)
    (hmul0 : ∀ i j k l, j ≠ k → e i j * e k l = 0) (hstar : ∀ i j, star (e i j) = e j i)
    {ρ : Fin n → Fin n} (hρ : ∀ j, r j (ρ j)) (hρ' : ∀ j l, r j l → ρ j = ρ l)
    {m : Fin n → ℕ} {w : ∀ i, Fin (m i) → H →L[ℂ] H} {q : H →L[ℂ] H} (hq : IsStarProjection q)
    (hw : ∀ i s, star (w i s) * w i s = q)
    (hwle : ∀ i s, e i i * (w i s * star (w i s)) = w i s * star (w i s))
    (hwo : ∀ i s t, s ≠ t → w i s * star (w i s) * (w i t * star (w i t)) = 0)
    {v : (Σ j : Fin n, Fin (m (ρ j))) → H →L[ℂ] H}
    (hv : ∀ j s, v ⟨j, s⟩ = e j (ρ j) * w (ρ j) s) :
    (∀ x, star (v x) * v x = q) ∧
      (∀ x y, x ≠ y → v x * star (v x) * (v y * star (v y)) = 0) ∧
      ∀ j l, (∑ x, v x * star (v x)) * e j l = e j l * ∑ x, v x * star (v x) ∧
        (∑ x, v x * star (v x)) * e j l ∈ unitsSpan fun x y => v x * star (v y) := by
  have hρρ : ∀ j, e (ρ j) j * e j (ρ j) = e (ρ j) (ρ j) := fun j =>
    hmul _ _ _ (hr.symm (hρ j)) (hρ j)
  have hew : ∀ i s, e i i * w i s = w i s := fun i s => by
    conv_lhs => rw [← mul_star_mul_self_of_star_mul_self hq (hw i s), ← mul_assoc, hwle]
    exact mul_star_mul_self_of_star_mul_self hq (hw i s)
  have hwe : ∀ i s, star (w i s) * e i i = star (w i s) := fun i s => by
    have := congrArg star (hew i s)
    simpa [star_mul, hstar] using this
  -- the final projection of `v (j, s)`
  have hvv : ∀ j s, v ⟨j, s⟩ * star (v ⟨j, s⟩) =
      e j (ρ j) * (w (ρ j) s * star (w (ρ j) s)) * e (ρ j) j := fun j s => by
    rw [hv, star_mul, hstar]
    simp only [mul_assoc]
  refine ⟨?_, ?_, fun j l => ?_⟩
  · rintro ⟨j, s⟩
    rw [hv, star_mul, hstar, mul_assoc, ← mul_assoc (e (ρ j) j), hρρ, hew, hw]
  · rintro ⟨j, s⟩ ⟨j', s'⟩ hxy
    rw [hvv, hvv]
    by_cases hj : j = j'
    · subst hj
      have hs : s ≠ s' := fun h => hxy (by rw [h])
      calc e j (ρ j) * (w (ρ j) s * star (w (ρ j) s)) * e (ρ j) j *
            (e j (ρ j) * (w (ρ j) s' * star (w (ρ j) s')) * e (ρ j) j)
          = e j (ρ j) * (w (ρ j) s * star (w (ρ j) s) * (e (ρ j) j * e j (ρ j)) *
              (w (ρ j) s' * star (w (ρ j) s'))) * e (ρ j) j := by simp only [mul_assoc]
        _ = 0 := by
          rw [hρρ, mul_assoc (w (ρ j) s * star (w (ρ j) s)), hwle, hwo _ _ _ hs, mul_zero,
            zero_mul]
    · calc e j (ρ j) * (w (ρ j) s * star (w (ρ j) s)) * e (ρ j) j *
            (e j' (ρ j') * (w (ρ j') s' * star (w (ρ j') s')) * e (ρ j') j')
          = e j (ρ j) * (w (ρ j) s * star (w (ρ j) s)) * (e (ρ j) j * e j' (ρ j')) *
              ((w (ρ j') s' * star (w (ρ j') s')) * e (ρ j') j') := by simp only [mul_assoc]
        _ = 0 := by rw [hmul0 _ _ _ _ hj, mul_zero, zero_mul]
  · by_cases hjl : r j l
    · have hρjl : ρ j = ρ l := hρ' j l hjl
      -- the sum of the final projections over the pieces of one index
      have hS : ∑ x, v x * star (v x) =
          ∑ j, e j (ρ j) * (∑ s, w (ρ j) s * star (w (ρ j) s)) * e (ρ j) j := by
        rw [Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun s _ => hvv j s
      have h1 : (∑ x, v x * star (v x)) * e j l =
          e j (ρ j) * (∑ s, w (ρ j) s * star (w (ρ j) s)) * e (ρ j) l := by
        rw [hS, Finset.sum_mul, Finset.sum_eq_single j]
        · rw [mul_assoc, hmul _ _ _ (hr.symm (hρ j)) hjl]
        · intro j' _ hj'
          rw [mul_assoc, hmul0 _ _ _ _ hj', mul_zero]
        · intro h
          exact absurd (Finset.mem_univ j) h
      have h2 : e j l * ∑ x, v x * star (v x) =
          e j (ρ l) * (∑ s, w (ρ l) s * star (w (ρ l) s)) * e (ρ l) l := by
        rw [hS, Finset.mul_sum, Finset.sum_eq_single l]
        · rw [← mul_assoc, ← mul_assoc, hmul _ _ _ hjl (hρ l)]
        · intro l' _ hl'
          rw [← mul_assoc, ← mul_assoc, hmul0 _ _ _ _ (Ne.symm hl'), zero_mul, zero_mul]
        · intro h
          exact absurd (Finset.mem_univ l) h
      refine ⟨?_, ?_⟩
      · rw [h1, h2, hρjl]
      · have key : ∀ (i : Fin n) (_ : ρ l = i) (s : Fin (m i)),
            ∃ y : Σ j : Fin n, Fin (m (ρ j)), v y = e l i * w i s := by
          rintro i rfl s
          exact ⟨⟨l, s⟩, hv l s⟩
        rw [Finset.sum_mul]
        refine Submodule.sum_mem _ fun x _ => ?_
        obtain ⟨j', s⟩ := x
        by_cases hj' : j' = j
        · subst hj'
          obtain ⟨y, hy⟩ := key (ρ j') hρjl.symm s
          have h3 : v ⟨j', s⟩ * star (v ⟨j', s⟩) * e j' l = v ⟨j', s⟩ * star (v y) := by
            rw [hy, star_mul, hstar, hv, star_mul, hstar]
            simp only [mul_assoc]
            rw [hmul _ _ _ (hr.symm (hρ j')) hjl]
          rw [h3]
          exact Submodule.subset_span ⟨(⟨j', s⟩, y), rfl⟩
        · rw [hvv, mul_assoc, hmul0 _ _ _ _ hj', mul_zero]
          exact Submodule.zero_mem _
    · rw [hzero j l hjl, mul_zero, zero_mul]
      exact ⟨rfl, Submodule.zero_mem _⟩

/-- **Dyadic matrix units almost containing a finite-dimensional subalgebra.** In a factor `M` of
type II₁, for a finite-dimensional star-subalgebra `A ⊆ M` there are a projection `R ∈ M` of trace
less than `ε` commuting with `A` and a system of `2 ^ k × 2 ^ k` matrix units of `M` with sum `1`,
`k ≥ k₀`, whose span contains `(1 - R) * a` for all `a ∈ A`. -/
theorem IsIIOneFactor.exists_dyadic_units_of_finiteDimensional (hM : M.IsIIOneFactor)
    (hΞ : M.IsTraceSeq Ξ) (A : StarSubalgebra ℂ (H →L[ℂ] H)) [FiniteDimensional ℂ A]
    (hA : ∀ a ∈ A, a ∈ M) (k₀ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (k : ℕ) (e : (Fin k → Bool) → (Fin k → Bool) → H →L[ℂ] H) (R : H →L[ℂ] H), k₀ ≤ k ∧
      IsMatrixUnitsOf e 1 ∧ (∀ a b, e a b ∈ M) ∧ R ∈ M ∧ IsStarProjection R ∧
      (vecSum Ξ R).re < ε ∧ ∀ a ∈ A, R * a = a * R ∧ (1 - R) * a ∈ unitsSpan e := by
  classical
  obtain ⟨n, r, eA, hr, hAmem, hzero, -, hmul, hmul0, hstar, hsum, hspan⟩ :=
    exists_matrixUnits_of_finiteDimensional A
  have hMmem : ∀ i j, eA i j ∈ M := fun i j => hA _ (hAmem i j)
  -- a chosen index in every block
  let S₀ : Setoid (Fin n) := ⟨r, hr⟩
  set ρ : Fin n → Fin n := fun j => (Quotient.mk S₀ j).out with hρdef
  have hρ : ∀ j, r j (ρ j) := fun j => hr.symm (Quotient.mk_out (s := S₀) j)
  have hρ' : ∀ j l, r j l → ρ j = ρ l := fun j l h => by
    simp only [hρdef]
    rw [Quotient.sound (s := S₀) h]
  have hdiag : ∀ i, IsStarProjection (eA i i) := fun i =>
    ⟨hmul i i i (hr.refl i) (hr.refl i), hstar i i⟩
  -- the scale `c = 2 ^ (-K)`
  obtain ⟨K₁, hK₁⟩ := exists_pow_lt_of_lt_one (div_pos hε (Nat.cast_add_one_pos (α := ℝ) n))
    (by norm_num : (1 / 2 : ℝ) < 1)
  set K := max k₀ K₁ with hK
  set c : ℝ := (1 / 2) ^ K with hc
  have hc0 : 0 < c := by positivity
  have hc1 : c ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hnc : n * c < ε := by
    have h1 : c ≤ (1 / 2) ^ K₁ :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_right _ _)
    have h2 : (1 / 2 : ℝ) ^ K₁ * (n + 1) < ε := by rwa [lt_div_iff₀ (by positivity)] at hK₁
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have h2K : c * 2 ^ K = 1 := by
    rw [hc, ← mul_pow]
    norm_num
  have hτsum : ∀ {ι : Type} (s : Finset ι) (g : ι → H →L[ℂ] H),
      vecSum Ξ (∑ i ∈ s, g i) = ∑ i ∈ s, vecSum Ξ (g i) := fun s g =>
    map_sum (AddMonoidHom.mk' (vecSum Ξ) (vecSum_add Ξ)) g s
  -- the traces of the diagonal units
  set t : Fin n → ℝ := fun i => (vecSum Ξ (eA i i)).re with ht
  have ht0 : ∀ i, 0 ≤ t i := fun i => by
    simp only [ht]
    rw [vecSum_eq_norm_sq_of_isStarProjection Ξ (hdiag i), Complex.ofReal_re]
    positivity
  have htρ : ∀ j, t (ρ j) = t j := fun j => by
    simp only [ht]
    rw [← hmul (ρ j) j (ρ j) (hr.symm (hρ j)) (hρ j), hΞ.mul_comm _ (hMmem _ _) _ (hMmem _ _),
      hmul j (ρ j) j (hρ j) (hr.symm (hρ j))]
  have ht1 : ∑ j, t j = 1 := by
    have h := congrArg Complex.re (hτsum Finset.univ fun i => eA i i)
    rw [hsum, hΞ.vecSum_one, Complex.one_re, Complex.re_sum] at h
    exact h.symm
  set m : Fin n → ℕ := fun i => ⌊t i / c⌋₊ with hm
  have hm1 : ∀ i, m i * c ≤ t i := fun i => by
    have := Nat.floor_le (div_nonneg (ht0 i) hc0.le)
    rwa [le_div_iff₀ hc0] at this
  have hm2 : ∀ i, t i < (m i + 1) * c := fun i => by
    have := Nat.lt_floor_add_one (t i / c)
    rwa [div_lt_iff₀ hc0] at this
  -- a projection of trace `c`, and pieces of trace `c` below the diagonal units
  obtain ⟨q₀, hq₀M, hq₀, -, hq₀t⟩ := hM.exists_isStarProjection_vecSum_eq hΞ (one_mem M)
    (IsStarProjection.one _) hc0.le (by rw [hΞ.vecSum_one]; simpa using hc1)
  have hcut : ∀ i, ∃ f : Fin (m i) → H →L[ℂ] H, (∀ s, f s ∈ M) ∧
      (∀ s, IsStarProjection (f s)) ∧ (∀ s, eA i i * f s = f s) ∧
      (∀ s t, s ≠ t → f s * f t = 0) ∧ ∀ s, vecSum Ξ (f s) = (c : ℂ) := fun i => by
    obtain ⟨p, hpM, hpp, hle, hpt⟩ := hM.exists_isStarProjection_vecSum_eq hΞ (hMmem i i)
      (hdiag i) (mul_nonneg (Nat.cast_nonneg (m i)) hc0.le) (hm1 i)
    obtain ⟨f, hfM, hfp, hfle, hfo, hft, -⟩ :=
      hM.exists_orthogonal_family hΞ hc0.le (m i) hpM hpp hpt
    exact ⟨f, hfM, hfp, fun s => by rw [← hfle s, ← mul_assoc, hle], hfo, hft⟩
  choose f hfM hfp hfle hfo hft using hcut
  have hwex : ∀ i (s : Fin (m i)), ∃ w ∈ M, star w * w = q₀ ∧ w * star w = f i s := fun i s =>
    hΞ.exists_partialIsometry_of_vecSum_eq hM.1 hq₀M (hfM i s) hq₀ (hfp i s) (by rw [hq₀t, hft])
  choose w hwM hw hww using hwex
  -- the partial isometries onto the transported pieces
  set v : (Σ j : Fin n, Fin (m (ρ j))) → H →L[ℂ] H :=
    fun x => eA x.1 (ρ x.1) * w (ρ x.1) x.2 with hv
  obtain ⟨hv1, hv2, hv3⟩ := cut_units hr hzero hmul hmul0 hstar hρ hρ' hq₀ hw
    (fun i s => by rw [hww, hfle]) (fun i s t hst => by rw [hww, hww, hfo i s t hst])
    (v := v) (fun j s => rfl)
  have hvM : ∀ x, v x ∈ M := fun x => mul_mem (hMmem _ _) (hwM _ _)
  have hg : ∀ x, IsStarProjection (v x * star (v x)) := fun x =>
    ⟨by rw [IsIdempotentElem, ← mul_assoc, mul_star_mul_self_of_star_mul_self hq₀ (hv1 x)],
      by simp [IsSelfAdjoint, star_mul]⟩
  set S := ∑ x, v x * star (v x) with hS
  have hSp : IsStarProjection S :=
    isStarProjection_sum _ (fun x _ => hg x) fun x _ y _ hxy => hv2 x y hxy
  have hSM : S ∈ M := sum_mem fun x _ => mul_mem (hvM x) (star_mem (hvM x))
  have hgt : ∀ x, vecSum Ξ (v x * star (v x)) = (c : ℂ) := fun x => by
    rw [hΞ.mul_comm _ (hvM x) _ (star_mem (hvM x)), hv1, hq₀t]
  -- the number of pieces
  set L : ℕ := ∑ j, m (ρ j) with hL
  have hcard : Fintype.card (Σ j : Fin n, Fin (m (ρ j))) = L := by
    simp [hL]
  have hSt : vecSum Ξ S = ((L * c : ℝ) : ℂ) := by
    rw [hS, hτsum]
    simp only [hgt]
    rw [Finset.sum_const, Finset.card_univ, hcard]
    simp
  have hLle : (L : ℝ) * c ≤ 1 := by
    rw [← ht1, hL]
    push_cast
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => by rw [← htρ j]; exact hm1 (ρ j)
  have hL2 : L ≤ 2 ^ K := by
    have h : (L : ℝ) ≤ 2 ^ K := by
      calc (L : ℝ) = L * c * 2 ^ K := by rw [mul_assoc, h2K, mul_one]
        _ ≤ 1 * 2 ^ K := by gcongr
        _ = 2 ^ K := one_mul _
    exact_mod_cast h
  -- the rest `R` and its pieces
  set R := 1 - S with hR
  have hRp : IsStarProjection R := hSp.one_sub
  have hRM : R ∈ M := sub_mem (one_mem M) hSM
  have hRt : vecSum Ξ R = (((2 ^ K - L : ℕ) * c : ℝ) : ℂ) := by
    rw [hR, vecSum_sub, hΞ.vecSum_one, hSt, Nat.cast_sub hL2]
    have h : (c : ℂ) * 2 ^ K = 1 := by exact_mod_cast h2K
    push_cast
    linear_combination -h
  have hRε : (vecSum Ξ R).re < ε := by
    have h1 : (vecSum Ξ R).re = 1 - L * c := by
      rw [hR, vecSum_sub, hΞ.vecSum_one, hSt]
      simp
    rw [h1, ← ht1, hL]
    push_cast
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    calc ∑ j, (t j - m (ρ j) * c) ≤ ∑ _j : Fin n, c := Finset.sum_le_sum fun j _ => by
          have := hm2 (ρ j)
          rw [htρ j] at this
          linarith
      _ = n * c := by simp
      _ < ε := hnc
  obtain ⟨fR, hfRM, hfRp, hfRle, hfRo, hfRt, hfRs⟩ :=
    hM.exists_orthogonal_family hΞ hc0.le (2 ^ K - L) hRM hRp hRt
  have hfRle' : ∀ s, fR s * R = fR s := fun s => by
    have := congrArg star (hfRle s)
    simpa [star_mul, hRp.isSelfAdjoint.star_eq, (hfRp s).isSelfAdjoint.star_eq] using this
  have hwRex : ∀ s, ∃ w ∈ M, star w * w = q₀ ∧ w * star w = fR s := fun s =>
    hΞ.exists_partialIsometry_of_vecSum_eq hM.1 hq₀M (hfRM s) hq₀ (hfRp s) (by rw [hq₀t, hfRt])
  choose wR hwRM hwR hwwR using hwRex
  have hSR : ∀ x, v x * star (v x) * R = 0 := fun x => by
    rw [hR, mul_sub, mul_one, hS, Finset.mul_sum, Finset.sum_eq_single x,
      (hg x).isIdempotentElem.eq, sub_self]
    · intro y _ hy
      exact hv2 x y (Ne.symm hy)
    · intro h
      exact absurd (Finset.mem_univ x) h
  have hRS : ∀ x, R * (v x * star (v x)) = 0 := fun x => by
    have := congrArg star (hSR x)
    simpa [star_mul, hRp.isSelfAdjoint.star_eq, mul_assoc] using this
  -- all the partial isometries together
  set V : (Σ j : Fin n, Fin (m (ρ j))) ⊕ Fin (2 ^ K - L) → H →L[ℂ] H := Sum.elim v wR with hV
  have hVM : ∀ x, V x ∈ M := by
    rintro (x | s)
    · exact hvM x
    · exact hwRM s
  have hunits : IsMatrixUnitsOf (fun x y => V x * star (V y)) 1 := by
    refine IsMatrixUnitsOf.of_partialIsometries hq₀ ?_ ?_ ?_
    · rintro (x | s)
      · exact hv1 x
      · exact hwR s
    · rintro (x | s) (y | s') hxy
      · exact hv2 x y fun h => hxy (by rw [h])
      · simp only [hV, Sum.elim_inl, Sum.elim_inr]
        rw [hwwR, ← hfRle s', ← mul_assoc, hSR, zero_mul]
      · simp only [hV, Sum.elim_inl, Sum.elim_inr]
        rw [hwwR, ← hfRle' s, mul_assoc, hRS, mul_zero]
      · simp only [hV, Sum.elim_inr]
        rw [hwwR, hwwR]
        exact hfRo s s' fun h => hxy (by rw [h])
    · rw [Fintype.sum_sum_type]
      simp only [hV, Sum.elim_inl, Sum.elim_inr, hwwR]
      rw [hfRs, ← hS, hR]
      abel
  have hcardP : Fintype.card (Fin K → Bool) =
      Fintype.card ((Σ j : Fin n, Fin (m (ρ j))) ⊕ Fin (2 ^ K - L)) := by
    rw [Fintype.card_sum, hcard, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]
    omega
  let σ : (Fin K → Bool) ≃ (Σ j : Fin n, Fin (m (ρ j))) ⊕ Fin (2 ^ K - L) :=
    Fintype.equivOfCardEq hcardP
  have hle : unitsSpan (fun x y => v x * star (v y)) ≤
      unitsSpan fun a b => V (σ a) * star (V (σ b)) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨x, y⟩, rfl⟩
    exact Submodule.subset_span ⟨(σ.symm (Sum.inl x), σ.symm (Sum.inl y)), by simp [hV]⟩
  refine ⟨K, fun a b => V (σ a) * star (V (σ b)), R, le_max_left _ _, hunits.reindex σ,
    fun a b => mul_mem (hVM _) (star_mem (hVM _)), hRM, hRp, hRε, fun a ha => ?_⟩
  have hS1 : 1 - R = S := by
    rw [hR]
    abel
  refine Submodule.span_induction
    (p := fun a _ => R * a = a * R ∧
      (1 - R) * a ∈ unitsSpan fun a b => V (σ a) * star (V (σ b))) ?_ ?_ ?_ ?_ (hspan a ha)
  · rintro _ ⟨⟨j, l⟩, rfl⟩
    obtain ⟨h1, h2⟩ := hv3 j l
    refine ⟨?_, ?_⟩
    · rw [hR, sub_mul, mul_sub, one_mul, mul_one, h1]
    · rw [hS1]
      exact hle h2
  · exact ⟨by simp, by simp⟩
  · intro a b _ _ ha hb
    exact ⟨by rw [mul_add, add_mul, ha.1, hb.1], by rw [mul_add]; exact add_mem ha.2 hb.2⟩
  · intro z a _ ha
    exact ⟨by rw [mul_smul_comm, smul_mul_assoc, ha.1],
      by rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ha.2⟩

/-- **Approximation from dyadic matrix units.** In a hyperfinite factor `M` of type II₁,
finitely many elements of `M` are approximated within `ε` in trace norm by elements of the span
of one system of `2 ^ k × 2 ^ k` matrix units of `M` with sum `1`, `k ≥ k₀`. -/
theorem IsIIOneFactor.exists_dyadic_units_near (hM : M.IsIIOneFactor) (hyp : M.IsHyperfiniteB)
    (hΞ : M.IsTraceSeq Ξ) {m : ℕ} (x : Fin m → H →L[ℂ] H) (hx : ∀ i, x i ∈ M) (k₀ : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (k : ℕ) (e : (Fin k → Bool) → (Fin k → Bool) → H →L[ℂ] H), k₀ ≤ k ∧
      IsMatrixUnitsOf e 1 ∧ (∀ a b, e a b ∈ M) ∧
      ∀ i, ∃ y ∈ unitsSpan e, ‖ampApply Ξ (x i - y)‖ < ε := by
  obtain ⟨A, hmono, hfin, hAM, hdense⟩ := hyp.exists_chain_dense Ξ
  exact exists_dyadic_units_near_of_units hmono hdense (fun n k₁ δ hδ => by
    have := hfin n
    exact hM.exists_dyadic_units_of_finiteDimensional hΞ (A n) (hAM n) k₁ hδ) x hx k₀ hε

end VonNeumannAlgebra
