/-
Matrix entries of lattice representations as tests for the PBW family.
-/
import Canon.Lemmas.QuantumGroup.HadicPBW.CartanDiagonal
import Canon.Lemmas.QuantumGroup.HadicPBW.LatticeRep
import Canon.Lemmas.QuantumGroup.HighestWeight.GradedAction
import Canon.Lemmas.QuantumGroup.HighestWeight.Pairing
import Canon.Lemmas.QuantumGroup.PBW.BraidOp
import Canon.Lemmas.QuantumGroup.PBW.DividedBasis
import Canon.Lemmas.QuantumGroup.RootVectorMap
import Canon.Lemmas.RootSystem.WordPositivity
import Canon.QuantumGroup.Grading
import Canon.QuantumGroup.Triangular

/-!
# Tests for the PBW family of `U_h(𝔤)`

The matrix entries of the lattice representations on the simple modules of large dominant
weights separate the members of the PBW family of `U_h(𝔤)`.
-/

open PowerSeries

namespace QuantumGroup

namespace UhB

section Combinatorics

variable {I : Type*} [Fintype I] (C : CartanDatum I)

/-- The sum of the coordinates of a non-negative element of the root lattice, counted by
`Finsupp.sum` with values in the natural numbers. -/
theorem natCast_sum_toNat {γ : I →₀ ℤ} (hγ : 0 ≤ γ) :
    (((γ.sum fun _ a => a.toNat : ℕ)) : ℤ) = ∑ i, γ i := by
  rw [Finsupp.sum, Nat.cast_sum]
  rw [← Finset.sum_subset (Finset.subset_univ γ.support) fun i _ hi => by
    simpa using hi]
  exact Finset.sum_congr rfl fun i _ => Int.toNat_of_nonneg (Finsupp.le_def.mp hγ i)

/-- For a reduced word, the height of the weight of an ordered monomial is the sum of the
coordinates of its weight `∑ r, n r • γ_r`. -/
theorem natCast_pbwDeg {w : List I} (hw : C.IsReducedWord w) (n : Fin w.length → ℕ) :
    ((pbwDeg C w n : ℕ) : ℤ) = ∑ i, (∑ r, n r • C.wordRoot w r) i := by
  rw [pbwDeg, Nat.cast_sum]
  simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, nsmul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Nat.cast_mul, natCast_sum_toNat (CartanDatum.IsReducedWord.wordRoot_nonneg C hw r),
    Finset.mul_sum]

/-- For a reduced word, every exponent of an ordered monomial is at most the height of its
weight: the roots of the word are positive. -/
theorem le_pbwDeg {w : List I} (hw : C.IsReducedWord w) (n : Fin w.length → ℕ)
    (r : Fin w.length) : n r ≤ pbwDeg C w n := by
  have h0 := CartanDatum.IsReducedWord.wordRoot_nonneg C hw r
  obtain ⟨i, hi⟩ : ∃ i, C.wordRoot w r i ≠ 0 := by
    by_contra hcon
    exact C.wordRoot_ne_zero w r (Finsupp.ext fun i => not_not.mp fun hi => hcon ⟨i, hi⟩)
  have h1 : 1 ≤ (C.wordRoot w r).sum fun _ a => a.toNat := by
    have h2 : (C.wordRoot w r i).toNat ≤ (C.wordRoot w r).sum fun _ a => a.toNat :=
      Finset.single_le_sum (f := fun j => (C.wordRoot w r j).toNat) (fun _ _ => Nat.zero_le _)
        (Finsupp.mem_support_iff.mpr hi)
    have h3 : 0 ≤ C.wordRoot w r i := Finsupp.le_def.mp h0 i
    omega
  calc n r = n r * 1 := (mul_one _).symm
    _ ≤ n r * ((C.wordRoot w r).sum fun _ a => a.toNat) := Nat.mul_le_mul_left _ h1
    _ ≤ pbwDeg C w n :=
      Finset.single_le_sum (f := fun r => n r * ((C.wordRoot w r).sum fun _ a => a.toNat))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)

/-- For a reduced word, only finitely many ordered monomials have a given weight. -/
theorem finite_setOf_sum_smul_wordRoot_eq {w : List I} (hw : C.IsReducedWord w) (β : I →₀ ℤ) :
    {n : Fin w.length → ℕ | ∑ r, n r • C.wordRoot w r = β}.Finite := by
  refine Set.Finite.subset
    (Fintype.piFinset fun _ : Fin w.length => Finset.range ((∑ i, β i).toNat + 1)).finite_toSet
    fun n hn => ?_
  have hn : ∑ r, n r • C.wordRoot w r = β := hn
  rw [Finset.mem_coe, Fintype.mem_piFinset]
  intro r
  rw [Finset.mem_range]
  have h1 := le_pbwDeg C hw n r
  have h2 := natCast_pbwDeg C hw n
  rw [hn] at h2
  omega

/-- Two integer vectors, one below the other, with sums of coordinates in the opposite order
are equal. -/
theorem eq_of_le_of_sum_le {β β' : I → ℤ} (h : ∀ i, β i ≤ β' i)
    (hs : ∑ i, β' i ≤ ∑ i, β i) : β = β' := by
  funext i
  by_contra hne
  have h1 : β i < β' i := lt_of_le_of_ne (h i) hne
  have h2 := Finset.sum_lt_sum (fun j _ => h j) ⟨i, Finset.mem_univ i, h1⟩
  omega

end Combinatorics

section Coordinates

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} {k : Type*} [Field k]
  {q : kˣ} {R : LatticeDatum C Λ} {V : Type*} [AddCommGroup V] [Module k V] [Module (Uq k q R) V]
  [IsScalarTower k (Uq k q R) V] {ι : Type*} (b : Module.Basis ι k V) (wt : ι → Λ →+ ℤ)

/-- In a basis of weight vectors, `K μ` multiplies the coordinate at a basis vector by the
scalar by which it acts on that basis vector. -/
theorem repr_K_smul (hb : ∀ a, b a ∈ weightSpace q R V (wt a)) (μ : Λ) (v : V) (a : ι) :
    b.repr (Uq.K k q R μ • v) a = ((q ^ wt a μ : kˣ) : k) * b.repr v a := by
  classical
  have h : (b.coord a).comp (Algebra.lsmul k k V (Uq.K k q R μ)) =
      ((q ^ wt a μ : kˣ) : k) • b.coord a := b.ext fun a₀ => by
    have hK : Algebra.lsmul k k V (Uq.K k q R μ) (b a₀) = ((q ^ wt a₀ μ : kˣ) : k) • b a₀ :=
      hb a₀ μ
    rw [LinearMap.comp_apply, hK, LinearMap.smul_apply, Module.Basis.coord_apply,
      Module.Basis.coord_apply, map_smul, Finsupp.smul_apply, Module.Basis.repr_self,
      smul_eq_mul, smul_eq_mul, Finsupp.single_apply]
    split_ifs with h
    · rw [h]
    · rw [mul_zero, mul_zero]
  exact LinearMap.congr_fun h v

/-- In a basis of weight vectors, a vector of weight `μ` has no coordinate at the basis vectors
of the other weights. -/
theorem repr_eq_zero_of_mem_weightSpace (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (hb : ∀ a, b a ∈ weightSpace q R V (wt a)) {μ : Λ →+ ℤ} {v : V}
    (hv : v ∈ weightSpace q R V μ) {a : ι} (ha : wt a ≠ μ) : b.repr v a = 0 := by
  by_contra h0
  refine ha (injective_zpow_weight hq (funext fun ν => ?_))
  have h1 := repr_K_smul b wt hb ν v a
  rw [hv ν, map_smul, Finsupp.smul_apply, smul_eq_mul] at h1
  exact (mul_right_cancel₀ h0 h1).symm

/-- In a basis of weight vectors, a vector of weight `μ` is a combination of the basis vectors
of weight `μ`. -/
theorem mem_span_of_mem_weightSpace (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (hb : ∀ a, b a ∈ weightSpace q R V (wt a)) {μ : Λ →+ ℤ} {v : V}
    (hv : v ∈ weightSpace q R V μ) : v ∈ Submodule.span k (b '' {a | wt a = μ}) := by
  refine Submodule.span_mono (Set.image_mono fun a ha => ?_) (b.mem_span_repr_support v)
  by_contra hne
  exact (Finsupp.mem_support_iff.mp ha) (repr_eq_zero_of_mem_weightSpace b wt hq hb hv hne)

/-- The matrix of the action of `K μ` in a basis of weight vectors is diagonal. -/
theorem toMatrix_lsmul_K [Fintype ι] [DecidableEq ι]
    (hb : ∀ a, b a ∈ weightSpace q R V (wt a)) (μ : Λ) :
    LinearMap.toMatrix b b (Algebra.lsmul k k V (Uq.K k q R μ)) =
      Matrix.diagonal fun a => ((q ^ wt a μ : kˣ) : k) := by
  ext a' a
  have hK : Algebra.lsmul k k V (Uq.K k q R μ) (b a) = ((q ^ wt a μ : kˣ) : k) • b a := hb a μ
  rw [LinearMap.toMatrix_apply, hK, map_smul, Finsupp.smul_apply,
    Module.Basis.repr_self, smul_eq_mul, Finsupp.single_apply, Matrix.diagonal_apply]
  split_ifs with h1 h2 h2
  · rw [mul_one, h1]
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · rw [mul_zero]

end Coordinates

section Divided

variable {I : Type*} [DecidableEq I] {k : Type*} [Field k] {q : kˣ} {C : CartanDatum I}

/-- If the root vectors `e_r` of a word are homogeneous of degrees `γ_r`, the ordered monomial
`E^(n)` in their divided powers is homogeneous of degree `∑ r, n r • γ_r`. -/
theorem pbwDividedE_mem_gradedPart (w : List I)
    (hEg : ∀ r : Fin w.length,
      rootVectorE q C (Uq.E k q (RootDatum.rootLattice C)) (Uq.F k q (RootDatum.rootLattice C))
          (fun i => Uq.K k q (RootDatum.rootLattice C) (Finsupp.single i 1))
          (fun i => Uq.K k q (RootDatum.rootLattice C) (Finsupp.single i (-1))) w r ∈
        Uq.gradedPart k q (RootDatum.rootLattice C) (C.wordRoot w r))
    (n : Fin w.length → ℕ) :
    pbwDividedE q C (Uq.E k q (RootDatum.rootLattice C)) (Uq.F k q (RootDatum.rootLattice C))
        (fun i => Uq.K k q (RootDatum.rootLattice C) (Finsupp.single i 1))
        (fun i => Uq.K k q (RootDatum.rootLattice C) (Finsupp.single i (-1))) w n ∈
      Uq.gradedPart k q (RootDatum.rootLattice C) (∑ r, n r • C.wordRoot w r) := by
  rw [pbwDividedE_eq_smul]
  exact Submodule.smul_mem _ _ (Uq.prod_reverse_ofFn_mem_gradedPart
    (R := RootDatum.rootLattice C) _ _ fun r => SetLike.pow_mem_graded (n r) (hEg r))

/-- If `q` is not a root of unity and the monomials in the root vectors `e_r` of a word, in
decreasing order, are independent and span the positive part, then the ordered monomials
`E^(n)` in their divided powers are independent and lie in the positive part. -/
theorem linearIndependent_pbwDividedE_and_mem_posPart (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (w : List I)
    (hE : LinearIndependent k (fun n : Fin w.length → ℕ =>
      (List.ofFn fun r => rootVectorE q C (Uq.E k q (RootDatum.rootLattice C))
        (Uq.F k q (RootDatum.rootLattice C))
        (fun i => Uq.K k q (RootDatum.rootLattice C) (Finsupp.single i 1))
        (fun i => Uq.K k q (RootDatum.rootLattice C) (Finsupp.single i (-1))) w r ^
          n r).reverse.prod))
    (hEs : Submodule.span k (Set.range fun n : Fin w.length → ℕ =>
      (List.ofFn fun r => rootVectorE q C (Uq.E k q (RootDatum.rootLattice C))
        (Uq.F k q (RootDatum.rootLattice C))
        (fun i => Uq.K k q (RootDatum.rootLattice C) (Finsupp.single i 1))
        (fun i => Uq.K k q (RootDatum.rootLattice C) (Finsupp.single i (-1))) w r ^
          n r).reverse.prod) =
      Subalgebra.toSubmodule (Uq.posPart k q (RootDatum.rootLattice C))) :
    LinearIndependent k (pbwDividedE q C (Uq.E k q (RootDatum.rootLattice C))
        (Uq.F k q (RootDatum.rootLattice C))
        (fun i => Uq.K k q (RootDatum.rootLattice C) (Finsupp.single i 1))
        (fun i => Uq.K k q (RootDatum.rootLattice C) (Finsupp.single i (-1))) w) ∧
      ∀ n, pbwDividedE q C (Uq.E k q (RootDatum.rootLattice C))
        (Uq.F k q (RootDatum.rootLattice C))
        (fun i => Uq.K k q (RootDatum.rootLattice C) (Finsupp.single i 1))
        (fun i => Uq.K k q (RootDatum.rootLattice C) (Finsupp.single i (-1))) w n ∈
          Uq.posPart k q (RootDatum.rootLattice C) := by
  obtain ⟨h1, h2⟩ := linearIndependent_and_span_of_eq_smul
    (y := pbwDividedE q C (Uq.E k q (RootDatum.rootLattice C))
      (Uq.F k q (RootDatum.rootLattice C))
      (fun i => Uq.K k q (RootDatum.rootLattice C) (Finsupp.single i 1))
      (fun i => Uq.K k q (RootDatum.rootLattice C) (Finsupp.single i (-1))) w)
    (fun n => ∏ r, Ring.inverse (qFactorial (q ^ C.d (w.get r)) (n r)))
    (fun n => Finset.prod_ne_zero_iff.mpr fun r _ => by
      rw [Ring.inverse_eq_inv']
      exact inv_ne_zero (qFactorial_ne_zero _
        (Uq.zpow_eq_one_of_pow_ne_one hq (C.d_pos _).ne') _))
    (fun n => pbwDividedE_eq_smul q C _ _ _ _ w n) hE
  refine ⟨h1, fun n => ?_⟩
  have h3 : pbwDividedE q C (Uq.E k q (RootDatum.rootLattice C))
      (Uq.F k q (RootDatum.rootLattice C))
      (fun i => Uq.K k q (RootDatum.rootLattice C) (Finsupp.single i 1))
      (fun i => Uq.K k q (RootDatum.rootLattice C) (Finsupp.single i (-1))) w n ∈
      Submodule.span k (Set.range (pbwDividedE q C (Uq.E k q (RootDatum.rootLattice C))
        (Uq.F k q (RootDatum.rootLattice C))
        (fun i => Uq.K k q (RootDatum.rootLattice C) (Finsupp.single i 1))
        (fun i => Uq.K k q (RootDatum.rootLattice C) (Finsupp.single i (-1))) w)) :=
    Submodule.subset_span ⟨n, rfl⟩
  rw [h2, hEs] at h3
  exact h3

/-- If `q` is not a root of unity and the ordered monomials in the root vectors `f_r` of a word
are independent and span the negative part, then the ordered monomials `F^(m)` in their divided
powers are independent and lie in the negative part. -/
theorem linearIndependent_pbwDividedF_and_mem_negPart (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (w : List I)
    (hF : LinearIndependent k (pbwMonomialF q C (Uq.E k q (RootDatum.rootLattice C))
      (Uq.F k q (RootDatum.rootLattice C))
      (fun i => Uq.K k q (RootDatum.rootLattice C) (Finsupp.single i 1))
      (fun i => Uq.K k q (RootDatum.rootLattice C) (Finsupp.single i (-1))) w))
    (hFs : Submodule.span k (Set.range (pbwMonomialF q C (Uq.E k q (RootDatum.rootLattice C))
      (Uq.F k q (RootDatum.rootLattice C))
      (fun i => Uq.K k q (RootDatum.rootLattice C) (Finsupp.single i 1))
      (fun i => Uq.K k q (RootDatum.rootLattice C) (Finsupp.single i (-1))) w)) =
      Subalgebra.toSubmodule (Uq.negPart k q (RootDatum.rootLattice C))) :
    LinearIndependent k (pbwDividedF q C (Uq.E k q (RootDatum.rootLattice C))
        (Uq.F k q (RootDatum.rootLattice C))
        (fun i => Uq.K k q (RootDatum.rootLattice C) (Finsupp.single i 1))
        (fun i => Uq.K k q (RootDatum.rootLattice C) (Finsupp.single i (-1))) w) ∧
      ∀ m, pbwDividedF q C (Uq.E k q (RootDatum.rootLattice C))
        (Uq.F k q (RootDatum.rootLattice C))
        (fun i => Uq.K k q (RootDatum.rootLattice C) (Finsupp.single i 1))
        (fun i => Uq.K k q (RootDatum.rootLattice C) (Finsupp.single i (-1))) w m ∈
          Uq.negPart k q (RootDatum.rootLattice C) := by
  obtain ⟨h1, h2⟩ := linearIndependent_and_span_of_eq_smul
    (y := pbwDividedF q C (Uq.E k q (RootDatum.rootLattice C))
      (Uq.F k q (RootDatum.rootLattice C))
      (fun i => Uq.K k q (RootDatum.rootLattice C) (Finsupp.single i 1))
      (fun i => Uq.K k q (RootDatum.rootLattice C) (Finsupp.single i (-1))) w)
    (fun m => ∏ r, Ring.inverse (qFactorial (q ^ C.d (w.get r)) (m r)))
    (fun m => Finset.prod_ne_zero_iff.mpr fun r _ => by
      rw [Ring.inverse_eq_inv']
      exact inv_ne_zero (qFactorial_ne_zero _
        (Uq.zpow_eq_one_of_pow_ne_one hq (C.d_pos _).ne') _))
    (fun m => pbwDividedF_eq_smul q C _ _ _ _ w m) hF
  refine ⟨h1, fun m => ?_⟩
  have h3 : pbwDividedF q C (Uq.E k q (RootDatum.rootLattice C))
      (Uq.F k q (RootDatum.rootLattice C))
      (fun i => Uq.K k q (RootDatum.rootLattice C) (Finsupp.single i 1))
      (fun i => Uq.K k q (RootDatum.rootLattice C) (Finsupp.single i (-1))) w m ∈
      Submodule.span k (Set.range (pbwDividedF q C (Uq.E k q (RootDatum.rootLattice C))
        (Uq.F k q (RootDatum.rootLattice C))
        (fun i => Uq.K k q (RootDatum.rootLattice C) (Finsupp.single i 1))
        (fun i => Uq.K k q (RootDatum.rootLattice C) (Finsupp.single i (-1))) w)) :=
    Submodule.subset_span ⟨m, rfl⟩
  rw [h2, hFs] at h3
  exact h3

end Divided

section Transfer

variable {I : Type*} [DecidableEq I] (k : Type*) [Field k] [Algebra ℚ k] (C : CartanDatum I)
  (t : k⟦X⟧)

variable {A A' B : Type*} [Ring A] [Algebra k⟦X⟧ A] [Ring A']
  [Algebra (FractionRing k⟦X⟧) A'] [Ring B] [Algebra k⟦X⟧ B] [Algebra (FractionRing k⟦X⟧) B]
  [IsScalarTower k⟦X⟧ (FractionRing k⟦X⟧) B]

/-- Two algebra homomorphisms, over `k⟦X⟧` and over its field of fractions, that agree on four
families of elements agree on the ordered monomials in the divided powers of their root vectors
`E_γ`, formed at `q = e^{t h}` and at its image in the field of fractions. -/
theorem map_pbwDividedE_eq (φ : A →ₐ[k⟦X⟧] B) (ψ : A' →ₐ[FractionRing k⟦X⟧] B)
    (e f g ginv : I → A) (e' f' g' ginv' : I → A') (he : ∀ i, φ (e i) = ψ (e' i))
    (hf : ∀ i, φ (f i) = ψ (f' i)) (hg : ∀ i, φ (g i) = ψ (g' i))
    (hginv : ∀ i, φ (ginv i) = ψ (ginv' i)) (w : List I) (n : Fin w.length → ℕ) :
    φ (pbwDividedE (UhB.q k t) C e f g ginv w n) =
      ψ (pbwDividedE (qFrac k t) C e' f' g' ginv' w n) := by
  rw [map_pbwDividedE, map_pbwDividedE, qFrac,
    pbwDividedE_baseChange (UhB.q k t) C fun i n => isUnit_qFactorial_q_pow k t (C.d i) n]
  simp only [he, hf, hg, hginv]

/-- Two algebra homomorphisms, over `k⟦X⟧` and over its field of fractions, that agree on four
families of elements agree on the ordered monomials in the divided powers of their root vectors
`F_γ`, formed at `q = e^{t h}` and at its image in the field of fractions. -/
theorem map_pbwDividedF_eq (φ : A →ₐ[k⟦X⟧] B) (ψ : A' →ₐ[FractionRing k⟦X⟧] B)
    (e f g ginv : I → A) (e' f' g' ginv' : I → A') (he : ∀ i, φ (e i) = ψ (e' i))
    (hf : ∀ i, φ (f i) = ψ (f' i)) (hg : ∀ i, φ (g i) = ψ (g' i))
    (hginv : ∀ i, φ (ginv i) = ψ (ginv' i)) (w : List I) (n : Fin w.length → ℕ) :
    φ (pbwDividedF (UhB.q k t) C e f g ginv w n) =
      ψ (pbwDividedF (qFrac k t) C e' f' g' ginv' w n) := by
  rw [map_pbwDividedF, map_pbwDividedF, qFrac,
    pbwDividedF_baseChange (UhB.q k t) C fun i n => isUnit_qFactorial_q_pow k t (C.d i) n]
  simp only [he, hf, hg, hginv]

end Transfer

section Kernel

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type*} [Field k]
  {q : kˣ}

/-- In a basis of weight vectors of a module over the quantum group of the root lattice, the
image of a basis vector of weight `y a` under a homogeneous element of degree `μ` has no
coordinate at the basis vectors of weights other than `y a + μ`. -/
theorem repr_smul_eq_zero_of_mem_gradedPart {V : Type*} [AddCommGroup V] [Module k V]
    [Module (Uq k q (RootDatum.rootLattice C)) V]
    [IsScalarTower k (Uq k q (RootDatum.rootLattice C)) V] (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    {ι : Type*} (b : Module.Basis ι k V) (y : ι → I → ℤ)
    (hb : ∀ a, b a ∈ weightSpace q (RootDatum.rootLattice C) V (C.weight (y a)))
    {μ : I →₀ ℤ} {u : Uq k q (RootDatum.rootLattice C)}
    (hu : u ∈ Uq.gradedPart k q (RootDatum.rootLattice C) μ) {a a' : ι}
    (h : y a' ≠ y a + C.toWeight ⇑μ) : b.repr (u • b a) a' = 0 :=
  repr_eq_zero_of_mem_weightSpace b (fun a => C.weight (y a)) hq hb
    (Uq.smul_mem_weightSpace_of_mem_gradedPart hu (hb a)) fun h' => h (C.weight_injective h')

omit [Fintype I] in
/-- A non-negative element of the root lattice is the sum of the simple roots of a multiset. -/
theorem exists_multiset_count_eq {η : I →₀ ℤ} (hη : 0 ≤ η) :
    ∃ ν : Multiset I, ∀ i, (ν.count i : ℤ) = η i := by
  refine ⟨Finsupp.toMultiset (η.mapRange Int.toNat rfl), fun i => ?_⟩
  rw [Finsupp.count_toMultiset, Finsupp.mapRange_apply]
  exact Int.toNat_of_nonneg (Finsupp.le_def.mp hη i)

/-- In the simple module of a dominant highest weight with coordinates `x i`, a homogeneous
element of the negative part of degree `-η`, with `0 ≤ η i ≤ x i` for all `i`, that kills the
highest weight vector is zero. -/
theorem eq_zero_of_smul_simpleVac_eq_zero (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (x : I → ℕ) {η : I →₀ ℤ} (hη : 0 ≤ η)
    (hηx : ∀ i, η i ≤ x i) {X : Uq k q (RootDatum.rootLattice C)}
    (hX : X ∈ Uq.negPart k q (RootDatum.rootLattice C))
    (hXη : X ∈ Uq.gradedPart k q (RootDatum.rootLattice C) (-η))
    (h : X • simpleVac q (RootDatum.rootLattice C) (C.weight fun i => (x i : ℤ)) = 0) :
    X = 0 := by
  obtain ⟨ν, hν⟩ := exists_multiset_count_eq hη
  have h1 : (ν.map (RootDatum.rootLattice C).root).sum = η :=
    Finsupp.ext fun i => by rw [Uq.sum_map_root_apply, hν]
  refine Uq.eq_zero_of_smul_simpleVac_eq_zero hC hq x (ν := ν) (fun i => ?_) hX (h1 ▸ hXη) h
  have h2 := hηx i
  rw [← hν i] at h2
  exact_mod_cast h2

/-- In the simple module of a dominant highest weight with coordinates `x i`, a homogeneous
element of the positive part of degree `B`, with `0 ≤ B i ≤ x i` for all `i`, that kills the
weight space of weight `x - B` is zero. -/
theorem eq_zero_of_smul_weightSpace_eq_zero (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (x : I → ℕ) {B : I →₀ ℤ} (hB : 0 ≤ B)
    (hBx : ∀ i, B i ≤ x i) {X : Uq k q (RootDatum.rootLattice C)}
    (hX : X ∈ Uq.posPart k q (RootDatum.rootLattice C))
    (hXB : X ∈ Uq.gradedPart k q (RootDatum.rootLattice C) B)
    (h : ∀ v ∈ weightSpace q (RootDatum.rootLattice C)
        (SimpleModule q (RootDatum.rootLattice C) (C.weight fun i => (x i : ℤ)))
        (C.weight ((fun i => (x i : ℤ)) - C.toWeight ⇑B)), X • v = 0) : X = 0 := by
  obtain ⟨ν, hν⟩ := exists_multiset_count_eq hB
  have h1 : (ν.map (RootDatum.rootLattice C).root).sum = B :=
    Finsupp.ext fun i => by rw [Uq.sum_map_root_apply, hν]
  have h2 : (fun i => (ν.count i : ℤ)) = ⇑B := funext hν
  have h3 : X ∈ Uq.posSub q (RootDatum.rootLattice C) := by
    rw [Uq.posSub_eq_posPart]
    exact hX
  refine Uq.eq_zero_of_smul_weightSpace_simpleModule_eq_zero hC hq x (ν := ν) (fun i => ?_) h3
    (h1 ▸ hXB) (h2 ▸ h)
  have h4 := hBx i
  rw [← hν i] at h4
  exact_mod_cast h4

/-- **The matrix of tests has trivial kernel.**  In the simple module `L(x)` of a dominant
highest weight, with a basis of weight vectors, let `f m` be independent homogeneous elements
of the negative part of degree `-η` and `e n` independent homogeneous elements of the positive
part of degree `B`, with `0 ≤ η ≤ x` and `0 ≤ B ≤ x`.  If a combination of the elements
`f m * K η * e n` has vanishing matrix entries from the basis vectors of weight `x - B` to
those of weight `x - η`, then its coefficients vanish. -/
theorem eq_zero_of_forall_sum_mul_repr_eq_zero (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (x : I → ℕ) {ι : Type*}
    (b : Module.Basis ι k
      (SimpleModule q (RootDatum.rootLattice C) (C.weight fun i => (x i : ℤ))))
    (y : ι → I → ℤ)
    (hb : ∀ a, b a ∈ weightSpace q (RootDatum.rootLattice C)
      (SimpleModule q (RootDatum.rootLattice C) (C.weight fun i => (x i : ℤ))) (C.weight (y a)))
    {M N : Type*} (f : M → Uq k q (RootDatum.rootLattice C))
    (e : N → Uq k q (RootDatum.rootLattice C)) (hf : LinearIndependent k f)
    (he : LinearIndependent k e) {η B : I →₀ ℤ} (hη : 0 ≤ η) (hηx : ∀ i, η i ≤ x i)
    (hB : 0 ≤ B) (hBx : ∀ i, B i ≤ x i) (Tm : Finset M) (Tn : Finset N)
    (hfneg : ∀ m ∈ Tm, f m ∈ Uq.negPart k q (RootDatum.rootLattice C))
    (hfdeg : ∀ m ∈ Tm, f m ∈ Uq.gradedPart k q (RootDatum.rootLattice C) (-η))
    (hepos : ∀ n ∈ Tn, e n ∈ Uq.posPart k q (RootDatum.rootLattice C))
    (hedeg : ∀ n ∈ Tn, e n ∈ Uq.gradedPart k q (RootDatum.rootLattice C) B)
    (p : M → N → k)
    (h : ∀ a' a, y a' = (fun i => (x i : ℤ)) - C.toWeight ⇑η →
      y a = (fun i => (x i : ℤ)) - C.toWeight ⇑B →
      ∑ m ∈ Tm, ∑ n ∈ Tn, p m n *
        b.repr ((f m * Uq.K k q (RootDatum.rootLattice C) η * e n) • b a) a' = 0) :
    ∀ m ∈ Tm, ∀ n ∈ Tn, p m n = 0 := by
  classical
  obtain ⟨-, hv, hEv⟩ := isHighestWeightVector_simpleVac q (RootDatum.rootLattice C)
    (C.weight fun i => (x i : ℤ))
  have htop := Uq.weightSpace_highest_eq_span hC hq hv hEv
    (span_simpleVac q (RootDatum.rootLattice C) (C.weight fun i => (x i : ℤ)))
  -- the vectors `e n • b a` are multiples of the highest weight vector
  have hS : ∀ n ∈ Tn, ∀ a, y a = (fun i => (x i : ℤ)) - C.toWeight ⇑B → ∃ s : k,
      e n • b a = s • simpleVac q (RootDatum.rootLattice C) (C.weight fun i => (x i : ℤ)) := by
    intro n hn a ha
    have h1 := Uq.smul_mem_weightSpace_of_mem_gradedPart (hedeg n hn) (hb a)
    rw [ha, sub_add_cancel, htop] at h1
    obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp h1
    exact ⟨s, hs.symm⟩
  choose! s hs using hS
  have hκ : ((q ^ (C.weight fun i => (x i : ℤ)) η : kˣ) : k) ≠ 0 := Units.ne_zero _
  -- the combination kills the basis vectors of weight `x - B`
  have hV : ∀ a, y a = (fun i => (x i : ℤ)) - C.toWeight ⇑B →
      ∑ m ∈ Tm, ∑ n ∈ Tn,
        p m n • (f m * Uq.K k q (RootDatum.rootLattice C) η * e n) • b a = 0 := by
    intro a ha
    refine b.ext_elem fun a' => ?_
    rw [map_zero, Finsupp.zero_apply, map_sum, Finsupp.finsetSum_apply]
    simp only [map_sum, Finsupp.finsetSum_apply, map_smul, Finsupp.smul_apply, smul_eq_mul]
    by_cases ha' : y a' = (fun i => (x i : ℤ)) - C.toWeight ⇑η
    · exact h a' a ha' ha
    · refine Finset.sum_eq_zero fun m hm => Finset.sum_eq_zero fun n hn => ?_
      have hu : f m * Uq.K k q (RootDatum.rootLattice C) η * e n ∈
          Uq.gradedPart k q (RootDatum.rootLattice C) (-η + 0 + B) :=
        SetLike.mul_mem_graded (SetLike.mul_mem_graded (hfdeg m hm)
          (Uq.K_mem_gradedPart k q (RootDatum.rootLattice C) η)) (hedeg n hn)
      rw [repr_smul_eq_zero_of_mem_gradedPart hq b y hb hu, mul_zero]
      intro hcon
      apply ha'
      rw [hcon, ha, add_zero]
      simp only [Finsupp.coe_add, Finsupp.coe_neg, CartanDatum.toWeight_add,
        CartanDatum.toWeight_neg]
      abel
  -- the coefficients of the `f m` on the highest weight vector vanish
  have hc : ∀ a, y a = (fun i => (x i : ℤ)) - C.toWeight ⇑B →
      ∀ m ∈ Tm, ∑ n ∈ Tn, p m n * s n a = 0 := by
    intro a ha m hm
    have hY : (∑ m ∈ Tm, (∑ n ∈ Tn, p m n * (s n a *
        ((q ^ (C.weight fun i => (x i : ℤ)) η : kˣ) : k))) • f m) •
        simpleVac q (RootDatum.rootLattice C) (C.weight fun i => (x i : ℤ)) = 0 := by
      rw [← hV a ha, Finset.sum_smul]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [smul_assoc, Finset.sum_smul]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [mul_smul, mul_smul (f m * _), hs n hn a ha, smul_comm _ (s n a), mul_smul (f m),
        hv η, smul_comm (f m), mul_smul]
    have hY0 := eq_zero_of_smul_simpleVac_eq_zero hC hq x hη hηx
      (Subalgebra.sum_mem _ fun m hm => Subalgebra.smul_mem _ (hfneg m hm) _)
      (Submodule.sum_mem _ fun m hm => Submodule.smul_mem _ _ (hfdeg m hm)) hY
    have h1 := linearIndependent_iff'.mp hf Tm _ hY0 m hm
    simp only [← mul_assoc, ← Finset.sum_mul] at h1
    exact (mul_eq_zero.mp h1).resolve_right hκ
  -- the combinations of the `e n` kill the weight space of weight `x - B`
  intro m hm
  have hX : ∀ v ∈ weightSpace q (RootDatum.rootLattice C)
      (SimpleModule q (RootDatum.rootLattice C) (C.weight fun i => (x i : ℤ)))
      (C.weight ((fun i => (x i : ℤ)) - C.toWeight ⇑B)), (∑ n ∈ Tn, p m n • e n) • v = 0 := by
    intro v hv'
    have h1 := mem_span_of_mem_weightSpace b (fun a => C.weight (y a)) hq hb hv'
    have h2 : Submodule.span k (b '' {a | C.weight (y a) =
        C.weight ((fun i => (x i : ℤ)) - C.toWeight ⇑B)}) ≤
        LinearMap.ker (Algebra.lsmul k k (SimpleModule q (RootDatum.rootLattice C)
          (C.weight fun i => (x i : ℤ))) (∑ n ∈ Tn, p m n • e n)) := by
      rw [Submodule.span_le]
      rintro _ ⟨a, ha, rfl⟩
      have ha' : y a = (fun i => (x i : ℤ)) - C.toWeight ⇑B := C.weight_injective ha
      show (∑ n ∈ Tn, p m n • e n) • b a = 0
      rw [Finset.sum_smul, ← zero_smul k (simpleVac q (RootDatum.rootLattice C)
        (C.weight fun i => (x i : ℤ))), ← hc a ha' m hm, Finset.sum_smul]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [smul_assoc, hs n hn a ha', mul_smul]
    exact h2 h1
  have hX0 := eq_zero_of_smul_weightSpace_eq_zero hC hq x hB hBx
    (Subalgebra.sum_mem _ fun n hn => Subalgebra.smul_mem _ (hepos n hn) _)
    (Submodule.sum_mem _ fun n hn => Submodule.smul_mem _ _ (hedeg n hn)) hX
  exact linearIndependent_iff'.mp he Tn _ hX0

end Kernel

section Matrices

variable {n : Type*} [Fintype n] [DecidableEq n] {S : Type*} [CommRing S]

/-- An entry of a product `P * D * Q` with `D` diagonal, when the diagonal entries of `D` are
all equal to `c` at the indices where the relevant column of `Q` does not vanish. -/
theorem mul_diagonal_mul_apply_eq (P Q : Matrix n n S) (δ : n → S) (a' a : n) (c : S)
    (h : ∀ b, Q b a ≠ 0 → δ b = c) :
    (P * Matrix.diagonal δ * Q) a' a = c * (P * Q) a' a := by
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.mul_diagonal]
  by_cases hQ : Q b a = 0
  · rw [hQ, mul_zero, mul_zero, mul_zero]
  · rw [h b hQ]
    ring

/-- An entry of a product `P * D * Q` with `D` diagonal vanishes when, at every index, the
relevant row of `P` or the relevant column of `Q` vanishes. -/
theorem mul_diagonal_mul_apply_eq_zero (P Q : Matrix n n S) (δ : n → S) (a' a : n)
    (h : ∀ b, P a' b = 0 ∨ Q b a = 0) : (P * Matrix.diagonal δ * Q) a' a = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [Matrix.mul_diagonal]
  rcases h b with h | h
  · rw [h, zero_mul, zero_mul]
  · rw [h, mul_zero]

end Matrices

section Tests

variable {I : Type*} [DecidableEq I] (k : Type*) [Field k] [Algebra ℚ k] (C : CartanDatum I)
  (t : k⟦X⟧)

omit [DecidableEq I] in
/-- The image in the field of fractions of a power of `q = e^{t h}` is the power of the image
of `q`. -/
theorem algebraMap_q_zpow (z : ℤ) :
    algebraMap k⟦X⟧ (FractionRing k⟦X⟧) ((UhB.q k t ^ z : (k⟦X⟧)ˣ) : k⟦X⟧) =
      ((qFrac k t ^ z : (FractionRing k⟦X⟧)ˣ) : FractionRing k⟦X⟧) := by
  rw [qFrac, ← map_zpow]
  rfl

/-- The tests of `Hadic.eq_zero_of_hasSum_zero_of_tests` for the family `F^(m) K_m H^κ E^(n)`
of `U_h(𝔤)`, as matrix entries of a lattice representation on the simple module of a large
dominant weight.  The hypotheses `hE`, `hF`, `hdeg` are the PBW theorem over the field of
fractions of `k⟦X⟧`. -/
theorem exists_tests_latticeRep [Fintype I] (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → qFrac k t ^ n ≠ 1) (w : List I) (hw : C.IsLongestWord w)
    (hE : LinearIndependent (FractionRing k⟦X⟧) (fun n : Fin w.length → ℕ =>
        (List.ofFn fun r => rootVectorE (qFrac k t) C
          (Uq.E (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C))
          (Uq.F (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C))
          (fun i => Uq.K (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C)
            (Finsupp.single i 1))
          (fun i => Uq.K (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C)
            (Finsupp.single i (-1))) w r ^ n r).reverse.prod) ∧
      Submodule.span (FractionRing k⟦X⟧) (Set.range fun n : Fin w.length → ℕ =>
        (List.ofFn fun r => rootVectorE (qFrac k t) C
          (Uq.E (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C))
          (Uq.F (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C))
          (fun i => Uq.K (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C)
            (Finsupp.single i 1))
          (fun i => Uq.K (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C)
            (Finsupp.single i (-1))) w r ^ n r).reverse.prod) =
        Subalgebra.toSubmodule
          (Uq.posPart (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C)))
    (hF : LinearIndependent (FractionRing k⟦X⟧)
        (pbwMonomialF (qFrac k t) C
          (Uq.E (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C))
          (Uq.F (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C))
          (fun i => Uq.K (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C)
            (Finsupp.single i 1))
          (fun i => Uq.K (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C)
            (Finsupp.single i (-1))) w) ∧
      Submodule.span (FractionRing k⟦X⟧) (Set.range
        (pbwMonomialF (qFrac k t) C
          (Uq.E (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C))
          (Uq.F (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C))
          (fun i => Uq.K (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C)
            (Finsupp.single i 1))
          (fun i => Uq.K (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C)
            (Finsupp.single i (-1))) w)) =
        Subalgebra.toSubmodule
          (Uq.negPart (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C)))
    (hdeg : ∀ r : Fin w.length,
      rootVectorE (qFrac k t) C
          (Uq.E (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C))
          (Uq.F (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C))
          (fun i => Uq.K (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C)
            (Finsupp.single i 1))
          (fun i => Uq.K (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C)
            (Finsupp.single i (-1))) w r ∈
        Uq.gradedPart (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C)
          (C.wordRoot w r) ∧
      rootVectorF (qFrac k t) C
          (Uq.E (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C))
          (Uq.F (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C))
          (fun i => Uq.K (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C)
            (Finsupp.single i 1))
          (fun i => Uq.K (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C)
            (Finsupp.single i (-1))) w r ∈
        Uq.gradedPart (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C)
          (-C.wordRoot w r))
    (m₀ n₀ : Fin w.length → ℕ) :
    ∃ bound : I → ℕ, ∀ x : I → ℕ, (∀ j, bound j ≤ x j) → ∀ (d : ℕ)
      (b : Module.Basis (Fin d) (FractionRing k⟦X⟧)
        (SimpleModule (qFrac k t) (RootDatum.rootLattice C) (C.weight fun i => (x i : ℤ))))
      (y : Fin d → I → ℤ) (ρ : UhB k C t →ₐ[k⟦X⟧] Matrix (Fin d) (Fin d) k⟦X⟧),
      (∀ a, b a ∈ weightSpace (qFrac k t) (RootDatum.rootLattice C)
        (SimpleModule (qFrac k t) (RootDatum.rootLattice C) (C.weight fun i => (x i : ℤ)))
        (C.weight (y a))) →
      (∀ i, ρ (UhB.H k C t i) = Matrix.diagonal fun a => ((y a i : ℤ) : k⟦X⟧)) →
      (∀ i, (ρ (UhB.E k C t i)).map (algebraMap k⟦X⟧ (FractionRing k⟦X⟧)) =
        LinearMap.toMatrix b b (Algebra.lsmul (FractionRing k⟦X⟧) (FractionRing k⟦X⟧)
          (SimpleModule (qFrac k t) (RootDatum.rootLattice C) (C.weight fun i => (x i : ℤ)))
          (Uq.E (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C) i))) →
      (∀ i, (ρ (UhB.F k C t i)).map (algebraMap k⟦X⟧ (FractionRing k⟦X⟧)) =
        LinearMap.toMatrix b b (Algebra.lsmul (FractionRing k⟦X⟧) (FractionRing k⟦X⟧)
          (SimpleModule (qFrac k t) (RootDatum.rootLattice C) (C.weight fun i => (x i : ℤ)))
          (Uq.F (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C) i))) →
      ∃ (T : Finset ((Fin w.length → ℕ) × (Fin w.length → ℕ))) (𝒥 : Type)
        (σ : 𝒥 → Fin d × Fin d)
        (c : 𝒥 → (Fin w.length → ℕ) × (Fin w.length → ℕ) → k⟦X⟧),
        (m₀, n₀) ∈ T ∧ (∀ τ ∈ T, pbwDeg C w τ.2 = pbwDeg C w n₀) ∧
        (∀ j m n κ, (m, n) ∈ T →
          ρ (pbwFamily k C t w (m, n, κ)) (σ j).1 (σ j).2 =
            (κ.prod fun i a => ((C.d i * x i : ℕ) : k⟦X⟧) ^ a) * c j (m, n)) ∧
        (∀ j m n κ, (m, n) ∉ T → pbwDeg C w n₀ ≤ pbwDeg C w n →
          ρ (pbwFamily k C t w (m, n, κ)) (σ j).1 (σ j).2 = 0) ∧
        ∀ p : (Fin w.length → ℕ) × (Fin w.length → ℕ) → k⟦X⟧,
          (∀ j, ∑ τ ∈ T, p τ * c j τ = 0) → ∀ τ ∈ T, p τ = 0 := by
  classical
  have hred : C.IsReducedWord w := hw.1
  -- the weights of the ordered monomials
  obtain ⟨wt, hwt⟩ : ∃ wt : (Fin w.length → ℕ) → I →₀ ℤ,
      ∀ n, wt n = ∑ r, n r • C.wordRoot w r := ⟨_, fun _ => rfl⟩
  have hwt0 : ∀ n, 0 ≤ wt n := fun n => by
    rw [hwt]
    exact Finset.sum_nonneg fun r _ =>
      nsmul_nonneg (CartanDatum.IsReducedWord.wordRoot_nonneg C hred r) _
  have hdegwt : ∀ n, ((pbwDeg C w n : ℕ) : ℤ) = ∑ i, wt n i := fun n => by
    rw [hwt]
    exact natCast_pbwDeg C hred n
  -- the ordered monomials over the field of fractions
  obtain ⟨eD, heD⟩ : ∃ eD : (Fin w.length → ℕ) →
      Uq (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C),
      eD = pbwDividedE (qFrac k t) C
        (Uq.E (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C))
        (Uq.F (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C))
        (fun i => Uq.K (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C)
          (Finsupp.single i 1))
        (fun i => Uq.K (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C)
          (Finsupp.single i (-1))) w := ⟨_, rfl⟩
  obtain ⟨fD, hfD⟩ : ∃ fD : (Fin w.length → ℕ) →
      Uq (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C),
      fD = pbwDividedF (qFrac k t) C
        (Uq.E (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C))
        (Uq.F (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C))
        (fun i => Uq.K (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C)
          (Finsupp.single i 1))
        (fun i => Uq.K (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C)
          (Finsupp.single i (-1))) w := ⟨_, rfl⟩
  have hEli : LinearIndependent (FractionRing k⟦X⟧) eD ∧ ∀ n, eD n ∈
      Uq.posPart (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C) := by
    rw [heD]
    exact linearIndependent_pbwDividedE_and_mem_posPart hq w hE.1 hE.2
  have hFli : LinearIndependent (FractionRing k⟦X⟧) fD ∧ ∀ m, fD m ∈
      Uq.negPart (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C) := by
    rw [hfD]
    exact linearIndependent_pbwDividedF_and_mem_negPart hq w hF.1 hF.2
  have hEdeg : ∀ n, eD n ∈
      Uq.gradedPart (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C) (wt n) :=
    fun n => by
      rw [heD, hwt]
      exact pbwDividedE_mem_gradedPart w (fun r => (hdeg r).1) n
  have hFdeg : ∀ m, fD m ∈
      Uq.gradedPart (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C) (-wt m) :=
    fun m => by
      rw [hfD, hwt]
      exact Uq.pbwDividedF_mem_gradedPart w (fun r => (hdeg r).2) m
  -- the ordered monomials of `U_h`
  obtain ⟨EDh, hEDh⟩ : ∃ EDh : (Fin w.length → ℕ) → UhB k C t,
      EDh = pbwDividedE (UhB.q k t) C (UhB.E k C t) (UhB.F k C t)
        (fun i => (UhB.K k C t i : UhB k C t))
        (fun i => ((UhB.K k C t i)⁻¹ : (UhB k C t)ˣ)) w := ⟨_, rfl⟩
  obtain ⟨FDh, hFDh⟩ : ∃ FDh : (Fin w.length → ℕ) → UhB k C t,
      FDh = pbwDividedF (UhB.q k t) C (UhB.E k C t) (UhB.F k C t)
        (fun i => (UhB.K k C t i : UhB k C t))
        (fun i => ((UhB.K k C t i)⁻¹ : (UhB k C t)ˣ)) w := ⟨_, rfl⟩
  have hfam : ∀ m n κ, pbwFamily k C t w (m, n, κ) =
      FDh m * (rootK k C t (wt m) : UhB k C t) * cartanMonomial k C t κ * EDh n := by
    intro m n κ
    rw [hFDh, hEDh, hwt]
    rfl
  refine ⟨fun i => max (wt m₀ i).toNat (wt n₀ i).toNat,
    fun x hx d b y ρ hb hH hρE hρF => ?_⟩
  have hηx : ∀ i, wt m₀ i ≤ x i := fun i =>
    Int.toNat_le.mp ((le_max_left _ _).trans (hx i))
  have hBx : ∀ i, wt n₀ i ≤ x i := fun i =>
    Int.toNat_le.mp ((le_max_right _ _).trans (hx i))
  -- the two maps to matrices over the field of fractions
  obtain ⟨φ, hφ⟩ : ∃ φ : UhB k C t →ₐ[k⟦X⟧] Matrix (Fin d) (Fin d) (FractionRing k⟦X⟧),
      ∀ u, φ u = (ρ u).map (algebraMap k⟦X⟧ (FractionRing k⟦X⟧)) :=
    ⟨(Algebra.ofId k⟦X⟧ (FractionRing k⟦X⟧)).mapMatrix.comp ρ, fun u => rfl⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Uq (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C) →ₐ[
      FractionRing k⟦X⟧] Matrix (Fin d) (Fin d) (FractionRing k⟦X⟧),
      ∀ u, ψ u = LinearMap.toMatrix b b (Algebra.lsmul (FractionRing k⟦X⟧) (FractionRing k⟦X⟧)
        (SimpleModule (qFrac k t) (RootDatum.rootLattice C) (C.weight fun i => (x i : ℤ))) u) :=
    ⟨(LinearMap.toMatrixAlgEquiv b).toAlgHom.comp (Algebra.lsmul _ _ _), fun u => rfl⟩
  have hψr : ∀ u a' a, ψ u a' a = b.repr (u • b a) a' := fun u a' a => by
    rw [hψ, LinearMap.toMatrix_apply]
    rfl
  have halg : ∀ u a' a, algebraMap k⟦X⟧ (FractionRing k⟦X⟧) (ρ u a' a) = φ u a' a :=
    fun u a' a => by
      rw [hφ]
      rfl
  have hφK : ∀ γ : I →₀ ℤ, φ (rootK k C t γ : UhB k C t) =
      ψ (Uq.K (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C) γ) := by
    intro γ
    rw [hφ, hψ, map_rootK_of_map_H_diagonal k C t ρ y hH γ,
      toMatrix_lsmul_K b (fun a => C.weight (y a)) hb γ, Matrix.diagonal_map (map_zero _)]
    congr 1
    funext a
    exact algebraMap_q_zpow k t _
  have hφE : ∀ i, φ (UhB.E k C t i) =
      ψ (Uq.E (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C) i) := fun i => by
    rw [hφ, hψ]
    exact hρE i
  have hφF : ∀ i, φ (UhB.F k C t i) =
      ψ (Uq.F (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C) i) := fun i => by
    rw [hφ, hψ]
    exact hρF i
  have hφKi : ∀ i, φ (UhB.K k C t i : UhB k C t) =
      ψ (Uq.K (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C)
        (Finsupp.single i 1)) := by
    intro i
    rw [hφ, hψ, map_K_of_map_H_diagonal k C t ρ y hH i,
      toMatrix_lsmul_K b (fun a => C.weight (y a)) hb, Matrix.diagonal_map (map_zero _)]
    congr 1
    funext a
    rw [algebraMap_q_zpow, CartanDatum.weight_single, one_mul]
  have hφKi' : ∀ i, φ (((UhB.K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) =
      ψ (Uq.K (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C)
        (Finsupp.single i (-1))) := by
    intro i
    rw [hφ, hψ, map_K_inv_of_map_H_diagonal k C t ρ y hH i,
      toMatrix_lsmul_K b (fun a => C.weight (y a)) hb, Matrix.diagonal_map (map_zero _)]
    congr 1
    funext a
    rw [algebraMap_q_zpow, CartanDatum.weight_single, neg_one_mul]
  have hφED : ∀ n, φ (EDh n) = ψ (eD n) := fun n => by
    rw [hEDh, heD]
    exact map_pbwDividedE_eq k C t φ ψ _ _ _ _ _ _ _ _ hφE hφF hφKi hφKi' w n
  have hφFD : ∀ m, φ (FDh m) = ψ (fD m) := fun m => by
    rw [hFDh, hfD]
    exact map_pbwDividedF_eq k C t φ ψ _ _ _ _ _ _ _ _ hφE hφF hφKi hφKi' w m
  -- a non-zero matrix entry of a homogeneous element relates the weights of its indices
  have hvan : ∀ (uh : UhB k C t)
      (uq : Uq (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C)) (μ : I →₀ ℤ),
      φ uh = ψ uq →
      uq ∈ Uq.gradedPart (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C) μ →
      ∀ a' a, ρ uh a' a ≠ 0 → y a' = y a + C.toWeight ⇑μ := by
    intro uh uq μ huq hμ a' a hne
    by_contra hcon
    refine hne (IsFractionRing.injective k⟦X⟧ (FractionRing k⟦X⟧) ?_)
    rw [map_zero, halg, huq, hψr, repr_smul_eq_zero_of_mem_gradedPart hq b y hb hμ hcon]
  have hQ : ∀ n a' a, ρ (EDh n) a' a ≠ 0 → y a' = y a + C.toWeight ⇑(wt n) := fun n =>
    hvan _ _ _ (hφED n) (hEdeg n)
  have hP : ∀ m a' a, ρ (FDh m * (rootK k C t (wt m) : UhB k C t)) a' a ≠ 0 →
      y a' = y a + C.toWeight ⇑(-wt m + 0) := fun m =>
    hvan _ (fD m * Uq.K (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C) (wt m)) _
      (by rw [map_mul, map_mul, hφFD, hφK])
      (SetLike.mul_mem_graded (hFdeg m) (Uq.K_mem_gradedPart _ _ _ _))
  -- the finite set of pairs
  have hTm := finite_setOf_sum_smul_wordRoot_eq C hred (wt m₀)
  have hTn := finite_setOf_sum_smul_wordRoot_eq C hred (wt n₀)
  have hmemTm : ∀ m, m ∈ hTm.toFinset ↔ wt m = wt m₀ := fun m => by
    rw [Set.Finite.mem_toFinset, hwt m]
    rfl
  have hmemTn : ∀ n, n ∈ hTn.toFinset ↔ wt n = wt n₀ := fun n => by
    rw [Set.Finite.mem_toFinset, hwt n]
    rfl
  have hmemT : ∀ m n, (m, n) ∈ hTm.toFinset ×ˢ hTn.toFinset ↔
      wt m = wt m₀ ∧ wt n = wt n₀ := fun m n => by
    rw [Finset.mem_product, hmemTm, hmemTn]
  refine ⟨hTm.toFinset ×ˢ hTn.toFinset,
    {j : Fin d × Fin d // y j.1 = (fun i => (x i : ℤ)) - C.toWeight ⇑(wt m₀) ∧
      y j.2 = (fun i => (x i : ℤ)) - C.toWeight ⇑(wt n₀)},
    Subtype.val,
    fun j τ => ρ (FDh τ.1 * (rootK k C t (wt τ.1) : UhB k C t) * EDh τ.2) j.1.1 j.1.2,
    (hmemT m₀ n₀).mpr ⟨rfl, rfl⟩, ?_, ?_, ?_, ?_⟩
  · -- the degrees on `T`
    intro τ hτ
    have h1 := ((hmemT τ.1 τ.2).mp hτ).2
    have h2 := hdegwt τ.2
    rw [h1, ← hdegwt n₀] at h2
    exact_mod_cast h2
  · -- the values on the members of `T`
    rintro ⟨⟨a', a⟩, ha', ha⟩ m n κ hmn
    have hn := ((hmemT m n).mp hmn).2
    show ρ (pbwFamily k C t w (m, n, κ)) a' a =
      _ * ρ (FDh m * (rootK k C t (wt m) : UhB k C t) * EDh n) a' a
    rw [hfam, map_mul ρ (_ * cartanMonomial k C t κ) (EDh n),
      map_mul ρ _ (cartanMonomial k C t κ), map_mul ρ (FDh m * _) (EDh n),
      map_cartanMonomial_of_map_H_diagonal k C t ρ y hH κ]
    refine mul_diagonal_mul_apply_eq _ _ _ a' a _ fun b' hb' => ?_
    have h1 := hQ n b' a hb'
    rw [ha, hn, sub_add_cancel] at h1
    simp only [h1]
    refine Finsupp.prod_congr fun i _ => ?_
    push_cast
    rfl
  · -- vanishing outside `T`
    rintro ⟨⟨a', a⟩, ha', ha⟩ m n κ hmn hdeg'
    show ρ (pbwFamily k C t w (m, n, κ)) a' a = 0
    rw [hfam, map_mul ρ (_ * cartanMonomial k C t κ) (EDh n),
      map_mul ρ _ (cartanMonomial k C t κ),
      map_cartanMonomial_of_map_H_diagonal k C t ρ y hH κ]
    refine mul_diagonal_mul_apply_eq_zero _ _ _ a' a fun b' => ?_
    by_contra hcon
    rw [not_or] at hcon
    obtain ⟨hPb, hQb⟩ := hcon
    have h1 := hQ n b' a hQb
    have h2 := hP m a' b' hPb
    -- the weight of the basis vector `b b'` is below the highest weight
    have hne : weightSpace (qFrac k t) (RootDatum.rootLattice C)
        (SimpleModule (qFrac k t) (RootDatum.rootLattice C) (C.weight fun i => (x i : ℤ)))
        (C.weight (y b')) ≠ ⊥ := fun hbot => b.ne_zero b' (by
      have h3 := hb b'
      rw [hbot] at h3
      exact (Submodule.mem_bot _).mp h3)
    obtain ⟨-, hv, hEv⟩ := isHighestWeightVector_simpleVac (qFrac k t)
      (RootDatum.rootLattice C) (C.weight fun i => (x i : ℤ))
    obtain ⟨ν, hν⟩ := Uq.exists_of_weightSpace_ne_bot hq hv hEv (span_simpleVac _ _ _) hne
    rw [ha] at h1
    have h4 : C.toWeight (⇑(wt n₀) - ⇑(wt n)) = C.toWeight fun i => (ν.count i : ℤ) := by
      rw [CartanDatum.toWeight_sub]
      funext i
      have h5 := congrFun hν i
      have h6 := congrFun h1 i
      simp only [Pi.sub_apply, Pi.add_apply] at h5 h6 ⊢
      linarith
    have h5 := hC.toWeight_injective h4
    have h6 : wt n = wt n₀ := by
      refine DFunLike.coe_injective (eq_of_le_of_sum_le (fun i => ?_) ?_)
      · have h7 := congrFun h5 i
        simp only [Pi.sub_apply] at h7
        have h8 := Int.natCast_nonneg (ν.count i)
        omega
      · rw [← hdegwt, ← hdegwt]
        exact_mod_cast hdeg'
    have h7 : wt m = wt m₀ := by
      rw [h6, sub_add_cancel] at h1
      rw [h1, ha', add_zero, Finsupp.coe_neg, CartanDatum.toWeight_neg] at h2
      have h8 : C.toWeight ⇑(wt m) = C.toWeight ⇑(wt m₀) := by
        funext i
        have h9 := congrFun h2 i
        simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply] at h9
        linarith
      exact DFunLike.coe_injective (hC.toWeight_injective h8)
    exact hmn ((hmemT m n).mpr ⟨h7, h6⟩)
  · -- the matrix of tests has trivial kernel
    rintro p hp ⟨m, n⟩ hτ
    rw [Finset.mem_product] at hτ
    have key := eq_zero_of_forall_sum_mul_repr_eq_zero hC hq x b y hb fD eD hFli.1 hEli.1
      (hwt0 m₀) hηx (hwt0 n₀) hBx hTm.toFinset hTn.toFinset (fun m _ => hFli.2 m)
      (fun m hm => (hmemTm m).mp hm ▸ hFdeg m) (fun n _ => hEli.2 n)
      (fun n hn => (hmemTn n).mp hn ▸ hEdeg n)
      (fun m n => algebraMap k⟦X⟧ (FractionRing k⟦X⟧) (p (m, n))) ?_ m hτ.1 n hτ.2
    · exact IsFractionRing.injective k⟦X⟧ (FractionRing k⟦X⟧) (key.trans (map_zero _).symm)
    · intro a' a ha' ha
      have h1 := congrArg (algebraMap k⟦X⟧ (FractionRing k⟦X⟧)) (hp ⟨(a', a), ha', ha⟩)
      rw [map_zero, Finset.sum_product, map_sum] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [map_mul, halg, map_mul, map_mul, hφFD, hφK, hφED, ← map_mul, ← map_mul, hψr,
        (hmemTm m).mp hm]


/-- The tests of `Hadic.eq_zero_of_hasSum_zero_of_tests` for the family `F^(m) K_m H^κ E^(n)`
of `U_h(𝔤)`: matrix entries of the lattice representations on the simple modules of large
dominant weights. -/
theorem exists_tests [Fintype I] (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → qFrac k t ^ n ≠ 1) (w : List I) (hw : C.IsLongestWord w)
    (hE : LinearIndependent (FractionRing k⟦X⟧) (fun n : Fin w.length → ℕ =>
        (List.ofFn fun r => rootVectorE (qFrac k t) C
          (Uq.E (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C))
          (Uq.F (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C))
          (fun i => Uq.K (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C)
            (Finsupp.single i 1))
          (fun i => Uq.K (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C)
            (Finsupp.single i (-1))) w r ^ n r).reverse.prod) ∧
      Submodule.span (FractionRing k⟦X⟧) (Set.range fun n : Fin w.length → ℕ =>
        (List.ofFn fun r => rootVectorE (qFrac k t) C
          (Uq.E (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C))
          (Uq.F (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C))
          (fun i => Uq.K (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C)
            (Finsupp.single i 1))
          (fun i => Uq.K (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C)
            (Finsupp.single i (-1))) w r ^ n r).reverse.prod) =
        Subalgebra.toSubmodule
          (Uq.posPart (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C)))
    (hF : LinearIndependent (FractionRing k⟦X⟧)
        (pbwMonomialF (qFrac k t) C
          (Uq.E (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C))
          (Uq.F (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C))
          (fun i => Uq.K (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C)
            (Finsupp.single i 1))
          (fun i => Uq.K (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C)
            (Finsupp.single i (-1))) w) ∧
      Submodule.span (FractionRing k⟦X⟧) (Set.range
        (pbwMonomialF (qFrac k t) C
          (Uq.E (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C))
          (Uq.F (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C))
          (fun i => Uq.K (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C)
            (Finsupp.single i 1))
          (fun i => Uq.K (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C)
            (Finsupp.single i (-1))) w)) =
        Subalgebra.toSubmodule
          (Uq.negPart (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C)))
    (hdeg : ∀ r : Fin w.length,
      rootVectorE (qFrac k t) C
          (Uq.E (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C))
          (Uq.F (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C))
          (fun i => Uq.K (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C)
            (Finsupp.single i 1))
          (fun i => Uq.K (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C)
            (Finsupp.single i (-1))) w r ∈
        Uq.gradedPart (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C)
          (C.wordRoot w r) ∧
      rootVectorF (qFrac k t) C
          (Uq.E (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C))
          (Uq.F (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C))
          (fun i => Uq.K (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C)
            (Finsupp.single i 1))
          (fun i => Uq.K (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C)
            (Finsupp.single i (-1))) w r ∈
        Uq.gradedPart (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C)
          (-C.wordRoot w r))
    (m₀ n₀ : Fin w.length → ℕ) :
    ∃ bound : I → ℕ, ∀ x : I → ℕ, (∀ j, bound j ≤ x j) →
      ∃ (T : Finset ((Fin w.length → ℕ) × (Fin w.length → ℕ))) (𝒥 : Type)
        (ℓ : 𝒥 → UhB k C t →ₗ[k⟦X⟧] k⟦X⟧)
        (c : 𝒥 → (Fin w.length → ℕ) × (Fin w.length → ℕ) → k⟦X⟧),
        (m₀, n₀) ∈ T ∧ (∀ τ ∈ T, pbwDeg C w τ.2 = pbwDeg C w n₀) ∧
        (∀ j m n κ, (m, n) ∈ T →
          ℓ j (pbwFamily k C t w (m, n, κ)) =
            (κ.prod fun i a => ((C.d i * x i : ℕ) : k⟦X⟧) ^ a) * c j (m, n)) ∧
        (∀ j m n κ, (m, n) ∉ T → pbwDeg C w n₀ ≤ pbwDeg C w n →
          ℓ j (pbwFamily k C t w (m, n, κ)) = 0) ∧
        ∀ p : (Fin w.length → ℕ) × (Fin w.length → ℕ) → k⟦X⟧,
          (∀ j, ∑ τ ∈ T, p τ * c j τ = 0) → ∀ τ ∈ T, p τ = 0 := by
  obtain ⟨bound, h⟩ := exists_tests_latticeRep k C t hC hq w hw hE hF hdeg m₀ n₀
  refine ⟨bound, fun x hx => ?_⟩
  obtain ⟨d, b, y, ρ, hb, hH, hρE, hρF⟩ := exists_latticeRep k C t hC hq x
  obtain ⟨T, 𝒥, σ, c, hT⟩ := h x hx d b y ρ hb hH hρE hρF
  exact ⟨T, 𝒥, fun j => (Matrix.entryLinearMap k⟦X⟧ k⟦X⟧ (σ j).1 (σ j).2).comp ρ.toLinearMap, c,
    hT⟩

end Tests

end UhB

end QuantumGroup
