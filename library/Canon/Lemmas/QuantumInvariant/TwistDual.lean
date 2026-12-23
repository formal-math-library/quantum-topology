/-
The partial traces of the braiding of a weight module of a quantum group and of its dual.
-/
import Canon.Lemmas.QuantumInvariant.BraidingPartialTrace
import Canon.Lemmas.QuantumInvariant.BraidingWord
import Canon.Lemmas.QuantumGroup.Hopf

/-!
# The twisted partial traces of the braiding of a module and of its dual

Let `ρ` be a matrix module of the quantum group `Uq K (s ^ D) (RootDatum.rootLattice C)` of a
Cartan datum of finite type, at a parameter `v = s ^ D` that is not a root of unity, and suppose
that `ρ` is the sum of its weight spaces.  The braiding `c` of `ρ` with itself, written along a
reduced word of the longest element of the Weyl group, has two twisted partial traces: over the
second factor, twisted by `K_{-2ρ}` (`QuantumGroup.twistedTrace`), and over the first factor,
twisted by `K_{2ρ}`, which is the same construction after the exchange of the two factors.  Both
commute with the quantum group.  This file compares them, for `ρ` and for its dual.

* `QuantumGroup.exists_mulVec_forall_F_mulVec_eq_zero`: below a singular vector of weight `ν`
  there is a vector of weight `w₀ ν` killed by every `F_i`, reached by an element of the quantum
  group that is injective on the vectors of weight `ν`.
* `QuantumGroup.twistedTrace_braiding_mulVec_of_isSingular`,
  `QuantumGroup.twistedTrace_submatrix_swap_braiding_mulVec_of_isSingular`: both partial traces
  multiply a singular vector of weight `ν` by `v ^ (ν, ν + 2ρ)`.
* `QuantumGroup.twistedTrace_submatrix_swap_braiding`: over an algebraically closed field in
  which `2 ≠ 0` the two partial traces are equal.
* `QuantumGroup.transpose_twistedTrace_braiding_of_dual`,
  `QuantumGroup.twistedTrace_submatrix_swap_braiding_of_dual`: for the dual module, the partial
  traces are the transposes of those of the module.
-/

namespace QuantumGroup

open QuantumInvariant
open scoped Kronecker Matrix

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}
variable {K : Type*} [Field K] {s : Kˣ}
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K}

/-! ### A lowest weight vector below a singular vector -/

/-- In a module that is the sum of its weight spaces, at a parameter that is not a root of
unity, the power `F_i ^ n` is injective on the vectors whose weight `μ` has `μ i = n`. -/
theorem eq_zero_of_F_pow_mulVec_eq_zero (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) {μ : I → ℤ} {x : ι → K}
    (hx : x ∈ weightVectors C s ρ μ) (i : I) {n : ℕ} (hn : μ i = n)
    (h : (ρ (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i ^ n)).mulVec x = 0) : x = 0 := by
  obtain ⟨N, hN⟩ := exists_pow_E_F_eq_zero hq hW
  have hmem : RepModule.of (columnRep ρ) x ∈
      Uq.rootEigenspace (s ^ C.index) (RootDatum.rootLattice C) (RepModule (columnRep ρ)) i n := by
    rw [Uq.mem_rootEigenspace, RepModule.smul_of, columnRep_apply, ← map_smul,
      EmbeddingLike.apply_eq_iff_eq, ← hn]
    exact hx i
  have hE : RepModule.of (columnRep ρ) x ∈
      Uq.nilE (s ^ C.index) (RootDatum.rootLattice C) (RepModule (columnRep ρ)) i := by
    refine ⟨N, ?_⟩
    rw [RepModule.smul_of, columnRep_apply, (hN i).1, Matrix.zero_mulVec, map_zero]
  have h0 := Uq.eq_zero_of_F_pow_smul_eq_zero hq hmem hE (by
    rw [RepModule.smul_of, columnRep_apply, h, map_zero])
  exact (RepModule.of (columnRep ρ)).map_eq_zero_iff.mp h0

/-- In a module that is the sum of its weight spaces, at a parameter that is not a root of
unity, the power `E_i ^ n` is injective on the vectors whose weight `μ` has `μ i = -n`. -/
theorem eq_zero_of_E_pow_mulVec_eq_zero (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) {μ : I → ℤ} {x : ι → K}
    (hx : x ∈ weightVectors C s ρ μ) (i : I) {n : ℕ} (hn : μ i = -(n : ℤ))
    (h : (ρ (Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i ^ n)).mulVec x = 0) : x = 0 := by
  obtain ⟨N, hN⟩ := exists_pow_E_F_eq_zero hq hW
  have hmem : RepModule.of (columnRep ρ) x ∈
      Uq.rootEigenspace (s ^ C.index) (RootDatum.rootLattice C) (RepModule (columnRep ρ)) i
        (-(n : ℤ)) := by
    rw [Uq.mem_rootEigenspace, RepModule.smul_of, columnRep_apply, ← map_smul,
      EmbeddingLike.apply_eq_iff_eq, ← hn]
    exact hx i
  have hF : RepModule.of (columnRep ρ) x ∈
      Uq.nilF (s ^ C.index) (RootDatum.rootLattice C) (RepModule (columnRep ρ)) i := by
    refine ⟨N, ?_⟩
    rw [RepModule.smul_of, columnRep_apply, (hN i).2, Matrix.zero_mulVec, map_zero]
  have h0 := Uq.eq_zero_of_E_pow_smul_eq_zero hq hmem hF (by
    rw [RepModule.smul_of, columnRep_apply, h, map_zero])
  exact (RepModule.of (columnRep ρ)).map_eq_zero_iff.mp h0

/-- In a module that is the sum of its weight spaces, at a parameter that is not a root of
unity, every word `w` has an element of the quantum group that maps the vectors of weight `μ`
injectively to vectors of weight `w μ`. -/
theorem exists_mulVec_mem_weightVectors_weightWord (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) (w : List I) (μ : I → ℤ) :
    ∃ u : Uq K (s ^ C.index) (RootDatum.rootLattice C), ∀ x ∈ weightVectors C s ρ μ,
      (ρ u).mulVec x ∈ weightVectors C s ρ (C.weightWord w μ) ∧ ((ρ u).mulVec x = 0 → x = 0) := by
  induction w with
  | nil =>
    refine ⟨1, fun x hx => ?_⟩
    rw [map_one, Matrix.one_mulVec]
    exact ⟨hx, id⟩
  | cons i w ih =>
    obtain ⟨u, hu⟩ := ih
    rcases le_total 0 (C.weightWord w μ i) with hi | hi
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hi
      refine ⟨Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i ^ n * u, fun x hx => ?_⟩
      rw [map_mul, ← Matrix.mulVec_mulVec]
      refine ⟨?_, fun h => (hu x hx).2 (eq_zero_of_F_pow_mulVec_eq_zero hq hW (hu x hx).1 i hn h)⟩
      have h1 := F_pow_mulVec_mem_weightVectors (hu x hx).1 i n
      rwa [← hn] at h1
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr hi)
      have hn' : C.weightWord w μ i = -(n : ℤ) := by omega
      refine ⟨Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i ^ n * u, fun x hx => ?_⟩
      rw [map_mul, ← Matrix.mulVec_mulVec]
      refine ⟨?_, fun h => (hu x hx).2 (eq_zero_of_E_pow_mulVec_eq_zero hq hW (hu x hx).1 i hn' h)⟩
      have h1 := E_pow_mulVec_mem_weightVectors (hu x hx).1 i n
      have e : C.weightWord w μ + (n : ℤ) • C.simpleRoot i = C.weightWord (i :: w) μ := by
        rw [CartanDatum.weightWord_cons, CartanDatum.simpleReflection, hn', neg_smul,
          sub_neg_eq_add]
      rwa [e] at h1

/-- The weights of the submodule generated by a singular vector of weight `ν` are `ν` minus
combinations of simple roots with coefficients `≥ 0`. -/
theorem exists_toWeight_of_mulVec_mem_weightVectors
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) {ν μ : I → ℤ} {y : ι → K}
    (hy : IsWeightVector C s ρ ν y) (hys : IsSingular C s ρ y)
    (u : Uq K (s ^ C.index) (RootDatum.rootLattice C))
    (hu : (ρ u).mulVec y ∈ weightVectors C s ρ μ) (hu0 : (ρ u).mulVec y ≠ 0) :
    ∃ β : I → ℤ, 0 ≤ β ∧ μ = ν - C.toWeight β := by
  classical
  by_contra hcon
  push Not at hcon
  set x : (I → ℤ) → ι → K := fun μ' => if μ' = ν then y else 0 with hxdef
  have hx1 : x ν = y := if_pos rfl
  have hx0 : ∀ μ', μ' ≠ ν → x μ' = 0 := fun μ' h => if_neg h
  have hxwt : ∀ μ', IsWeightVector C s ρ μ' (x μ') := by
    intro μ'
    by_cases h : μ' = ν
    · rw [h, hx1]
      exact hy
    · rw [hx0 μ' h]
      exact (weightVectors C s ρ μ').zero_mem
  have hxsing : ∀ μ', IsSingular C s ρ (x μ') := by
    intro μ'
    by_cases h : μ' = ν
    · rw [h, hx1]
      exact hys
    · rw [hx0 μ' h]
      exact fun i => Matrix.mulVec_zero _
  have hmem : (ρ u).mulVec y ∈ Submodule.span K (hwLattice C s ρ K x : Set (ι → K)) := by
    refine mulVec_mem_span_hwLattice (A := K) hq (fun μ ν => ⟨_, rfl⟩) hxwt hxsing u y
      (Submodule.subset_span ?_)
    rw [← hx1]
    exact self_mem_hwLattice x ν
  have hle : Submodule.span K (hwLattice C s ρ K x : Set (ι → K)) ≤
      ⨆ (μ' : I → ℤ) (_ : μ' ≠ μ), weightVectors C s ρ μ' := by
    rw [Submodule.span_le]
    intro t ht
    rw [SetLike.mem_coe] at ht ⊢
    induction ht using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨l, μ', rfl⟩ := ht
      by_cases h : μ' = ν
      · have h1 := fMono_mulVec_mem_weightVectors (hxwt μ') l
        rw [h] at h1 ⊢
        exact Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem
          (fun h2 => hcon _ (listDeg_nonneg l) h2.symm) h1)
      · rw [hx0 μ' h, Matrix.mulVec_zero]
        exact Submodule.zero_mem _
    | zero => exact Submodule.zero_mem _
    | add u v _ _ hu hv => exact Submodule.add_mem _ hu hv
    | smul c u _ hu => exact Submodule.smul_mem _ _ hu
  have hdis := iSupIndep_weightVectors (ρ := ρ) hq μ
  exact hu0 (Submodule.disjoint_def.1 hdis _ hu (hle hmem))

/-- **A lowest weight vector below a singular vector.**  In a module that is the sum of its
weight spaces, at a parameter that is not a root of unity, let `y` be a singular vector of weight
`ν` and `w₀` a reduced word of the longest element of the Weyl group.  Some element `u` of the
quantum group is injective on the vectors of weight `ν` and maps `y` to a vector of weight
`w₀ ν` killed by every `F_i`. -/
theorem exists_mulVec_forall_F_mulVec_eq_zero (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) {w₀ : List I} (hw₀ : C.IsLongestWord w₀)
    {ν : I → ℤ} {y : ι → K} (hy : IsWeightVector C s ρ ν y) (hys : IsSingular C s ρ y) :
    ∃ u : Uq K (s ^ C.index) (RootDatum.rootLattice C),
      (∀ x ∈ weightVectors C s ρ ν, (ρ u).mulVec x = 0 → x = 0) ∧
      (ρ u).mulVec y ∈ weightVectors C s ρ (C.weightWord w₀ ν) ∧
      ∀ i, (ρ (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i)).mulVec ((ρ u).mulVec y) = 0 := by
  have hC := CartanDatum.IsLongestWord.isFiniteType C hw₀
  obtain ⟨u, hu⟩ := exists_mulVec_mem_weightVectors_weightWord hq hW w₀ ν
  refine ⟨u, fun x hx => (hu x hx).2, (hu y hy).1, fun i => ?_⟩
  by_contra ht
  have hFz := F_mulVec_mem_weightVectors (hu y hy).1 i
  obtain ⟨u', hu'⟩ := exists_mulVec_mem_weightVectors_weightWord hq hW w₀.reverse
    (C.weightWord w₀ ν - C.simpleRoot i)
  have h1 := (hu' _ hFz).1
  have h0 : (ρ (u' * Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i * u)).mulVec y ≠ 0 := by
    rw [map_mul, map_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    exact fun h => ht ((hu' _ hFz).2 h)
  have h1' : (ρ (u' * Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i * u)).mulVec y ∈
      weightVectors C s ρ (C.weightWord w₀.reverse (C.weightWord w₀ ν - C.simpleRoot i)) := by
    rw [map_mul, map_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    exact h1
  obtain ⟨β, hβ, hβeq⟩ := exists_toWeight_of_mulVec_mem_weightVectors hq hy hys _ h1' h0
  obtain ⟨γ, hγ, hγeq⟩ := CartanDatum.IsLongestWord.exists_weightWord_toWeight C hw₀ hβ
  have h2 := congrArg (C.weightWord w₀) hβeq
  rw [CartanDatum.weightWord_weightWord_reverse, CartanDatum.weightWord_sub, hγeq] at h2
  have h3 : C.toWeight γ = C.toWeight (Pi.single i 1) := by
    rw [CartanDatum.toWeight_single]
    have h4 : C.weightWord w₀ ν - C.simpleRoot i - (C.weightWord w₀ ν - C.toWeight γ) = 0 :=
      sub_eq_zero.mpr h2
    have h5 : C.toWeight γ - C.simpleRoot i = 0 := by
      rw [← h4]
      abel
    exact sub_eq_zero.mp h5
  have h6 := hC.toWeight_injective h3
  have h7 := hγ i
  rw [h6] at h7
  simp at h7

/-! ### The partial trace over the second factor -/

/-- The value of the twisted partial trace of the braiding on a weight vector killed by every
`F_i`, in a module that is the sum of its weight spaces. -/
theorem twistedTrace_braiding_mulVec_of_forall_F_eq_zero
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) (hW : ⨆ μ, weightVectors C s ρ μ = ⊤)
    {w₀ : List I} (hw₀ : C.IsLongestWord w₀) {κ : I → ℤ} {z : ι → K}
    (hz : IsWeightVector C s ρ κ z)
    (hzF : ∀ i, (ρ (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i)).mulVec z = 0) :
    (twistedTrace (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho)))
        (braiding C s ρ ρ w₀)).mulVec z =
      ((s ^ (C.scaledWeightForm κ κ + -(C.index * C.form C.twoRho κ)) : Kˣ) : K) • z := by
  have hG : (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho))).mulVec z =
      ((s ^ (-(C.index * C.form C.twoRho κ)) : Kˣ) : K) • z := by
    rw [K_mulVec_of_mem_weightVectors hz, ← zpow_mul]
    congr 3
    unfold CartanDatum.form
    simp only [Finsupp.neg_apply, neg_mul, Finset.sum_neg_distrib, mul_neg]
  have h := twistedTrace_mulVec_of_isWeightVector hW
    (fun ν' => ((s ^ C.scaledWeightForm κ ν' : Kˣ) : K)) hz hG
    (fun ν' y' hy' => braiding_mulVec_of_forall_F_eq_zero_of_iSup_weightVectors hq hW hw₀ hz
      hy' hzF)
  rw [h, ← Units.val_mul, ← zpow_add]

/-- **The twisted partial trace of the braiding on a singular vector.**  In a module that is the
sum of its weight spaces, at a parameter that is not a root of unity, the partial trace over the
second factor of the braiding, twisted by `K_{-2ρ}`, multiplies a singular vector of weight `ν`
by `v ^ (ν, ν + 2ρ)`. -/
theorem twistedTrace_braiding_mulVec_of_isSingular
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) (hW : ⨆ μ, weightVectors C s ρ μ = ⊤)
    {w₀ : List I} (hw₀ : C.IsLongestWord w₀) {ν : I → ℤ} {y : ι → K}
    (hy : IsWeightVector C s ρ ν y) (hys : IsSingular C s ρ y) :
    (twistedTrace (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho)))
        (braiding C s ρ ρ w₀)).mulVec y =
      ((s ^ (C.scaledWeightForm ν ν + C.index * C.form C.twoRho ν) : Kˣ) : K) • y := by
  have hC := CartanDatum.IsLongestWord.isFiniteType C hw₀
  have hbr := isBraiding_braiding_of_iSup_weightVectors hq hW hw₀
  obtain ⟨u, huinj, huwt, huF⟩ := exists_mulVec_forall_F_mulVec_eq_zero hq hW hw₀ hy hys
  set X := twistedTrace (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho)))
    (braiding C s ρ ρ w₀) with hX
  have hcomm := twistedTrace_mul_map (ρ := ρ) hC hbr.1 hbr.2.1 hbr.2.2.1
  -- the value on the lowest weight vector
  have hz := twistedTrace_braiding_mulVec_of_forall_F_eq_zero hq hW hw₀ huwt huF
  have hexp : C.scaledWeightForm (C.weightWord w₀ ν) (C.weightWord w₀ ν) +
      -(C.index * C.form C.twoRho (C.weightWord w₀ ν)) =
      C.scaledWeightForm ν ν + C.index * C.form C.twoRho ν := by
    have e1 := C.scaledWeightForm_weightWord w₀ ν ν
    have e2 := CartanDatum.IsLongestWord.scaledWeightForm_rho_weightWord C hw₀ ν
    have e3 := C.scaledWeightForm_toWeight_left C.twoRho (C.weightWord w₀ ν)
    have e4 := C.scaledWeightForm_toWeight_left C.twoRho ν
    rw [hC.toWeight_twoRho] at e3 e4
    rw [e1, ← e3, ← e4, e2]
    ring
  rw [hexp, ← hX] at hz
  -- transport along `u`
  have hXy : X.mulVec y ∈ weightVectors C s ρ ν := by
    intro i
    rw [Matrix.mulVec_mulVec, ← hcomm, ← Matrix.mulVec_mulVec, hy i, Matrix.mulVec_smul]
  have hsub : X.mulVec y -
      ((s ^ (C.scaledWeightForm ν ν + C.index * C.form C.twoRho ν) : Kˣ) : K) • y ∈
      weightVectors C s ρ ν :=
    Submodule.sub_mem _ hXy (Submodule.smul_mem _ _ hy)
  refine sub_eq_zero.1 (huinj _ hsub ?_)
  rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← hcomm,
    ← Matrix.mulVec_mulVec, hz, sub_self]

/-! ### The Chevalley twist of a matrix module -/

/-- A vector has weight `μ` in the Chevalley twist of a module exactly when it has weight `-μ`
in the module. -/
theorem isWeightVector_comp_chevalleyHom {μ : I → ℤ} {x : ι → K} :
    IsWeightVector C s (ρ.comp (Uq.chevalleyHom K (s ^ C.index) (RootDatum.rootLattice C))) μ x ↔
      IsWeightVector C s ρ (-μ) x := by
  constructor
  · intro h i
    have hi := h i
    rw [AlgHom.comp_apply, Uq.chevalleyHom_K] at hi
    have h1 := mulVec_eq_inv_smul_of_mul_eq_one (T' := ρ (Uq.K K (s ^ C.index)
      (RootDatum.rootLattice C) (Finsupp.single i 1))) (by
        rw [← map_mul, Uq.K_mul_K_neg, map_one]) (Units.ne_zero _) hi
    rw [h1, ← Units.val_inv_eq_inv_val, ← zpow_neg, Pi.neg_apply, mul_neg]
  · intro h i
    rw [AlgHom.comp_apply, Uq.chevalleyHom_K, K_mulVec_of_mem_weightVectors h]
    congr 3
    simp [Finsupp.single_apply]

/-- The Chevalley twist of a module that is the sum of its weight spaces is the sum of its
weight spaces. -/
theorem iSup_weightVectors_comp_chevalleyHom (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) :
    ⨆ μ, weightVectors C s
      (ρ.comp (Uq.chevalleyHom K (s ^ C.index) (RootDatum.rootLattice C))) μ = ⊤ := by
  rw [eq_top_iff, ← hW]
  refine iSup_le fun μ x hx => Submodule.mem_iSup_of_mem (-μ) ?_
  refine isWeightVector_comp_chevalleyHom.2 ?_
  rwa [neg_neg]

omit [Fintype I] [DecidableEq I] [Fintype ι] [DecidableEq ι] in
/-- Exchanging the two factors of the rows and of the columns of a Kronecker product exchanges
its factors. -/
theorem kronecker_submatrix_swap (A B : Matrix ι ι K) :
    (A ⊗ₖ B).submatrix Prod.swap Prod.swap = B ⊗ₖ A := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp [Matrix.kroneckerMap_apply, mul_comm]

omit [Fintype I] [DecidableEq I] [DecidableEq ι] in
/-- Two matrices on pairs commute after the exchange of the factors if they commute. -/
theorem submatrix_swap_mul_submatrix_swap {M N : Matrix (ι × ι) (ι × ι) K} (h : M * N = N * M) :
    M.submatrix Prod.swap Prod.swap * N.submatrix Prod.swap Prod.swap =
      N.submatrix Prod.swap Prod.swap * M.submatrix Prod.swap Prod.swap := by
  have h1 := Matrix.submatrix_mul_equiv M N Prod.swap (Equiv.prodComm ι ι) Prod.swap
  have h2 := Matrix.submatrix_mul_equiv N M Prod.swap (Equiv.prodComm ι ι) Prod.swap
  rw [Equiv.coe_prodComm] at h1 h2
  rw [h1, h2, h]

/-- **The partial trace over the first factor commutes with the quantum group.**  If `M`
commutes with the action of the quantum group on the tensor square of a module, the partial
trace of `M` over the first factor, twisted by `K_{2ρ}`, commutes with its action on the
module. -/
theorem twistedTrace_submatrix_swap_mul_map (hC : C.IsFiniteType)
    {M : Matrix (ι × ι) (ι × ι) K}
    (hE : ∀ i, M * tensorE C s ρ i = tensorE C s ρ i * M)
    (hF : ∀ i, M * tensorF C s ρ i = tensorF C s ρ i * M)
    (hK : ∀ γ, M * tensorK C s ρ γ = tensorK C s ρ γ * M)
    (u : Uq K (s ^ C.index) (RootDatum.rootLattice C)) :
    twistedTrace (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) C.twoRho))
        (M.submatrix Prod.swap Prod.swap) * ρ u =
      ρ u * twistedTrace (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) C.twoRho))
        (M.submatrix Prod.swap Prod.swap) := by
  set ρω := ρ.comp (Uq.chevalleyHom K (s ^ C.index) (RootDatum.rootLattice C)) with hρω
  have hE' : ∀ i, M.submatrix Prod.swap Prod.swap * tensorE C s ρω i =
      tensorE C s ρω i * M.submatrix Prod.swap Prod.swap := by
    intro i
    have e : tensorE C s ρω i = (tensorF C s ρ i).submatrix Prod.swap Prod.swap := by
      have e1 : (tensorF C s ρ i).submatrix Prod.swap Prod.swap =
          (ρ (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i) ⊗ₖ
              ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C)
                (-Finsupp.single i 1))).submatrix Prod.swap Prod.swap +
            ((1 : Matrix ι ι K) ⊗ₖ
              ρ (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i)).submatrix
                Prod.swap Prod.swap := rfl
      rw [e1, kronecker_submatrix_swap, kronecker_submatrix_swap, add_comm, tensorE, hρω,
        AlgHom.comp_apply, AlgHom.comp_apply, Uq.chevalleyHom_E, Uq.chevalleyHom_K]
    rw [e]
    exact submatrix_swap_mul_submatrix_swap (hF i)
  have hF' : ∀ i, M.submatrix Prod.swap Prod.swap * tensorF C s ρω i =
      tensorF C s ρω i * M.submatrix Prod.swap Prod.swap := by
    intro i
    have e : tensorF C s ρω i = (tensorE C s ρ i).submatrix Prod.swap Prod.swap := by
      have e1 : (tensorE C s ρ i).submatrix Prod.swap Prod.swap =
          (ρ (Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i) ⊗ₖ
              (1 : Matrix ι ι K)).submatrix Prod.swap Prod.swap +
            (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (Finsupp.single i 1)) ⊗ₖ
              ρ (Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i)).submatrix
                Prod.swap Prod.swap := rfl
      rw [e1, kronecker_submatrix_swap, kronecker_submatrix_swap, add_comm, tensorF, hρω,
        AlgHom.comp_apply, AlgHom.comp_apply, Uq.chevalleyHom_F, Uq.chevalleyHom_K, neg_neg]
    rw [e]
    exact submatrix_swap_mul_submatrix_swap (hE i)
  have hK' : ∀ γ, M.submatrix Prod.swap Prod.swap * tensorK C s ρω γ =
      tensorK C s ρω γ * M.submatrix Prod.swap Prod.swap := by
    intro γ
    have e : tensorK C s ρω γ = (tensorK C s ρ (-γ)).submatrix Prod.swap Prod.swap := by
      unfold tensorK
      rw [kronecker_submatrix_swap, hρω, AlgHom.comp_apply, Uq.chevalleyHom_K]
    rw [e]
    exact submatrix_swap_mul_submatrix_swap (hK (-γ))
  have h := twistedTrace_mul_map (ρ := ρω) hC hE' hF' hK'
    (Uq.chevalleyHom K (s ^ C.index) (RootDatum.rootLattice C) u)
  have e1 : ρω (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho)) =
      ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) C.twoRho) := by
    rw [hρω, AlgHom.comp_apply, Uq.chevalleyHom_K, neg_neg]
  have e2 : ρω (Uq.chevalleyHom K (s ^ C.index) (RootDatum.rootLattice C) u) = ρ u := by
    rw [hρω, AlgHom.comp_apply, ← AlgHom.comp_apply (Uq.chevalleyHom K (s ^ C.index)
      (RootDatum.rootLattice C)), Uq.chevalleyHom_comp_self, AlgHom.id_apply]
  rwa [e1, e2] at h

/-- **The partial trace over the first factor of the braiding on a singular vector.**  In a
module that is the sum of its weight spaces, at a parameter that is not a root of unity, the
partial trace over the first factor of the braiding, twisted by `K_{2ρ}`, multiplies a singular
vector of weight `ν` by `v ^ (ν, ν + 2ρ)`. -/
theorem twistedTrace_submatrix_swap_braiding_mulVec_of_isSingular
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) (hW : ⨆ μ, weightVectors C s ρ μ = ⊤)
    {w₀ : List I} (hw₀ : C.IsLongestWord w₀) {ν : I → ℤ} {y : ι → K}
    (hy : IsWeightVector C s ρ ν y) (hys : IsSingular C s ρ y) :
    (twistedTrace (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) C.twoRho))
        ((braiding C s ρ ρ w₀).submatrix Prod.swap Prod.swap)).mulVec y =
      ((s ^ (C.scaledWeightForm ν ν + C.index * C.form C.twoRho ν) : Kˣ) : K) • y := by
  have hbr := isBraiding_braiding_of_iSup_weightVectors hq hW hw₀
  have hG : (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) C.twoRho)).mulVec y =
      ((s ^ (C.index * C.form C.twoRho ν) : Kˣ) : K) • y := by
    rw [K_mulVec_of_mem_weightVectors hy, ← zpow_mul]
    rfl
  have hM : ∀ (κ : I → ℤ) (x : ι → K), IsWeightVector C s ρ κ x →
      ((braiding C s ρ ρ w₀).submatrix Prod.swap Prod.swap).mulVec (fun p => y p.1 * x p.2) =
        ((s ^ C.scaledWeightForm κ ν : Kˣ) : K) • fun p : ι × ι => x p.1 * y p.2 := by
    intro κ x hx
    have h1 := Matrix.submatrix_mulVec_equiv (braiding C s ρ ρ w₀)
      (fun p : ι × ι => y p.1 * x p.2) Prod.swap (Equiv.prodComm ι ι)
    rw [Equiv.coe_prodComm] at h1
    rw [h1]
    have e : (fun p : ι × ι => y p.1 * x p.2) ∘ ⇑(Equiv.prodComm ι ι).symm =
        fun p : ι × ι => x p.1 * y p.2 := by
      funext p
      exact mul_comm _ _
    rw [e, hbr.2.2.2 κ ν x y hx hy hys]
    funext p
    simp only [Function.comp_apply, Pi.smul_apply, Prod.fst_swap, Prod.snd_swap, smul_eq_mul]
    ring
  have h := twistedTrace_mulVec_of_isWeightVector hW
    (fun κ => ((s ^ C.scaledWeightForm κ ν : Kˣ) : K)) hy hG hM
  rw [h, ← Units.val_mul, ← zpow_add]

/-- Over an algebraically closed field in which `2 ≠ 0`, two matrices that commute with the
action of the quantum group on a module that is the sum of its weight spaces are equal as soon
as they agree on the singular weight vectors. -/
theorem eq_of_mul_map_of_isSingular [IsAlgClosed K] (h2 : (2 : K) ≠ 0) (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) (hW : ⨆ μ, weightVectors C s ρ μ = ⊤)
    {X Y : Matrix ι ι K} (hX : ∀ u, X * ρ u = ρ u * X) (hY : ∀ u, Y * ρ u = ρ u * Y)
    (h : ∀ (ν : I → ℤ) (y : ι → K), IsWeightVector C s ρ ν y → IsSingular C s ρ y →
      X.mulVec y = Y.mulVec y) : X = Y := by
  refine matrix_ext_of_mulVec fun t => ?_
  have ht : t ∈ singularSpan C s ρ := by
    rw [singularSpan_eq_top h2 hC hq hW]
    exact Submodule.mem_top
  induction ht using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨l, ν, x, hx, hxs, rfl⟩ := ht
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hX, hY, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, h ν x hx hxs]
  | zero => rw [Matrix.mulVec_zero, Matrix.mulVec_zero]
  | add u v _ _ hu hv => rw [Matrix.mulVec_add, Matrix.mulVec_add, hu, hv]
  | smul c u _ hu => rw [Matrix.mulVec_smul, Matrix.mulVec_smul, hu]

/-- **The two twisted partial traces of the braiding agree.**  Over an algebraically closed
field in which `2 ≠ 0`, at a parameter that is not a root of unity, on a module that is the sum
of its weight spaces, the partial trace of the braiding over the first factor, twisted by
`K_{2ρ}`, is its partial trace over the second factor, twisted by `K_{-2ρ}`. -/
theorem twistedTrace_submatrix_swap_braiding [IsAlgClosed K] (h2 : (2 : K) ≠ 0)
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) (hW : ⨆ μ, weightVectors C s ρ μ = ⊤)
    {w₀ : List I} (hw₀ : C.IsLongestWord w₀) :
    twistedTrace (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) C.twoRho))
        ((braiding C s ρ ρ w₀).submatrix Prod.swap Prod.swap) =
      twistedTrace (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho)))
        (braiding C s ρ ρ w₀) := by
  have hC := CartanDatum.IsLongestWord.isFiniteType C hw₀
  have hbr := isBraiding_braiding_of_iSup_weightVectors hq hW hw₀
  refine eq_of_mul_map_of_isSingular h2 hC hq hW
    (twistedTrace_submatrix_swap_mul_map hC hbr.1 hbr.2.1 hbr.2.2.1)
    (twistedTrace_mul_map hC hbr.1 hbr.2.1 hbr.2.2.1) fun ν y hy hys => ?_
  rw [twistedTrace_submatrix_swap_braiding_mulVec_of_isSingular hq hW hw₀ hy hys,
    twistedTrace_braiding_mulVec_of_isSingular hq hW hw₀ hy hys]

/-! ### The dual module -/

variable {ρ' : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K}

/-- **The twisted partial traces of the braidings of a module and of its dual.**  Let `ρ'` be
the dual of the matrix module `ρ`: `K_μ`, `E_i`, `F_i` act on it by the transposes of the
matrices of their antipodes `K_{-μ}`, `-E_i K_i⁻¹`, `-K_i F_i`.  Over an algebraically closed
field in which `2 ≠ 0`, at a parameter that is not a root of unity, if both are the sums of
their weight spaces, the transpose of the partial trace over the second factor of the braiding
of `ρ'`, twisted by `K_{-2ρ}`, is the partial trace over the first factor of the braiding of
`ρ`, twisted by `K_{2ρ}`. -/
theorem transpose_twistedTrace_braiding_of_dual [IsAlgClosed K] (h2 : (2 : K) ≠ 0)
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) (hW : ⨆ μ, weightVectors C s ρ μ = ⊤)
    (hW' : ⨆ μ, weightVectors C s ρ' μ = ⊤)
    (hK : ∀ μ, ρ' (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) μ) =
      (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-μ)))ᵀ)
    (hE : ∀ i, ρ' (Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i) =
      -(ρ (Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i) *
        ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-Finsupp.single i 1)))ᵀ)
    (hF : ∀ i, ρ' (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i) =
      -(ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (Finsupp.single i 1)) *
        ρ (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i))ᵀ)
    {w₀ : List I} (hw₀ : C.IsLongestWord w₀) :
    (twistedTrace (ρ' (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho)))
        (braiding C s ρ' ρ' w₀))ᵀ =
      twistedTrace (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) C.twoRho))
        ((braiding C s ρ ρ w₀).submatrix Prod.swap Prod.swap) := by
  have hC := CartanDatum.IsLongestWord.isFiniteType C hw₀
  have hbr := isBraiding_braiding_of_iSup_weightVectors hq hW hw₀
  have hbr' := isBraiding_braiding_of_iSup_weightVectors hq hW' hw₀
  set Y := twistedTrace (ρ' (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho)))
    (braiding C s ρ' ρ' w₀) with hY
  have hYcomm : ∀ u, Y * ρ' u = ρ' u * Y :=
    twistedTrace_mul_map (ρ := ρ') hC hbr'.1 hbr'.2.1 hbr'.2.2.1
  -- the transpose commutes with the action of the quantum group on `ρ`
  have hK' : ∀ γ, Yᵀ * ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) γ) =
      ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) γ) * Yᵀ := by
    intro γ
    have h := congrArg Matrix.transpose
      (hYcomm (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-γ)))
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hK, neg_neg, Matrix.transpose_transpose] at h
    exact h.symm
  have hE' : ∀ i, Yᵀ * ρ (Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i) =
      ρ (Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i) * Yᵀ := by
    intro i
    have h := congrArg Matrix.transpose
      (hYcomm (Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i))
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hE, Matrix.transpose_neg,
      Matrix.transpose_transpose, neg_mul, mul_neg, neg_inj] at h
    have h1 : ρ (Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i) =
        ρ (Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i) *
          ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-Finsupp.single i 1)) *
          ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (Finsupp.single i 1)) := by
      rw [mul_assoc, ← map_mul, Uq.K_neg_mul_K, map_one, mul_one]
    calc Yᵀ * ρ (Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i)
        = Yᵀ * (ρ (Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i) *
            ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-Finsupp.single i 1))) *
            ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (Finsupp.single i 1)) := by
          rw [mul_assoc, ← h1]
      _ = ρ (Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i) *
            ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-Finsupp.single i 1)) *
            (Yᵀ * ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (Finsupp.single i 1))) := by
          rw [← h, mul_assoc]
      _ = _ := by rw [hK', ← mul_assoc, ← h1]
  have hF' : ∀ i, Yᵀ * ρ (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i) =
      ρ (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i) * Yᵀ := by
    intro i
    have h := congrArg Matrix.transpose
      (hYcomm (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i))
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hF, Matrix.transpose_neg,
      Matrix.transpose_transpose, neg_mul, mul_neg, neg_inj] at h
    have h1 : ρ (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i) =
        ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-Finsupp.single i 1)) *
          (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (Finsupp.single i 1)) *
          ρ (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i)) := by
      rw [← mul_assoc, ← map_mul, Uq.K_neg_mul_K, map_one, one_mul]
    calc Yᵀ * ρ (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i)
        = Yᵀ * ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-Finsupp.single i 1)) *
            (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (Finsupp.single i 1)) *
            ρ (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i)) := by
          rw [mul_assoc, ← h1]
      _ = ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-Finsupp.single i 1)) *
            (Yᵀ * (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (Finsupp.single i 1)) *
            ρ (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i))) := by
          rw [hK', mul_assoc]
      _ = _ := by rw [← h, ← mul_assoc, ← h1]
  have hcomm : ∀ u, Yᵀ * ρ u = ρ u * Yᵀ := by
    intro u
    induction u using Uq.induction_on with
    | algebraMap r => rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, Matrix.mul_smul,
        Matrix.smul_mul, mul_one, one_mul]
    | E i => exact hE' i
    | F i => exact hF' i
    | K μ => exact hK' μ
    | add x y hx hy => rw [map_add, mul_add, add_mul, hx, hy]
    | mul x y hx hy => rw [map_mul, ← mul_assoc, hx, mul_assoc, hy, mul_assoc]
  refine eq_of_mul_map_of_isSingular h2 hC hq hW hcomm
    (twistedTrace_submatrix_swap_mul_map hC hbr.1 hbr.2.1 hbr.2.2.1) fun ν y hy hys => ?_
  rw [twistedTrace_submatrix_swap_braiding_mulVec_of_isSingular hq hW hw₀ hy hys]
  -- the lowest weight vectors of `ρ'` and the raising operators generate `ρ'`
  set ρω := ρ'.comp (Uq.chevalleyHom K (s ^ C.index) (RootDatum.rootLattice C)) with hρω
  have hspan := singularSpan_eq_top (ρ := ρω) h2 hC hq (iSup_weightVectors_comp_chevalleyHom hW')
  -- a vector in the image of a raising operator is orthogonal to `y`
  have horth : ∀ (i : I) (φ : ι → K),
      (ρ' (Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i)).mulVec φ ⬝ᵥ y = 0 := by
    intro i φ
    rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, hE, Matrix.transpose_neg,
      Matrix.transpose_transpose, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec,
      K_mulVec_of_mem_weightVectors hy, Matrix.mulVec_smul, hys i, smul_zero, neg_zero,
      dotProduct_zero]
  have key : ∀ φ : ι → K, Y.mulVec φ ⬝ᵥ y =
      ((s ^ (C.scaledWeightForm ν ν + C.index * C.form C.twoRho ν) : Kˣ) : K) * (φ ⬝ᵥ y) := by
    intro φ
    have hφ : φ ∈ singularSpan C s ρω := by
      rw [hspan]
      exact Submodule.mem_top
    induction hφ using Submodule.span_induction with
    | mem φ hφ =>
      obtain ⟨l, κ, ψ, hψ, hψs, rfl⟩ := hφ
      have hψwt : IsWeightVector C s ρ' (-κ) ψ := isWeightVector_comp_chevalleyHom.1 hψ
      have hψF : ∀ i, (ρ' (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i)).mulVec ψ = 0 := by
        intro i
        have h := hψs i
        rwa [hρω, AlgHom.comp_apply, Uq.chevalleyHom_E] at h
      have hYψ := twistedTrace_braiding_mulVec_of_forall_F_eq_zero hq hW' hw₀ hψwt hψF
      rw [← hY] at hYψ
      cases l with
      | nil =>
        rw [fMono_nil, map_one, Matrix.one_mulVec, hYψ, smul_dotProduct, smul_eq_mul]
        by_cases h0 : ψ ⬝ᵥ y = 0
        · rw [h0, mul_zero, mul_zero]
        · -- the weights are opposite
          have hκ : -κ = -ν := by
            refine injective_zpow_d_mul (C := C) (s := s) hq (funext fun i => ?_)
            have h1 : (ρ' (Uq.K K (s ^ C.index) (RootDatum.rootLattice C)
                (Finsupp.single i 1))).mulVec ψ ⬝ᵥ y =
                ψ ⬝ᵥ (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C)
                  (-Finsupp.single i 1))).mulVec y := by
              rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, hK,
                Matrix.transpose_transpose]
            rw [hψwt i, smul_dotProduct, smul_eq_mul, K_mulVec_of_mem_weightVectors hy,
              dotProduct_smul, smul_eq_mul] at h1
            have h3 := mul_right_cancel₀ h0 h1
            change (((s ^ C.index) ^ ((C.d i : ℤ) * (-κ) i) : Kˣ) : K) =
              (((s ^ C.index) ^ ((C.d i : ℤ) * (-ν) i) : Kˣ) : K)
            rw [h3]
            congr 2
            simp [Finsupp.single_apply]
          have hκ' : κ = ν := neg_injective hκ
          have e1 : C.scaledWeightForm (-ν) (-ν) = C.scaledWeightForm ν ν := by
            unfold CartanDatum.scaledWeightForm
            rw [Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]
          have e2 : C.form C.twoRho (-ν) = -C.form C.twoRho ν := by
            unfold CartanDatum.form
            simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
          rw [hκ', e1, e2, mul_neg, neg_neg]
      | cons p l =>
        have e : (ρω (fMono C s (p :: l))).mulVec ψ =
            (ρ' (Uq.E K (s ^ C.index) (RootDatum.rootLattice C) p.1)).mulVec
              (Ring.inverse (qFactorial ((s ^ C.index) ^ C.d p.1) (p.2 + 1)) •
                (ρ' (Uq.E K (s ^ C.index) (RootDatum.rootLattice C) p.1 ^ p.2)).mulVec
                  ((ρω (fMono C s l)).mulVec ψ)) := by
          rw [fMono_cons, map_mul, dividedPowerB, map_smul, hρω, AlgHom.comp_apply, map_pow,
            Uq.chevalleyHom_F, pow_succ', map_mul, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
            Matrix.mulVec_mulVec, Matrix.smul_mul, Matrix.smul_mulVec, mul_assoc]
        rw [e, horth, mul_zero, Matrix.mulVec_mulVec, hYcomm, ← Matrix.mulVec_mulVec, horth]
    | zero => rw [Matrix.mulVec_zero, zero_dotProduct, mul_zero]
    | add φ φ' _ _ h h' => rw [Matrix.mulVec_add, add_dotProduct, add_dotProduct, h, h', mul_add]
    | smul c φ _ h =>
      rw [Matrix.mulVec_smul, smul_dotProduct, smul_dotProduct, h, smul_eq_mul, smul_eq_mul,
        mul_left_comm]
  funext a
  have h := key (Pi.single a 1)
  rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, single_one_dotProduct,
    single_one_dotProduct] at h
  rw [h, Pi.smul_apply, smul_eq_mul]

/-- **The twist of the dual module.**  Let `ρ'` be the dual of the matrix module `ρ`: `K_μ`,
`E_i`, `F_i` act on it by the transposes of the matrices of their antipodes `K_{-μ}`,
`-E_i K_i⁻¹`, `-K_i F_i`.  Over an algebraically closed field in which `2 ≠ 0`, at a parameter
that is not a root of unity, if both are the sums of their weight spaces, the partial trace over
the first factor of the braiding of `ρ'`, twisted by `K_{2ρ}`, is the transpose of that
of `ρ`. -/
theorem twistedTrace_submatrix_swap_braiding_of_dual [IsAlgClosed K] (h2 : (2 : K) ≠ 0)
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) (hW : ⨆ μ, weightVectors C s ρ μ = ⊤)
    (hW' : ⨆ μ, weightVectors C s ρ' μ = ⊤)
    (hK : ∀ μ, ρ' (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) μ) =
      (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-μ)))ᵀ)
    (hE : ∀ i, ρ' (Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i) =
      -(ρ (Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i) *
        ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-Finsupp.single i 1)))ᵀ)
    (hF : ∀ i, ρ' (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i) =
      -(ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (Finsupp.single i 1)) *
        ρ (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i))ᵀ)
    {w₀ : List I} (hw₀ : C.IsLongestWord w₀) :
    twistedTrace (ρ' (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) C.twoRho))
        ((braiding C s ρ' ρ' w₀).submatrix Prod.swap Prod.swap) =
      (twistedTrace (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) C.twoRho))
        ((braiding C s ρ ρ w₀).submatrix Prod.swap Prod.swap))ᵀ := by
  rw [twistedTrace_submatrix_swap_braiding h2 hq hW' hw₀,
    ← transpose_twistedTrace_braiding_of_dual h2 hq hW hW' hK hE hF hw₀,
    Matrix.transpose_transpose]

end QuantumGroup
