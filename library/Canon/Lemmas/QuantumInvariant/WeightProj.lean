/-
Weight spaces and weight projections of a matrix module of a quantum group.
-/
import Canon.QuantumInvariant.RMatrixBraiding
import Canon.QuantumGroup.WeightBraiding
import Canon.Lemmas.QuantumGroup.Presentation
import Canon.Lemmas.QuantumGroup.RootLatticePresentation
import Canon.Lemmas.QuantumGroup.DividedPower
import Mathlib.LinearAlgebra.Eigenspace.Pi
import Mathlib.Order.CompactlyGenerated.Basic

/-!
# Weight spaces and weight projections of a matrix module

Let `ρ` be a module of finite dimension with a basis over the quantum group
`Uq K (s ^ D) (RootDatum.rootLattice C)`, given by matrices, as in
`Canon.QuantumInvariant.RMatrixBraiding`; its parameter is `v = s ^ D`.  This file studies the
weight spaces `weightVectors C s ρ μ` of `ρ` and the weight projections `weightProj C s ρ μ`.

* The generators move the weight spaces: `E_i` and its divided powers raise the weight by
  multiples of the simple root `α_i`, `F_i` and its divided powers lower it, and `K_ν` acts on
  the weight space of `μ` by the scalar `v ^ (ν, μ)`.
* When `v` is not a root of unity the weight spaces are independent
  (`iSupIndep_weightVectors`) and only finitely many of them are non-zero
  (`finite_setOf_weightVectors_ne_bot`).
* When moreover the module is the sum of its weight spaces, the weight projections are
  orthogonal idempotents with sum one (`weightProj_mul_self`, `weightProj_mul_of_ne`,
  `finsum_weightProj`), and the divided powers `E_i^(t)` and `F_i^(t)` act by zero for large `t`
  (`exists_dividedPower_eq_zero`).
* Under the same hypotheses the projections `coordProj (weightProj C s ρ) i n` onto the vectors
  whose weight has `i`-th coordinate `n` are, for each `i`, orthogonal idempotents with sum one
  (`coordProj_weightProj_mul`, `finsum_coordProj_weightProj`), and `K_i` acts on the image of
  the `n`-th of them by `v_i ^ n` (`K_mul_coordProj_weightProj`).
* The value of `braiding` along a word that is a reduced word of the longest element of the Weyl
  group, and along one that is not (`braiding_of_isLongestWord`,
  `braiding_of_not_isLongestWord`).
-/

namespace QuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {K : Type*} [Field K]
  {s : Kˣ} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K}

/-! ### The generators move the weight spaces -/

/-- Membership in a weight space, spelled out: each `K_i` multiplies the vector by
`v ^ (d i * μ i)`. -/
theorem mem_weightVectors {μ : I → ℤ} {x : ι → K} :
    x ∈ weightVectors C s ρ μ ↔
      ∀ i, (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (Finsupp.single i 1))).mulVec x =
        (((s ^ C.index) ^ ((C.d i : ℤ) * μ i) : Kˣ) : K) • x :=
  Iff.rfl

omit [Fintype I] [DecidableEq I] in
/-- The pairing of the root lattice datum with a basis vector is the symmetrized Cartan
integer. -/
theorem pairing_rootLattice_single_one (i j : I) :
    (RootDatum.rootLattice C).pairing i (Finsupp.single j 1) = (C.d j : ℤ) * C.cartan j i := by
  simp [RootDatum.rootLattice]

/-- `E_i` maps the weight space of `μ` into that of `μ + α_i`. -/
theorem E_mulVec_mem_weightVectors {μ : I → ℤ} {x : ι → K} (hx : x ∈ weightVectors C s ρ μ)
    (i : I) :
    (ρ (Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i)).mulVec x ∈
      weightVectors C s ρ (μ + C.simpleRoot i) := by
  intro j
  rw [Matrix.mulVec_mulVec, ← map_mul, Uq.K_mul_E, map_smul, map_mul, Matrix.smul_mulVec,
    ← Matrix.mulVec_mulVec, hx j, Matrix.mulVec_smul, smul_smul, pairing_rootLattice_single_one,
    ← Units.val_mul, ← zpow_add]
  congr 3
  simp only [Pi.add_apply, CartanDatum.simpleRoot]
  ring

/-- `F_i` maps the weight space of `μ` into that of `μ - α_i`. -/
theorem F_mulVec_mem_weightVectors {μ : I → ℤ} {x : ι → K} (hx : x ∈ weightVectors C s ρ μ)
    (i : I) :
    (ρ (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i)).mulVec x ∈
      weightVectors C s ρ (μ - C.simpleRoot i) := by
  intro j
  rw [Matrix.mulVec_mulVec, ← map_mul, Uq.K_mul_F, map_smul, map_mul, Matrix.smul_mulVec,
    ← Matrix.mulVec_mulVec, hx j, Matrix.mulVec_smul, smul_smul, pairing_rootLattice_single_one,
    ← Units.val_mul, ← zpow_add]
  congr 3
  simp only [Pi.sub_apply, CartanDatum.simpleRoot]
  ring

/-- On a vector of weight `μ`, the generator `K_ν` acts by the scalar `v ^ (ν, μ)`, where
`(ν, μ) = ∑ i, ν i * (d i * μ i)`. -/
theorem K_mulVec_of_mem_weightVectors {μ : I → ℤ} {x : ι → K}
    (hx : x ∈ weightVectors C s ρ μ) (ν : I →₀ ℤ) :
    (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) ν)).mulVec x =
      (((s ^ C.index) ^ (∑ i, ν i * ((C.d i : ℤ) * μ i)) : Kˣ) : K) • x := by
  have hmem : ν ∈ AddSubgroup.closure (Set.range fun i : I => Finsupp.single i (1 : ℤ)) := by
    rw [addSubgroup_closure_range_single_one]
    exact AddSubgroup.mem_top ν
  induction hmem using AddSubgroup.closure_induction with
  | mem ν hν =>
    obtain ⟨i, rfl⟩ := hν
    rw [hx i]
    congr 3
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [Finsupp.single_eq_of_ne hj, zero_mul])
      (fun h => absurd (Finset.mem_univ i) h), Finsupp.single_eq_same, one_mul]
  | zero => simp [Uq.K_zero]
  | add a b _ _ ha hb =>
    rw [← Uq.K_mul_K, map_mul, ← Matrix.mulVec_mulVec, hb, Matrix.mulVec_smul, ha, smul_smul,
      mul_comm, ← Units.val_mul, ← zpow_add]
    congr 3
    simp only [Finsupp.add_apply, add_mul, Finset.sum_add_distrib]
  | neg a _ ha =>
    have h1 : (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-a))).mulVec
        ((ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) a)).mulVec x) = x := by
      rw [Matrix.mulVec_mulVec, ← map_mul, Uq.K_neg_mul_K, map_one, Matrix.one_mulVec]
    rw [ha, Matrix.mulVec_smul] at h1
    have h2 : (((s ^ C.index) ^ (∑ i, (-a) i * ((C.d i : ℤ) * μ i)) : Kˣ) : K) *
        (((s ^ C.index) ^ (∑ i, a i * ((C.d i : ℤ) * μ i)) : Kˣ) : K) = 1 := by
      rw [← Units.val_mul, ← zpow_add]
      simp
    calc (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-a))).mulVec x
        = ((((s ^ C.index) ^ (∑ i, (-a) i * ((C.d i : ℤ) * μ i)) : Kˣ) : K) *
            (((s ^ C.index) ^ (∑ i, a i * ((C.d i : ℤ) * μ i)) : Kˣ) : K)) •
              (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-a))).mulVec x := by
          rw [h2, one_smul]
      _ = _ := by rw [mul_smul, h1]

/-- A power of `E_i` maps the weight space of `μ` into that of `μ + t α_i`. -/
theorem E_pow_mulVec_mem_weightVectors {μ : I → ℤ} {x : ι → K}
    (hx : x ∈ weightVectors C s ρ μ) (i : I) (t : ℕ) :
    (ρ (Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i ^ t)).mulVec x ∈
      weightVectors C s ρ (μ + (t : ℤ) • C.simpleRoot i) := by
  induction t with
  | zero => simpa using hx
  | succ t ih =>
    rw [pow_succ', map_mul, ← Matrix.mulVec_mulVec]
    have h := E_mulVec_mem_weightVectors ih i
    have e : μ + (t : ℤ) • C.simpleRoot i + C.simpleRoot i =
        μ + ((t + 1 : ℕ) : ℤ) • C.simpleRoot i := by
      push_cast
      rw [add_smul, one_smul, add_assoc]
    rwa [e] at h

/-- A power of `F_i` maps the weight space of `μ` into that of `μ - t α_i`. -/
theorem F_pow_mulVec_mem_weightVectors {μ : I → ℤ} {x : ι → K}
    (hx : x ∈ weightVectors C s ρ μ) (i : I) (t : ℕ) :
    (ρ (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i ^ t)).mulVec x ∈
      weightVectors C s ρ (μ - (t : ℤ) • C.simpleRoot i) := by
  induction t with
  | zero => simpa using hx
  | succ t ih =>
    rw [pow_succ', map_mul, ← Matrix.mulVec_mulVec]
    have h := F_mulVec_mem_weightVectors ih i
    have e : μ - (t : ℤ) • C.simpleRoot i - C.simpleRoot i =
        μ - ((t + 1 : ℕ) : ℤ) • C.simpleRoot i := by
      push_cast
      rw [add_smul, one_smul, sub_sub]
    rwa [e] at h

/-- The divided power `E_i^(t)` maps the weight space of `μ` into that of `μ + t α_i`. -/
theorem dividedPower_E_mulVec_mem_weightVectors {μ : I → ℤ} {x : ι → K}
    (hx : x ∈ weightVectors C s ρ μ) (i : I) (t : ℕ) :
    (ρ (dividedPowerB ((s ^ C.index) ^ C.d i)
        (Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i) t)).mulVec x ∈
      weightVectors C s ρ (μ + (t : ℤ) • C.simpleRoot i) := by
  unfold dividedPowerB
  rw [map_smul, Matrix.smul_mulVec]
  exact Submodule.smul_mem _ _ (E_pow_mulVec_mem_weightVectors hx i t)

/-- The divided power `F_i^(t)` maps the weight space of `μ` into that of `μ - t α_i`. -/
theorem dividedPower_F_mulVec_mem_weightVectors {μ : I → ℤ} {x : ι → K}
    (hx : x ∈ weightVectors C s ρ μ) (i : I) (t : ℕ) :
    (ρ (dividedPowerB ((s ^ C.index) ^ C.d i)
        (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i) t)).mulVec x ∈
      weightVectors C s ρ (μ - (t : ℤ) • C.simpleRoot i) := by
  unfold dividedPowerB
  rw [map_smul, Matrix.smul_mulVec]
  exact Submodule.smul_mem _ _ (F_pow_mulVec_mem_weightVectors hx i t)

/-- The weight projection of `μ` takes its values in the weight space of `μ`. -/
theorem weightProj_mulVec_mem (μ : I → ℤ) (x : ι → K) :
    (weightProj C s ρ μ).mulVec x ∈ weightVectors C s ρ μ := by
  classical
  unfold weightProj
  split_ifs with h
  · rw [LinearMap.toMatrix'_mulVec]
    exact Submodule.projection_apply_mem h x
  · rw [Matrix.zero_mulVec]
    exact Submodule.zero_mem _

/-! ### Independence and finiteness -/

/-- The weight space of `μ` lies in the joint eigenspace of the operators `K_i` for the
eigenvalues `v ^ (d i * μ i)`. -/
theorem weightVectors_le_iInf_maxGenEigenspace (μ : I → ℤ) :
    weightVectors C s ρ μ ≤ ⨅ i, Module.End.maxGenEigenspace (Matrix.toLin'
      (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (Finsupp.single i 1))))
        (((s ^ C.index) ^ ((C.d i : ℤ) * μ i) : Kˣ) : K) := by
  intro x hx
  rw [Submodule.mem_iInf]
  intro i
  refine Module.End.eigenspace_le_maxGenEigenspace (Module.End.mem_eigenspace_iff.2 ?_)
  rw [Matrix.toLin'_apply]
  exact hx i

/-- When the parameter is not a root of unity, a weight is determined by the scalars
`v ^ (d i * μ i)`. -/
theorem injective_zpow_d_mul (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) :
    Function.Injective fun (μ : I → ℤ) (i : I) =>
      ((((s ^ C.index) ^ ((C.d i : ℤ) * μ i) : Kˣ) : K)) := by
  have hinj : Function.Injective fun z : ℤ => (s ^ C.index) ^ z := by
    rw [injective_zpow_iff_not_isOfFinOrder, isOfFinOrder_iff_pow_eq_one]
    rintro ⟨n, hn, hn'⟩
    exact hq n hn.ne' hn'
  intro μ μ' h
  funext i
  have h1 : (s ^ C.index) ^ ((C.d i : ℤ) * μ i) = (s ^ C.index) ^ ((C.d i : ℤ) * μ' i) :=
    Units.ext (congrFun h i)
  have h2 : (C.d i : ℤ) * μ i = (C.d i : ℤ) * μ' i := hinj h1
  have hd : (C.d i : ℤ) ≠ 0 := by exact_mod_cast (C.d_pos i).ne'
  exact mul_left_cancel₀ hd h2

/-- When the parameter is not a root of unity, the weight spaces of a module are independent. -/
theorem iSupIndep_weightVectors (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) :
    iSupIndep (weightVectors C s ρ) := by
  have hcomm : ∀ i j : I, Commute
      (Matrix.toLin' (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (Finsupp.single i 1))))
      (Matrix.toLin' (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C)
        (Finsupp.single j 1)))) := by
    intro i j
    show Matrix.toLin' _ ∘ₗ Matrix.toLin' _ = Matrix.toLin' _ ∘ₗ Matrix.toLin' _
    rw [← Matrix.toLin'_mul, ← Matrix.toLin'_mul, ← map_mul, ← map_mul, Uq.K_mul_K, Uq.K_mul_K,
      add_comm]
  have h1 := Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo
    (fun i : I => Matrix.toLin'
      (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (Finsupp.single i 1))))
    (fun i j φ => Module.End.mapsTo_maxGenEigenspace_of_comm (hcomm j i) φ)
  exact (h1.comp (injective_zpow_d_mul hq)).mono weightVectors_le_iInf_maxGenEigenspace

/-- When the parameter is not a root of unity, only finitely many weight spaces of a module are
non-zero. -/
theorem finite_setOf_weightVectors_ne_bot (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) :
    {μ | weightVectors C s ρ μ ≠ ⊥}.Finite :=
  WellFoundedGT.finite_ne_bot_of_iSupIndep (iSupIndep_weightVectors hq)

/-! ### Modules that are the sum of their weight spaces -/

omit [DecidableEq ι] in
/-- Two matrices with the same action on all vectors are equal. -/
theorem matrix_ext_of_mulVec {A B : Matrix ι ι K} (h : ∀ x, A.mulVec x = B.mulVec x) : A = B := by
  classical
  refine Matrix.toLin'.injective (LinearMap.ext fun x => ?_)
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, h]

/-- In a module that is the sum of its weight spaces, two matrices with the same action on all
weight vectors are equal. -/
theorem matrix_ext_of_weightVectors (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) {A B : Matrix ι ι K}
    (h : ∀ μ, ∀ x ∈ weightVectors C s ρ μ, A.mulVec x = B.mulVec x) : A = B := by
  have hle : (⨆ μ, weightVectors C s ρ μ) ≤
      LinearMap.ker (Matrix.toLin' A - Matrix.toLin' B) := by
    refine iSup_le fun μ x hx => ?_
    rw [LinearMap.mem_ker, LinearMap.sub_apply, Matrix.toLin'_apply, Matrix.toLin'_apply,
      h μ x hx, sub_self]
  refine matrix_ext_of_mulVec fun x => ?_
  have hx : x ∈ LinearMap.ker (Matrix.toLin' A - Matrix.toLin' B) := hle (by rw [hW]; trivial)
  rw [LinearMap.mem_ker, LinearMap.sub_apply, Matrix.toLin'_apply, Matrix.toLin'_apply] at hx
  exact sub_eq_zero.1 hx

/-- When the parameter is not a root of unity and the module is the sum of its weight spaces,
each weight space is complementary to the sum of the others. -/
theorem isCompl_weightVectors (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) (μ : I → ℤ) :
    IsCompl (weightVectors C s ρ μ) (⨆ ν : {ν : I → ℤ // ν ≠ μ}, weightVectors C s ρ ν) := by
  refine ⟨?_, codisjoint_iff.2 (eq_top_iff.2 ?_)⟩
  · have h := iSupIndep_weightVectors (ρ := ρ) hq μ
    rwa [iSup_subtype'] at h
  · rw [← hW]
    refine iSup_le fun ν => ?_
    by_cases hν : ν = μ
    · rw [hν]
      exact le_sup_left
    · exact le_sup_of_le_right
        (le_iSup (fun ν : {ν : I → ℤ // ν ≠ μ} => weightVectors C s ρ ν) ⟨ν, hν⟩)

/-- Under the same hypotheses, the weight projection is the projection onto the weight space
along the sum of the other weight spaces. -/
theorem weightProj_eq_toMatrix' (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) (μ : I → ℤ) :
    weightProj C s ρ μ = LinearMap.toMatrix' ((weightVectors C s ρ μ).projection
      (⨆ ν : {ν : I → ℤ // ν ≠ μ}, weightVectors C s ρ ν) (isCompl_weightVectors hq hW μ)) := by
  unfold weightProj
  rw [dif_pos (isCompl_weightVectors hq hW μ)]

/-- The weight projection of `μ` fixes the vectors of weight `μ`. -/
theorem weightProj_mulVec_of_mem (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) {μ : I → ℤ} {x : ι → K}
    (hx : x ∈ weightVectors C s ρ μ) : (weightProj C s ρ μ).mulVec x = x := by
  rw [weightProj_eq_toMatrix' hq hW, LinearMap.toMatrix'_mulVec,
    Submodule.projection_apply_of_mem_left _ hx]

/-- The weight projection of `μ` kills the vectors of any other weight. -/
theorem weightProj_mulVec_of_mem_of_ne (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) {μ ν : I → ℤ} {x : ι → K}
    (hx : x ∈ weightVectors C s ρ ν) (hν : ν ≠ μ) : (weightProj C s ρ μ).mulVec x = 0 := by
  rw [weightProj_eq_toMatrix' hq hW, LinearMap.toMatrix'_mulVec]
  exact Submodule.projection_apply_of_mem_right _
    (le_iSup (fun ν : {ν : I → ℤ // ν ≠ μ} => weightVectors C s ρ ν) ⟨ν, hν⟩ hx)

/-- The weight projections are idempotent. -/
theorem weightProj_mul_self (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) (μ : I → ℤ) :
    weightProj C s ρ μ * weightProj C s ρ μ = weightProj C s ρ μ := by
  refine matrix_ext_of_mulVec fun x => ?_
  rw [← Matrix.mulVec_mulVec, weightProj_mulVec_of_mem hq hW (weightProj_mulVec_mem μ x)]

/-- The weight projections of different weights are orthogonal. -/
theorem weightProj_mul_of_ne (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) {μ ν : I → ℤ} (h : μ ≠ ν) :
    weightProj C s ρ μ * weightProj C s ρ ν = 0 := by
  refine matrix_ext_of_mulVec fun x => ?_
  rw [← Matrix.mulVec_mulVec,
    weightProj_mulVec_of_mem_of_ne hq hW (weightProj_mulVec_mem ν x) h.symm, Matrix.zero_mulVec]

/-- Only finitely many weight projections are non-zero. -/
theorem finite_setOf_weightProj_ne_zero (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (_hW : ⨆ μ, weightVectors C s ρ μ = ⊤) : {μ | weightProj C s ρ μ ≠ 0}.Finite := by
  refine (finite_setOf_weightVectors_ne_bot (ρ := ρ) hq).subset fun μ hμ hbot => hμ ?_
  refine matrix_ext_of_mulVec fun x => ?_
  have h := weightProj_mulVec_mem (ρ := ρ) μ x
  rw [hbot, Submodule.mem_bot] at h
  rw [h, Matrix.zero_mulVec]

open Classical in
/-- The sum of the weight projections over a set `A` of weights fixes the vectors whose weight is
in `A` and kills the vectors of the other weights. -/
theorem finsum_mem_weightProj_mulVec (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) (A : Set (I → ℤ)) {μ : I → ℤ} {x : ι → K}
    (hx : x ∈ weightVectors C s ρ μ) :
    (∑ᶠ ν ∈ A, weightProj C s ρ ν).mulVec x = if μ ∈ A then x else 0 := by
  have hfin := finite_setOf_weightProj_ne_zero (ρ := ρ) hq hW
  have hsum : ∑ᶠ ν ∈ A, weightProj C s ρ ν =
      ∑ ν ∈ hfin.toFinset.filter (· ∈ A), weightProj C s ρ ν := by
    refine finsum_cond_eq_sum_of_cond_iff _ fun {ν} hν => ?_
    rw [Finset.mem_filter, Set.Finite.mem_toFinset]
    exact ⟨fun h => ⟨hν, h⟩, fun h => h.2⟩
  have hterm : ∀ ν, (weightProj C s ρ ν).mulVec x = if ν = μ then x else 0 := by
    intro ν
    split_ifs with h
    · rw [h, weightProj_mulVec_of_mem hq hW hx]
    · exact weightProj_mulVec_of_mem_of_ne hq hW hx (Ne.symm h)
  have hmem : μ ∈ hfin.toFinset.filter (· ∈ A) ↔ weightProj C s ρ μ ≠ 0 ∧ μ ∈ A := by
    rw [Finset.mem_filter, Set.Finite.mem_toFinset]
    exact Iff.rfl
  rw [hsum, Matrix.sum_mulVec]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq']
  by_cases hA : μ ∈ A
  · by_cases h0 : weightProj C s ρ μ = 0
    · have hx0 : x = 0 := by
        rw [← weightProj_mulVec_of_mem hq hW hx, h0, Matrix.zero_mulVec]
      rw [hx0, ite_self, ite_self]
    · rw [if_pos (hmem.2 ⟨h0, hA⟩), if_pos hA]
  · rw [if_neg hA, if_neg fun h => hA (hmem.1 h).2]

/-- The weight projections add up to the identity. -/
theorem finsum_weightProj (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) : ∑ᶠ μ, weightProj C s ρ μ = 1 := by
  classical
  refine matrix_ext_of_weightVectors hW fun μ x hx => ?_
  rw [← finsum_mem_univ, finsum_mem_weightProj_mulVec hq hW Set.univ hx, if_pos (Set.mem_univ _),
    Matrix.one_mulVec]

/-- When the parameter is not a root of unity, the coordinates of the weights of a module are
bounded. -/
theorem exists_natAbs_le_of_weightVectors_ne_bot (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) :
    ∃ B : ℕ, ∀ μ : I → ℤ, weightVectors C s ρ μ ≠ ⊥ → ∀ i, (μ i).natAbs ≤ B := by
  have hfin := finite_setOf_weightVectors_ne_bot (ρ := ρ) hq
  refine ⟨∑ μ ∈ hfin.toFinset, ∑ i, (μ i).natAbs, fun μ hμ i => ?_⟩
  have h1 : (μ i).natAbs ≤ ∑ j, (μ j).natAbs :=
    Finset.single_le_sum (f := fun j => (μ j).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
  have h2 : ∑ j, (μ j).natAbs ≤ ∑ ν ∈ hfin.toFinset, ∑ j, (ν j).natAbs :=
    Finset.single_le_sum (f := fun ν : I → ℤ => ∑ j, (ν j).natAbs) (fun _ _ => Nat.zero_le _)
      (hfin.mem_toFinset.2 hμ)
  exact h1.trans h2

/-- The divided powers `E_i^(t)` and `F_i^(t)` act by zero for all large `t`, with a bound that
does not depend on `i`. -/
theorem exists_dividedPower_eq_zero (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) :
    ∃ N : ℕ, ∀ (i : I) (t : ℕ), N ≤ t →
      ρ (dividedPowerB ((s ^ C.index) ^ C.d i)
        (Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i) t) = 0 ∧
      ρ (dividedPowerB ((s ^ C.index) ^ C.d i)
        (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i) t) = 0 := by
  obtain ⟨B, hB⟩ := exists_natAbs_le_of_weightVectors_ne_bot (ρ := ρ) hq
  refine ⟨B + 1, fun i t ht => ⟨?_, ?_⟩⟩
  · refine matrix_ext_of_weightVectors hW fun μ x hx => ?_
    rw [Matrix.zero_mulVec]
    by_cases hμ : weightVectors C s ρ μ = ⊥
    · rw [hμ, Submodule.mem_bot] at hx
      rw [hx, Matrix.mulVec_zero]
    have hmem := dividedPower_E_mulVec_mem_weightVectors hx i t
    by_cases hμ' : weightVectors C s ρ (μ + (t : ℤ) • C.simpleRoot i) = ⊥
    · rwa [hμ', Submodule.mem_bot] at hmem
    exfalso
    have h1 := hB μ hμ i
    have h2 := hB _ hμ' i
    simp only [Pi.add_apply, Pi.smul_apply, CartanDatum.simpleRoot, C.cartan_diag,
      smul_eq_mul] at h2
    omega
  · refine matrix_ext_of_weightVectors hW fun μ x hx => ?_
    rw [Matrix.zero_mulVec]
    by_cases hμ : weightVectors C s ρ μ = ⊥
    · rw [hμ, Submodule.mem_bot] at hx
      rw [hx, Matrix.mulVec_zero]
    have hmem := dividedPower_F_mulVec_mem_weightVectors hx i t
    by_cases hμ' : weightVectors C s ρ (μ - (t : ℤ) • C.simpleRoot i) = ⊥
    · rwa [hμ', Submodule.mem_bot] at hmem
    exfalso
    have h1 := hB μ hμ i
    have h2 := hB _ hμ' i
    simp only [Pi.sub_apply, Pi.smul_apply, CartanDatum.simpleRoot, C.cartan_diag,
      smul_eq_mul] at h2
    omega

/-! ### The projections onto the vectors with a given coordinate of the weight -/

/-- The projection `coordProj (weightProj C s ρ) i n` fixes the vectors whose weight has `i`-th
coordinate `n` and kills the vectors of the other weights. -/
theorem coordProj_weightProj_mulVec (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) {μ : I → ℤ} {x : ι → K}
    (hx : x ∈ weightVectors C s ρ μ) (i : I) (n : ℤ) :
    (coordProj (weightProj C s ρ) i n).mulVec x = if μ i = n then x else 0 := by
  unfold coordProj
  rw [finsum_mem_weightProj_mulVec hq hW _ hx]
  by_cases h : μ i = n
  · rw [if_pos h, if_pos (show μ ∈ {μ : I → ℤ | μ i = n} from h)]
  · rw [if_neg h, if_neg (show μ ∉ {μ : I → ℤ | μ i = n} from h)]

/-- The projections `coordProj (weightProj C s ρ) i n`, for a fixed `i`, are orthogonal
idempotents. -/
theorem coordProj_weightProj_mul (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) (i : I) (m n : ℤ) :
    coordProj (weightProj C s ρ) i m * coordProj (weightProj C s ρ) i n =
      if m = n then coordProj (weightProj C s ρ) i n else 0 := by
  refine matrix_ext_of_weightVectors hW fun μ x hx => ?_
  rw [← Matrix.mulVec_mulVec, coordProj_weightProj_mulVec hq hW hx i n]
  by_cases hmn : m = n
  · rw [if_pos hmn, coordProj_weightProj_mulVec hq hW hx i n, hmn]
    by_cases h : μ i = n
    · rw [if_pos h, coordProj_weightProj_mulVec hq hW hx i n, if_pos h]
    · rw [if_neg h, Matrix.mulVec_zero]
  · rw [if_neg hmn, Matrix.zero_mulVec]
    by_cases h : μ i = n
    · rw [if_pos h, coordProj_weightProj_mulVec hq hW hx i m,
        if_neg fun h' => hmn (h'.symm.trans h)]
    · rw [if_neg h, Matrix.mulVec_zero]

/-- For a fixed `i`, only finitely many of the projections `coordProj (weightProj C s ρ) i n`
are non-zero. -/
theorem finite_setOf_coordProj_weightProj_ne_zero (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) (i : I) :
    {n | coordProj (weightProj C s ρ) i n ≠ 0}.Finite := by
  refine ((finite_setOf_weightProj_ne_zero (ρ := ρ) hq hW).image fun μ => μ i).subset
    fun n hn => ?_
  by_contra hcon
  refine hn (finsum_mem_eq_zero_of_forall_eq_zero fun μ hμ => ?_)
  by_contra hμ0
  exact hcon ⟨μ, hμ0, hμ⟩

/-- For a fixed `i`, the projections `coordProj (weightProj C s ρ) i n` add up to the
identity. -/
theorem finsum_coordProj_weightProj (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) (i : I) :
    ∑ᶠ n, coordProj (weightProj C s ρ) i n = 1 := by
  have hfin := finite_setOf_coordProj_weightProj_ne_zero (ρ := ρ) hq hW i
  refine matrix_ext_of_weightVectors hW fun μ x hx => ?_
  rw [finsum_eq_sum_of_support_subset (s := hfin.toFinset) _
    (fun n hn => Finset.mem_coe.2 (hfin.mem_toFinset.2 hn)), Matrix.sum_mulVec,
    Matrix.one_mulVec]
  simp_rw [coordProj_weightProj_mulVec hq hW hx i]
  rw [Finset.sum_ite_eq]
  by_cases h : μ i ∈ hfin.toFinset
  · rw [if_pos h]
  · rw [if_neg h]
    have h0 : coordProj (weightProj C s ρ) i (μ i) = 0 := by
      by_contra h0
      exact h (hfin.mem_toFinset.2 h0)
    have hx' := coordProj_weightProj_mulVec hq hW hx i (μ i)
    rw [if_pos rfl, h0, Matrix.zero_mulVec] at hx'
    exact hx'

/-- On the image of the projection `coordProj (weightProj C s ρ) i n` the generator `K_i` acts
by the scalar `v_i ^ n`, where `v_i = v ^ d i`. -/
theorem K_mul_coordProj_weightProj (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) (i : I) (n : ℤ) :
    ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (Finsupp.single i 1)) *
        coordProj (weightProj C s ρ) i n =
      ((((s ^ C.index) ^ C.d i) ^ n : Kˣ) : K) • coordProj (weightProj C s ρ) i n := by
  refine matrix_ext_of_weightVectors hW fun μ x hx => ?_
  rw [← Matrix.mulVec_mulVec, Matrix.smul_mulVec, coordProj_weightProj_mulVec hq hW hx i n]
  by_cases h : μ i = n
  · rw [if_pos h, hx i, h, zpow_mul, zpow_natCast]
  · rw [if_neg h, Matrix.mulVec_zero, smul_zero]

/-- Along a reduced word of the longest element of the Weyl group the braiding of two modules
is the R-matrix in its product form, acting on the tensor product after the exchange of the two
factors. -/
theorem braiding_of_isLongestWord {ι' : Type*} [Fintype ι'] [DecidableEq ι']
    {ρ' : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι' ι' K} {w : List I}
    (hw : C.IsLongestWord w) :
    braiding C s ρ ρ' w = (Matrix.kroneckerAlgEquiv ι' ι K
      (rMatrixFormula (fun μ ν => ((s ^ C.scaledWeightForm μ ν : Kˣ) : K))
        (fun i => (s ^ C.index) ^ C.d i)
        (fun i t => ρ' (dividedPowerB ((s ^ C.index) ^ C.d i)
          (Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i) t))
        (fun i t => ρ' (dividedPowerB ((s ^ C.index) ^ C.d i)
          (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i) t))
        (weightProj C s ρ')
        (fun i t => ρ (dividedPowerB ((s ^ C.index) ^ C.d i)
          (Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i) t))
        (fun i t => ρ (dividedPowerB ((s ^ C.index) ^ C.d i)
          (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i) t))
        (weightProj C s ρ) w)).submatrix id Prod.swap := by
  rw [braiding, if_pos hw]

/-- For a word that is not a reduced word of the longest element of the Weyl group the value of
`braiding` is the zero matrix. -/
theorem braiding_of_not_isLongestWord {ι' : Type*} [Fintype ι'] [DecidableEq ι']
    {ρ' : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι' ι' K} {w : List I}
    (hw : ¬ C.IsLongestWord w) :
    braiding C s ρ ρ' w = 0 := by
  rw [braiding, if_neg hw]

end QuantumGroup
