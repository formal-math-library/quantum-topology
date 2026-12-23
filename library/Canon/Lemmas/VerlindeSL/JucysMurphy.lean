/-
The double braiding with the vector comodule: Jucys–Murphy elements are natural.
-/
import Canon.Lemmas.VerlindeSL.TensorSquare
import Canon.Lemmas.QuantumMatrix.TransposeHom
import Canon.Lemmas.KazhdanWenzl.WordComoduleTower
import Canon.Lemmas.Hecke.Seminormal.JucysMurphyMul

/-!
# The double braiding with the vector comodule

Let `V` be the vector comodule of `O_q(SL_n)` over `ℂ`, let `φ_ij` be the matrix coefficients of
the vector representation (`QuantumGroup.OqSL.rCoeff`, for a scalar `c` with `c ^ n * q = 1`) and
`τ` the transpose of `O_q(SL_n)` (`QuantumGroup.OqSL.transposeHom`). For a comodule `X` the
operators

* `VerlindeSL.rightR X : x ⊗ e_j ↦ ∑ i, φ_ij · x ⊗ e_i` and
* `VerlindeSL.rightRT X : x ⊗ e_i ↦ ∑ j, (φ_ij ∘ τ) · x ⊗ e_j`

on `X ⊗ ℂⁿ` are sums of actions of functionals on `X` tensored with matrix units, so they commute
with `f ⊗ 1` for every map of comodules `f` (`VerlindeSL.rightR_naturality`,
`VerlindeSL.rightRT_naturality`); so does their product `VerlindeSL.doubleBraid X`.
-/

open scoped TensorProduct

open CategoryTheory MonoidalCategory QuantumGroup

namespace VerlindeSL

section DoubleBraid

variable {q : ℂˣ} {n : ℕ} {c : ℂ} (hc : c ^ n * (q : ℂ) = 1)

/-- The matrix coefficient `φ_ij ∘ τ` of the transposed vector representation. -/
noncomputable def rCoeffT (i j : Fin n) : (OqSL ℂ q n).1 →ₗ[ℂ] ℂ :=
  OqSL.rCoeff q hc i j ∘ₗ (OqSL.transposeHom (R := ℂ) (q := q) (n := n)).toLinearMap

theorem rCoeffT_apply (i j : Fin n) (a : (OqSL ℂ q n).1) :
    rCoeffT hc i j a = OqSL.rRep q hc (OqSL.transposeHom a) i j := rfl

/-- The operator `x ⊗ e_j ↦ ∑ i, φ_ij · x ⊗ e_i` on `X ⊗ ℂⁿ`. -/
noncomputable def rightR (X : FDComod ℂ (OqSL ℂ q n).1) :
    X ⊗[ℂ] (Fin n → ℂ) →ₗ[ℂ] X ⊗[ℂ] (Fin n → ℂ) :=
  ∑ i, ∑ j, inclRight X i ∘ₗ FDComod.act (OqSL.rCoeff q hc i j) X ∘ₗ coeffRight X j

/-- The operator `x ⊗ e_i ↦ ∑ j, (φ_ij ∘ τ) · x ⊗ e_j` on `X ⊗ ℂⁿ`. -/
noncomputable def rightRT (X : FDComod ℂ (OqSL ℂ q n).1) :
    X ⊗[ℂ] (Fin n → ℂ) →ₗ[ℂ] X ⊗[ℂ] (Fin n → ℂ) :=
  ∑ i, ∑ j, inclRight X j ∘ₗ FDComod.act (rCoeffT hc i j) X ∘ₗ coeffRight X i

/-- The double braiding of a comodule with the vector comodule, as an operator on `X ⊗ ℂⁿ`. -/
noncomputable def doubleBraid (X : FDComod ℂ (OqSL ℂ q n).1) :
    X ⊗[ℂ] (Fin n → ℂ) →ₗ[ℂ] X ⊗[ℂ] (Fin n → ℂ) :=
  rightRT hc X ∘ₗ rightR hc X

theorem rightR_tmul (X : FDComod ℂ (OqSL ℂ q n).1) (x : X) (v : Fin n → ℂ) :
    rightR hc X (x ⊗ₜ[ℂ] v) =
      ∑ i, ∑ j, v j • (FDComod.act (OqSL.rCoeff q hc i j) X x ⊗ₜ[ℂ] (Pi.single i 1 : Fin n → ℂ)) := by
  simp only [rightR, LinearMap.sum_apply, LinearMap.comp_apply, coeffRight_tmul, inclRight_apply,
    map_smul, TensorProduct.smul_tmul']

theorem rightR_tmul_single (X : FDComod ℂ (OqSL ℂ q n).1) (x : X) (j : Fin n) :
    rightR hc X (x ⊗ₜ[ℂ] (Pi.single j 1 : Fin n → ℂ)) =
      ∑ i, FDComod.act (OqSL.rCoeff q hc i j) X x ⊗ₜ[ℂ] (Pi.single i 1 : Fin n → ℂ) := by
  rw [rightR_tmul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single j]
  · rw [Pi.single_eq_same, one_smul]
  · intro l _ hl
    rw [Pi.single_eq_of_ne hl, zero_smul]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem rightRT_tmul (X : FDComod ℂ (OqSL ℂ q n).1) (x : X) (v : Fin n → ℂ) :
    rightRT hc X (x ⊗ₜ[ℂ] v) =
      ∑ i, ∑ j, v i • (FDComod.act (rCoeffT hc i j) X x ⊗ₜ[ℂ] (Pi.single j 1 : Fin n → ℂ)) := by
  simp only [rightRT, LinearMap.sum_apply, LinearMap.comp_apply, coeffRight_tmul, inclRight_apply,
    map_smul, TensorProduct.smul_tmul']

theorem rightRT_tmul_single (X : FDComod ℂ (OqSL ℂ q n).1) (x : X) (i : Fin n) :
    rightRT hc X (x ⊗ₜ[ℂ] (Pi.single i 1 : Fin n → ℂ)) =
      ∑ j, FDComod.act (rCoeffT hc i j) X x ⊗ₜ[ℂ] (Pi.single j 1 : Fin n → ℂ) := by
  rw [rightRT_tmul, Finset.sum_eq_single i]
  · simp only [Pi.single_eq_same, one_smul]
  · intro l _ hl
    simp only [Pi.single_eq_of_ne hl, zero_smul, Finset.sum_const_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The operator `rightR` commutes with `f ⊗ 1` for every map of comodules `f`. -/
theorem rightR_naturality {X Y : FDComod ℂ (OqSL ℂ q n).1} (f : X ⟶ Y) :
    (FDComod.Hom.toLinearMap f).rTensor (Fin n → ℂ) ∘ₗ rightR hc X =
      rightR hc Y ∘ₗ (FDComod.Hom.toLinearMap f).rTensor (Fin n → ℂ) := by
  refine TensorProduct.ext' fun x v => ?_
  simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, rightR_tmul, map_sum, map_smul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← LinearMap.comp_apply, FDComod.act_comm (OqSL.rCoeff q hc i j) f]
  rfl

/-- The operator `rightRT` commutes with `f ⊗ 1` for every map of comodules `f`. -/
theorem rightRT_naturality {X Y : FDComod ℂ (OqSL ℂ q n).1} (f : X ⟶ Y) :
    (FDComod.Hom.toLinearMap f).rTensor (Fin n → ℂ) ∘ₗ rightRT hc X =
      rightRT hc Y ∘ₗ (FDComod.Hom.toLinearMap f).rTensor (Fin n → ℂ) := by
  refine TensorProduct.ext' fun x v => ?_
  simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, rightRT_tmul, map_sum, map_smul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← LinearMap.comp_apply, FDComod.act_comm (rCoeffT hc i j) f]
  rfl

/-- **The double braiding is natural**: it commutes with `f ⊗ 1` for every map of comodules
`f`. -/
theorem doubleBraid_naturality {X Y : FDComod ℂ (OqSL ℂ q n).1} (f : X ⟶ Y) :
    (FDComod.Hom.toLinearMap f).rTensor (Fin n → ℂ) ∘ₗ doubleBraid hc X =
      doubleBraid hc Y ∘ₗ (FDComod.Hom.toLinearMap f).rTensor (Fin n → ℂ) := by
  rw [doubleBraid, doubleBraid, ← LinearMap.comp_assoc, rightRT_naturality, LinearMap.comp_assoc,
    rightR_naturality, LinearMap.comp_assoc]

/-! ### The vector comodule -/

/-- A functional `φ` acts on the basis vector `e_l` of the vector comodule by
`∑ s, φ (x s l) • e_s`. -/
theorem act_vectorComodule_single (φ : (OqSL ℂ q n).1 →ₗ[ℂ] ℂ) (l : Fin n) :
    FDComod.act φ (OqSL.vectorComodule q n) (Pi.single l 1) =
      ∑ s, φ (OqSL.x s l) • (Pi.single s 1 : Fin n → ℂ) := by
  change TensorProduct.rid ℂ (Fin n → ℂ) (φ.lTensor (Fin n → ℂ)
    (OqSL.vectorCoact q n (Pi.single l 1))) = _
  rw [OqSL.vectorCoact_single, map_sum, map_sum]
  simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul]

private theorem sum_sum_ite_smul {M : Type*} [AddCommMonoid M] [Module ℂ M]
    (g : Fin n → Fin n → M) (a b : Fin n) (α : ℂ) :
    ∑ i, ∑ s, (if s = a ∧ i = b then α else 0) • g s i = α • g a b := by
  rw [Finset.sum_eq_single b, Finset.sum_eq_single a]
  · rw [if_pos ⟨rfl, rfl⟩]
  · intro s _ hs
    rw [if_neg fun h => hs h.1, zero_smul]
  · intro h
    exact absurd (Finset.mem_univ _) h
  · intro i _ hi
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [if_neg fun h => hi h.2, zero_smul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The operator `rightR` of the vector comodule on basis vectors. -/
theorem rightR_vectorComodule_single (b j : Fin n) :
    rightR hc (OqSL.vectorComodule q n)
        ((Pi.single b 1 : Fin n → ℂ) ⊗ₜ[ℂ] (Pi.single j 1 : Fin n → ℂ)) =
      (c * if j = b then (q : ℂ) else 1) •
          ((Pi.single b 1 : Fin n → ℂ) ⊗ₜ[ℂ] (Pi.single j 1 : Fin n → ℂ)) +
        (if j < b then c * ((q : ℂ) - (↑q⁻¹ : ℂ)) else 0) •
          ((Pi.single j 1 : Fin n → ℂ) ⊗ₜ[ℂ] (Pi.single b 1 : Fin n → ℂ)) := by
  rw [rightR_tmul_single]
  have h1 : ∀ i : Fin n, FDComod.act (OqSL.rCoeff q hc i j) (OqSL.vectorComodule q n)
      (Pi.single b 1) ⊗ₜ[ℂ] (Pi.single i 1 : Fin n → ℂ) =
      ∑ s, (if s = b ∧ i = j then c * (if j = b then (q : ℂ) else 1) else 0) •
          ((Pi.single s 1 : Fin n → ℂ) ⊗ₜ[ℂ] (Pi.single i 1 : Fin n → ℂ)) +
        ∑ s, (if s = j ∧ i = b then (if j < b then c * ((q : ℂ) - (↑q⁻¹ : ℂ)) else 0) else 0) •
          ((Pi.single s 1 : Fin n → ℂ) ⊗ₜ[ℂ] (Pi.single i 1 : Fin n → ℂ)) := by
    intro i
    rw [act_vectorComodule_single, TensorProduct.sum_tmul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [OqSL.rCoeff_apply, OqSL.rRep_x, rMat_apply, ← add_smul, TensorProduct.smul_tmul']
    congr 2
    by_cases h : j < b <;> simp [h]
  simp only [h1, Finset.sum_add_distrib]
  rw [sum_sum_ite_smul (fun s i => (Pi.single s 1 : Fin n → ℂ) ⊗ₜ[ℂ] (Pi.single i 1 : Fin n → ℂ)),
    sum_sum_ite_smul (fun s i => (Pi.single s 1 : Fin n → ℂ) ⊗ₜ[ℂ] (Pi.single i 1 : Fin n → ℂ))]

/-- The operator `rightRT` of the vector comodule on basis vectors. -/
theorem rightRT_vectorComodule_single (b i : Fin n) :
    rightRT hc (OqSL.vectorComodule q n)
        ((Pi.single b 1 : Fin n → ℂ) ⊗ₜ[ℂ] (Pi.single i 1 : Fin n → ℂ)) =
      (c * if i = b then (q : ℂ) else 1) •
          ((Pi.single b 1 : Fin n → ℂ) ⊗ₜ[ℂ] (Pi.single i 1 : Fin n → ℂ)) +
        (if b < i then c * ((q : ℂ) - (↑q⁻¹ : ℂ)) else 0) •
          ((Pi.single i 1 : Fin n → ℂ) ⊗ₜ[ℂ] (Pi.single b 1 : Fin n → ℂ)) := by
  rw [rightRT_tmul_single]
  have h1 : ∀ j : Fin n, FDComod.act (rCoeffT hc i j) (OqSL.vectorComodule q n)
      (Pi.single b 1) ⊗ₜ[ℂ] (Pi.single j 1 : Fin n → ℂ) =
      ∑ s, (if s = b ∧ j = i then c * (if i = b then (q : ℂ) else 1) else 0) •
          ((Pi.single s 1 : Fin n → ℂ) ⊗ₜ[ℂ] (Pi.single j 1 : Fin n → ℂ)) +
        ∑ s, (if s = i ∧ j = b then (if b < i then c * ((q : ℂ) - (↑q⁻¹ : ℂ)) else 0) else 0) •
          ((Pi.single s 1 : Fin n → ℂ) ⊗ₜ[ℂ] (Pi.single j 1 : Fin n → ℂ)) := by
    intro j
    rw [act_vectorComodule_single, TensorProduct.sum_tmul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [rCoeffT_apply, OqSL.transposeHom_x, OqSL.rRep_x, rMat_apply, ← add_smul,
      TensorProduct.smul_tmul']
    have e1 : (if b = s ∧ i = j then c * (if j = s then (q : ℂ) else 1) else 0) =
        if s = b ∧ j = i then c * (if i = b then (q : ℂ) else 1) else 0 := by
      by_cases h1 : s = b
      · subst h1
        by_cases h2 : j = i
        · subst h2
          simp
        · simp [h2, Ne.symm h2]
      · simp [h1, Ne.symm h1]
    have e2 : (if (b = j ∧ i = s) ∧ j < s then c * ((q : ℂ) - (↑q⁻¹ : ℂ)) else 0) =
        if s = i ∧ j = b then (if b < i then c * ((q : ℂ) - (↑q⁻¹ : ℂ)) else 0) else 0 := by
      by_cases h1 : s = i
      · subst h1
        by_cases h2 : j = b
        · subst h2
          simp
        · simp [h2, Ne.symm h2]
      · simp [h1, Ne.symm h1]
    rw [e1, e2]
  simp only [h1, Finset.sum_add_distrib]
  rw [sum_sum_ite_smul (fun s j => (Pi.single s 1 : Fin n → ℂ) ⊗ₜ[ℂ] (Pi.single j 1 : Fin n → ℂ)),
    sum_sum_ite_smul (fun s j => (Pi.single s 1 : Fin n → ℂ) ⊗ₜ[ℂ] (Pi.single j 1 : Fin n → ℂ))]

private theorem ext_single_tmul_single {M : Type*} [AddCommMonoid M] [Module ℂ M]
    {f g : (Fin n → ℂ) ⊗[ℂ] (Fin n → ℂ) →ₗ[ℂ] M}
    (h : ∀ a b, f ((Pi.single a 1 : Fin n → ℂ) ⊗ₜ[ℂ] (Pi.single b 1 : Fin n → ℂ)) =
      g ((Pi.single a 1 : Fin n → ℂ) ⊗ₜ[ℂ] (Pi.single b 1 : Fin n → ℂ))) : f = g := by
  refine TensorProduct.ext ((Pi.basisFun ℂ (Fin n)).ext fun a =>
    (Pi.basisFun ℂ (Fin n)).ext fun b => ?_)
  simpa using h a b

/-- On the vector comodule, `rightR` followed by the exchange of the two factors is `c / q` times
the exchange operator of the Hecke algebra. -/
theorem comm_comp_rightR_vectorComodule :
    (TensorProduct.comm ℂ (Fin n → ℂ) (Fin n → ℂ)).toLinearMap ∘ₗ
        rightR hc (OqSL.vectorComodule q n) =
      (c * (↑q⁻¹ : ℂ)) • FDComod.Hom.toLinearMap (OqSL.vectorExchange q n) := by
  refine ext_single_tmul_single fun b j => ?_
  have hq' : (↑q⁻¹ : ℂ) = (q : ℂ)⁻¹ := Units.val_inv_eq_inv_val q
  have hq0 : (q : ℂ) ≠ 0 := q.ne_zero
  rw [LinearMap.comp_apply, rightR_vectorComodule_single, map_add, map_smul, map_smul,
    LinearEquiv.coe_coe, TensorProduct.comm_tmul, TensorProduct.comm_tmul, LinearMap.smul_apply,
    OqSL.toLinearMap_vectorExchange_single, smul_add, smul_smul, smul_smul, hq']
  rcases lt_trichotomy b j with h | rfl | h
  · rw [HeckeAlgebraB.TensorRep.alpha_of_lt _ _ h, HeckeAlgebraB.TensorRep.beta,
      if_neg h.ne, if_neg h.ne', if_neg h.not_gt, mul_zero, zero_smul, add_zero, zero_add]
    congr 1
    field_simp
  · rw [HeckeAlgebraB.TensorRep.alpha_self, HeckeAlgebraB.TensorRep.beta, if_pos rfl, if_pos rfl,
      if_neg (lt_irrefl _), zero_smul, add_zero, mul_zero, zero_smul, add_zero]
    congr 1
    field_simp
  · rw [HeckeAlgebraB.TensorRep.alpha, HeckeAlgebraB.TensorRep.beta, if_neg h.ne', if_neg h.ne',
      if_neg h.not_gt, if_neg h.ne, if_pos h, add_comm]
    congr 1
    · congr 1
      field_simp
    · congr 1
      field_simp

/-- On the vector comodule, `rightRT` is `rightR` conjugated by the exchange of the two
factors. -/
theorem rightRT_vectorComodule :
    rightRT hc (OqSL.vectorComodule q n) =
      (TensorProduct.comm ℂ (Fin n → ℂ) (Fin n → ℂ)).toLinearMap ∘ₗ
        rightR hc (OqSL.vectorComodule q n) ∘ₗ
          (TensorProduct.comm ℂ (Fin n → ℂ) (Fin n → ℂ)).toLinearMap := by
  refine ext_single_tmul_single fun b i => ?_
  rw [rightRT_vectorComodule_single, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, TensorProduct.comm_tmul, rightR_vectorComodule_single, map_add, map_smul,
    map_smul, TensorProduct.comm_tmul, TensorProduct.comm_tmul]
  rcases eq_or_ne i b with rfl | h
  · rfl
  · rw [if_neg h, if_neg h.symm]

/-! ### Tensoring with the vector comodule -/

/-- The matrix coefficient `φ_ij ∘ τ` acts on a tensor product of comodules by
`∑ k, (φ_ik ∘ τ) ⊗ (φ_kj ∘ τ)`. -/
theorem act_rCoeffT_tensor (M N : FDComod ℂ (OqSL ℂ q n).1) (i j : Fin n) (m : M) (y : N) :
    FDComod.act (rCoeffT hc i j) (M ⊗ N) (m ⊗ₜ[ℂ] y) =
      ∑ k, FDComod.act (rCoeffT hc i k) M m ⊗ₜ[ℂ] FDComod.act (rCoeffT hc k j) N y := by
  have key : ∀ (u : M ⊗[ℂ] (OqSL ℂ q n).1) (v : N ⊗[ℂ] (OqSL ℂ q n).1),
      TensorProduct.rid ℂ (M ⊗[ℂ] N) ((rCoeffT hc i j).lTensor (M ⊗[ℂ] N)
        (FDComod.mulTensor ℂ M N (OqSL ℂ q n).1 (u ⊗ₜ[ℂ] v))) =
      ∑ k, TensorProduct.rid ℂ M ((rCoeffT hc i k).lTensor M u) ⊗ₜ[ℂ]
        TensorProduct.rid ℂ N ((rCoeffT hc k j).lTensor N v) := by
    intro u v
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul x a =>
      induction v using TensorProduct.induction_on with
      | zero => simp
      | tmul y b =>
        simp only [FDComod.mulTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.rid_tmul,
          rCoeffT_apply, map_mul, Matrix.mul_apply, Finset.sum_smul,
          TensorProduct.smul_tmul_smul]
      | add v₁ v₂ h₁ h₂ =>
        simp only [TensorProduct.tmul_add, map_add, h₁, h₂, Finset.sum_add_distrib]
    | add u₁ u₂ h₁ h₂ =>
      simp only [TensorProduct.add_tmul, map_add, h₁, h₂, Finset.sum_add_distrib]
  exact key (M.coact m) (N.coact y)

variable (n) in
/-- An operator `g` of `ℂⁿ ⊗ ℂⁿ` placed on the last two factors of `(N ⊗ ℂⁿ) ⊗ ℂⁿ`. -/
noncomputable def placeLast (N : Type*) [AddCommGroup N] [Module ℂ N]
    (g : (Fin n → ℂ) ⊗[ℂ] (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) ⊗[ℂ] (Fin n → ℂ)) :
    (N ⊗[ℂ] (Fin n → ℂ)) ⊗[ℂ] (Fin n → ℂ) →ₗ[ℂ] (N ⊗[ℂ] (Fin n → ℂ)) ⊗[ℂ] (Fin n → ℂ) :=
  (TensorProduct.assoc ℂ N (Fin n → ℂ) (Fin n → ℂ)).symm.toLinearMap ∘ₗ g.lTensor N ∘ₗ
    (TensorProduct.assoc ℂ N (Fin n → ℂ) (Fin n → ℂ)).toLinearMap

theorem placeLast_tmul {N : Type*} [AddCommGroup N] [Module ℂ N]
    (g : (Fin n → ℂ) ⊗[ℂ] (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) ⊗[ℂ] (Fin n → ℂ)) (x : N)
    (v w : Fin n → ℂ) :
    placeLast n N g ((x ⊗ₜ[ℂ] v) ⊗ₜ[ℂ] w) =
      (TensorProduct.assoc ℂ N (Fin n → ℂ) (Fin n → ℂ)).symm (x ⊗ₜ[ℂ] g (v ⊗ₜ[ℂ] w)) := rfl

theorem placeLast_comp {N : Type*} [AddCommGroup N] [Module ℂ N]
    (g g' : (Fin n → ℂ) ⊗[ℂ] (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) ⊗[ℂ] (Fin n → ℂ)) :
    placeLast n N (g ∘ₗ g') = placeLast n N g ∘ₗ placeLast n N g' := by
  refine TensorProduct.ext_threefold fun x v w => ?_
  simp only [placeLast, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.assoc_tmul,
    LinearMap.lTensor_tmul, LinearEquiv.apply_symm_apply]

theorem placeLast_smul {N : Type*} [AddCommGroup N] [Module ℂ N] (a : ℂ)
    (g : (Fin n → ℂ) ⊗[ℂ] (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) ⊗[ℂ] (Fin n → ℂ)) :
    placeLast n N (a • g) = a • placeLast n N g := by
  refine TensorProduct.ext_threefold fun x v w => ?_
  simp only [placeLast, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.assoc_tmul,
    LinearMap.lTensor_tmul, LinearMap.smul_apply, TensorProduct.tmul_smul, map_smul]

variable (n) in
/-- The exchange of the last two factors of `(N ⊗ ℂⁿ) ⊗ ℂⁿ`. -/
noncomputable def swapLast (N : Type*) [AddCommGroup N] [Module ℂ N] :
    (N ⊗[ℂ] (Fin n → ℂ)) ⊗[ℂ] (Fin n → ℂ) →ₗ[ℂ] (N ⊗[ℂ] (Fin n → ℂ)) ⊗[ℂ] (Fin n → ℂ) :=
  placeLast n N (TensorProduct.comm ℂ (Fin n → ℂ) (Fin n → ℂ)).toLinearMap

@[simp]
theorem swapLast_tmul {N : Type*} [AddCommGroup N] [Module ℂ N] (x : N) (v w : Fin n → ℂ) :
    swapLast n N ((x ⊗ₜ[ℂ] v) ⊗ₜ[ℂ] w) = (x ⊗ₜ[ℂ] w) ⊗ₜ[ℂ] v := rfl

private theorem ext_tmul_tmul_single {N M : Type*} [AddCommGroup N] [Module ℂ N]
    [AddCommMonoid M] [Module ℂ M]
    {f g : (N ⊗[ℂ] (Fin n → ℂ)) ⊗[ℂ] (Fin n → ℂ) →ₗ[ℂ] M}
    (h : ∀ (x : N) (v : Fin n → ℂ) (j : Fin n),
      f ((x ⊗ₜ[ℂ] v) ⊗ₜ[ℂ] (Pi.single j 1 : Fin n → ℂ)) =
        g ((x ⊗ₜ[ℂ] v) ⊗ₜ[ℂ] (Pi.single j 1 : Fin n → ℂ))) : f = g := by
  refine TensorProduct.ext (TensorProduct.ext' fun x v =>
    (Pi.basisFun ℂ (Fin n)).ext fun j => ?_)
  simpa using h x v j

/-- The operator `rightR` of `N ⊗ V`: first `rightR` of `V` on the last two factors, then
`rightR` of `N` on the first and the last factor. -/
theorem rightR_tensor_vectorComodule (N : FDComod ℂ (OqSL ℂ q n).1) :
    rightR hc (N ⊗ OqSL.vectorComodule q n) =
      swapLast n N ∘ₗ (rightR hc N).rTensor (Fin n → ℂ) ∘ₗ swapLast n N ∘ₗ
        placeLast n N (rightR hc (OqSL.vectorComodule q n)) := by
  refine ext_tmul_tmul_single fun x v j => ?_
  rw [rightR_tmul_single]
  simp only [LinearMap.comp_apply]
  rw [placeLast_tmul, rightR_tmul_single]
  simp only [TensorProduct.tmul_sum, map_sum, TensorProduct.assoc_symm_tmul, swapLast_tmul,
    LinearMap.rTensor_tmul, rightR_tmul_single, TensorProduct.sum_tmul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [act_rCoeff_tensor, TensorProduct.sum_tmul]

/-- The operator `rightRT` of `N ⊗ V`: first `rightRT` of `N` on the first and the last factor,
then `rightRT` of `V` on the last two factors. -/
theorem rightRT_tensor_vectorComodule (N : FDComod ℂ (OqSL ℂ q n).1) :
    rightRT hc (N ⊗ OqSL.vectorComodule q n) =
      placeLast n N (rightRT hc (OqSL.vectorComodule q n)) ∘ₗ swapLast n N ∘ₗ
        (rightRT hc N).rTensor (Fin n → ℂ) ∘ₗ swapLast n N := by
  refine ext_tmul_tmul_single fun x v i => ?_
  have hV : ∀ k : Fin n, rightRT hc (OqSL.vectorComodule q n)
      (v ⊗ₜ[ℂ] (Pi.single k 1 : Fin n → ℂ)) =
      ∑ j, FDComod.act (rCoeffT hc k j) (OqSL.vectorComodule q n) v ⊗ₜ[ℂ]
        (Pi.single j 1 : Fin n → ℂ) :=
    fun k => rightRT_tmul_single hc (OqSL.vectorComodule q n) v k
  rw [rightRT_tmul_single]
  simp only [LinearMap.comp_apply, swapLast_tmul, LinearMap.rTensor_tmul]
  rw [rightRT_tmul_single]
  simp only [TensorProduct.sum_tmul, map_sum, swapLast_tmul, placeLast_tmul, hV,
    TensorProduct.tmul_sum, TensorProduct.assoc_symm_tmul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [act_rCoeffT_tensor, TensorProduct.sum_tmul]

theorem swapLast_swapLast {N : Type*} [AddCommGroup N] [Module ℂ N]
    (y : (N ⊗[ℂ] (Fin n → ℂ)) ⊗[ℂ] (Fin n → ℂ)) : swapLast n N (swapLast n N y) = y := by
  have h : swapLast n N ∘ₗ swapLast n N = LinearMap.id :=
    TensorProduct.ext_threefold fun x v w => rfl
  exact LinearMap.congr_fun h y

/-- **The double braiding of `N ⊗ V`** is the double braiding of `N`, placed on the first and the
last factor by the braiding `g = P ∘ R_V` of the last two factors: `J_{N ⊗ V} = g (J_N ⊗ 1) g`. -/
theorem doubleBraid_tensor_vectorComodule (N : FDComod ℂ (OqSL ℂ q n).1) :
    doubleBraid hc (N ⊗ OqSL.vectorComodule q n) =
      placeLast n N ((TensorProduct.comm ℂ (Fin n → ℂ) (Fin n → ℂ)).toLinearMap ∘ₗ
          rightR hc (OqSL.vectorComodule q n)) ∘ₗ
        (doubleBraid hc N).rTensor (Fin n → ℂ) ∘ₗ
          placeLast n N ((TensorProduct.comm ℂ (Fin n → ℂ) (Fin n → ℂ)).toLinearMap ∘ₗ
            rightR hc (OqSL.vectorComodule q n)) := by
  have h1 : ∀ u, placeLast n N (rightRT hc (OqSL.vectorComodule q n)) (swapLast n N u) =
      placeLast n N ((TensorProduct.comm ℂ (Fin n → ℂ) (Fin n → ℂ)).toLinearMap ∘ₗ
        rightR hc (OqSL.vectorComodule q n)) u := by
    intro u
    rw [swapLast, ← LinearMap.comp_apply, ← placeLast_comp, rightRT_vectorComodule]
    congr 2
    refine LinearMap.ext fun y => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.comm_comm]
  have h2 : ∀ u, swapLast n N (placeLast n N (rightR hc (OqSL.vectorComodule q n)) u) =
      placeLast n N ((TensorProduct.comm ℂ (Fin n → ℂ) (Fin n → ℂ)).toLinearMap ∘ₗ
        rightR hc (OqSL.vectorComodule q n)) u := by
    intro u
    rw [swapLast, ← LinearMap.comp_apply, ← placeLast_comp]
  refine LinearMap.ext fun t => ?_
  rw [doubleBraid, rightRT_tensor_vectorComodule, rightR_tensor_vectorComodule]
  simp only [LinearMap.comp_apply]
  rw [swapLast_swapLast, h2, h1, doubleBraid, LinearMap.rTensor_comp, LinearMap.comp_apply]

/-! ### The tensor powers of the vector comodule -/

/-- A functional acts on the unit comodule by its value at `1`. -/
theorem act_unit (φ : (OqSL ℂ q n).1 →ₗ[ℂ] ℂ) :
    FDComod.act φ (𝟙_ (FDComod ℂ (OqSL ℂ q n).1)) = φ 1 • LinearMap.id := by
  ext
  change TensorProduct.rid ℂ ℂ (φ.lTensor ℂ ((1 : ℂ) ⊗ₜ[ℂ] (1 : (OqSL ℂ q n).1))) = φ 1 • (1 : ℂ)
  simp

private theorem ext_tmul_single {N M : Type*} [AddCommGroup N] [Module ℂ N]
    [AddCommMonoid M] [Module ℂ M] {f g : N ⊗[ℂ] (Fin n → ℂ) →ₗ[ℂ] M}
    (h : ∀ (x : N) (j : Fin n), f (x ⊗ₜ[ℂ] (Pi.single j 1 : Fin n → ℂ)) =
      g (x ⊗ₜ[ℂ] (Pi.single j 1 : Fin n → ℂ))) : f = g := by
  refine TensorProduct.ext (LinearMap.ext fun x => (Pi.basisFun ℂ (Fin n)).ext fun j => ?_)
  simpa using h x j

/-- The double braiding of the unit comodule is the identity. -/
theorem doubleBraid_unit :
    doubleBraid hc (𝟙_ (FDComod ℂ (OqSL ℂ q n).1)) = LinearMap.id := by
  have h1 : rightR hc (𝟙_ (FDComod ℂ (OqSL ℂ q n).1)) = LinearMap.id := by
    refine ext_tmul_single fun x j => ?_
    rw [rightR_tmul_single, LinearMap.id_apply, Finset.sum_eq_single j]
    · rw [act_unit, OqSL.rCoeff_apply, map_one, Matrix.one_apply_eq, one_smul,
        LinearMap.id_apply]
    · intro i _ hi
      rw [act_unit, OqSL.rCoeff_apply, map_one, Matrix.one_apply_ne hi, zero_smul,
        LinearMap.zero_apply, TensorProduct.zero_tmul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have h2 : rightRT hc (𝟙_ (FDComod ℂ (OqSL ℂ q n).1)) = LinearMap.id := by
    refine ext_tmul_single fun x i => ?_
    rw [rightRT_tmul_single, LinearMap.id_apply, Finset.sum_eq_single i]
    · rw [act_unit, rCoeffT_apply, map_one, map_one, Matrix.one_apply_eq, one_smul,
        LinearMap.id_apply]
    · intro j _ hj
      rw [act_unit, rCoeffT_apply, map_one, map_one, Matrix.one_apply_ne hj.symm, zero_smul,
        LinearMap.zero_apply, TensorProduct.zero_tmul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [doubleBraid, h1, h2, LinearMap.comp_id]

/-- **The double braiding of the tensor powers of the vector comodule** is the action of the
multiplicative Jucys–Murphy element, up to the scalar `(c / q) ^ (2 m)`. -/
theorem doubleBraid_lpow (m : ℕ) :
    doubleBraid hc (KazhdanWenzl.lpow (OqSL.vectorComodule q n) m) =
      (c * (↑q⁻¹ : ℂ)) ^ (2 * m) •
        FDComod.Hom.toLinearMap (OqSL.lpowHecke q n (m + 1)
          (HeckeAlgebraB.jmMul ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) m)) := by
  induction m with
  | zero =>
    rw [HeckeAlgebraB.jmMul_zero, map_one, Nat.mul_zero, pow_zero, one_smul]
    exact doubleBraid_unit hc
  | succ m ih =>
    have h1 : doubleBraid hc (KazhdanWenzl.lpow (OqSL.vectorComodule q n) (m + 1)) =
        doubleBraid hc (KazhdanWenzl.lpow (OqSL.vectorComodule q n) m ⊗
          OqSL.vectorComodule q n) := rfl
    have h2 : FDComod.Hom.toLinearMap (OqSL.lpowHecke q n (m + 1 + 1)
          (HeckeAlgebraB.jmMul ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) (m + 1))) =
        placeLast n _ (FDComod.Hom.toLinearMap (OqSL.vectorExchange q n)) ∘ₗ
          (FDComod.Hom.toLinearMap (OqSL.lpowHecke q n (m + 1)
            (HeckeAlgebraB.jmMul ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) m))).rTensor (Fin n → ℂ) ∘ₗ
          placeLast n _ (FDComod.Hom.toLinearMap (OqSL.vectorExchange q n)) := by
      rw [HeckeAlgebraB.jmMul_succ, map_mul, map_mul, OqSL.lpowHecke_T_last,
        OqSL.lpowHecke_incl]
      rfl
    rw [h1, doubleBraid_tensor_vectorComodule, comm_comp_rightR_vectorComodule, placeLast_smul,
      ih, h2]
    refine LinearMap.ext fun y => ?_
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, LinearMap.rTensor_smul,
      smul_smul]
    congr 1
    ring

include hc in
/-- **Jucys–Murphy elements are natural, with the scalars of the double braiding.** For every map
of comodules `f : V^{⊗m} ⟶ V^{⊗m'}`, the map `f ⊗ V` intertwines the actions of the
multiplicative Jucys–Murphy elements on `m + 1` and on `m' + 1` strands, up to the scalars
`(c / q) ^ (2 m)` and `(c / q) ^ (2 m')`. -/
theorem lpowHecke_jmMul_comp_whiskerRight {m m' : ℕ}
    (f : KazhdanWenzl.lpow (OqSL.vectorComodule q n) m ⟶
      KazhdanWenzl.lpow (OqSL.vectorComodule q n) m') :
    (c * (↑q⁻¹ : ℂ)) ^ (2 * m) •
        (OqSL.lpowHecke q n (m + 1) (HeckeAlgebraB.jmMul ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) m) ≫
          f ▷ OqSL.vectorComodule q n) =
      (c * (↑q⁻¹ : ℂ)) ^ (2 * m') •
        (f ▷ OqSL.vectorComodule q n ≫
          OqSL.lpowHecke q n (m' + 1)
            (HeckeAlgebraB.jmMul ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) m')) := by
  apply FDComod.hom_ext
  have h := doubleBraid_naturality hc f
  rw [doubleBraid_lpow, doubleBraid_lpow] at h
  rw [FDComod.toLinearMap_smul, FDComod.toLinearMap_smul, FDComod.toLinearMap_comp,
    FDComod.toLinearMap_comp]
  rw [LinearMap.comp_smul, LinearMap.smul_comp] at h
  exact h

end DoubleBraid

section Commute

variable {q : ℂˣ} {n : ℕ}

/-- **Jucys–Murphy elements commute with all endomorphisms of comodules.** For every endomorphism
`f` of the comodule `V^{⊗m}` of `O_q(SL_n)`, not only for those given by the Hecke algebra, the
endomorphism `f ⊗ V` of `V^{⊗(m+1)}` commutes with the action of the multiplicative
Jucys–Murphy element `T_(m-1) ⋯ T_0 T_0 ⋯ T_(m-1)`. -/
theorem whiskerRight_comp_lpowHecke_jmMul (hn : n ≠ 0) {m : ℕ}
    (f : KazhdanWenzl.lpow (OqSL.vectorComodule q n) m ⟶
      KazhdanWenzl.lpow (OqSL.vectorComodule q n) m) :
    f ▷ OqSL.vectorComodule q n ≫
        OqSL.lpowHecke q n (m + 1) (HeckeAlgebraB.jmMul ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) m) =
      OqSL.lpowHecke q n (m + 1) (HeckeAlgebraB.jmMul ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) m) ≫
        f ▷ OqSL.vectorComodule q n := by
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq ((↑q⁻¹ : ℂ)) (Nat.pos_of_ne_zero hn)
  have hc' : c ^ n * (q : ℂ) = 1 := by rw [hc]; simp
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_pow hn, zero_mul] at hc'
    exact zero_ne_one hc'
  have h := lpowHecke_jmMul_comp_whiskerRight hc' f
  have hs : (c * (↑q⁻¹ : ℂ)) ^ (2 * m) ≠ 0 := pow_ne_zero _ (mul_ne_zero hc0 (Units.ne_zero _))
  exact (smul_right_injective _ hs h).symm

/-- The endomorphism `f ⊗ V` commutes with the action of every element of the subalgebra
generated by the multiplicative Jucys–Murphy element. -/
theorem whiskerRight_comp_lpowHecke_of_mem_adjoin (hn : n ≠ 0) {m : ℕ}
    (f : KazhdanWenzl.lpow (OqSL.vectorComodule q n) m ⟶
      KazhdanWenzl.lpow (OqSL.vectorComodule q n) m)
    {x : HeckeAlgebraB ℂ ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) (m + 1)}
    (hx : x ∈ Algebra.adjoin ℂ
      {HeckeAlgebraB.jmMul ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) m}) :
    f ▷ OqSL.vectorComodule q n ≫ OqSL.lpowHecke q n (m + 1) x =
      OqSL.lpowHecke q n (m + 1) x ≫ f ▷ OqSL.vectorComodule q n := by
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    rw [Set.mem_singleton_iff.1 hy]
    exact whiskerRight_comp_lpowHecke_jmMul hn f
  | algebraMap r =>
    have e : OqSL.lpowHecke q n (m + 1) (algebraMap ℂ _ r) =
        r • 𝟙 (KazhdanWenzl.lpow (OqSL.vectorComodule q n) (m + 1)) := by
      rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
      rfl
    rw [e, Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp]
  | add y z _ _ hy hz =>
    rw [map_add, Preadditive.comp_add, Preadditive.add_comp, hy, hz]
  | mul y z _ _ hy hz =>
    rw [map_mul, End.mul_def, ← Category.assoc, hz, Category.assoc, hy, Category.assoc]

end Commute

end VerlindeSL
