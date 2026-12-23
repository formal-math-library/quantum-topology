import Canon.RepresentationTheory.Categorification.KLR.BoxProd.Map
import Canon.Models.KlrOneVertexZero

noncomputable section

namespace KlrOneVertexValues

open CategoryTheory TensorProduct QuiverHecke SimpleGraph SimpleGraph.GradedKlrModule
  KlrOneVertexZero

/-- `E = P_∅ = ℚ`, the one-dimensional module over `R(∅)`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
Proposition 3.3 (proof), pdf p. 36.
-/
abbrev E : G₁.GradedKlrModule.{0} ℚ 0 := G₁.klrEmptyModule ℚ

/-- The element `1` of `E = ℚ`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
Proposition 3.3 (proof), pdf p. 36.
-/
abbrev o : E.carrier := (1 : ℚ)

/-- The grading of `E`: `ℚ` in degree `0`, nothing elsewhere.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 36.
-/
theorem E_grading (d : ℤ) : E.grading d = if d = 0 then ⊤ else ⊥ := rfl

attribute [local instance] klrEmptyModuleK in
/-- Multiplication by `c`, an `R(∅)`-linear map `ℚ → ℚ`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 36.
-/
def scalarLin (c : ℚ) : ℚ →ₗ[G₁.KlrHull ℚ (0 : Fin 1 →₀ ℕ).degree] ℚ where
  toFun x := c * x
  map_add' x y := mul_add c x y
  map_smul' a x := by
    change c * (G₁.klrEmptyAug ℚ a * x) = G₁.klrEmptyAug ℚ a * (c * x)
    ring

/-- The scalar map `c • id : E ⟶ E`, a grading-preserving `R(∅)`-module map.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 36.
-/
def scalarEnd (c : ℚ) : E ⟶ E :=
  (⟨scalarLin c, fun d x hx => by
      rw [E_grading] at hx ⊢
      by_cases hd : d = 0
      · rw [if_pos hd]; trivial
      · rw [if_neg hd, Submodule.mem_bot] at hx
        rw [if_neg hd, Submodule.mem_bot, hx]
        exact mul_zero c⟩ : GradedKlrModule.Hom E E)

/-- `(c • id) x = c x`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 36.
-/
theorem scalarEnd_apply (c : ℚ) (x : E.carrier) :
    (scalarEnd c).hom x = (show E.carrier from c * (show ℚ from x)) := rfl

attribute [local instance] KlrParabolicInclusion.indModuleK

/-- `E ⊠ E`, a graded `R(∅) ⊗ R(∅)`-module.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.6,
Lemma 2.20, pdf p. 34 (`M ⊗ N`).
-/
abbrev N : G₁.GradedKlrPairModule.{0} ℚ 0 0 := E.boxProd E

/-- `1_∅ 1_∅ = 1_∅`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
Proposition 3.3 (proof), pdf p. 36.
-/
theorem e0_mul_e0 : G₁.klrEmptyIdem ℚ * G₁.klrEmptyIdem ℚ = G₁.klrEmptyIdem ℚ := by
  have := klrUnit_mul_gen_idem (G := G₁) (k := ℚ) (ν := 0) (fun a => a.elim0)
  rw [klrUnit_zero_eq_klrEmptyIdem, if_pos empty_mem_seq_zero] at this
  exact this

/-- The value map `E ⊗ E = ℚ ⊗ ℚ → ℚ`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 36.
-/
def valN : E.carrier ⊗[ℚ] E.carrier →+ ℚ := (TensorProduct.lid ℚ ℚ).toLinearMap.toAddMonoidHom

/-- `val (m ⊗ n) = m n`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 36.
-/
theorem valN_tmul (m n : E.carrier) :
    valN (m ⊗ₜ[ℚ] n) = (show ℚ from m) * (show ℚ from n) := by
  change TensorProduct.lid ℚ ℚ ((show ℚ from m) ⊗ₜ[ℚ] (show ℚ from n)) = _
  rw [TensorProduct.lid_tmul, smul_eq_mul]

/-- `Ψ (a ⊗ x) = aug a · val x` on `R(∅) ⊗_ℤ (E ⊠ E)`, additive.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 36.
-/
def psiAdd : R0 ⊗[ℤ] N.carrier →+ ℚ :=
  TensorProduct.liftAddHom
    (AddMonoidHom.mk' (fun a => (AddMonoidHom.mulLeft (G₁.klrEmptyAug ℚ a)).comp valN)
      (fun a b => AddMonoidHom.ext fun x => by
        change G₁.klrEmptyAug ℚ (a + b) * valN x =
          G₁.klrEmptyAug ℚ a * valN x + G₁.klrEmptyAug ℚ b * valN x
        rw [map_add, add_mul]))
    (fun r a x => by
      revert x
      change ∀ x : E.carrier ⊗[ℚ] E.carrier,
        G₁.klrEmptyAug ℚ (r • a) * valN x = G₁.klrEmptyAug ℚ a * valN (r • x)
      intro x
      rw [map_zsmul, map_zsmul, smul_mul_assoc, mul_smul_comm])

/-- `Ψ (a ⊗ x) = aug a · val x`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 36.
-/
theorem psiAdd_tmul (a : R0) (x : N.carrier) :
    psiAdd (a ⊗ₜ[ℤ] x) = G₁.klrEmptyAug ℚ a * valN x := rfl

attribute [local instance] klrEmptyModuleK

/-- `Ψ`, `R(∅)`-linear (`R(∅)` acting on `ℚ` through `aug`).
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 36.
-/
def psi : R0 ⊗[ℤ] N.carrier →ₗ[R0] ℚ where
  toFun := psiAdd
  map_add' := map_add psiAdd
  map_smul' a' x := by
    change psiAdd (a' • x) = G₁.klrEmptyAug ℚ a' * psiAdd x
    induction x using TensorProduct.induction_on with
    | zero => rw [smul_zero, map_zero, mul_zero]
    | tmul a m => rw [smul_tmul', smul_eq_mul, psiAdd_tmul, psiAdd_tmul, map_mul, mul_assoc]
    | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, mul_add]

/-- `val ((a • id) ⊠ (b • id)) (1 ⊗ 1) = a b`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 36.
-/
theorem valN_boxProdMap (a b : ℚ) :
    valN ((boxProdMap (scalarEnd a) (scalarEnd b)).hom (show N.carrier from o ⊗ₜ[ℚ] o)) =
      a * b := by
  change valN (boxProdMapLin (scalarEnd a) (scalarEnd b) (o ⊗ₜ[ℚ] o)) = _
  rw [boxProdMapLin_tmul, valN_tmul]
  change (a * 1) * (b * 1) = a * b
  ring

end KlrOneVertexValues
