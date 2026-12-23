import Canon.Lemmas.MainEquivalence.Doubled.Proofs.KernelValues
import Canon.Lemmas.MainEquivalence.Torsors.ConnectedProduct

/-!
# Central points of a product of groups

A central point of a product of two groups is the product of two central points, one in each factor.
Products of central points act on bundles as the products of their actions.

## Main definitions and results

* `SatakeTheory.MainEquivalence.bunCentre_eq_mul`: products act as products.
* `SatakeTheory.MainEquivalence.keepLeft`, `SatakeTheory.MainEquivalence.keepRight`: the endomorphisms
  of a product that keep one component.
* `SatakeTheory.MainEquivalence.comp_keepLeft_mul_comp_keepRight`: points are products.
-/

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory LanglandsStatement
  HopfAlgebra ClassicalLanglands AlgebraicGeometry.SchemeTorsor
open _root_.MainEquivalence (leftFactor rightFactor leftFactor_tmul rightFactor_tmul)
open scoped TensorProduct MonObj

noncomputable section

attribute [local instance] BorelTorus.isMonHom_algHomEquivSpec

namespace SatakeTheory.MainEquivalence

/-- **Products of central points** act as the products. -/
theorem bunCentre_eq_mul {k : CommRingCat.{u}} {X F F₁ F₂ G : Over (Spec k)} [GrpObj F] [GrpObj F₁]
    [GrpObj F₂] [GrpObj G] {j : F ⟶ G} {j₁ : F₁ ⟶ G} {j₂ : F₂ ⟶ G} [IsMonHom j] [IsMonHom j₁]
    [IsMonHom j₂] (hj : SchemeTorsor.IsCentralPoint j) (hj₁ : SchemeTorsor.IsCentralPoint j₁)
    (hj₂ : SchemeTorsor.IsCentralPoint j₂) {z : 𝟙_ (Over (Spec k)) ⟶ F}
    {z₁ : 𝟙_ (Over (Spec k)) ⟶ F₁} {z₂ : 𝟙_ (Over (Spec k)) ⟶ F₂}
    (h : z ≫ j = (z₁ ≫ j₁) * (z₂ ≫ j₂)) :
    bunCentre (X := X) hj z = bunCentre hj₁ z₁ * bunCentre hj₂ z₂ :=
  Subtype.ext (NatTrans.ext (funext fun A => BunPoint.Hom.ext
    (Category.comp_id (𝟙 A.algebra)).symm
    (congrArg SchemeTorsor.Hom.hom (translateBy_mul A.torsor (hj₁.comp (toUnit _ ≫ z₁))
      (hj₂.comp (toUnit _ ≫ z₂)) (hj.comp (toUnit _ ≫ z))
      (by rw [Category.assoc, Category.assoc, Category.assoc, h, MonObj.comp_mul])))))

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂]

variable (k H₁ H₂) in
/-- The endomorphism of a product of groups that keeps the first component. -/
abbrev keepLeft : hopfGroup k (H₁ ⊗[k] H₂) ⟶ hopfGroup k (H₁ ⊗[k] H₂) :=
  isogenyHom ((FDComod.includeLeftBialgHom k H₁ H₂).comp (leftFactor k H₁ H₂))

variable (k H₁ H₂) in
/-- The endomorphism of a product of groups that keeps the second component. -/
abbrev keepRight : hopfGroup k (H₁ ⊗[k] H₂) ⟶ hopfGroup k (H₁ ⊗[k] H₂) :=
  isogenyHom ((FDComod.includeRightBialgHom k H₁ H₂).comp (rightFactor k H₁ H₂))

theorem keepLeft_comp_left : keepLeft k H₁ H₂ ≫ isogenyHom (FDComod.includeLeftBialgHom k H₁ H₂) =
    isogenyHom (FDComod.includeLeftBialgHom k H₁ H₂) :=
  (algHomEquivSpec_comp _ _).symm.trans (congrArg algHomEquivSpec (AlgHom.ext fun a => by
    change (leftFactor k H₁ H₂ (a ⊗ₜ 1)) ⊗ₜ[k] (1 : H₂) = a ⊗ₜ 1
    rw [leftFactor_tmul, Bialgebra.counit_one, one_smul]))

theorem keepLeft_comp_right :
    keepLeft k H₁ H₂ ≫ isogenyHom (FDComod.includeRightBialgHom k H₁ H₂) = 1 :=
  (algHomEquivSpec_comp _ _).symm.trans ((congrArg algHomEquivSpec (AlgHom.ext fun b => by
    change (leftFactor k H₁ H₂ (1 ⊗ₜ b)) ⊗ₜ[k] (1 : H₂) = _
    simp [leftFactor_tmul, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul',
      Algebra.TensorProduct.one_def])).trans algHomEquivSpec_one)

theorem keepRight_comp_right :
    keepRight k H₁ H₂ ≫ isogenyHom (FDComod.includeRightBialgHom k H₁ H₂) =
      isogenyHom (FDComod.includeRightBialgHom k H₁ H₂) :=
  (algHomEquivSpec_comp _ _).symm.trans (congrArg algHomEquivSpec (AlgHom.ext fun b => by
    change (1 : H₁) ⊗ₜ[k] (rightFactor k H₁ H₂ (1 ⊗ₜ b)) = 1 ⊗ₜ b
    rw [rightFactor_tmul, Bialgebra.counit_one, one_smul]))

theorem keepRight_comp_left :
    keepRight k H₁ H₂ ≫ isogenyHom (FDComod.includeLeftBialgHom k H₁ H₂) = 1 :=
  (algHomEquivSpec_comp _ _).symm.trans ((congrArg algHomEquivSpec (AlgHom.ext fun a => by
    change (1 : H₁) ⊗ₜ[k] (rightFactor k H₁ H₂ (a ⊗ₜ 1)) = _
    simp [rightFactor_tmul, Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul,
      Algebra.TensorProduct.one_def])).trans algHomEquivSpec_one)

variable {F : Over (Spec (CommRingCat.of k))}

/-- **A point of a product** is the product of its components. -/
theorem comp_keepLeft_mul_comp_keepRight (g : F ⟶ hopfGroup k (H₁ ⊗[k] H₂)) :
    (g ≫ keepLeft k H₁ H₂) * (g ≫ keepRight k H₁ H₂) = g := by
  refine isPullback_includeBialgHom.hom_ext ?_ ?_
  · rw [MonObj.mul_comp, Category.assoc, Category.assoc, keepLeft_comp_left, keepRight_comp_left,
      MonObj.comp_one, mul_one]
  · rw [MonObj.mul_comp, Category.assoc, Category.assoc, keepLeft_comp_right, keepRight_comp_right,
      MonObj.comp_one, one_mul]

variable {j : F ⟶ hopfGroup k (H₁ ⊗[k] H₂)} (hj : SchemeTorsor.IsCentralPoint j)

include hj

/-- The first component of a central point is central. -/
theorem isCentralPoint_comp_keepLeft : SchemeTorsor.IsCentralPoint (j ≫ keepLeft k H₁ H₂) :=
  fun T t g => by
  have h := isCentralPoint_comp_includeLeft hj t
    (g ≫ isogenyHom (FDComod.includeLeftBialgHom k _ _))
  refine isPullback_includeBialgHom.hom_ext ?_ ?_
  · rw [MonObj.mul_comp, MonObj.mul_comp, Category.assoc, Category.assoc, keepLeft_comp_left]
    exact h
  · rw [MonObj.mul_comp, MonObj.mul_comp, Category.assoc, Category.assoc, keepLeft_comp_right,
      MonObj.comp_one, MonObj.comp_one, one_mul, mul_one]

/-- The second component of a central point is central. -/
theorem isCentralPoint_comp_keepRight : SchemeTorsor.IsCentralPoint (j ≫ keepRight k H₁ H₂) :=
  fun T t g => by
  have h := isCentralPoint_comp_includeRight hj t
    (g ≫ isogenyHom (FDComod.includeRightBialgHom k _ _))
  refine isPullback_includeBialgHom.hom_ext ?_ ?_
  · rw [MonObj.mul_comp, MonObj.mul_comp, Category.assoc, Category.assoc, keepRight_comp_left,
      MonObj.comp_one, MonObj.comp_one, one_mul, mul_one]
  · rw [MonObj.mul_comp, MonObj.mul_comp, Category.assoc, Category.assoc, keepRight_comp_right]
    exact h

end SatakeTheory.MainEquivalence

end
