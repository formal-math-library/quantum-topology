import Canon.Lemmas.StatementNotions.WebsterWilliamson.Flag.ThomQuotient
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.Translation

/-!
# Inverse images in squares of quotient stacks

Two composites of maps of quotient stacks may be related by natural elements of the group. Then they
have the same iterated inverse images of sheaves.

## Main definitions

* `WebsterWilliamson.QuotientStack.Map.Translation.refl`: a map is related to itself.
* `WebsterWilliamson.QuotientStack.squareIso`: iterated inverse images in a square.

## Main results

* `WebsterWilliamson.QuotientStack.squareIso_comp_constantIso`: the constant sheaves.
-/

open CategoryTheory Opposite

noncomputable section

namespace WebsterWilliamson.QuotientStack

/-- A map is related to itself by the unit. -/
def Map.Translation.refl {k : Type} [CommRing k] {S T : QuotientStack k} (φ : Map S T) :
    Translation φ φ where
  elem _ := 1
  elem_mapPoint _ _ := (map_one _).symm
  elem_smul_onPoints _ := one_smul _ _
  elem_smul _ _ := (one_mul _).trans (mul_one _).symm

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime]

section

variable {S T U : QuotientStack k} {φ : Map S T} (hφ : φ.IsSmooth) {π : Map T U} (hπ : π.IsSmooth)

variable (F ℓ) in
/-- The inverse image for the composite of two smooth maps. -/
def inverseImageCompNatIso : inverseImage (F := F) hπ ℤ_[ℓ] ⋙ inverseImage hφ ℤ_[ℓ] ≅
    inverseImage (hπ.comp hφ) ℤ_[ℓ] :=
  NatIso.ofComponents (inverseImageCompIso hφ hπ) fun f ↦ (inverseImageComp F ℓ hφ hπ).naturality f

theorem inverseImageCompNatIso_inv_comp_constantIso [NeZero (ℓ : k)] (b : ℤ) :
    (inverseImageCompNatIso F ℓ hφ hπ).inv.app (Charts.constantSheaf F ℓ ∅ b) ≫
      (inverseImage hφ ℤ_[ℓ]).map (constantIso F hπ ℓ b).hom ≫ (constantIso F hφ ℓ b).hom =
        (constantIso F (hπ.comp hφ) ℓ b).hom := by
  rw [map_constantIso]
  exact (inverseImageCompNatIso F ℓ hφ hπ).inv_hom_id_app_assoc _ _

end

variable {S₀ S T₀ T : QuotientStack k} {φ : Map S₀ S} (hφ : φ.IsSmooth) {π₀ : Map T₀ S₀}
  (hπ₀ : π₀.IsSmooth) {π : Map T S} (hπ : π.IsSmooth) {a : Map T₀ T} (ha : a.IsSmooth)
  (t : (π.comp a).Translation (φ.comp π₀))

variable (F ℓ) in
/-- The iterated inverse images of sheaves in a square of quotient stacks. -/
def squareIso : inverseImage (F := F) hφ ℤ_[ℓ] ⋙ inverseImage hπ₀ ℤ_[ℓ] ≅
    inverseImage hπ ℤ_[ℓ] ⋙ inverseImage ha ℤ_[ℓ] :=
  inverseImageCompNatIso F ℓ hπ₀ hφ ≪≫ t.inverseImageIso F (hπ.comp ha) (hφ.comp hπ₀) ℤ_[ℓ] ≪≫
    (inverseImageCompNatIso F ℓ ha hπ).symm

theorem squareIso_hom_app_app (X : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))
    (r : Chart T₀ F) : ((squareIso F ℓ hφ hπ₀ hπ ha t).hom.app X).hom.app (op r) =
      X.obj.map ((t.chartMapIso F (hπ.comp ha) (hφ.comp hπ₀)).hom.app r).op :=
  rfl

theorem squareIso_comp_constantIso [NeZero (ℓ : k)] (b : ℤ) :
    (squareIso F ℓ hφ hπ₀ hπ ha t).hom.app (Charts.constantSheaf F ℓ ∅ b) ≫
      (inverseImage ha ℤ_[ℓ]).map (constantIso F hπ ℓ b).hom ≫ (constantIso F ha ℓ b).hom =
        (inverseImage hπ₀ ℤ_[ℓ]).map (constantIso F hφ ℓ b).hom ≫ (constantIso F hπ₀ ℓ b).hom := by
  rw [map_constantIso hπ₀, ← t.inverseImageIso_comp_constantIso F (hπ.comp ha) (hφ.comp hπ₀) ℓ b]
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (inverseImageCompNatIso_inv_comp_constantIso ha hπ b))))

end WebsterWilliamson.QuotientStack
