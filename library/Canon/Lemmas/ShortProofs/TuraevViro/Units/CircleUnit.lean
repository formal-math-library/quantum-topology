/-
Two vertices glued along a circle coloured by the unit of the Drinfeld centre.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.CircleVertex
import Canon.Lemmas.StringNet.ExtendedCylinderUnit
import Canon.TensorCat.Scalar

/-!
# Gluing along a circle with the unit colour

When the circle along which two discs are glued carries the unit of the Drinfeld centre, the
new edge between the marked points crosses nothing.  So the vertex of the glued 2-cell is the
vertex of the second disc inside a loop, placed beside the vertex of the first.  If the sides of
the second disc are then contracted, as they are when that disc was glued to a disc without
further boundary, only a scalar and the dimension of the loop remain.

## Main results

* `ShortProofs.TuraevViroExtended.circleVertex_unit`: the glued vertex.
* `ShortProofs.TuraevViroExtended.eta_comp_pivotalEvaluation`: a loop has the dimension of its
  colour.
* `ShortProofs.TuraevViroExtended.circleVertex_unit_contract`: the contracted vertex.
-/

universe w v u

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory StringNet

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- With the unit colour the edge between the marked points crosses nothing: the glued vertex
is the vertex of the second disc inside the loop `K`, next to the vertex of the first disc. -/
theorem circleVertex_unit {A B : C} (R : 𝟙_ C ⟶ A)
    (v : 𝟙_ C ⟶ 𝟙_ C ⊗ B) (K : C) :
    circleVertex (𝟙_ (Center C)) R v K =
      η_ K (Kᘁ : C) ≫ K ◁ ((λ_ (Kᘁ : C)).inv ≫ (v ≫ (λ_ B).hom) ▷ (Kᘁ : C)) ≫
        (λ_ (K ⊗ (B ⊗ (Kᘁ : C)))).inv ≫ R ▷ (K ⊗ (B ⊗ (Kᘁ : C))) := by
  show crossCup ((ρ_ K).hom ≫ (λ_ K).inv) R (η_ K (Kᘁ : C)) v = _
  unfold crossCup
  have h : K ◁ ((λ_ (Kᘁ : C)).inv ≫ v ▷ (Kᘁ : C) ≫ (α_ (𝟙_ C) B (Kᘁ : C)).hom) ≫
      (α_ K (𝟙_ C) (B ⊗ (Kᘁ : C))).inv ≫ ((ρ_ K).hom ≫ (λ_ K).inv) ▷ (B ⊗ (Kᘁ : C)) ≫
        (α_ (𝟙_ C) K (B ⊗ (Kᘁ : C))).hom =
      K ◁ ((λ_ (Kᘁ : C)).inv ≫ (v ≫ (λ_ B).hom) ▷ (Kᘁ : C)) ≫
        (λ_ (K ⊗ (B ⊗ (Kᘁ : C)))).inv := by
    monoidal
  exact congrArg (η_ K (Kᘁ : C) ≫ ·) ((reassoc_of% h) _)

variable [PivotalCategoryB C]

/-- A loop evaluates to the dimension of its colour. -/
theorem eta_comp_pivotalEvaluation [IsSpherical C] (K : C) :
    η_ K (Kᘁ : C) ≫ pivotalEvaluation K = PivotalCategoryB.dim K := by
  unfold PivotalCategoryB.dim pivotalEvaluation
  rw [IsSpherical.leftTrace_eq_rightTrace, PivotalCategoryB.rightTrace, Category.id_comp]

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsSpherical C]

/-- **The contracted vertex.**  When a contraction `q` of the sides of the second disc sends its
vertex to `c` and the loop `K` has dimension `d`, the glued vertex contracts to `c * d` times
the vertex of the first disc. -/
theorem circleVertex_unit_contract {A B : C} (R : 𝟙_ C ⟶ A)
    (v : 𝟙_ C ⟶ 𝟙_ C ⊗ B) (K : C) (q : B ⟶ 𝟙_ C) (c d : k)
    (hc : v ≫ (λ_ B).hom ≫ q = c • 𝟙 (𝟙_ C)) (hd : d • 𝟙 (𝟙_ C) = PivotalCategoryB.dim K) :
    circleVertex (𝟙_ (Center C)) R v K ≫
        A ◁ (K ◁ (q ▷ (Kᘁ : C) ≫ (λ_ (Kᘁ : C)).hom) ≫ pivotalEvaluation K) ≫ (ρ_ A).hom =
      (c * d) • R := by
  have hloop : K ◁ ((λ_ (Kᘁ : C)).inv ≫ (v ≫ (λ_ B).hom) ▷ (Kᘁ : C)) ≫
      K ◁ (q ▷ (Kᘁ : C) ≫ (λ_ (Kᘁ : C)).hom) = c • 𝟙 (K ⊗ (Kᘁ : C)) := by
    rw [← whiskerLeft_comp, Category.assoc, ← comp_whiskerRight_assoc, Category.assoc, hc,
      MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.smul_comp, Category.id_comp,
      Linear.comp_smul, Iso.inv_hom_id, MonoidalLinear.whiskerLeft_smul, whiskerLeft_id]
  have hR : (λ_ (𝟙_ C)).inv ≫ R ▷ (𝟙_ C) ≫ (ρ_ A).hom = R := by
    rw [rightUnitor_naturality, ← unitors_equal, Iso.inv_hom_id_assoc]
  rw [circleVertex_unit R v K]
  simp only [Category.assoc]
  rw [← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc, Category.assoc,
    reassoc_of% hloop, hR, Linear.smul_comp, Category.id_comp, Linear.comp_smul,
    ← Category.assoc, eta_comp_pivotalEvaluation, ← hd, Linear.smul_comp, Category.id_comp,
    smul_smul]

end ShortProofs.TuraevViroExtended
