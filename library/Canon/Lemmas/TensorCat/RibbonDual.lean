/-
Consequences of the ribbon axiom: the trace of a ribbon structure is invariant under taking
duals.
-/
import Canon.Lemmas.Center.Mate
import Canon.Lemmas.Pivotal.BraidedMate
import Canon.Lemmas.Pivotal.Ribbon

/-!
# The trace of a ribbon structure and duals

Let `θ` be an automorphism of the identity functor of a braided monoidal category with duals.

* `TensorCat.ribbonTrace_eq_of_exactPairing`: the trace `TensorCat.ribbonTrace θ f` of
  `f : X ⟶ X` may be computed with any right dual `X'` of `X`: it is the composite of the
  coevaluation `𝟙 ⟶ X ⊗ X'`, the morphism `(f ≫ θ_X) ⊗ 𝟙`, the braiding and the evaluation
  `X' ⊗ X ⟶ 𝟙`.
* `TensorCat.IsRibbon.rightMate_app`: for a ribbon structure, the mate of `θ_X` with respect
  to any right dual `X'` is `θ_{X'}`.
* `TensorCat.ribbonTrace_rightMate`, `TensorCat.ribbonTrace_rightAdjointMate`: for a ribbon
  structure, an endomorphism and its dual have the same trace.
* `TensorCat.ribbonDim_rightDual`: an object and its dual have the same dimension.
* `TensorCat.sPairing_of_exactPairing`: `s_{Y', X'} = s_{X, Y}` for duals `X'`, `Y'` of `X`, `Y`.
-/

open CategoryTheory MonoidalCategory BraidedCategory

universe v u

namespace TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- The trace computed with any right dual `X'` of `X`: the coevaluation `𝟙 ⟶ X ⊗ X'`, then
`(f ≫ θ_X) ⊗ 𝟙`, the braiding, and the evaluation `X' ⊗ X ⟶ 𝟙`. No double dual occurs. -/
theorem ribbonTrace_eq_of_exactPairing (θ : 𝟭 C ≅ 𝟭 C) (X X' : C) [ExactPairing X X']
    (f : X ⟶ X) :
    ribbonTrace θ f = η_ X X' ≫ (f ≫ θ.hom.app X) ▷ X' ≫ (β_ X X').hom ≫ ε_ X X' :=
  (ribbonTrace_eq_braiding_comp_evaluation θ f).trans
    (Pivotal.coevaluation_comp_swapEvaluation_eq X (Xᘁ : C) X' (f ≫ θ.hom.app X))

variable {θ : 𝟭 C ≅ 𝟭 C}

/-- For a ribbon structure `θ`, the mate of `θ_X` with respect to any right dual `X'` of `X`
is `θ_{X'}`. -/
theorem IsRibbon.rightMate_app (h : IsRibbon θ) (X X' : C) [ExactPairing X X'] :
    Pivotal.rightMate X X' X X' (θ.hom.app X) = θ.hom.app X' :=
  Pivotal.rightMate_eq_of_comm X (Xᘁ : C) X' (θ.hom.app X) (θ.hom.app (Xᘁ : C)) (θ.hom.app X')
    (h.2 X) (θ.hom.naturality (Pivotal.rightMate X (Xᘁ : C) X X' (𝟙 X))).symm

/-- For a ribbon structure `θ` and any right dual `X'` of `X`, pairing with `θ_{X'}` on the
dual is pairing with `θ_X` on the object. -/
theorem IsRibbon.whiskerRight_app_comp_evaluation (h : IsRibbon θ) (X X' : C)
    [ExactPairing X X'] :
    θ.hom.app X' ▷ X ≫ ε_ X X' = X' ◁ θ.hom.app X ≫ ε_ X X' := by
  rw [← h.rightMate_app X X']
  exact Pivotal.rightMate_evaluation X X' X X' (θ.hom.app X)

/-- For a ribbon structure, the mate of an endomorphism `f` of `X`, an endomorphism of any
right dual `X'` of `X`, has the same trace as `f`. -/
theorem ribbonTrace_rightMate (h : IsRibbon θ) (X X' : C) [ExactPairing X X'] (f : X ⟶ X) :
    ribbonTrace θ (Pivotal.rightMate X X' X X' f) = ribbonTrace θ f := by
  have hnat : θ.hom.app X ≫ f = f ≫ θ.hom.app X := (θ.hom.naturality f).symm
  have hmate : Pivotal.rightMate X X' X X' f ≫ θ.hom.app X' =
      Pivotal.rightMate X X' X X' (f ≫ θ.hom.app X) := by
    rw [← hnat, ← h.rightMate_app X X']
    exact (CenterInduction.rightMate_comp (X := X) (Y := X) (Z := X) (X' := X') (Y' := X') (Z' := X')
      (θ.hom.app X) f).symm
  calc
    _ = (η_ X X' ≫ (β_ X' X).inv) ≫
          (Pivotal.rightMate X X' X X' f ≫ θ.hom.app X') ▷ X ≫ (β_ X' X).hom ≫
          Pivotal.swapEvaluation X X' :=
      @ribbonTrace_eq_of_exactPairing C _ _ _ _ θ X' X (exactPairing_swap X X') _
    _ = η_ X X' ≫ (f ≫ θ.hom.app X) ▷ X' ≫ Pivotal.swapEvaluation X X' := by
      rw [hmate]
      exact Pivotal.coevaluation_comp_rightMate_comp_swapEvaluation X X' (f ≫ θ.hom.app X)
    _ = _ := (ribbonTrace_eq_of_exactPairing θ X X' f).symm

/-- For a ribbon structure, an endomorphism and its dual have the same trace. -/
theorem ribbonTrace_rightAdjointMate (h : IsRibbon θ) {X : C} (f : X ⟶ X) :
    ribbonTrace θ (rightAdjointMate f) = ribbonTrace θ f :=
  ribbonTrace_rightMate h X (Xᘁ : C) f

/-- For a ribbon structure, any right dual `X'` of `X` has the same dimension as `X`. -/
theorem ribbonDim_eq_of_exactPairing (h : IsRibbon θ) (X X' : C) [ExactPairing X X'] :
    ribbonDim θ X' = ribbonDim θ X := by
  have hid : Pivotal.rightMate X X' X X' (𝟙 X) = 𝟙 X' := by
    apply Pivotal.eq_of_whiskerRight_comp_evaluation_eq (X := X) (X' := X')
    rw [Pivotal.rightMate_evaluation X X' X X' (𝟙 X), whiskerLeft_id, id_whiskerRight]
  have := ribbonTrace_rightMate h X X' (𝟙 X)
  rwa [hid] at this

/-- For a ribbon structure, an object and its dual have the same dimension. -/
theorem ribbonDim_rightDual (h : IsRibbon θ) (X : C) :
    ribbonDim θ (Xᘁ : C) = ribbonDim θ X :=
  ribbonDim_eq_of_exactPairing h X (Xᘁ : C)

/-- For a ribbon structure, the S-matrix entry of right duals `Y'`, `X'` of `Y`, `X` is the
entry of `X`, `Y`: `s_{Y', X'} = s_{X, Y}`. -/
theorem sPairing_of_exactPairing (h : IsRibbon θ) (X X' Y Y' : C) [ExactPairing X X']
    [ExactPairing Y Y'] : sPairing θ Y' X' = sPairing θ X Y := by
  have hm := Pivotal.rightMate_monodromy X X' Y Y'
  have := ribbonTrace_rightMate h (X ⊗ Y) (Y' ⊗ X') (Pivotal.monodromy X Y)
  rw [hm] at this
  exact this

end TensorCat
