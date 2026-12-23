import Canon.Lemmas.CategoryTheory.FourierMukai.Graph
import Canon.Lemmas.FoundationalLemmas.SiftedComplete.PairedColimits
import Canon.Lemmas.InfinityCat.FibreSiftedColimits
import Canon.Lemmas.InfinityCat.PresentableAlgebras.SmallRetract
import Canon.Lemmas.InfinityCat.PrLLimits.ArrowEnds
import Canon.Lemmas.Supplements.PresentableMorita.Duals.SegalFamily
import Canon.Lemmas.FurtherNotions.InfinityTests.SimplicialShape
import Canon.Lemmas.FurtherNotions.SelfModule.ChangeOfAlgebra

/-!
# Geometric realisations from those of the levels

Let the levels of a simplicial infinity-category with the Segal condition have geometric
realisations, kept by the structure maps.  Arrows with given ends and triangles with a given edge
are fibres of isofibrations between the levels, so they have geometric realisations too, and
composition keeps them.

## Main results

* `Supplements.IsSegalFamily.isIsofibration_after`,
  `Supplements.IsSegalFamily.isIsofibration_before`: a triangle moves along equivalences of an
  edge and the opposite vertex.
* `Supplements.hasRealisations_of_levels`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open InfinityCat

noncomputable section

namespace InfinityCat

variable {L A B C D : SSet.{u}}

/-- A map to a product keeps the colimits that both of its components keep. -/
theorem PreservesColimitsOfShape.lift {f : A ⟶ B} {g : A ⟶ C}
    (hf : PreservesColimitsOfShape L f) (hg : PreservesColimitsOfShape L g) :
    PreservesColimitsOfShape L (CartesianMonoidalCategory.lift f g) := fun h x hx => by
  have := FoundationalLemmas.isColimitCocone_lift (hf h x hx) (hg h x hx)
  rwa [← comp_lift] at this

/-- Pairs over `C`, with a map of the first component, are a base change of that component. -/
theorem isPullback_lift_fst {P : SSet.{u}} {a : P ⟶ A} {b : P ⟶ B} {f : A ⟶ C} {g : B ⟶ C}
    (sq : IsPullback a b f g) (h : A ⟶ D) :
    IsPullback a (CartesianMonoidalCategory.lift (a ≫ h) b) (CartesianMonoidalCategory.lift h f)
      (D ◁ g) := by
  have := (FourierMukai.isPullback_graph sq.flip h).paste_vert
    (IsPullback.of_vert_isIso ⟨BraidedCategory.braiding_naturality_left g D⟩)
  simpa using this

end InfinityCat

namespace Supplements

variable {Φ : SimplicialObject SSet.{u}}

/-- The pairs of arrows that follow each other. -/
theorem isPullback_composable : IsPullback
    (pullback.fst (Φ.δ (0 : Fin 2)) (Φ.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op))
    (pullback.snd _ _) (Φ.δ (0 : Fin 2)) (Φ.δ (1 : Fin 2)) := by
  have h := IsPullback.of_hasPullback (Φ.δ (0 : Fin 2))
    (Φ.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
  rwa [show Φ.δ (1 : Fin 2) = Φ.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op from
    congrArg (fun t => Φ.map (Quiver.Hom.op t)) SimplexCategory.δ_one_eq_const]

namespace IsSegalFamily

/-- The objects form an infinity-category. -/
theorem quasicategory_zero (hΦ : IsSegalFamily Φ) : SSet.Quasicategory (Φ _⦋0⦌) :=
  have := hΦ.isIsofibration_ends.2.1
  quasicategory_of_retract (lift (𝟙 (Φ _⦋0⦌)) (𝟙 _)) (fst _ _) (lift_fst _ _)

/-- Triangles move along equivalences of their first edge and their last vertex. -/
theorem isIsofibration_after (hΦ : IsSegalFamily Φ) :
    IsIsofibration (lift (Φ.δ 2) (Φ.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op)) := by
  have := hΦ.quasicategory_zero
  have := hΦ.isIsofibration_ends.1
  have := (isIsofibration_snd (Φ _⦋1⦌) (Φ _⦋0⦌)).1
  have h₁ := hΦ.isIsofibration_ends.of_isPullback
    (FourierMukai.isPullback_graph isPullback_composable (Φ.δ 0))
  have := h₁.1
  have h₂ := (FurtherNotions.isIsofibration_of_rlp (hΦ.rlp_lift 0)).trans h₁
  rw [comp_lift, pullback.lift_fst, pullback.lift_snd_assoc] at h₂
  refine (congrArg₂ (fun f g => IsIsofibration (lift f g)) ?_ ?_).mp h₂
  · refine congrArg (fun t => Φ.map (Quiver.Hom.op t)) ?_
    ext i : 3
    fin_cases i <;> rfl
  · refine (Φ.map_comp _ _).symm.trans (congrArg (fun t => Φ.map (Quiver.Hom.op t)) ?_)
    ext i : 3
    fin_cases i
    rfl

/-- Triangles move along equivalences of their first vertex and their last edge. -/
theorem isIsofibration_before (hΦ : IsSegalFamily Φ) :
    IsIsofibration (lift (Φ.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op) (Φ.δ 0)) := by
  have := hΦ.quasicategory_zero
  have := hΦ.isIsofibration_ends.1
  have := (isIsofibration_snd (Φ _⦋0⦌) (Φ _⦋1⦌)).1
  have h₁ := hΦ.isIsofibration_ends.of_isPullback
    (isPullback_lift_fst isPullback_composable (Φ.δ 1))
  have := h₁.1
  have h₂ := (FurtherNotions.isIsofibration_of_rlp (hΦ.rlp_lift 0)).trans h₁
  rw [comp_lift, pullback.lift_fst_assoc, pullback.lift_snd] at h₂
  refine (congrArg (fun f => IsIsofibration (lift f (Φ.δ (0 : Fin 3)))) ?_).mp h₂
  refine (Φ.map_comp _ _).symm.trans (congrArg (fun t => Φ.map (Quiver.Hom.op t)) ?_)
  ext i : 3
  fin_cases i
  rfl

end IsSegalFamily

/-- **Geometric realisations of arrows**: they exist, and composition keeps them, if the levels have
geometric realisations and the structure maps keep these. -/
theorem hasRealisations_of_levels (hΦ : IsSegalFamily Φ)
    (hcol : ∀ k, HasColimitsOfShape (NDelta.{u} 1) (Φ _⦋k⦌))
    (hf : ∀ {k l : SimplexCategory} (f : k ⟶ l),
      PreservesColimitsOfShape (NDelta.{u} 1) (Φ.map f.op)) : HasRealisations Φ where
  hasColimitsOfShape _ _ := hasColimitsOfShape_fibre hΦ.isIsofibration_ends isSifted_nDelta_one
    (hcol 1) ((hf _).lift (hf _)) _
  preservesColimitsOfShape_after _ _ := preservesColimitsOfShape_fibre hΦ.isIsofibration_after
    hΦ.isIsofibration_ends isSifted_nDelta_one (hcol 2) ((hf _).lift (hf _)) (hf _) _ rfl
  preservesColimitsOfShape_before _ _ := preservesColimitsOfShape_fibre hΦ.isIsofibration_before
    hΦ.isIsofibration_ends isSifted_nDelta_one (hcol 2) ((hf _).lift (hf _)) (hf _) _ rfl

end Supplements

end
