/-
The skein category of a presentation over the plane is evaluated faithfully in the coefficients.
-/
import Canon.Lemmas.RibbonGraph.Surface.DiscValue.Soundness
import Canon.Lemmas.RibbonGraph.Surface.PresentedSkeinPlane

/-!
# The value of the skein category of a presentation at the plane

The functor to the skein category of all colours, the inverse of the inclusion of the open square
in the plane and the value of ribbon diagrams compose to a linear map from the morphisms of the
skein category of a presentation over the plane to the morphisms of the coefficients. It takes
the drawing of an expression to the value of the expression. So a combination of drawings is zero
in the skein category of the presentation exactly when the combination of their values is zero.

## Main statements

* `RibbonGraphB.PresentedSkeinCat.exists_linearMap_eval`: the linear map.
* `RibbonGraphB.PresentedSkeinCat.sum_smul_homMk_drawing_eq_zero_iff`: the relations between
  drawings are those of the coefficients.
-/

open CategoryTheory MonoidalCategory Set TopologicalSpace
open scoped Manifold

universe w v u

noncomputable section

namespace RibbonGraphB.PresentedSkeinCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ)
  {G : Set C} {A B : FreeMonoidalCategory (C × Bool)}
  (hA : ((RibbonDiagramB.boundary A).toSurface.inclusion
    (le_top : openSquareOpens ≤ (⊤ : Opens (ℝ × ℝ)))).IsUpwardIn G)
  (hB : ((RibbonDiagramB.boundary B).toSurface.inclusion
    (le_top : openSquareOpens ≤ (⊤ : Opens (ℝ × ℝ)))).IsUpwardIn G)

/-- **The value on the skein category of a presentation.** Over the plane there is a linear map
from the morphisms between the boundaries of two rows to the morphisms of the coefficients
between the objects of the rows that takes every drawing of an expression to the value of the
expression. -/
theorem exists_linearMap_eval :
    ∃ L : (obj k hθ ⟨_, hA⟩ ⟶ obj k hθ ⟨_, hB⟩) →ₗ[k]
        (RibbonDiagramB.obj A ⟶ RibbonDiagramB.obj B),
      ∀ (D : RibbonDiagramB C A B)
        (E : Diagram (RibbonDiagramB.boundary A) (RibbonDiagramB.boundary B)),
        E.figure = RibbonDiagramB.figure D →
          ∀ hc : (E.toSurface.inclusion
              (le_top : openSquareOpens ≤ (⊤ : Opens (ℝ × ℝ)))).IsColouredIn G,
            L (homMk k hθ (X := ⟨_, hA⟩) (Y := ⟨_, hB⟩) ⟨_, hc⟩) =
              RibbonDiagramB.eval θ D := by
  obtain ⟨L, hL⟩ := (isCentredEvaluation_presentedVal hθ).exists_linearMap_homMk k
    (fun c _ _ hA hB T h => Diagram.sum_presentedVal_eq_zero_of_isCubeRelation hθ hA hB c T h)
    (RibbonDiagramB.isCentred_boundary A) (RibbonDiagramB.isCentred_boundary B)
  have := SkeinCat.isEquivalence_inclusion_openSquare (C := C) k θ hθ
  let ι := SkeinCat.inclusion (C := C) k θ (le_top : openSquareOpens ≤ (⊤ : Opens (ℝ × ℝ)))
  have : ι.Additive := SkeinCat.inclusion_additive k θ _
  have : ι.Linear k := { map_smul := fun f r => SkeinCat.inclusion_map_smul k θ _ r f }
  have := toSkein_additive k hθ (⊤ : Opens (ℝ × ℝ)) G
  have := toSkein_linear k hθ (⊤ : Opens (ℝ × ℝ)) G
  let e : (SkeinCat.obj k θ (RibbonDiagramB.boundary A).toSurface ⟶
      SkeinCat.obj k θ (RibbonDiagramB.boundary B).toSurface) ≃ₗ[k] _ :=
    LinearEquiv.ofBijective (ι.mapLinearMap k) ⟨ι.map_injective, ι.map_surjective⟩
  let t := (toSkein k hθ (⊤ : Opens (ℝ × ℝ)) G).mapLinearMap k
    (X := obj k hθ ⟨_, hA⟩) (Y := obj k hθ ⟨_, hB⟩)
  let r : ((RibbonDiagramB.boundary A).evalObj ⟶ (RibbonDiagramB.boundary B).evalObj) →ₗ[k]
      (RibbonDiagramB.obj A ⟶ RibbonDiagramB.obj B) :=
    { toFun := fun f => (RibbonDiagramB.rowEval A).inv ≫ f ≫ (RibbonDiagramB.rowEval B).hom
      map_add' := fun f g => by simp
      map_smul' := fun a f => by simp }
  refine ⟨r.comp (L.comp (e.symm.toLinearMap.comp t)), fun D E hE hc => ?_⟩
  have h₁ : t (homMk k hθ (X := ⟨_, hA⟩) (Y := ⟨_, hB⟩) ⟨_, hc⟩) =
      e (SkeinCat.homMk k θ E.toSurface) :=
    (toSkein_map_homMk k hθ _).trans (SkeinCat.inclusion_map_homMk k θ le_top E.toSurface).symm
  have h₂ : e.symm (t (homMk k hθ (X := ⟨_, hA⟩) (Y := ⟨_, hB⟩) ⟨_, hc⟩)) =
      SkeinCat.homMk k θ E.toSurface := by
    rw [h₁]; exact e.symm_apply_apply _
  change r (L (e.symm _)) = _
  refine ((congrArg (fun z => r (L z)) h₂).trans (congrArg r
    ((hL E).trans (RibbonDiagramB.hasValue_presentedVal hθ D E hE)))).trans ?_
  change (RibbonDiagramB.rowEval A).inv ≫ _ ≫ (RibbonDiagramB.rowEval B).hom = _
  simp

/-- **The relations between drawings are those of the coefficients.** Over the plane a linear
combination of the drawings of expressions between two rows is zero in the skein category of the
presentation exactly when the combination of the values of the expressions is zero. -/
theorem sum_smul_homMk_drawing_eq_zero_iff {n : ℕ} (c : Fin n → k)
    (D : Fin n → RibbonDiagramB C A B)
    (E : Fin n → Diagram (RibbonDiagramB.boundary A) (RibbonDiagramB.boundary B))
    (hE : ∀ i, (E i).figure = RibbonDiagramB.figure (D i))
    (hc : ∀ i, ((E i).toSurface.inclusion
      (le_top : openSquareOpens ≤ (⊤ : Opens (ℝ × ℝ)))).IsColouredIn G) :
    ∑ i, c i • homMk k hθ (X := ⟨_, hA⟩) (Y := ⟨_, hB⟩) ⟨_, hc i⟩ = 0 ↔
      ∑ i, c i • RibbonDiagramB.eval θ (D i) = 0 := by
  obtain ⟨L, hL⟩ := exists_linearMap_eval k hθ hA hB
  refine ⟨fun h => ?_, fun h => sum_smul_homMk_toSurface_eq_zero k hθ
    (U := (⊤ : Opens (ℝ × ℝ))) (fun _ _ => trivial) le_top
    c D E hE h hA hB hc⟩
  calc ∑ i, c i • RibbonDiagramB.eval θ (D i)
      = L (∑ i, c i • homMk k hθ (X := ⟨_, hA⟩) (Y := ⟨_, hB⟩) ⟨_, hc i⟩) := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hL (D i) (E i) (hE i) (hc i)]
    _ = 0 := by rw [h, map_zero]

end RibbonGraphB.PresentedSkeinCat

end
