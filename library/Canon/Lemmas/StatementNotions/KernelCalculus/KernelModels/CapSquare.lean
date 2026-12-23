/-
The square of a dot at a cap over the point, with short kernel checks.
-/
import Canon.Lemmas.Diagram.LayerSquares
import Canon.Lemmas.StatementNotions.KernelCalculus.KernelModels.PointBubble
import Canon.Lemmas.StatementNotions.KernelCalculus.KernelModels.RowObjects
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi

/-!
# The square of a dot at a cap over the point

At the transform by a cap of a shift and twist of the structure sheaf of the point there are no
morphisms of twice the bidegree of a dot.  So the composite of a dot with its shift vanishes
there, and with it the square of the dot in the value of every word of layers.

## Main results

* `KernelCalculus.KhovanovStudies.KernelModels.dot_comp_shift_pairUp_eq_zero`
* `KernelCalculus.KhovanovStudies.KernelModels.dotEnd_sq_pairUp_eq_zero`
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry GradedRingDiagram Diagram

open CautisKamnitzer KernelCalculus.CautisKamnitzer

namespace KernelCalculus.KhovanovStudies.KernelModels

variable {w : Fin 2 → ℤ} {N : ℕ}

/-- A functor under a condition keeps zero if the functor does. -/
theorem preservesZeroMorphisms_guardedFunctor {A B : Type*} [Category* A] [Category* B]
    [HasZeroMorphisms A] [HasZeroMorphisms B] [HasZeroObject B] {p : Prop} [Decidable p]
    {F : p → A ⥤ B} (hF : ∀ h, (F h).PreservesZeroMorphisms) :
    (guardedFunctor p F).PreservesZeroMorphisms := by
  unfold guardedFunctor
  split
  · exact hF _
  · exact ⟨fun _ _ => (isZero_zero B).eq_of_src _ _⟩

/-- An endomorphism to a twofold image vanishes if all those at an isomorphic object do. -/
theorem eq_zero_of_iso {C : Type*} [Category C] [HasZeroMorphisms C] (S : C ⥤ C) {Z W : C}
    (u : Z ≅ W) (h : ∀ g : W ⟶ S.obj (S.obj W), g = 0) (f : Z ⟶ S.obj (S.obj Z)) : f = 0 := by
  have h0 := h (u.inv ≫ f ≫ S.map (S.map u.hom))
  rwa [← cancel_mono (S.map (S.map u.hom)), ← cancel_epi u.inv, zero_comp, comp_zero]

variable (hN : 0 < N)

/-- The layers keep zero. -/
theorem preservesZeroMorphisms_layerStepFunctor (s : LayerStep) (n : ℕ) :
    (layerStepFunctor w N s n).PreservesZeroMorphisms :=
  ⟨fun _ _ => funext fun _ =>
    (preservesZeroMorphisms_guardedFunctor fun h =>
      ⟨fun X Y => by
        let _ := wordOrder n
        show (kernelTransform w _).map (0 : X ⟨h⟩ ⟶ Y ⟨h⟩) = 0
        exact Functor.map_zero _ _ _⟩).map_zero _ _⟩

/-- The value keeps zero. -/
theorem preservesZeroMorphisms_rowValue : ∀ n, (rowValue w hN n).PreservesZeroMorphisms
  | 0 => ⟨fun X Y => by
      show (totalValue w N).map (0 : X ⟨hN⟩ ⟶ Y ⟨hN⟩) = 0
      refine ModuleCat.hom_ext (LinearMap.ext fun v => DFinsupp.ext fun p => ?_)
      simp [totalValue]
      rfl⟩
  | _ + 1 => ⟨fun _ _ => ModuleCat.hom_ext (LinearMap.ext fun _ =>
      Subsingleton.elim (α := PUnit) _ _)⟩

/-- **The composite of a dot with its shift vanishes at a cap over the point.** -/
theorem dot_comp_shift_pairUp_eq_zero {X : RowCategory w N 0} (hX : pointBase w hN X) (a : ℕ) :
    (rowDot w N 2 a).app (((layerFunctors w hN).flat.pairUp 0 0).obj X) ≫
      (rowShift w N 2).map
        ((rowDot w N 2 a).app (((layerFunctors w hN).flat.pairUp 0 0).obj X)) = 0 := by
  obtain ⟨s, t, ⟨e⟩⟩ := hX
  funext h
  let _ := wordOrder 0
  exact eq_zero_of_iso (dotTwistShift w (n := 2) h.down.le)
    (eqToIso (pairUp_obj_eq w hN le_rfl hN h.down X) ≪≫
      (capTransform w (Nat.zero_le N) h.down.le 0).mapIso e)
    (hom_capTransform_dotShift_dotShift_eq_zero w (show 0 + 2 ≤ N from h.down.le) s t) _

/-- **The square of a dot of a pair added to the point vanishes in every word.** -/
theorem dotEnd_sq_pairUp_eq_zero {X : RowCategory w N 0} (hX : pointBase w hN X)
    (B : List LayerStep) (a : ℕ) :
    (layerFunctors w hN).dotEnd B (((layerFunctors w hN).flat.pairUp 0 0).obj X) (B.length, a) *
      (layerFunctors w hN).dotEnd B (((layerFunctors w hN).flat.pairUp 0 0).obj X)
        (B.length, a) = 0 :=
  have : ∀ s n, ((layerFunctors w hN).step s n).PreservesZeroMorphisms :=
    preservesZeroMorphisms_layerStepFunctor
  have : ∀ n, ((layerFunctors w hN).value n).PreservesZeroMorphisms :=
    preservesZeroMorphisms_rowValue hN
  LayerFunctors.dotEnd_sq_eq_zero_of_comp_eq_zero B (dot_comp_shift_pairUp_eq_zero hN hX a)

end KernelCalculus.KhovanovStudies.KernelModels

end
