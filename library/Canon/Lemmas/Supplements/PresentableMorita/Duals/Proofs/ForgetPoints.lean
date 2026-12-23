import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.EndsFibration
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.PointArrows
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.PointFamilies
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.PointHomotopies
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.TriangleEdges

/-!
# Forgetting points on arrows and triangles

In a Morita category the arrows with points lie over the arrows with points of the ends by a
coCartesian fibration, and the triangles with points over the triangles with points of the short
sides by a trivial fibration.

## Main results

* `Supplements.PointedMorita.isCoCartesianFibration_relEnds`
* `Supplements.PointedMorita.hasTriangleLifts`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open HigherCat HigherCat.Bridge InfinityCat
open SSet (ι₀ ι₁)

noncomputable section

attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver

namespace Supplements

section Transfer

variable {Ψ Φ Λ C : SimplicialObject SSet.{u}} (α : Ψ ≅ Λ) (β : Φ ≅ C) {π : Ψ ⟶ Φ} {φ : Λ ⟶ C}
  (w : α.hom ≫ φ = π ≫ β.hom)

include w

/-- The squares of an isomorphism of maps. -/
theorem isPullback_app_of_iso (d : SimplexCategoryᵒᵖ) :
    IsPullback (α.hom.app d) (π.app d) (φ.app d) (β.hom.app d) :=
  IsPullback.of_horiz_isIso ⟨NatTrans.congr_app w d⟩

/-- Isomorphic maps have the same arrows over their ends. -/
theorem isCoCartesianFibration_relEnds_of_iso (h : IsCoCartesianFibration (relEnds φ)) :
    IsCoCartesianFibration (relEnds π) := by
  have hw := fun d => NatTrans.congr_app w d
  have e₁ : segalFamilyEnds Φ ≫ (β.hom.app (op ⦋0⦌) ⊗ₘ β.hom.app (op ⦋0⦌)) = β.hom.app (op ⦋1⦌) ≫
    segalFamilyEnds C := by
    rw [lift_map, comp_lift]
    exact congrArg₂ lift (β.hom.naturality _) (β.hom.naturality _)
  have e₁' : segalFamilyEnds Ψ ≫ (α.hom.app (op ⦋0⦌) ⊗ₘ α.hom.app (op ⦋0⦌)) = α.hom.app (op ⦋1⦌) ≫
    segalFamilyEnds Λ := by
    rw [lift_map, comp_lift]
    exact congrArg₂ lift (α.hom.naturality _) (α.hom.naturality _)
  have e₂ : (π.app (op ⦋0⦌) ⊗ₘ π.app (op ⦋0⦌)) ≫ (β.hom.app (op ⦋0⦌) ⊗ₘ β.hom.app (op ⦋0⦌)) =
      (α.hom.app (op ⦋0⦌) ⊗ₘ α.hom.app (op ⦋0⦌)) ≫ (φ.app (op ⦋0⦌) ⊗ₘ φ.app (op ⦋0⦌)) := by
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
    exact congrArg₂ (· ⊗ₘ ·) (hw _).symm (hw _).symm
  let m := pullback.map (segalFamilyEnds Φ) (π.app (op ⦋0⦌) ⊗ₘ π.app (op ⦋0⦌)) (segalFamilyEnds C)
    (φ.app (op ⦋0⦌) ⊗ₘ φ.app (op ⦋0⦌)) (β.hom.app (op ⦋1⦌))
    (α.hom.app (op ⦋0⦌) ⊗ₘ α.hom.app (op ⦋0⦌)) (β.hom.app (op ⦋0⦌) ⊗ₘ β.hom.app (op ⦋0⦌)) e₁ e₂
  have hm : IsIso m := inferInstance
  have sq : IsPullback (α.hom.app (op ⦋1⦌)) (relEnds π) (relEnds φ) m :=
    IsPullback.of_horiz_isIso ⟨pullback.hom_ext
      (by rw [Category.assoc, relEnds_fst, Category.assoc, pullback.lift_fst, relEnds_fst_assoc]
          exact hw _)
      (by rw [Category.assoc, relEnds_snd, Category.assoc, pullback.lift_snd, relEnds_snd_assoc,
        e₁'])⟩
  exact h.of_isPullback sq

/-- Isomorphic maps have the same homotopies of triangles. -/
theorem HasTriangleHomotopies.of_iso (h : HasTriangleHomotopies φ) : HasTriangleHomotopies π := by
  intro B A l H h₀ hA h₂ h₁
  have hw := fun d => NatTrans.congr_app w d
  have hπ : l ≫ π.app (op ⦋2⦌) ≫ β.hom.app (op ⦋2⦌) =
      (l ≫ α.hom.app (op ⦋2⦌)) ≫ φ.app (op ⦋2⦌) :=
    (congrArg (l ≫ ·) (hw _).symm).trans (Category.assoc _ _ _).symm
  have hβ : ∀ j, Φ.δ j ≫ β.hom.app (op ⦋1⦌) = β.hom.app (op ⦋2⦌) ≫ C.δ j := fun j =>
    β.hom.naturality _
  have hα : ∀ j, Ψ.δ j ≫ α.hom.app (op ⦋1⦌) = α.hom.app (op ⦋2⦌) ≫ Λ.δ j := fun j =>
    α.hom.naturality _
  have side : ∀ j, H ≫ Φ.δ j = fst _ _ ≫ l ≫ π.app (op ⦋2⦌) ≫ Φ.δ j →
      (H ≫ β.hom.app (op ⦋2⦌)) ≫ C.δ j =
        fst _ _ ≫ (l ≫ α.hom.app (op ⦋2⦌)) ≫ φ.app (op ⦋2⦌) ≫ C.δ j := fun j hj => by
    rw [Category.assoc, ← hβ, reassoc_of% hj, hβ, ← Category.assoc _ (φ.app _), ← hπ]
    simp only [Category.assoc]
  obtain ⟨l', hl', hl'A, hl'₂, hl'₁⟩ := h A (l ≫ α.hom.app (op ⦋2⦌)) (H ≫ β.hom.app (op ⦋2⦌))
    (by rw [← Category.assoc, h₀, Category.assoc, hπ])
    (by rw [← Category.assoc, hA, ← hπ]
        simp only [Category.assoc])
    (side 2 h₂) (side 0 h₁)
  have hinv : ∀ {T : SSet.{u}} (x : T ⟶ Ψ _⦋1⦌) (y : T ⟶ Ψ _⦋1⦌),
      x ≫ α.hom.app (op ⦋1⦌) = y ≫ α.hom.app (op ⦋1⦌) → x = y := fun x y e =>
    (cancel_mono (α.hom.app (op ⦋1⦌))).1 e
  have hl'α : (l' ≫ α.inv.app (op ⦋2⦌)) ≫ α.hom.app (op ⦋2⦌) = l' := by
    rw [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  refine ⟨l' ≫ α.inv.app (op ⦋2⦌), (cancel_mono (β.hom.app (op ⦋2⦌))).1 ?_,
    (cancel_mono (α.hom.app (op ⦋2⦌))).1 ?_, hinv _ _ ?_, hinv _ _ ?_⟩
  · refine (Category.assoc _ _ _).trans ((congrArg ((l' ≫ α.inv.app _) ≫ ·) (hw _).symm).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ φ.app _) hl'α).trans ?_)
    rw [hl', Category.assoc]
  · rw [Category.assoc, hl'α, hl'A, Category.assoc]
  · rw [Category.assoc, hα, ← Category.assoc, hl'α, hl'₂, Category.assoc, Category.assoc, hα]
  · rw [Category.assoc, hα, ← Category.assoc, hl'α, hl'₁, Category.assoc, Category.assoc, hα]

end Transfer

/-- The ends of arrows have no cells. -/
theorem len_lastShape_obj_zero {n : ℕ} (hn : 1 ≤ n) :
    ((lastShape n).obj ⦋0⦌ ⟨n - 1, by omega⟩).len = 0 := by
  rw [lastShape_eq_sliceFunctor hn]
  exact (sliceFunctor_len _ _ _ _).trans (if_pos rfl)

namespace PointedMorita

variable {V W : SSet.{u}} {q : V ⟶ NFin.{u}} {w : W ⟶ V} {n : ℕ} {P : PointedMorita q w n}
  (h : IsPointing q w) (hn : 1 ≤ n)
include h hn

/-- **Algebras have unique points.** -/
theorem rlp_forgetLast_zero :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (P.forgetLast.app (op ⦋0⦌)) := by
  obtain ⟨α, β, hαβ⟩ := P.exists_family_iso h hn (1 : ℕ)
  refine MorphismProperty.of_isPullback (isPullback_app_of_iso α β hαβ (op ⦋0⦌)) ?_
  exact h.isMonoidalFibration.trivialFibrations_forgetAlg hn (len_lastShape_obj_zero hn)

/-- **Arrows with points over arrows with points of their ends** form a coCartesian fibration. -/
theorem isCoCartesianFibration_relEnds : IsCoCartesianFibration (relEnds P.forgetLast) := by
  obtain ⟨α, β, hαβ⟩ := P.exists_family_iso h hn (1 : ℕ)
  refine isCoCartesianFibration_relEnds_of_iso α β hαβ ?_
  obtain ⟨i, hi⟩ := exists_lastShape_map_δ_ne hn
  exact (h.isMonoidalFibration.isCoCartesianFibration_relForget hn _ _ (mono_lastShape_map _)
    (mono_lastShape_map _) hi (len_lastShape_obj_zero hn)).1

/-- **Triangles with points** are triangles with points of their short sides. -/
theorem hasTriangleLifts : HasTriangleLifts P.forgetLast := by
  refine HasTriangleHomotopies.hasTriangleLifts ?_ (P.isSegalFamily_pointed h hn)
    (P.isSegalFamily h hn)
  obtain ⟨α, β, hαβ⟩ := P.exists_family_iso h hn (1 : ℕ)
  refine HasTriangleHomotopies.of_iso α β hαβ fun {B} A l H h₀ hA h₂ h₁ => ?_
  exact h.isMonoidalFibration.exists_lifted_homotopy hn ((lastShape n).map (SimplexCategory.δ 2))
    ((lastShape n).map (SimplexCategory.δ 0)) A l H h₀ hA h₂ h₁

end PointedMorita

end Supplements

end
