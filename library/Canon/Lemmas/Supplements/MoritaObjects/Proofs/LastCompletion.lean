import Canon.Lemmas.AdditionalLemmas.Completion.Witnesses.Existence
import Canon.Lemmas.AdditionalLemmas.SegalCompletion.Completion
import Canon.Lemmas.HigherCat.OneFoldSegal
import Canon.Lemmas.Supplements.MoritaObjects.LastDirectionSlices

/-!
# Completions in the last direction exist

## Main results

* `Supplements.isCompletion_ofSimplicial_map`: completions of Segal spaces.
* `Supplements.exists_functor_isLastCompletion`: a functorial completion in the last direction.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat
open AdditionalLemmas.Completion AdditionalLemmas.SegalCompletion HigherCat.NUpleSimplicialSpace

namespace Supplements

/-- A fully faithful map from a Segal space to a complete one that meets every path component of
objects is a completion. -/
theorem isCompletion_ofSimplicial_map {S T : SimplicialObject SSet.{u}} {φ : S ⟶ T}
    (hS : IsSegalSpace S) (hT : IsCompleteSegalSpace T) (h : IsFullyFaithful φ)
    (hs : Function.Surjective (SSet.mapπ₀ (φ.app (op ⦋0⦌)))) :
    IsCompletion (ofSimplicial.map φ) := by
  obtain ⟨_, _, h₁⟩ := exists_completion.{u}
  obtain ⟨L, η, hη⟩ := exists_functor_isCompletion h₁ 0
  exact isCompletion_of_isFullyFaithful hη ((isNFoldSegal_ofSimplicial_iff S).2 hS)
    ⟨⟨fun i => i.elim0, fun i => i.elim0⟩, fun _ => hS.1 1, fun i => i.elim0⟩ (fun _ => hT)
      (fun _ => h) fun _ => hs

/-- Isomorphisms on both sides do not change whether a map of simplicial spaces is fully faithful
and meets every path component of objects. -/
theorem isFullyFaithful_of_comp_eq {S T S' T' : SimplicialObject SSet.{u}} {φ : S ⟶ T} {e : T ≅ T'}
    {i : S ≅ S'} {ψ : S' ⟶ T'} (w : φ ≫ e.hom = i.hom ≫ ψ) (h : IsFullyFaithful ψ)
    (hs : Function.Surjective (SSet.mapπ₀ (ψ.app (op ⦋0⦌)))) :
    IsFullyFaithful φ ∧ Function.Surjective (SSet.mapπ₀ (φ.app (op ⦋0⦌))) := by
  have hi {A B : SimplicialObject SSet.{u}} (u : A ≅ B) : IsFullyFaithful u.hom :=
    isFullyFaithful_of_isWeakEquivalence (isWeakEquivalence_of_isIso _)
      (isWeakEquivalence_of_isIso _)
  exact ⟨(hi e).comp_iff.1 (w ▸ h.comp_iff.2 (hi i)),
    surjective_mapπ₀_of_comp_eq (NatTrans.congr_app w (op ⦋0⦌))
      (isWeakEquivalence_of_isIso _).bijective_mapπ₀.1
      (isWeakEquivalence_of_isIso _).bijective_mapπ₀.2 hs⟩

/-- A functor on simplicial objects in 2-uple simplicial spaces with a natural map from the identity
gives one on 3-uple simplicial spaces. -/
theorem exists_functor_splitThird {T : SimplicialObject (NUpleSimplicialSpace.{u} 2) ⥤
      SimplicialObject (NUpleSimplicialSpace.{u} 2)} (τ : 𝟭 _ ⟶ T) :
    ∃ (F : NUpleSimplicialSpace.{u} 3 ⥤ NUpleSimplicialSpace.{u} 3) (η : 𝟭 _ ⟶ F), ∀ X,
      ∃ (i : splitThird.obj X ≅ splitThird.obj X) (e : splitThird.obj (F.obj X) ≅
        T.obj (splitThird.obj X)), splitThird.map (η.app X) ≫ e.hom = i.hom ≫ τ.app _ := by
  refine ⟨splitThird ⋙ T ⋙ joinThird, splitJoinThird.inv ≫ Functor.whiskerLeft splitThird
    (Functor.whiskerRight τ joinThird), fun X => ⟨splitThird.mapIso (splitJoinThird.symm.app X) ≪≫
      joinSplitThird.app _, joinSplitThird.app _, ?_⟩⟩
  let S := splitThird.obj X
  exact ((congrArg (· ≫ joinSplitThird.hom.app (T.obj S)) (splitThird.map_comp _ _)).trans
    (Category.assoc _ _ _)).trans ((congrArg (splitThird.map (splitJoinThird.inv.app X) ≫ ·)
      (joinSplitThird.hom.naturality (τ.app S))).trans (Category.assoc _ _ _).symm)

/-- A completion in the last direction, in terms of the rows. -/
theorem isLastCompletion_iff {X Y : NUpleSimplicialSpace.{u} 3} {f : X ⟶ Y} : IsLastCompletion f ↔
    ∀ κ, IsCompletion (ofSimplicial.map
      (Functor.whiskerRight (splitThird.map f) ((evaluation _ _).obj (op κ)))) :=
  Iff.rfl

/-- **Completions in the last direction exist**, naturally.  Their maps are fully faithful in this
direction. -/
theorem exists_functor_isLastCompletion :
    ∃ (L : NUpleSimplicialSpace.{u} 3 ⥤ NUpleSimplicialSpace.{u} 3) (η : 𝟭 _ ⟶ L),
      ∀ X, IsNUpleSegal X → IsLastCompletion (η.app X) ∧ ∀ κ, IsFullyFaithful
        (Functor.whiskerRight (splitThird.map (η.app X)) ((evaluation _ _).obj κ)) := by
  obtain ⟨L₁, η₁, h₁⟩ := exists_completion.{u}
  obtain ⟨L, η, h⟩ := exists_functor_splitThird (rowsUnit (n := 2) η₁)
  refine ⟨L, η, fun X hX => ?_⟩
  obtain ⟨i, e, he⟩ := h X
  rw [isLastCompletion_iff]
  have key (κ : (Fin 2 → SimplexCategory)ᵒᵖ) : IsCompletion (ofSimplicial.map
      (Functor.whiskerRight (splitThird.map (η.app X)) ((evaluation _ _).obj κ))) ∧
        IsFullyFaithful
          (Functor.whiskerRight (splitThird.map (η.app X)) ((evaluation _ _).obj κ)) := by
    have hS := isSegalSpace_splitThird_comp hX κ.unop
    obtain ⟨hc, hm, hs⟩ := h₁ _ hS
    let ev := (evaluation (Fin 2 → SimplexCategory)ᵒᵖ SSet.{u}).obj κ
    have hw : Functor.whiskerRight (splitThird.map (η.app X)) ev ≫
        (Functor.isoWhiskerRight e ev).hom = (Functor.isoWhiskerRight i ev).hom ≫ η₁.app _ := by
      change _ ≫ Functor.whiskerRight e.hom ev = _
      rw [← Functor.whiskerRight_comp, he]
      rfl
    obtain ⟨hf, hs'⟩ := isFullyFaithful_of_comp_eq hw ((isFullyFaithful_iff_forall_mapSpace
      (hS.1 0) (hS.1 1) (hc.1.1 0) (hc.1.1 1)).2 hm) hs
    exact ⟨isCompletion_ofSimplicial_map hS (hc.of_iso (Functor.isoWhiskerRight e.symm ev)) hf hs',
      hf⟩
  exact ⟨fun κ => (key _).1, fun κ => (key κ).2⟩

end Supplements
