import Canon.Lemmas.AdditionalLemmas.Completion.Witnesses.Rows
import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.DwyerKan

/-!
# Complete first rows

A map of simplicial spaces is a completion if and only if it is a fully faithful map from a Segal
space to a complete Segal space that meets every path component of objects. An (n+1)-fold Segal
space with complete columns is completed by every map that is fully faithful in every row and meets
every path component of objects, if the rows of its target are Segal spaces, the first of them is
complete and the first column is essentially constant.

## Main results

* `RefinedNotions.isCompletion_ofSimplicial_map_iff`: completions of simplicial spaces.
* `RefinedNotions.isCompletion_of_isCompleteSegalSpace`: completions of (n+1)-fold Segal spaces with
  complete columns.
* `RefinedNotions.isCompletion_joinFirst_map`: the same for simplicial objects in n-uple simplicial
  spaces.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open FurtherTheory HigherCat HigherCat.NUpleSimplicialSpace AdditionalLemmas.Completion

namespace RefinedNotions

/-- The completions of simplicial spaces are the fully faithful maps from Segal spaces to complete
Segal spaces that meet every path component of objects. -/
theorem isCompletion_ofSimplicial_map_iff {Z Z' : SimplicialObject SSet.{u}} (φ : Z ⟶ Z') :
    IsCompletion (ofSimplicial.map φ) ↔ IsSegalSpace Z ∧ IsCompleteSegalSpace Z' ∧
      IsFullyFaithful φ ∧ Function.Surjective (SSet.mapπ₀ (φ.app (op ⦋0⦌))) := by
  rw [IsCompletion, isNFoldSegal_ofSimplicial_iff, isCompleteNFoldSegal_ofSimplicial_iff]
  refine and_congr_right fun h => and_congr_right fun h' => ?_
  rw [isFullyFaithful_iff_forall_mapSpace (h.1 0) (h.1 1) (h'.1.1 0) (h'.1.1 1), and_comm]
  refine and_congr ?_ (forall₂_congr (isWeakEquivalence_homSpaceMap_ofSimplicial_iff φ))
  have e := FusionLoops.HigherCat.isEquivalentObj_ofSimplicial_iff_of_isCompleteSegalSpace Z' h'
  refine ⟨fun H c => ?_, fun H z => ?_⟩
  · obtain ⟨z, rfl⟩ := SSet.π₀.mk_surjective c
    obtain ⟨x, hx⟩ := H z
    exact ⟨SSet.π₀.mk x, (e _ _).1 hx⟩
  · obtain ⟨c, hc⟩ := H (SSet.π₀.mk z)
    obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
    exact ⟨x, (e _ _).2 hc⟩

variable {n : ℕ} {X Y : NUpleSimplicialSpace.{u} (n + 1)} {φ : X ⟶ Y}
  {L : NUpleSimplicialSpace.{u} n ⥤ NUpleSimplicialSpace.{u} n} {η : 𝟭 _ ⟶ L}

/-- Let the columns of an (n+1)-fold Segal space be complete. A map to an (n+1)-uple simplicial
space whose rows are Segal spaces, the first of them complete, and whose first column is essentially
constant is a completion if it is fully faithful in every row and meets every path component of
objects. -/
theorem isCompletion_of_isCompleteSegalSpace (hη : ∀ X, IsNFoldSegal X → IsCompletion (η.app X))
    (hX : IsNFoldSegal X) (h₁ : IsCompleteNFoldSegal (X.curry.obj (op ⦋1⦌)))
    (hY : ∀ κ : Fin n → SimplexCategory, IsSegalSpace (Y.curry ⋙ (evaluation _ _).obj (op κ)))
    (h₀ : IsEssentiallyConstant (Y.curry.obj (op ⦋0⦌)))
    (hr : IsCompleteSegalSpace (Y.curry ⋙ (evaluation _ _).obj (op (zeroIndex n))))
    (h : ∀ κ, IsFullyFaithful (Functor.whiskerRight (curryMap φ) ((evaluation _ _).obj κ)))
    (hs : Function.Surjective
      (SSet.mapπ₀ (((curryMap φ).app (op ⦋0⦌)).app (op (zeroIndex n))))) :
    IsCompletion φ := by
  have kX := hX.kanComplex_level
  have kY : ∀ a K, SSet.KanComplex ((Y.curry.obj a).obj K) := fun a K => by
    induction a using Opposite.rec with
    | _ a =>
      induction a using SimplexCategory.rec with
      | _ m => exact (hY K.unop).1 m
  have e₀ := hX.isEssentiallyConstant_curry_zero
  have cX := e₀.isCompleteNFoldSegal fun K => kX _
  have cY := h₀.isCompleteNFoldSegal (kY _)
  have hs' (K) : Function.Surjective (SSet.mapπ₀ (((curryMap φ).app (op ⦋0⦌)).app K)) := fun c => by
    obtain ⟨b, rfl⟩ := (h₀ K.unop).bijective_mapπ₀.2 c
    obtain ⟨a, rfl⟩ := hs b
    refine ⟨SSet.mapπ₀ ((X.curry.obj (op ⦋0⦌)).map (toZero K.unop).op) a, ?_⟩
    have e := ((curryMap φ).app (op ⦋0⦌)).naturality (toZero K.unop).op
    exact ((SSet.mapπ₀_comp_apply _ _ _).symm.trans (congrArg (fun f => SSet.mapπ₀ f a) e)).trans
      (SSet.mapπ₀_comp_apply _ _ _)
  have cY₁ : IsCompleteNFoldSegal (Y.curry.obj (op ⦋1⦌)) :=
    isCompleteNFoldSegal_of_cover (p := (curryMap φ).app (op ⦋1⦌)) (q := ends X.curry)
      (r := ends Y.curry) (s := (curryMap φ).app (op ⦋0⦌) ⊗ₘ (curryMap φ).app (op ⦋0⦌)) h
      (fun K => surjective_mapπ₀_tensorHom (hs' K) (hs' K)) (kY _) hη h₁ (cX.tensor cX)
      (cY.tensor cY)
  have c : ∀ a : SimplexCategory, IsCompleteNFoldSegal (Y.curry.obj (op a)) := fun a => by
    induction a using SimplexCategory.rec with
    | _ m => exact isCompleteNFoldSegal_obj_of_isSegalSpace hY cY cY₁ m
  have cY := isCompleteNFoldSegal_of_curry (isNFoldSegal_of_curry hY (fun a => (c a).1) h₀) c hr
  have kY := cY.1.kanComplex_level
  have := kanComplex_stdSimplex_zero.{u}
  refine ⟨hX, cY, isDwyerKanEquivalence_of_surjective kY hs fun x x' => ?_⟩
  have e : lift (X.objPoint x) (X.objPoint x') ≫
      ((curryMap φ).app (op ⦋0⦌) ⊗ₘ (curryMap φ).app (op ⦋0⦌)) =
        𝟙 _ ≫ lift (Y.objPoint (objMap φ x)) (Y.objPoint (objMap φ x')) := by
    ext : 1 <;> simp [objPoint_comp_curryMap]
  exact FusionLoops.HigherCat.isDwyerKanEquivalence_of_forall_isWeakEquivalence _
    (kanComplex_homSpace_obj kX x x') (kanComplex_homSpace_obj kY _ _) fun K =>
      (h K).isWeakEquivalence_hoPullback_map (I := Δ[0]) (kX _) (kX _) (kY _) (kY _)
        (NatTrans.congr_app e K)

/-- Let the columns of a simplicial object `V` in n-uple simplicial spaces be complete, and its
first column essentially constant. A map from `V` to such an object whose rows are Segal spaces, the
first of them complete, is a completion if it is fully faithful in every row and meets every path
component of objects. -/
theorem isCompletion_joinFirst_map {V W : SimplicialObject (NUpleSimplicialSpace.{u} n)} {σ : V ⟶ W}
    (hη : ∀ X, IsNFoldSegal X → IsCompletion (η.app X)) (hV : IsNFoldSegal ((joinFirst n).obj V))
    (h₁ : IsCompleteNFoldSegal (V.obj (op ⦋1⦌)))
    (hW : ∀ κ : Fin n → SimplexCategory, IsSegalSpace (W ⋙ (evaluation _ _).obj (op κ)))
    (h₀ : IsEssentiallyConstant (W.obj (op ⦋0⦌)))
    (hr : IsCompleteSegalSpace (W ⋙ (evaluation _ _).obj (op (zeroIndex n))))
    (h : ∀ κ, IsFullyFaithful (Functor.whiskerRight σ ((evaluation _ _).obj κ)))
    (hs : Function.Surjective (SSet.mapπ₀ ((σ.app (op ⦋0⦌)).app (op (zeroIndex n))))) :
    IsCompletion ((joinFirst n).map σ) := by
  let i : ((joinFirst n).obj V).curry ≅ V := joinSplitIso V
  let j : ((joinFirst n).obj W).curry ≅ W := joinSplitIso W
  have e : curryMap ((joinFirst n).map σ) ≫ j.hom = i.hom ≫ σ :=
    NatTrans.ext (funext fun a => NatTrans.ext (funext fun κ =>
      (Category.comp_id _).trans (Category.id_comp _).symm))
  have ff {A B : SimplicialObject (NUpleSimplicialSpace.{u} n)} (f : A ≅ B) (κ) :
      IsFullyFaithful (Functor.whiskerRight f.hom ((evaluation _ _).obj κ)) :=
    isFullyFaithful_of_isWeakEquivalence (isWeakEquivalence_of_isIso _)
      (isWeakEquivalence_of_isIso _)
  refine isCompletion_of_isCompleteSegalSpace hη hV (h₁.of_iso (i.app _).symm)
    (fun κ => (hW κ).of_iso (Functor.isoWhiskerRight j.symm _)) (h₀.of_iso (j.app _).symm)
    (hr.of_iso (Functor.isoWhiskerRight j.symm _)) (fun κ => ?_) hs
  refine (ff j κ).comp_iff.1 ?_
  rw [← Functor.whiskerRight_comp, e, Functor.whiskerRight_comp]
  exact (h κ).comp_iff.2 (ff i κ)

end RefinedNotions
