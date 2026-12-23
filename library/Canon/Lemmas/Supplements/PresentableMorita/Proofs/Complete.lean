import Canon.Lemmas.HigherCat.ClassifyingGammaComplete
import Canon.Lemmas.HigherCat.UnderlyingSegalBaseChange
import Canon.Lemmas.HigherCat.UnderlyingSegalLastComplete
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.ForgettingPoints
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.StrictPoints
import Canon.Lemmas.PointedMorita.Proofs.CompleteCells

/-!
# The Morita category of algebras with points needs no completion

Composite algebras with points are complete.  In the directions of composition an invertible cell
with points is trivial, as for algebras in pointed objects, and in the last direction the algebras
with points are the classifying diagram of an infinity-category.

## Main results

* `HigherCat.isCompleteNFoldSegal_underlyingSegal_of_map`: a criterion for completeness.
* `Supplements.PointedMorita.isCompleteNFoldSegal_pointed`
* `Supplements.PointedMorita.isWeakEquivalence_sourceCompletion`
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat InfinityCat

namespace HigherCat

variable {n : ℕ} {X Z : NUpleSimplicialSpace.{u} (n + 1)} (F : X ⟶ Z)
  (hX : ∀ K, SSet.KanComplex (X.obj K)) (hZ : ∀ K, SSet.KanComplex (Z.obj K))
  (hF : ∀ K : Fin (n + 1) → SimplexCategory, K (Fin.last n) = ⦋0⦌ →
    IsWeakEquivalence (F.app (op K)))

include hX hZ hF

/-- A map that is a weak equivalence at last index `0` is one of the underlying fold Segal spaces
there. -/
theorem isWeakEquivalence_underlyingSegal_map {K : Fin (n + 1) → SimplexCategory}
    (hK : K (Fin.last n) = ⦋0⦌) :
    IsWeakEquivalence (((underlyingSegal (n + 1)).map F).app (op K)) :=
  ((isHomotopyPullback_iff_of_isWeakEquivalence_right _ _ _ (hF K hK)).1
    ((isHomotopyPullback_flip_iff _ _ _ _).1 (isHomotopyPullback_underlyingSegalCounit
      (P := (· = ⦋0⦌)) rfl (n + 1) F hX hZ (fun K _ _ _ h => hF K (h _ rfl)) K fun j hj => by
        obtain rfl : j = Fin.last n := Fin.ext (by simpa using hj)
        exact hK))).2

/-- A fold Segal space is complete if its last direction is and it receives a map from a complete
one that is a weak equivalence at last index `0`. -/
theorem isCompleteNFoldSegal_underlyingSegal_of_map
    (cX : IsCompleteNFoldSegal ((underlyingSegal (n + 1)).obj X))
    (sZ : IsNFoldSegal ((underlyingSegal (n + 1)).obj Z))
    (cZ : ∀ K, IsCompleteSegalSpace (Z.slice (Fin.last n) K)) :
    IsCompleteNFoldSegal ((underlyingSegal (n + 1)).obj Z) := by
  have hZ' (K) := sZ.1.kanComplex_obj 0 K
  refine ⟨sZ, fun K => hZ' K, fun i => ?_⟩
  induction i using Fin.lastCases with
  | last => exact fun K => isCompleteSegalSpace_slice_last_underlyingSegal n Z cZ _
  | cast i =>
    intro k
    let S := HigherCat.sliceFunctor i.castSucc (zeroAfter i.castSucc k)
    have hlt : i.castSucc < Fin.last n := i.castSucc_lt_last
    have hK : zeroAfter i.castSucc k (Fin.last n) = ⦋0⦌ := if_pos hlt
    have hS (a : SimplexCategory) : S.obj a (Fin.last n) = ⦋0⦌ :=
      (Functor.congr_obj (if_neg hlt.ne') a).trans hK
    exact (isCompleteSegalSpace_iff_of_isWeakEquivalence
      (Functor.whiskerLeft S.op ((underlyingSegal (n + 1)).map F))
      (fun a => isWeakEquivalence_underlyingSegal_map F hX hZ hF (hS _))
      (fun a => cX.2.1 _) fun a => hZ' _).1 (cX.2.2 i.castSucc k)

end HigherCat

namespace Supplements.PointedMorita

open HomotopicalAlgebra SSet.modelCategoryQuillen

variable {V W : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}} {w : W ⟶ V} {n : ℕ} (P : PointedMorita q w n)
  (h : IsPointing q w) (hn : 1 ≤ n)
  (hc : ∀ K : SSet.{u + 1}, (∀ d, Small.{u} (K.obj d)) → IsSifted K →
    IsCompatibleWithColimitsOfShape K (𝟙 NFin.{u + 1}) q)

include h hn hc in
/-- **Algebras with points are complete.** -/
theorem isCompleteNFoldSegal_pointed (m : SegalGamma) :
    IsCompleteNFoldSegal ((underlyingSegal (n + 1)).obj (P.pointed.obj m)) := by
  have hq := h.isSymmetricMonoidal
  have hp := h.isPointedObjects
  have hr {K : SSet.{u + 1}} (hK : ∀ d, Small.{u} (K.obj d)) (hK' : IsSifted K) :
      IsCompatibleRows K (constRows 0 q) :=
    ⟨hc K hK hK', fun _ => ⟨𝟙 _, (Category.id_comp _).trans (Category.comp_id _).symm,
      fun _ _ hx => hx⟩⟩
  have hg (D : SSet.{u + 1}) (r : D ⟶ NDelta.{u + 1} 1)
      (hr' : IsDeltaOfSymmetric ((Straightening.leftPart w).ι ≫ w ≫ q) r) :
      HasGoodRelativeTensorProducts r :=
    hasGoodRelativeTensorProducts_pointed (π := constRows 0 q)
      (π' := constRows 0 ((Straightening.leftPart w).ι ≫ w ≫ q))
      (U := (Functor.const _).map ((Straightening.leftPart w).ι ≫ w)) (fun _ => hq) (fun _ => hp)
      (hr (small_nDelta 1) (isSifted_nDelta 1)) hr'
  obtain ⟨Y, F, hY, sY, hF⟩ := P.exists_pointedAlgebras h hn hg
  obtain ⟨ι, hι⟩ := (isAlgRows_constRows_zero_iff _ n _).2 hY
  obtain ⟨_, _, h₁⟩ := AdditionalLemmas.SegalCompletion.exists_completion.{u + 1}
  obtain ⟨L, η, hη⟩ := AdditionalLemmas.Completion.exists_functor_isCompletion h₁ (n + 1)
  let B : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} (n + 1) := (Y ⋙ underlyingSegal (n + 1)) ⋙ L
  let β : Y ⋙ underlyingSegal (n + 1) ⟶ B := Functor.whiskerLeft (Y ⋙ underlyingSegal (n + 1)) η
  have hβ (k) : IsCompletion (β.app k) := hη _ (sY k)
  let Q : PointedPresentation (gammaClassifyingDiagram q) n B :=
    { rows := _
      pointedRows := _
      proj := constRows 0 q
      pointedProj := constRows 0 ((Straightening.leftPart w).ι ≫ w ≫ q)
      forget := (Functor.const _).map ((Straightening.leftPart w).ι ≫ w)
      algebras := Y
      embedding := ι
      completion := β
      isRowPresentation := isRowPresentation_gammaClassifyingDiagram hq
      isPointedMoritaRows := ⟨fun _ => hp, hg, Y, β, ⟨ι, hι⟩, hβ⟩
      isAlgRowsEmbedding := hι
      isCompletion := hβ }
  have kP (K) : SSet.KanComplex ((P.pointed.obj m).obj K) := by
    obtain ⟨hK, hf⟩ := P.fibration_forget h m K
    exact isFibrant_of_fibration ((P.forget.app m).app K)
  exact isCompleteNFoldSegal_underlyingSegal_of_map (F.app m) (Q.kanComplex_algebras m) kP
    (fun K hK => have := hF m K hK; isWeakEquivalence_of_isIso _)
    (Q.isCompleteNFoldSegal_underlyingSegal_algebras (fun K hK hK' => hr hK hK') hn
      (isSymmetricMonoidalComplete_gammaClassifyingDiagram hq) m)
    (P.isCompletion_source m).1 (P.isCompleteSegalSpace_slice_last h m)

include h hn hc in
/-- **The algebras with points need no completion.** -/
theorem isWeakEquivalence_sourceCompletion (m : SegalGamma) (K) :
    IsWeakEquivalence ((P.sourceCompletion.app m).app K) :=
  (((P.isCompleteNFoldSegal_pointed h hn hc m).isCompletion_iff _).1 (P.isCompletion_source m)).2 K

end Supplements.PointedMorita
