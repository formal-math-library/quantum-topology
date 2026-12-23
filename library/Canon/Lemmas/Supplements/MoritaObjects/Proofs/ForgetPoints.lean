import Canon.Bridge.Proofs.HigherCat.PointedMorita.Pointed.Fibres
import Canon.Lemmas.FurtherTheory.InfinityCat.KanValues
import Canon.Lemmas.Supplements.MoritaObjects.Basic
import Canon.Lemmas.PointedMorita.Proofs.AlgebraChains
import Canon.Lemmas.FieldTheoryResults.DefectTriple.SectionPairs

/-!
# The functor that forgets points

Composite algebras of pointed objects are maps to the powers of the pointed objects.  Such maps are
composite algebras exactly when they are so without the points, so forgetting the points is a map of
composite algebras, and the square with the maps to the powers is a pullback.

## Main results

* `Supplements.range_app_eq_preimage`
* `Supplements.exists_forget`
* `Supplements.isPullback_forget`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  InfinityCat
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

noncomputable section

namespace Supplements

/-- A natural map to a functor to uple simplicial spaces factors through a levelwise injective one
if its images lie in the images of that one. -/
theorem exists_hom_of_range_le {J : Type*} [Category* J] {d : ℕ}
    {X Y A : J ⥤ NUpleSimplicialSpace.{u} d} (ι : Y ⟶ A) (φ : X ⟶ A)
    (hι : ∀ k K, Mono ((ι.app k).app K))
    (h : ∀ k K, Subcomplex.range ((φ.app k).app K) ≤ Subcomplex.range ((ι.app k).app K)) :
    ∃ F : X ⟶ Y, F ≫ ι = φ := by
  choose f hf using fun k K =>
    have := hι k K
    FieldTheoryResults.DefectTriple.exists_fac_mono ((ι.app k).app K) _ (h k K)
  have hk : ∀ k, Mono (ι.app k) := fun k => NatTrans.mono_of_mono_app _
  let F : ∀ k, X.obj k ⟶ Y.obj k := fun k =>
    { app := f k
      naturality := fun K K' g => (cancel_mono ((ι.app k).app K')).1 (by
        rw [Category.assoc, hf, Category.assoc, (ι.app k).naturality, reassoc_of% hf]
        exact (φ.app k).naturality g) }
  have hF : ∀ k, F k ≫ ι.app k = φ.app k := fun k => NatTrans.ext (funext (hf k))
  exact ⟨{ app := F, naturality := fun k k' g => (cancel_mono (ι.app k')).1 (by
    rw [Category.assoc, hF, Category.assoc, ι.naturality, reassoc_of% hF, φ.naturality]) },
      NatTrans.ext (funext hF)⟩

variable {n : ℕ} {V V' : SSet.{u}} {q : V ⟶ NFin.{u}} {q' : V' ⟶ NFin.{u}} {U : V' ⟶ V}
  {Y Y' : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)} {ι : Y ⟶ gammaAmbient V n}
  {ι' : Y' ⟶ gammaAmbient V' n}

/-- The image of the composite algebras is that of the chains of them. -/
theorem IsAlgGammaEmbedding.range_app (hι : IsAlgGammaEmbedding q ι) (k : SegalGamma)
    (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ) :
    Subcomplex.range ((ι.app k).app K) = Subcomplex.range
      (algLevelIncl q n k ((initFunctor n).obj K.unop) (stdSimplex.obj (K.unop (Fin.last n)))) := by
  refine (hι k K.unop).2.trans ((Subcomplex.range_comp _ _).symm.trans (congrArg _ ?_))
  exact (Category.assoc _ _ _).trans (congrArg ((core _).ι ≫ ·) ((ihom _).map_comp _ _).symm)

variable (h : IsPointedObjects q q' U) (hq : InfinityCat.IsSymmetricMonoidal q) (hn : 1 ≤ n)
  (hg : ∀ (D : SSet.{u}) (s : D ⟶ NDelta.{u} 1),
    IsDeltaOfSymmetric q s → HasGoodRelativeTensorProducts s)
  (hg' : ∀ (D : SSet.{u}) (s : D ⟶ NDelta.{u} 1),
    IsDeltaOfSymmetric q' s → HasGoodRelativeTensorProducts s)
  (hι : IsAlgGammaEmbedding q ι) (hι' : IsAlgGammaEmbedding q' ι')

include h hq hn hg hg' hι hι'

/-- **Points change nothing about composition.**  Chains of maps to a power of the pointed objects
are chains of composite algebras exactly when they are so without the points. -/
theorem range_app_eq_preimage (k : SegalGamma) (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ) :
    Subcomplex.range ((ι'.app k).app K) =
      (Subcomplex.range ((ι.app k).app K)).preimage (((gammaAmbientMap U n).app k).app K) := by
  obtain ⟨hq', ⟨hU, hc⟩, hfib, hall, -⟩ := h
  rw [hι'.range_app, hι.range_app]
  exact range_algLevelIncl hU
    (FurtherTheory.InfinityCat.leftFibrations_of_isCoCartesianEdge hfib hall)
    (fun e => ⟨hc e, fun h => hU ▸ (hall e).comp h⟩) hq' hq hg' hg hn _ _ _

/-- **Forgetting points.**  The functor that forgets the points of pointed objects maps their
composite algebras to composite algebras. -/
theorem exists_forget : ∃ F : Y' ⟶ Y, F ≫ ι = ι' ≫ gammaAmbientMap U n := by
  refine exists_hom_of_range_le _ _ (fun k K => (hι k K.unop).1) fun k K => ?_
  refine (Subcomplex.range_comp _ _).trans_le ((Subcomplex.image_le_iff _ _ _).2 ?_)
  exact (range_app_eq_preimage h hq hn hg hg' hι hι' k K).le

/-- Composite algebras of pointed objects are composite algebras together with points. -/
theorem isPullback_forget {F : Y' ⟶ Y} (hF : F ≫ ι = ι' ≫ gammaAmbientMap U n) (k : SegalGamma)
    (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ) :
    IsPullback ((ι'.app k).app K) ((F.app k).app K) (((gammaAmbientMap U n).app k).app K)
      ((ι.app k).app K) := by
  have := (hι k K.unop).1
  have := (hι' k K.unop).1
  refine IsPullback.mk' (congrArg (fun f => (f.app k).app K) hF).symm
    (fun _ _ _ h _ => (cancel_mono ((ι'.app k).app K)).1 h) fun C u v hw => ?_
  obtain ⟨l, hl⟩ := FieldTheoryResults.DefectTriple.exists_fac_mono ((ι'.app k).app K) u (by
    rw [range_app_eq_preimage h hq hn hg hg' hι hι']
    rintro Δ _ ⟨x, rfl⟩
    exact ⟨_, (ConcreteCategory.congr_hom (NatTrans.congr_app hw Δ) x).symm⟩)
  refine ⟨l, hl, (cancel_mono ((ι.app k).app K)).1 ?_⟩
  rw [← hw, ← hl, Category.assoc, Category.assoc]
  exact congrArg (l ≫ ·) (congrArg (fun f => (f.app k).app K) hF)

end Supplements

end
