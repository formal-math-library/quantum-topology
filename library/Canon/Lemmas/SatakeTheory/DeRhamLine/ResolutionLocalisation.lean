import Canon.Lemmas.FurtherTheory.DeRhamLine.LocalisationCoCartesian
import Canon.Lemmas.SatakeTheory.DeRhamLine.ResolutionTensor
import Canon.Lemmas.SatakeTheory.GroundLinear.UniversalEdges

/-!
# Complexes with an action and localisations of connections

The modules with connection of complexes with an action, followed by a localisation of the tuples of
connections, are a symmetric monoidal functor.

## Main results

* `SatakeTheory.ActionTuple.isSymMonFunctor_resolution`
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat DerivedGeometry

noncomputable section

namespace SatakeTheory.ActionTuple

variable {k : Type u} [Field k] {A : Type u} [Ring A] [Algebra k A] {R : CommDGAlgCat.{u} k}
  {δ : DGDerivation R} {t : R.obj.carrier} (ht : DGDerivation.IsCoordinate δ t) {x y : A}
  (hxy : y * x = x * y + 1)

/-- The modules with connection of a tuple have its positions. -/
theorem resolution_comp_positions :
    resolution ht hxy ⋙ ConnectionTuples.positions δ = toFinPtd k A :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ F =>
    ((isConeMap_resolution ht hxy F).indexHom.trans ((extension_map_indexHom δ F).trans
      (toComplexes_map_indexHom F))).trans ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- **Localisations of connections are symmetric monoidal on complexes with an action.** -/
theorem isSymMonFunctor_resolution {Q : SSet.{u + 1}} {q : Q ⟶ NFin.{u + 1}}
    (hq : IsCoCartesianFibration q) {Λ : nerve (ConnectionTuples δ) ⟶ Q}
    (hΛq : Λ ≫ q = ConnectionTuples.toNFin δ)
    (hΛ : InfinityCat.IsLocalization Λ (ConnectionTuples.quasiIsos δ)) :
    IsSymMonFunctor (toNFin k A) q (nerveMap (resolution ht hxy) ≫ Λ) := by
  refine ⟨?_, fun e he => ?_⟩
  · rw [Category.assoc, hΛq]
    refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun X => ?_)
    exact congrArg (fun G : ActionTuple k A ⥤ FinPtd.{u + 1} =>
      (show ComposableArrows _ _ from X) ⋙ G) (resolution_comp_positions ht hxy)
  · obtain ⟨X, Y, φ, rfl⟩ := ComposableArrows.mk₁_surjective e
    have h := FurtherTheory.DeRhamLine.isCoCartesianEdge_app_of_isLocalization hq hΛq hΛ
      ((resolution ht hxy).map φ)
        ((isUniversalMap_of_isCoCartesianEdge φ he).isStronglyCocartesian_resolution ht hxy)
    have e : (nerveMap (resolution ht hxy)).app (op ⦋1⦌) (ComposableArrows.mk₁ φ) =
        ComposableArrows.mk₁ ((resolution ht hxy).map φ) :=
      ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact (congrArg (fun e => IsCoCartesianEdge q (Λ.app _ e)) e).mpr h

end SatakeTheory.ActionTuple
