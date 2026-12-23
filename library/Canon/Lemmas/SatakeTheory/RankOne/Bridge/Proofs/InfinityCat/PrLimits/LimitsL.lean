import Canon.Bridge.Proofs.InfinityCat.PrLimits.LimitTransfer
import Canon.Bridge.Proofs.InfinityCat.PrLimits.Products
import Canon.Lemmas.SatakeTheory.RankOne.Bridge.Proofs.InfinityCat.PrLimits.PullbackL

/-!
# Limits in `PrL`

`PrL` has all small limits and its inclusion in large infinity-categories preserves them: products
and pullbacks do (Lurie, *Higher topos theory*, Proposition 5.5.3.13).

## Main results

* `InfinityCat.nonempty_diagramLimit_prL`, `InfinityCat.preservesSmallLimits_prL_inclusion`.
-/

universe w

open CategoryTheory SSet Simplicial SimplicialCategory Opposite Limits

namespace SatakeTheory.RankOne.InfinityCat

open _root_.InfinityCat

/-- **The inclusion of `PrL` in infinity-categories preserves pullbacks.** -/
theorem hasPreservedColimit_prL_inclusion_op_span
    (σ : pushout intervalZero.{w + 2} intervalZero.{w + 2} ⟶ InfinityCat.PrL.{w, w + 1}.op) :
    HasPreservedColimit (opFunctor.map PrL.inclusion) σ :=
  hasPreservedColimit_op_mapOfEnriched PresentableObj.forget.{w, w + 1}
    (PresentableObj.hasPreservedColimit_span_op _)

/-- **`PrL` has all small limits.** -/
theorem nonempty_diagramLimit_prL (K : SSet.{w + 2}) (hK : ∀ n, Small.{w} (K.obj n))
    (p : K ⟶ InfinityCat.PrL.{w, w + 1}) : Nonempty (DiagramLimit p) := by
  have : Quasicategory InfinityCat.PrL.{w, w + 1} := quasicategory_prL
  exact nonempty_diagramLimit_of_hasPreservedColimit_op
    hasPreservedColimit_prL_inclusion_op_coproduct
    hasPreservedColimit_prL_inclusion_op_span K hK p

/-- **The inclusion of `PrL` in large infinity-categories preserves small limits.** -/
theorem preservesSmallLimits_prL_inclusion :
    InfinityCat.PreservesSmallLimits.{w} PrL.inclusion.{w, w + 1} := by
  have : Quasicategory InfinityCat.PrL.{w, w + 1} := quasicategory_prL
  have : Quasicategory CatInfty.{w + 1} := quasicategory_catInfty
  exact preservesSmallLimits_of_hasPreservedColimit_op
    hasPreservedColimit_prL_inclusion_op_coproduct
    hasPreservedColimit_prL_inclusion_op_span

end SatakeTheory.RankOne.InfinityCat
