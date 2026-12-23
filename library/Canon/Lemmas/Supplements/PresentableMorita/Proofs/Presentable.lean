import Canon.Lemmas.InfinityCat.PrLTensor.Proofs.Members
import Canon.Lemmas.Supplements.PresentableMorita.Presentable

/-!
# The model of presentable infinity-categories

There is a symmetric monoidal infinity-category of presentable infinity-categories in the universe
of their objects, and it has good relative tensor products.

## Main results

* `Supplements.nonempty_prLModel`
* `Supplements.PrLModel.hasGoodRelativeTensorProducts`
-/

open CategoryTheory InfinityCat

namespace Supplements

/-- **There are few presentable infinity-categories.** -/
theorem nonempty_prLModel : Nonempty PrLModel :=
  let ⟨V, q, e, hq, he, h⟩ := exists_prLTensor_model.{0}
  ⟨⟨V, q, e, hq, he, h⟩⟩

/-- **Relative tensor products of presentable infinity-categories are good**: geometric realisations
of them exist, and the tensor product preserves them. -/
theorem PrLModel.hasGoodRelativeTensorProducts (S : PrLModel) {D : SSet.{1}} {r : D ⟶ NDelta.{1} 1}
    (hr : IsDeltaOfSymmetric S.proj r) : HasGoodRelativeTensorProducts r :=
  hasGoodRelativeTensorProducts_of_prLTensor S.isSymmetricMonoidal.isCoCartesianFibration
    S.isEquivalence S.comp_proj hr

end Supplements
