import Canon.Lemmas.HigherCat.Proofs.MoritaGammaMonoidal
import Canon.Lemmas.Supplements.PresentableMorita.Basic

/-!
# The Morita category of the algebras without points is symmetric monoidal

The target of the functor that forgets the points is the Morita category of `q`, for which this is
known.

## Main results

* `Supplements.PointedMorita.isMoritaGamma_target`: the target is the Morita category of `q`.
* `Supplements.PointedMorita.isSymmetricMonoidalComplete_target`: it is a symmetric monoidal
  (∞,n+1)-category.
-/

universe u

open HigherCat InfinityCat

namespace Supplements.PointedMorita

variable {V W : SSet.{u}} {q : V ⟶ NFin.{u}} {w : W ⟶ V} {n : ℕ} (P : PointedMorita q w n)

/-- The Morita category of the algebras without points is that of `q`. -/
theorem isMoritaGamma_target (h : IsPointing q w) : IsMoritaGamma q n P.target :=
  ⟨h.isSymmetricMonoidal, h.hasGoodRelativeTensorProducts, P.plain, P.targetCompletion,
    ⟨P.plainι, P.isEmbedding_plainι⟩, P.isCompletion_target⟩

/-- The Morita category of the algebras without points is a symmetric monoidal
(∞,n+1)-category. -/
theorem isSymmetricMonoidalComplete_target (h : IsPointing q w) (hn : 1 ≤ n) :
    IsSymmetricMonoidalComplete P.target :=
  (P.isMoritaGamma_target h).isSymmetricMonoidalComplete hn

end Supplements.PointedMorita
