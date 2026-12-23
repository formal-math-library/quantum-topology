import Canon.Other.Proofs.HigherCategory.Bordism.Point
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.EssentiallyConstant
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.GammaSegalFramed
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.NormalCellAdjoints
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.PointAdjoints
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.SegalSquare
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Completion.DualsFromImages

/-!
# Full dualisability in completions of framed bordisms

Framed bordisms form a symmetric monoidal `n`-fold Segal space under disjoint union and, the images
of their objects and cells having adjoints in injectively fibrant targets, every object of a
completion of them is fully dualisable.

## Main results

* `Canon.isSymmetricMonoidalNFoldSegalSpace_pBordFr`
* `Canon.GammaSpace.IsCompletion.isFullyDualizable_pBordFr`
-/

open CategoryTheory

namespace Canon

/-- Framed bordisms form a symmetric monoidal `n`-fold Segal space. -/
theorem isSymmetricMonoidalNFoldSegalSpace_pBordFr (n : ℕ) :
    (PBordFr n).IsSymmetricMonoidalNFoldSegalSpace :=
  ⟨fun m ↦ ⟨⟨fun k ↦ kanComplex_pBordFr (SegalGamma.mk m, k),
      fun i k ↦ isSegalSpace_direction_pBordFr m i k⟩,
      fun i k hk ↦ isWeakEquivalence_toZeroAbove_pBordFr m i k hk⟩,
    isWeakEquivalence_segalMap_pBordFr⟩

/-- Every object of a completion of framed bordisms is fully dualisable. -/
theorem GammaSpace.IsCompletion.isFullyDualizable_pBordFr {n : ℕ} {B : GammaSpace.{0} (n + 1)}
    {η : PBordFr (n + 1) ⟶ B} (hη : GammaSpace.IsCompletion η) (x : B.Object) :
    B.IsFullyDualizable x :=
  hη.isFullyDualizable_of_images (isSymmetricMonoidalNFoldSegalSpace_pBordFr (n + 1))
    (fun _ φ _ hd x ↦ Bordism.hasAdjointsAt_map_deloop_pBordFr hd
      (Functor.whiskerLeft _ (Functor.whiskerLeft _ (Functor.whiskerLeft _ φ))) x)
    (fun _ Φ hR _ hk hkn c ↦ Bordism.hasAdjointsAt_map_pBordFr hk hkn hR Φ c) x

end Canon
