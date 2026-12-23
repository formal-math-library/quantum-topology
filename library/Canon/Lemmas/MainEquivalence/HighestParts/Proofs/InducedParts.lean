import Canon.Lemmas.MainEquivalence.HighestParts.PoleEquations
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.SupportCovers

/-!
# Crystals on induced bundles of one degree

A crystal on pairs of bundles of a group gives crystals on pairs of bundles of a subgroup that are
zero except in one degree.

## Main definition and result

* `SatakeTheory.OneLabel.IsInducedPart`: one crystal is such a part of another.
* `SatakeTheory.OneLabel.exists_inducedPart`: all crystals have such parts, by a functor.
-/

noncomputable section

universe u

open CategoryTheory HopfAlgebra DerivedGeometry
open DerivedGeometry.ClassicalPrestack (restrictPointsι)
open LanglandsTheory.Kashiwara (avoiding)

namespace SatakeTheory.OneLabel

variable {k H L : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H] [CommRing L]
  [HopfAlgebra k L] {x : L} (hx : IsGroupLikeElem k x) (d : ℤ) (π : H →ₐc[k] L)

/-- `D` is the crystal that `A` gives on induced bundles of degree `d`, and zero on all others. -/
structure IsInducedPart (A : Crystals (loopPrestack k H (Fin 2)))
    (D : Crystals (loopPrestack k L (Fin 2))) : Prop where
  zeroOver : ZeroOver (avoiding _ {P | LoopChain.hasDegree x d (1 : Fin 2) 0 P}) D
  nonempty_iso : Nonempty
    ((crystalPullback (restrictPointsι _ _ (LoopChain.hasDegree.map hx))).obj D ≅
      (crystalPullback (induceDegree hx d π (1 : Fin 2) 0)).obj A)

/-- The crystals on induced bundles of one degree extend by zero to all bundles, by a functor. -/
theorem exists_inducedPart : ∃ Θ : Crystals (loopPrestack k H (Fin 2)) ⥤
    Crystals (loopPrestack k L (Fin 2)),
      (∀ A, ZeroOver (avoiding _ {P | LoopChain.hasDegree x d (1 : Fin 2) 0 P}) (Θ.obj A)) ∧
      Nonempty (Θ ⋙ crystalPullback (restrictPointsι _ _ (LoopChain.hasDegree.map hx)) ≅
        crystalPullback (induceDegree hx d π (1 : Fin 2) 0)) := by
  have h := isLocusCover_restrictPointsι (LoopChain.hasDegree.map hx)
    (cutOut_hasDegree hx d (1 : Fin 2) 0)
  let Z : ObjectProperty (Crystals (loopPrestack k L (Fin 2))) :=
    ZeroOver (avoiding _ {P | LoopChain.hasDegree x d (1 : Fin 2) 0 P})
  let F := Z.ι ⋙ crystalPullback (restrictPointsι _ (LoopChain.hasDegree x d (1 : Fin 2) 0)
    (LoopChain.hasDegree.map hx))
  have : F.IsEquivalence :=
    { faithful := ⟨fun {M N} _ _ e =>
        Z.hom_ext ((h.bijective_crystalPullback_map M.property N.obj).1 e)⟩
      full := ⟨fun {M N} f => by
        obtain ⟨g, hg⟩ := (h.bijective_crystalPullback_map M.property N.obj).2 f
        exact ⟨Z.homMk g, hg⟩⟩
      essSurj := ⟨fun K => by
        obtain ⟨M, hM, e⟩ := h.exists_crystalPullback_iso K
        exact ⟨⟨M, hM⟩, e⟩⟩ }
  exact ⟨crystalPullback (induceDegree hx d π (1 : Fin 2) 0) ⋙ F.inv ⋙ Z.ι,
    fun A => (F.inv.obj _).property,
    ⟨Functor.isoWhiskerLeft (crystalPullback _) F.asEquivalence.counitIso ≪≫
      Functor.rightUnitor _⟩⟩

end SatakeTheory.OneLabel
