import Canon.Lemmas.Links2.Proofs.StatedTangle.ClassEquiv
import Canon.Lemmas.Links2.Proofs.StatedTangle.CoreBands
import Canon.Lemmas.Links3.Proofs.Skein.Tangles.Represents

/-!
# Thickenings and bands along framed curves

`Published3.Links.Tangles.Represents` says that a thickening of a tangle of framed curves is
isotopic to a tangle of bands, `Published2.Links.StatedTangle.Represents` that up to isotopy the
bands run along the framed curves.  The two relations agree.

## Main result

* `Published3.Links.Tangles.represents_iff`
-/

open Set
open scoped Manifold ContDiff

namespace Published3.Links.Tangles

open Published2.Links.StatedTangle (IsBandsOf follows_of_smul)
open Skein.KRel Skein.MarkedBridge

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {α : Canon.Skein.StatedTangle F}
  {T : Skein.StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary F) ℤˣ}

/-- The bands of a thickening run along the framed curves. -/
theorem IsThickening.isBandsOf (h : IsThickening α T) : IsBandsOf α T := by
  obtain ⟨c, a, hp, hT, hal⟩ := h
  have hsmul : ∀ (L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ) (κ : ℝ),
      L (0, κ) = κ • L (0, 1) := fun L κ => by rw [← map_smul]; simp
  refine ⟨c, a, hp, hT, fun i t => ?_, fun j t ht => ?_⟩
  · obtain ⟨κ, hκ, e⟩ := hal.loop i t
    exact follows_of_smul hκ (hal.loop_core i t).symm
      ((congrArg Canon.Skein.FramedPoint.vector e).symm.trans (hsmul _ κ))
      (linearIndependent_pair_of_injective (hp.1.1.2.2.1 i t 0 (by simp)) (by simp))
  · obtain ⟨κ, hκ, e⟩ := hal.arc j t ht
    exact follows_of_smul hκ (hal.arc_core j ht).symm
      ((congrArg Canon.Skein.FramedPoint.vector e).symm.trans (hsmul _ κ))
      (linearIndependent_pair_of_injective
        (hp.1.2.2.1 j (t, 0) ⟨ht, by norm_num, zero_le_one⟩) (by simp))

/-- **The two relations of framed curves and bands agree.** -/
theorem represents_iff [T2Space F] (o : Canon.ManifoldOrientation (𝓡∂ 2) F) :
    Represents α T ↔ Published2.Links.StatedTangle.Represents α T := by
  constructor
  · rintro ⟨T', h, e⟩
    exact h.isBandsOf.represents.of_isotopic (.refl _)
      (isotopicB_equivalence.eqvGen_iff.1 (Quot.eqvGen_exact e))
  · intro h
    obtain ⟨T', h'⟩ := exists_isThickening α
    exact ⟨T', h', Quot.sound ((h'.isBandsOf.represents.isIsotopic_iff o h).1 (.refl _))⟩

end Published3.Links.Tangles
