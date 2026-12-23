import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.CutGraph
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Sides
import Canon.Other.Proofs.Manifold.ProductOrientation
import Canon.Other.Proofs.Manifold.StandardOrientation

/-!
# Settings of layered links

A closed connected oriented surface in space with a collar, a side, a cut system bounding discs in
that side and a dual one bounding discs outside it. Layered links of words on the surface are read
along the collar, and a word presents a side in a three-manifold relative to the two systems.

## Main definitions

* `LayeredSetting g`: the data, for systems of `g` curves;
* `LayeredSetting.Presents`: `PresentsSplitting` relative to its systems.

## Main results

* `LayeredSetting.boundsDiscBelow_low`, `LayeredSetting.boundsDiscAbove_high`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

/-- A surface in space with a collar, its lower side, and dual maximal cut systems of `g` curves,
the lower one bounding disjoint discs in that side and the upper one outside it. -/
structure LayeredSetting (g : ℕ) where
  /-- The surface. -/
  surface : ClosedOrientedManifold 2
  connectedSpace : ConnectedSpace surface.carrier
  /-- Its collar in space. -/
  collar : LayerCollar surface.carrier
  preservesOrientation : IsOrientationPreserving
    (surface.orientation.prod ManifoldOrientation.real) (standardOrientation 3) collar.toFun
  /-- The lower side. -/
  lowSide : Set (EuclideanSpace ℝ (Fin 3))
  isSideCollar : IsSideCollar collar.toFun lowSide
  /-- The lower system. -/
  low : CutVertex g surface.carrier
  /-- The upper system. -/
  high : CutVertex g surface.carrier
  boundDisjointDiscsIn_low : BoundDisjointDiscsIn lowSide
    fun i => (fun p => collar.toFun (p, 0)) '' (low.curve i).range
  boundDisjointDiscsIn_high : BoundDisjointDiscsIn (closure lowSide)ᶜ
    fun i => (fun p => collar.toFun (p, 0)) '' (high.curve i).range
  meetsOnce : ∀ i, (low.curve i).MeetsOnce (high.curve i)
  disjoint : ∀ i j, i ≠ j → Disjoint (low.curve i).range (high.curve j).range

namespace LayeredSetting

variable {g : ℕ} (s : LayeredSetting g)

/-- The word presents the side `U`. -/
def Presents (w : List (SignedBand s.surface.carrier)) {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] [IsManifold (𝓡 3) ∞ X]
    (oX : ManifoldOrientation (𝓡 3) X) (U : Set X) : Prop :=
  PresentsSplitting s.surface.orientation s.low.curve s.high.curve w oX U

/-- The lower curves bound discs in the lower side. -/
theorem boundsDiscIn_low (i : Fin g) :
    BoundsSmoothDiscIn s.lowSide ((fun p => s.collar.toFun (p, 0)) '' (s.low.curve i).range) :=
  s.boundDisjointDiscsIn_low.boundsDiscIn i

/-- The upper curves bound discs outside the lower side. -/
theorem boundsDiscIn_high (i : Fin g) :
    BoundsSmoothDiscIn (closure s.lowSide)ᶜ ((fun p => s.collar.toFun (p, 0)) '' (s.high.curve i).range) :=
  s.boundDisjointDiscsIn_high.boundsDiscIn i

/-- A curve bounding a disc in the lower side bounds one below the collar. -/
theorem boundsDiscBelow_of_boundsDiscIn {γ : SimpleClosedCurve (𝓡 2) s.surface.carrier}
    (h : BoundsSmoothDiscIn s.lowSide ((fun p => s.collar.toFun (p, 0)) '' γ.range)) :
    s.collar.BoundsDiscBelow γ := by
  obtain ⟨d, hd, himm, hinj, hrim, hin⟩ := h
  refine ⟨d, contMDiff_iff_contDiff.1 hd, fun z hz => ?_, hinj, hrim, ?_⟩
  · have h := himm z hz
    rwa [show differential 𝓘(ℝ, ℂ) (𝓡 3) d z = fderiv ℝ d z from mfderiv_eq_fderiv] at h
  · rw [disjoint_left]
    rintro x hx ⟨⟨p, t⟩, ⟨-, ht⟩, rfl⟩
    exact not_lt.2 ht ((s.isSideCollar.mem_iff p t).1 (hin hx))

/-- The lower curves bound discs below the collar. -/
theorem boundsDiscBelow_low (i : Fin g) : s.collar.BoundsDiscBelow (s.low.curve i) :=
  s.boundsDiscBelow_of_boundsDiscIn (s.boundsDiscIn_low i)

/-- The upper curves bound discs above the collar. -/
theorem boundsDiscAbove_high (i : Fin g) : s.collar.BoundsDiscAbove (s.high.curve i) := by
  obtain ⟨d, hd, himm, hinj, hrim, hin⟩ := s.boundsDiscIn_high i
  refine ⟨d, contMDiff_iff_contDiff.1 hd, fun z hz => ?_, hinj, hrim, ?_⟩
  · have h := himm z hz
    rwa [show differential 𝓘(ℝ, ℂ) (𝓡 3) d z = fderiv ℝ d z from mfderiv_eq_fderiv] at h
  · rw [disjoint_left]
    rintro x hx ⟨⟨p, t⟩, ⟨-, ht⟩, rfl⟩
    refine hin hx ?_
    rcases (mem_Iic.1 ht).lt_or_eq with h | h
    · exact subset_closure ((s.isSideCollar.mem_iff p t).2 h)
    · exact frontier_subset_closure (s.isSideCollar.frontier_eq.symm ▸ ⟨(p, t), ⟨trivial, h⟩, rfl⟩)

end LayeredSetting

end Canon
