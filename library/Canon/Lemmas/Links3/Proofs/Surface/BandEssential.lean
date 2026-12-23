import Canon.Bridge.Proofs.Waldhausen.Basic
import Canon.Lemmas.Links3.Proofs.Surface.NontrivialCurve
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Curves.EdgeSurface

/-!
# Essential bands and essential curves

A band of a regular level `h = 0` of a three-manifold is called essential when its core curve is not
null-homotopic in the level.  `Surface.IsEssentialCurve` asks that a curve bound neither a disc nor
a once-punctured disc.  The two agree when the level is compact, as it is for a splitting of a
closed three-manifold; in general the official notion excludes also the curves around a puncture.

## Main results

* `Published3.Links.Band.isEssentialCurve_iff`: on every regular level.
* `Published3.Links.Band.isEssential_iff`: on a compact regular level.
-/

open Set Metric
open scoped Manifold ContDiff

namespace Published3.Links.Band

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {h : N → ℝ}

/-- The core of a band is an embedded circle of the level. -/
theorem isEmbedding_loop [T2Space N] (a : WaldhausenSphere.Band h) :
    Topology.IsEmbedding a.loop :=
  (a.loop.continuous.isClosedEmbedding fun z w hzw =>
    Circle.ext (a.injOn (WaldhausenSphere.Band.norm_mem (Circle.norm_coe z))
      (WaldhausenSphere.Band.norm_mem (Circle.norm_coe w)) (congrArg Subtype.val hzw))).isEmbedding

/-- A band is essential exactly when its core is a simple closed curve of the level that is not
null-homotopic. -/
theorem isNontrivialSimpleClosedCurve_iff [T2Space N] (a : WaldhausenSphere.Band h) :
    Canon.IsNontrivialSimpleClosedCurve (range a.loop) ↔ a.IsEssential := by
  refine ⟨fun hC => ?_, fun ha => ⟨a.loop, isEmbedding_loop a, rfl, ha⟩⟩
  obtain ⟨-, hC⟩ := (NontrivialCurve.isNontrivialSimpleClosedCurve_iff _).1 hC
  exact fun ha => hC ⟨a.loop, isEmbedding_loop a, rfl, ha⟩

variable [IsManifold (𝓡 3) ∞ N] [T2Space N]

/-- **Essential curves of a regular level**: the core of a band is an essential curve of the level
exactly when the band is essential and its core does not go around a puncture. -/
theorem isEssentialCurve_iff (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0) (a : WaldhausenSphere.Band h) :
    Surface.IsEssentialCurve (range a.loop) ↔
      a.IsEssential ∧ ¬ Surface.IsPeripheralLoop (range a.loop) := by
  obtain ⟨_, -⟩ := Canon.Sutured.exists_isSurfaceIn_zeros hh hreg
  rw [NontrivialCurve.isEssentialCurve_iff, isNontrivialSimpleClosedCurve_iff]

/-- **Essential bands** of a compact regular level are those whose core is an essential curve of the
level. -/
theorem isEssential_iff (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0) (hc : IsCompact {x | h x = 0})
    (a : WaldhausenSphere.Band h) : a.IsEssential ↔ Surface.IsEssentialCurve (range a.loop) := by
  have : CompactSpace {x // h x = 0} := isCompact_iff_compactSpace.1 hc
  rw [isEssentialCurve_iff hh hreg,
    and_iff_left (Surface.not_isPeripheralLoop_of_compactSpace (range a.loop))]

end Published3.Links.Band
