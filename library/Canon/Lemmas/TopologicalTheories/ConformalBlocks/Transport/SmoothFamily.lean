/-
Smooth families of pointed curves over a space of parameters.
-/
import Canon.TopologicalTheories.ConformalBlocks.MarkedCurve

/-!
# Smooth families of pointed curves

A family of pointed curves over a real normed space is smooth when near every parameter and
point some holomorphic coordinates of the nearby curves, and near every marked or further point
the given coordinates, depend smoothly on parameter and point.  Over the real line these are the
smooth paths, and smooth paths in the parameters give smooth paths of curves.

## Main definitions

* `FarTopology.ConformalBlocks.PointedCurve.IsSmoothFamily`: the smooth families.
-/

noncomputable section

open scoped Topology Manifold ContDiff
open BordismB

namespace FarTopology.ConformalBlocks.PointedCurve

variable {S : MarkedSurface} {m : ℕ} {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- A function of parameter and point, smooth near `(p, x)`, which at each parameter near `p` is
a holomorphic coordinate near `x` of the curve of that parameter. -/
def IsParameterCoordinateAt (c : P → PointedCurve S m) (z : P → S.surface.carrier → ℂ) (p : P)
    (x : S.surface.carrier) : Prop :=
  ∃ U ∈ 𝓝 (p, x),
    ContMDiffOn (𝓘(ℝ, P).prod (𝓡 2)) 𝓘(ℝ, ℂ) ∞ (fun q : P × S.surface.carrier => z q.1 q.2) U ∧
      (∀ s, (c s).complexStructure.IsHolomorphicOn (z s) {y | (s, y) ∈ U}) ∧
      Function.Bijective (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (z p) x)

/-- A smooth family of pointed curves over a space of parameters. -/
def IsSmoothFamily (c : P → PointedCurve S m) : Prop :=
  (∀ p x, ∃ z, IsParameterCoordinateAt c z p x) ∧
    ∀ p i, ∃ U ∈ 𝓝 (p, (c p).point i), (∀ q ∈ U, q.2 ∈ (c q.1).coordDomain i) ∧
      ContMDiffOn (𝓘(ℝ, P).prod (𝓡 2)) 𝓘(ℝ, ℂ) ∞
        (fun q : P × S.surface.carrier => (c q.1).coord i q.2) U

/-- Over the real line the smooth families are the smooth paths. -/
theorem isSmoothFamily_iff_isSmoothPath {c : ℝ → PointedCurve S m} :
    IsSmoothFamily c ↔ IsSmoothPath c :=
  Iff.rfl

/-- Smooth maps of parameters pull smooth families back to smooth families. -/
theorem IsSmoothFamily.comp {c : P → PointedCurve S m} (hc : IsSmoothFamily c) {γ : Q → P}
    (hγ : ContDiff ℝ ∞ γ) : IsSmoothFamily fun q => c (γ q) := by
  have hmap : ContMDiff (𝓘(ℝ, Q).prod (𝓡 2)) (𝓘(ℝ, P).prod (𝓡 2)) ∞
      (fun w : Q × S.surface.carrier => (γ w.1, w.2)) :=
    (hγ.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  refine ⟨fun q x => ?_, fun q i => ?_⟩
  · obtain ⟨z, U, hU, hs, hh, hb⟩ := hc.1 (γ q) x
    exact ⟨fun s => z (γ s), (fun w : Q × S.surface.carrier => (γ w.1, w.2)) ⁻¹' U,
      hmap.continuous.continuousAt.preimage_mem_nhds hU,
      hs.comp hmap.contMDiffOn fun w hw => hw, fun s => hh (γ s), hb⟩
  · obtain ⟨U, hU, hd, hs⟩ := hc.2 (γ q) i
    exact ⟨(fun w : Q × S.surface.carrier => (γ w.1, w.2)) ⁻¹' U,
      hmap.continuous.continuousAt.preimage_mem_nhds hU, fun w hw => hd _ hw,
      hs.comp hmap.contMDiffOn fun w hw => hw⟩

/-- A smooth path of parameters gives a smooth path of curves. -/
theorem IsSmoothFamily.isSmoothPath_comp {c : P → PointedCurve S m} (hc : IsSmoothFamily c)
    {γ : ℝ → P} (hγ : ContDiff ℝ ∞ γ) : IsSmoothPath fun t => c (γ t) :=
  isSmoothFamily_iff_isSmoothPath.1 (hc.comp hγ)

end FarTopology.ConformalBlocks.PointedCurve

end
