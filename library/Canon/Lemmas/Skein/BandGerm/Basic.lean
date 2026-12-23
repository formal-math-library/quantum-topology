/-
Band germs: isotopy of framed links from conditions along the core curves only.
-/
import Canon.Lemmas.Skein.SubBand
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# Band germs: basic lemmas

A family of bands in a manifold `M` is determined up to isotopy by its behaviour along the core
curves.  A *band germ* (`Skein.IsBandGerm`) is a family of smooth maps `b i : ℝ × ℝ → M`, of
period `1` in the first variable, whose core curves `s ↦ b i (s, 0)` are embedded, pairwise
disjoint closed curves in the interior of `M` and whose differential is injective at the points
of the cores; nothing is asked away from the cores.

## Main results

The proofs read the maps in charts of `M`: injectivity of the differential is an open condition
and gives local injectivity, uniformly in the parameter, and a compactness argument
(`NormalBand.exists_pos_forall_injOn_shift`) turns this into the uniform width.
-/

open Set Filter Topology
open scoped Manifold ContDiff

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- Read in a chart of the target, a smooth map from a normed space is smooth on the preimage of
the domain of the chart. -/
theorem contDiffOn_extChartAt_comp {f : E' → M} (hf : ContMDiff 𝓘(ℝ, E') I ∞ f) (y : M) :
    ContDiffOn ℝ ∞ (extChartAt I y ∘ f) (f ⁻¹' (extChartAt I y).source) := by
  rw [← contMDiffOn_iff_contDiffOn]
  have h1 : ContMDiffOn I 𝓘(ℝ, E) ∞ (extChartAt I y) (chartAt H y).source :=
    contMDiffOn_extChartAt
  rw [extChartAt_source]
  exact h1.comp hf.contMDiffOn (fun x hx => hx)

omit [IsManifold I ∞ M] in
/-- The preimage of the domain of a chart under a continuous map is open. -/
theorem isOpen_preimage_extChartAt_source {X : Type*} [TopologicalSpace X] {f : X → M}
    (hf : Continuous f) (y : M) : IsOpen (f ⁻¹' (extChartAt I y).source) :=
  (isOpen_extChartAt_source (I := I) y).preimage hf

/-- The differential of a smooth map from a normed space into a manifold is injective at a point
exactly when the derivative of the map read in a chart of the target is. -/
theorem injective_mfderiv_iff_fderiv_extChartAt_comp {f : E' → M}
    (hf : ContMDiff 𝓘(ℝ, E') I ∞ f) (y : M) {p : E'} (hp : f p ∈ (extChartAt I y).source) :
    Function.Injective (mfderiv 𝓘(ℝ, E') I f p) ↔
      Function.Injective (fderiv ℝ (extChartAt I y ∘ f) p) := by
  have hfd : MDifferentiableAt 𝓘(ℝ, E') I f p := (hf.mdifferentiable (by simp)) p
  have hcd : MDifferentiableAt I 𝓘(ℝ, E) (extChartAt I y) (f p) :=
    mdifferentiableAt_extChartAt (by rwa [extChartAt_source] at hp)
  have hcomp := mfderiv_comp p hcd hfd
  rw [mfderiv_eq_fderiv] at hcomp
  rw [hcomp]
  have hinv := isInvertible_mfderiv_extChartAt (I := I) hp
  constructor
  · intro h
    exact hinv.injective.comp h
  · intro h
    exact Function.Injective.of_comp h

variable {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]

/-! ### Band germs -/

omit [IsManifold I ∞ M] [TopologicalSpace M] [ChartedSpace H M] in
/-- A map of the strip with period `1` in the first variable has the same values at parameters
whose first coordinates differ by an integer. -/
theorem apply_add_int_of_periodic {f : ℝ × ℝ → M} (hper : ∀ s t, f (s + 1, t) = f (s, t))
    (k : ℤ) (s t : ℝ) : f (s + k, t) = f (s, t) := by
  have h : Function.Periodic (fun s : ℝ => f (s, t)) 1 := fun s => hper s t
  have := (h.int_mul k) s
  simpa using this

end Skein
