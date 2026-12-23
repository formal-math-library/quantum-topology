import Canon.Other.Proofs.Lemmas.Manifold.LocalDiffeomorph
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Straight segments in plane charts of a surface

A segment of a surface without boundary is a straight segment in an injective plane chart. Read
in another chart it is a smooth regular curve.

## Main definitions

* `Canon.ChartSegment`: the segments, with `point` and `carrier`;
* `Canon.ChartSegment.reading`: a segment read in a chart.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon

/-- An injective local diffeomorphism has a smooth inverse on its image. -/
theorem contMDiffOn_invFun_of_isLocalDiffeomorph
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [Nonempty M]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
    {f : M → N} (hf : IsLocalDiffeomorph I J ∞ f) (hinj : Injective f) :
    ContMDiffOn J I ∞ (invFun f) (range f) := by
  rintro _ ⟨x, rfl⟩
  refine ((hf x).localInverse_contMDiffAt.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [(hf x).localInverse_eventuallyEq_right] with y hy
  exact hinj ((invFun_eq (f := f) ⟨_, hy⟩).trans hy.symm)

/-- A straight segment in an injective plane chart of a surface. -/
structure ChartSegment (X : Type*) [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] where
  /-- The chart. -/
  chart : ℝ × ℝ → X
  isLocalDiffeomorph : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ chart
  injective_chart : Injective chart
  /-- The start. -/
  start : ℝ × ℝ
  /-- The vector from the start to the end. -/
  dir : ℝ × ℝ
  dir_ne_zero : dir ≠ 0

namespace ChartSegment

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  (s : ChartSegment X)

/-- The line through a segment, the segment being the part of the parameters in `[0, 1]`. -/
def point (t : ℝ) : X := s.chart (s.start + t • s.dir)

/-- The points of a segment. -/
def carrier : Set X := s.point '' Icc 0 1

theorem contMDiff_point : ContMDiff 𝓘(ℝ) (𝓡 2) ∞ s.point :=
  s.isLocalDiffeomorph.contMDiff.comp
    (contDiff_const.add (contDiff_id.smul contDiff_const)).contMDiff

theorem injective_point : Injective s.point := fun _ _ h =>
  smul_left_injective ℝ s.dir_ne_zero (add_left_cancel (s.injective_chart h))

theorem isCompact_carrier : IsCompact s.carrier :=
  isCompact_Icc.image s.contMDiff_point.continuous

theorem isClosed_carrier [T2Space X] : IsClosed s.carrier := s.isCompact_carrier.isClosed

variable {w : ℝ × ℝ → X}

/-- The segment read in the chart `w`, meaningful where it lies in the image of `w`. -/
def reading (w : ℝ × ℝ → X) (t : ℝ) : ℝ × ℝ := invFun w (s.point t)

theorem apply_reading {t : ℝ} (ht : s.point t ∈ range w) : w (s.reading w t) = s.point t :=
  invFun_eq ht

theorem reading_eq_of_apply_eq (hinj : Injective w) {t : ℝ} {q : ℝ × ℝ} (h : w q = s.point t) :
    s.reading w t = q := by
  rw [reading, ← h, leftInverse_invFun hinj q]

variable (hw : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ w) (hinj : Injective w)

include hw in
theorem isOpen_domain : IsOpen (s.point ⁻¹' range w) :=
  hw.isOpen_range.preimage s.contMDiff_point.continuous

include hw hinj in
theorem contDiffOn_reading : ContDiffOn ℝ ∞ (s.reading w) (s.point ⁻¹' range w) :=
  ((contMDiffOn_invFun_of_isLocalDiffeomorph hw hinj).comp s.contMDiff_point.contMDiffOn
    subset_rfl).contDiffOn

include hw hinj in
/-- The reading is regular. -/
theorem deriv_reading_ne_zero {t : ℝ} (ht : s.point t ∈ range w) :
    deriv (s.reading w) t ≠ 0 := by
  intro h
  set T := s.point ⁻¹' range w
  have hT : IsOpen T := s.isOpen_domain hw
  have hd : HasDerivAt (s.reading w) 0 t := h ▸ (((s.contDiffOn_reading hw hinj).contDiffAt
    (hT.mem_nhds ht)).differentiableAt (by simp)).hasDerivAt
  have hline : HasDerivAt (fun r : ℝ => s.start + r • s.dir) s.dir t := by
    simpa using ((hasDerivAt_id t).smul_const s.dir).const_add s.start
  -- read back in the chart of the segment, the line would stand still
  have hR : DifferentiableAt ℝ (invFun s.chart ∘ w) (s.reading w t) := by
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (invFun s.chart ∘ w) (s.reading w t) := by
      refine ContMDiffAt.comp _ ?_ (hw.contMDiff _)
      rw [s.apply_reading ht]
      exact (contMDiffOn_invFun_of_isLocalDiffeomorph s.isLocalDiffeomorph
        s.injective_chart).contMDiffAt (s.isLocalDiffeomorph.isOpen_range.mem_nhds ⟨_, rfl⟩)
    exact h1.contDiffAt.differentiableAt (by simp)
  have h0 : HasDerivAt ((invFun s.chart ∘ w) ∘ s.reading w) 0 t := by
    simpa using hR.hasFDerivAt.comp_hasDerivAt t hd
  refine s.dir_ne_zero ((hline.congr_of_eventuallyEq ?_).unique h0)
  filter_upwards [hT.mem_nhds ht] with r hr
  show invFun s.chart (w (s.reading w r)) = _
  rw [s.apply_reading hr]
  exact leftInverse_invFun s.injective_chart _

end ChartSegment

end Canon
