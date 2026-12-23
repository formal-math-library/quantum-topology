/-
A smooth multicurve of an oriented surface is a multicurve: none of its curves bounds a disc.
-/
import Canon.Lemmas.Surface.NormalCurveNull
import Canon.Lemmas.Surface.NormalCurve.CurveSystem
import Canon.Lemmas.Surface.SmoothCurveTopology
import Canon.Lemmas.Surface.Curve

/-!
# Smooth multicurves are multicurves

A smooth multicurve is a finite union of disjoint smooth simple closed curves none of which
bounds a smooth disc; a multicurve is a finite union of disjoint simple closed curves none of
which bounds a disc, the disc being any topological embedding of the closed unit disc.  On an
oriented surface the first are among the second: a closed curve running on the boundary of an
embedded disc is freely homotopic to a constant curve, and no curve of a smooth multicurve is
(`Surface.IsCurveSystem.not_nullHomotopic`).

## Main statements

* `Surface.BoundsDisk.exists_loopHomotopic_const`: a closed curve on the boundary of an embedded
  disc is contracted in the disc.
* `Surface.IsSmoothMulticurve.isMulticurve`: a smooth multicurve of an oriented surface is a
  multicurve.
-/

open scoped Manifold ContDiff
open Set

namespace Surface

/-- A continuous closed curve which runs on a subset bounding a disc is freely homotopic to a
constant curve: it is contracted radially in the disc. -/
theorem BoundsDisk.exists_loopHomotopic_const {X : Type*} [TopologicalSpace X] {C : Set X}
    (hC : BoundsDisk C) {γ : ℝ → X} (hγ : Continuous γ) (hp : Function.Periodic γ 1)
    (hm : ∀ t, γ t ∈ C) : ∃ x : X, LoopHomotopic γ fun _ => x := by
  obtain ⟨f, hf, rfl⟩ := hC
  have hmem : ∀ t, γ t ∈ range f := fun t => image_subset_range _ _ (hm t)
  -- the curve read in the disc
  let g : ℝ → Metric.closedBall (0 : ℂ) 1 := fun t => hf.toHomeomorph.symm ⟨γ t, hmem t⟩
  have hg : Continuous g := hf.toHomeomorph.symm.continuous.comp (hγ.subtype_mk hmem)
  have hfg : ∀ t, f (g t) = γ t := fun t =>
    congrArg Subtype.val (hf.toHomeomorph.apply_symm_apply ⟨γ t, hmem t⟩)
  have hgp : ∀ t, g (t + 1) = g t := fun t => by
    have h1 : (⟨γ (t + 1), hmem (t + 1)⟩ : range f) = ⟨γ t, hmem t⟩ := Subtype.ext (hp t)
    show hf.toHomeomorph.symm ⟨γ (t + 1), hmem (t + 1)⟩ = hf.toHomeomorph.symm ⟨γ t, hmem t⟩
    rw [h1]
  -- the radial contraction, with the time clamped to the unit interval
  let r : ℝ → ℝ := fun u => 1 - max 0 (min u 1)
  have hr : Continuous r := by fun_prop
  have hr0 : ∀ u, 0 ≤ r u := fun u => by
    have : max 0 (min u 1) ≤ 1 := max_le zero_le_one (min_le_right _ _)
    simp only [r]
    linarith
  have hr1 : ∀ u, r u ≤ 1 := fun u => by
    have : 0 ≤ max 0 (min u 1) := le_max_left _ _
    simp only [r]
    linarith
  have hball : ∀ p : ℝ × ℝ, (r p.1 : ℂ) * (g p.2 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := fun p => by
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hr0 _)]
    have h1 : ‖(g p.2 : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 (g p.2).2
    nlinarith [hr0 p.1, hr1 p.1, norm_nonneg (g p.2 : ℂ)]
  refine ⟨f ⟨0, Metric.mem_closedBall_self zero_le_one⟩,
    fun p => f ⟨(r p.1 : ℂ) * (g p.2 : ℂ), hball p⟩, ?_, fun t => ?_, fun t => ?_, fun u t => ?_⟩
  · refine hf.continuous.comp (Continuous.subtype_mk ?_ hball)
    exact (Complex.continuous_ofReal.comp (hr.comp continuous_fst)).mul
      (continuous_subtype_val.comp (hg.comp continuous_snd))
  · have h1 : r 0 = 1 := by simp [r]
    rw [← hfg t]
    show f ⟨((r 0 : ℝ) : ℂ) * (g t : ℂ), hball (0, t)⟩ = f (g t)
    congr 1
    refine Subtype.ext ?_
    show ((r 0 : ℝ) : ℂ) * (g t : ℂ) = (g t : ℂ)
    rw [h1, Complex.ofReal_one, one_mul]
  · have h1 : r 1 = 0 := by simp [r]
    show f ⟨((r 1 : ℝ) : ℂ) * (g t : ℂ), hball (1, t)⟩ =
      f ⟨0, Metric.mem_closedBall_self zero_le_one⟩
    congr 1
    refine Subtype.ext ?_
    show ((r 1 : ℝ) : ℂ) * (g t : ℂ) = 0
    rw [h1, Complex.ofReal_zero, zero_mul]
  · show f ⟨(r u : ℂ) * (g (t + 1) : ℂ), hball (u, t + 1)⟩ =
      f ⟨(r u : ℂ) * (g t : ℂ), hball (u, t)⟩
    congr 1
    refine Subtype.ext ?_
    show (r u : ℂ) * (g (t + 1) : ℂ) = (r u : ℂ) * (g t : ℂ)
    rw [hgp t]

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S]

/-- **A smooth multicurve is a multicurve.**  On an oriented surface, a finite union of disjoint
smooth simple closed curves none of which bounds a smooth disc is a finite union of disjoint
simple closed curves none of which bounds a disc: a curve which bounded an embedded disc would
be freely homotopic to a constant curve. -/
theorem IsSmoothMulticurve.isMulticurve (o : Manifold.Orientation (𝓡∂ 2) S) {C : Set S}
    (hC : IsSmoothMulticurve C) : IsMulticurve C := by
  obtain ⟨n, γ, hγ, rfl⟩ := hC.exists_isCurveSystem
  refine ⟨n, fun i => range (γ i),
    fun i => ⟨(hγ.isSmoothSimpleClosedCurve i).isSimpleClosedCurve, fun hd => ?_⟩,
    hγ.pairwise_disjoint_range, rfl⟩
  obtain ⟨x, hx⟩ := hd.exists_loopHomotopic_const (hγ.contMDiff i).continuous (hγ.periodic i)
    fun t => mem_range_self t
  exact hγ.not_nullHomotopic o hC i x hx

end Surface
