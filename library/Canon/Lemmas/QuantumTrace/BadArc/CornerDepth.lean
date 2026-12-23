/-
The corner arc of a chart at a boundary puncture may be pushed to any depth.
-/
import Canon.Lemmas.QuantumTrace.BadArc.CornerBand
import Canon.Lemmas.QuantumTrace.BadArc.LocalClass
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Skein.TwoPunctures

/-!
# Corner arcs at any depth

Let `ψ` be a chart of an oriented surface `S` at a boundary puncture, defined on the half-plane
without the origin (the first four clauses of `Skein.IsOrientedCorner`).  The standard corner arc
is the vertical ribbon over the image of the arc of parabola `t ↦ (t (1 - t), 2 t - 1)`.  Its
image under the dilation of ratio `c` of the half-plane is again a ribbon around the puncture,
nearer to it when `c` is small.  This file shows that all these ribbons are boundary tangles of
`S` and that, for given labels, they have the same isotopy class: the corner arc of a chart may
be pushed as deep into the puncture as one wishes.

The half-disc of radius `3` of the half-plane without its centre is a surface with global plane
coordinates, the inclusion into the plane, and the chart embeds it in `S`.  The dilated arcs of
parabola are arcs of parabola of the half-disc, from the lower ray of the diameter to the upper
one, so the statement is a case of `Skein.IsPlaneCoordinates.class_eq_of_halfDisc`.

## Main definitions and statements

* `Skein.CornerDepth.disc`: the half-disc of radius `3` without its centre, an open subset of
  the half-plane, with its plane coordinates `Skein.CornerDepth.isPlaneCoordinates`.
* `Skein.CornerDepth.isMarkedEmbedding`: a chart at a boundary puncture embeds it.
* `Skein.CornerDepth.exists_isVerticalArc_class_eq`: the corner arc at depth `c`, a vertical
  arc which lies within distance `c` of the puncture and has the class of the standard corner
  arc.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.CornerDepth

open Surface DiscArc PuncturedHalfPlane

/-! ### The punctured half-disc -/

/-- The half-disc of radius `3` of the half-plane without its centre, an open subset of the
half-plane. -/
def disc : TopologicalSpace.Opens (EuclideanHalfSpace 2) where
  carrier := {x | x ≠ 0 ∧ ‖x.1‖ < 3}
  is_open' := by
    have hT1 : T1Space (EuclideanHalfSpace 2) :=
      inferInstanceAs (T1Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
    exact isOpen_ne.inter (isOpen_lt continuous_subtype_val.norm continuous_const)

/-- A point of the closed half-plane whose coordinates are those of a point of the plane with
nonnegative first coordinate. -/
theorem pt_val_of_nonneg {x : EuclideanSpace ℝ (Fin 2)} (hx : 0 ≤ x 0) :
    (HalfPlaneBand.pt (x 0) (x 1)).val = x := by
  rw [HalfPlaneBand.pt_val, max_eq_left hx]
  ext i
  fin_cases i <;> rfl

/-- The point of the half-plane with the coordinates of a point of the half-disc of the plane
without its centre lies in the punctured half-disc. -/
theorem pt_mem_disc {x : EuclideanSpace ℝ (Fin 2)} (hx : 0 ≤ x 0 ∧ x ≠ 0 ∧ ‖x‖ < 3) :
    HalfPlaneBand.pt (x 0) (x 1) ∈ disc := by
  refine ⟨fun h => hx.2.1 ?_, ?_⟩
  · rw [← pt_val_of_nonneg hx.1, h]
    rfl
  · rw [pt_val_of_nonneg hx.1]
    exact hx.2.2

/-- A base point of the punctured half-disc. -/
def base : disc :=
  ⟨HalfPlaneBand.pt 1 0, by
    have h : (HalfPlaneBand.pt 1 0).val = EuclideanSpace.single 0 (1 : ℝ) := by
      rw [HalfPlaneBand.pt_val, max_eq_left zero_le_one]
      ext i
      fin_cases i <;> simp
    refine ⟨fun e => ?_, ?_⟩
    · have h0 := congrArg (fun y : EuclideanSpace ℝ (Fin 2) => y 0) h
      rw [e] at h0
      simp at h0
      exact zero_ne_one h0
    · rw [h, PiLp.norm_single, norm_one]
      norm_num⟩

/-- The parametrisation of the punctured half-disc by its plane coordinates; the points of the
plane outside the half-disc go to the base point. -/
def par (x : EuclideanSpace ℝ (Fin 2)) : disc :=
  HalfPlaneOpens.toOpens disc base (HalfPlaneBand.pt (x 0) (x 1))

/-- The plane coordinates of the punctured half-disc: the inclusion into the plane. -/
def pl (y : disc) : EuclideanSpace ℝ (Fin 2) :=
  y.1.1

/-- The point of the half-plane under the parametrisation. -/
theorem coe_par {x : EuclideanSpace ℝ (Fin 2)} (hx : 0 ≤ x 0 ∧ x ≠ 0 ∧ ‖x‖ < 3) :
    (par x : EuclideanHalfSpace 2) = HalfPlaneBand.pt (x 0) (x 1) :=
  HalfPlaneOpens.coe_toOpens (pt_mem_disc hx)

/-- The punctured half-disc of radius `3` has global plane coordinates: the inclusion into the
plane, whose image is the half-disc without its centre; the interior points are those of the
open half-disc. -/
theorem isPlaneCoordinates :
    IsPlaneCoordinates {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0 ∧ ‖x‖ < 3}
      {x | 0 ≤ x 0 ∧ x ≠ 0 ∧ ‖x‖ < 3} par pl where
  isOpen := by
    have h1 : IsOpen {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0} :=
      isOpen_lt continuous_const (by fun_prop)
    have h2 : IsOpen {x : EuclideanSpace ℝ (Fin 2) | ‖x‖ < 3} :=
      isOpen_lt continuous_norm continuous_const
    exact h1.inter h2
  subset := fun x hx => ⟨hx.1.le, fun e => by rw [e] at hx; exact lt_irrefl _ hx.1, hx.2⟩
  contMDiffOn_par := fun x hx => by
    refine HalfPlaneOpens.contMDiffWithinAt_opens_of_coe ?_
    have h := HalfPlaneBand.contMDiffOn_pt (n := ∞)
      (T := {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 ∧ x ≠ 0 ∧ ‖x‖ < 3})
      (x := fun q : EuclideanSpace ℝ (Fin 2) => q 0) (y := fun q => q 1) (by fun_prop)
      (by fun_prop) (fun _ hq => hq.1) x hx
    exact h.congr (fun y hy => coe_par hy) (coe_par hx)
  contMDiff_pl := (𝓡∂ 2).contMDiff.comp contMDiff_subtype_val
  pl_par := fun x hx => by
    change (par x : EuclideanHalfSpace 2).val = x
    rw [coe_par hx, pt_val_of_nonneg hx.1]
  par_pl := fun y => by
    change HalfPlaneOpens.toOpens disc base (HalfPlaneBand.pt (y.1.val 0) (y.1.val 1)) = y
    rw [HalfPlaneArc.pt_val_self, HalfPlaneOpens.toOpens_coe]
  pl_mem := fun y => ⟨y.1.2, fun e => y.2.1 (Subtype.ext e), y.2.2⟩
  mem_boundary_iff := fun y => by
    have h := IsLocalDiffeomorph.preimage_boundary (I := 𝓡∂ 2) (I' := 𝓡∂ 2) (n := ∞) (by simp)
      (Manifold.isLocalDiffeomorph_subtype_val disc)
    rw [← h, mem_preimage, HalfPlaneArc.mem_boundary_iff]
    constructor
    · intro h0 hK
      exact (ne_of_gt hK.1) h0
    · intro hK
      exact le_antisymm (not_lt.1 fun h0 => hK ⟨h0, y.2.2⟩) y.1.2

/-! ### A chart at a boundary puncture embeds the punctured half-disc -/

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {ψ : EuclideanHalfSpace 2 → S}

/-- A point of the punctured half-disc lies in the standard half-disc, away from the origin. -/
theorem coe_mem (y : disc) : (y : EuclideanHalfSpace 2) ∈ standardHalfDisc \ {0} :=
  ⟨fun k => (PiLp.norm_apply_le y.1.1 k).trans y.2.2.le, y.2.1⟩

/-- **A chart at a boundary puncture embeds the punctured half-disc.**  A map from the
half-plane to an oriented surface which, away from the origin, is smooth and orientation
preserving and sends exactly the boundary points to boundary points, and which is injective on
the standard half-disc without the origin, restricts to an embedding of the half-disc of radius
`3` without its centre. -/
theorem isMarkedEmbedding (h1 : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ ψ {0}ᶜ)
    (h2 : ∀ x ≠ 0, halfPlaneOrientation.PreservesAt o ψ x)
    (h3 : Topology.IsClosedEmbedding ((standardHalfDisc \ {0}).domRestrict ψ))
    (h4 : ∀ x ≠ 0, (ψ x ∈ (𝓡∂ 2).boundary S ↔ x.1 0 = 0)) :
    IsMarkedEmbedding (halfPlaneOrientation.restrictOpens disc) o (∅ : Set disc) ∅
      (fun y : disc => ψ y.1) where
  contMDiff := h1.comp_contMDiff contMDiff_subtype_val fun y => y.2.1
  injective := fun y y' e => by
    have h := h3.injective (a₁ := ⟨y.1, coe_mem y⟩) (a₂ := ⟨y'.1, coe_mem y'⟩) e
    exact Subtype.ext (Subtype.mk.inj h)
  preserves := fun y => by
    have hT1 : T1Space (EuclideanHalfSpace 2) :=
      inferInstanceAs (T1Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
    have hd : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) ψ (y : EuclideanHalfSpace 2) :=
      (h1.contMDiffAt (isOpen_compl_singleton.mem_nhds y.2.1)).mdifferentiableAt (by simp)
    exact (h2 y.1 y.2.1).comp (halfPlaneOrientation.restrictOpens_preserves disc y) hd
      ((Manifold.isLocalDiffeomorph_subtype_val (n := 1) disc y).mdifferentiableAt one_ne_zero)
  boundary := fun y hy => by
    have h := IsLocalDiffeomorph.preimage_boundary (I := 𝓡∂ 2) (I' := 𝓡∂ 2) (n := ∞) (by simp)
      (Manifold.isLocalDiffeomorph_subtype_val disc)
    rw [← h, mem_preimage, HalfPlaneArc.mem_boundary_iff] at hy
    exact (h4 y.1 y.2.1).2 hy
  mapsTo := fun _ hx => hx.elim
  component := fun _ hx => hx.elim

/-! ### The arcs of parabola at depth `c` -/

/-- The lower end of the arc of parabola at depth `c`: the point `(0, -c)`. -/
def lowPt (c : ℝ) : EuclideanSpace ℝ (Fin 2) := (-c) • EuclideanSpace.single 1 1

/-- The control point of the arc of parabola at depth `c`: the point `(c / 2, 0)`. -/
def midPt (c : ℝ) : EuclideanSpace ℝ (Fin 2) := (c / 2) • EuclideanSpace.single 0 1

/-- The upper end of the arc of parabola at depth `c`: the point `(0, c)`. -/
def highPt (c : ℝ) : EuclideanSpace ℝ (Fin 2) := c • EuclideanSpace.single 1 1

/-- The arc of parabola at depth `c`: the image `t ↦ (c t (1 - t), c (2 t - 1))` of the standard
arc of parabola under the dilation of ratio `c`. -/
def curve (c : ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  bezierArc (lowPt c) (midPt c) (highPt c) t

/-- The first coordinate of the points of the arc of parabola at depth `c`. -/
theorem curve_apply_zero (c t : ℝ) : curve c t 0 = c * (t * (1 - t)) := by
  rw [curve, bezierArc_apply]
  simp only [lowPt, midPt, highPt, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
  norm_num
  ring

/-- The second coordinate of the points of the arc of parabola at depth `c`. -/
theorem curve_apply_one (c t : ℝ) : curve c t 1 = c * (2 * t - 1) := by
  rw [curve, bezierArc_apply]
  simp only [lowPt, midPt, highPt, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
  norm_num
  ring

/-- The lower end of the arc of parabola at depth `c` is at distance `c` from the origin. -/
theorem norm_lowPt {c : ℝ} (hc : 0 < c) : ‖lowPt c‖ = c := by
  rw [lowPt, norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, abs_neg,
    abs_of_pos hc]

/-- The control point of the arc of parabola at depth `c` is at distance `c / 2` from the
origin. -/
theorem norm_midPt {c : ℝ} (hc : 0 < c) : ‖midPt c‖ = c / 2 := by
  rw [midPt, norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs,
    abs_of_pos (by linarith)]

/-- The upper end of the arc of parabola at depth `c` is at distance `c` from the origin. -/
theorem norm_highPt {c : ℝ} (hc : 0 < c) : ‖highPt c‖ = c := by
  rw [highPt, norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, abs_of_pos hc]

/-- The arc of parabola at depth `c < 3` is an embedded arc of the open half-disc of radius `3`,
from the point `(0, -c)` to the point `(0, c)`. -/
theorem isArc_curve {c : ℝ} (hc : 0 < c) (hc3 : c < 3) :
    IsArc {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0 ∧ ‖x‖ < 3} (lowPt c) (highPt c) (curve c) := by
  refine isArc_bezierArc_halfDisc ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [lowPt]
  · simp [highPt]
  · simp only [midPt, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, if_true, mul_one]
    linarith
  · simp only [lowPt, highPt, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, if_true, mul_one]
    intro e
    linarith
  · rw [norm_lowPt hc]
    exact hc3
  · rw [norm_midPt hc]
    linarith
  · rw [norm_highPt hc]
    exact hc3

/-- The points of the arc of parabola at depth `c` lie within distance `c` of the origin. -/
theorem norm_curve_le {c : ℝ} (hc : 0 < c) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖curve c t‖ ≤ c := by
  have h1 : (0 : ℝ) ≤ 1 - t := by linarith [ht.2]
  have hb : ∀ {x : EuclideanSpace ℝ (Fin 2)}, ‖x‖ ≤ c → x ∈ Metric.closedBall (0 : _) c :=
    fun hx => mem_closedBall_zero_iff.2 hx
  have hl := hb (norm_lowPt hc).le
  have hm : midPt c ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) c :=
    hb (by rw [norm_midPt hc]; linarith)
  have hh := hb (norm_highPt hc).le
  have e1 := convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) c hl hm h1 ht.1 (by ring)
  have e2 := convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) c hm hh h1 ht.1 (by ring)
  exact mem_closedBall_zero_iff.1
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) c e1 e2 h1 ht.1 (by ring))

/-- The ribbon at depth `c` around the puncture of the chart `ψ`: the vertical band of
half-width `1 / 4` over the image under `ψ` of the arc of parabola at depth `c`, its middle line
rising from the height `0` to the height `1`. -/
def band (ψ : EuclideanHalfSpace 2 → S) (c : ℝ) : ℝ × ℝ → S × ℝ :=
  planeBand ((fun y : disc => ψ y.1) ∘ par) (fun p => curve c p.1)
    (fun p => 1 * p.1 + 1 / 4 * p.2)

/-- The point of the half-plane under the arc of parabola at depth `c`. -/
theorem coe_par_curve {c : ℝ} (hc : 0 < c) (hc3 : c < 3) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (par (curve c t) : EuclideanHalfSpace 2) =
      HalfPlaneBand.pt (c * (t * (1 - t))) (c * (2 * t - 1)) := by
  have hD : curve c t ∈ {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 ∧ x ≠ 0 ∧ ‖x‖ < 3} := by
    have h0 : 0 ≤ curve c t 0 := by
      rw [curve_apply_zero]
      exact mul_nonneg hc.le (mul_nonneg ht.1 (by linarith [ht.2]))
    refine ⟨h0, fun e => ?_, lt_of_le_of_lt (norm_curve_le hc ht) hc3⟩
    have e0 := curve_apply_zero c t
    have e1 := curve_apply_one c t
    rw [e] at e0 e1
    have e0' : c * (t * (1 - t)) = 0 := e0.symm
    have e1' : c * (2 * t - 1) = 0 := e1.symm
    rcases mul_eq_zero.1 e1' with h | h
    · exact hc.ne' h
    · have ht2 : t = 1 / 2 := by linarith
      rw [ht2] at e0'
      nlinarith
  rw [coe_par hD, curve_apply_zero, curve_apply_one]

omit [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] in
variable (ψ) in
/-- On the rectangle, the ribbon at depth `c` is the vertical band over the image under the chart
of the dilated arc of parabola. -/
theorem band_apply {c : ℝ} (hc : 0 < c) (hc3 : c < 3) {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    band ψ c p = (ψ (HalfPlaneBand.pt (c * (p.1 * (1 - p.1))) (c * (2 * p.1 - 1))),
      1 * p.1 + 1 / 4 * p.2) := by
  change (ψ (par (curve c p.1) : EuclideanHalfSpace 2), 1 * p.1 + 1 / 4 * p.2) = _
  rw [coe_par_curve hc hc3 hp.1]

section Chart

variable (h1 : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ ψ {0}ᶜ)
  (h2 : ∀ x ≠ 0, halfPlaneOrientation.PreservesAt o ψ x)
  (h3 : Topology.IsClosedEmbedding ((standardHalfDisc \ {0}).domRestrict ψ))
  (h4 : ∀ x ≠ 0, (ψ x ∈ (𝓡∂ 2).boundary S ↔ x.1 0 = 0))

include h1 h2 h3 h4

/-- **The ribbon at depth `c` is a boundary tangle** of the surface, for every chart at a
boundary puncture and every `0 < c < 3`, also when the two boundary edges at the puncture are one
and the same edge: its first end is the lower one. -/
theorem isTangleParam_band {c : ℝ} (hc : 0 < c) (hc3 : c < 3) :
    IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => band ψ c) := by
  have hb := (isArc_curve hc hc3).isPlanarBand_vertical 1 (by norm_num : (0 : ℝ) < 1 / 4)
  have hl : ‖lowPt c‖ < 3 := by rw [norm_lowPt hc]; exact hc3
  have hh : ‖highPt c‖ < 3 := by rw [norm_highPt hc]; exact hc3
  have hl0 : lowPt c 0 = 0 := by simp [lowPt]
  have hh0 : highPt c 0 = 0 := by simp [highPt]
  have hl1 : lowPt c 1 = -c := by simp [lowPt]
  have hh1 : highPt c 1 = c := by simp [highPt]
  refine isPlaneCoordinates.isTangleParam_planeBand_comp (isMarkedEmbedding h1 h2 h3 h4) hb
    ⟨hl0.ge, fun e => ?_, hl⟩ (fun h => (ne_of_gt h.1) hl0) ⟨hh0.ge, fun e => ?_, hh⟩
    (fun h => (ne_of_gt h.1) hh0) fun s hs s' hs' => ?_
  · rw [e] at hl1
    have : (0 : ℝ) = -c := hl1
    linarith
  · rw [e] at hh1
    have : (0 : ℝ) = c := hh1
    linarith
  · change 1 * (0 : ℝ) + 1 / 4 * s ≠ 1 * 1 + 1 / 4 * s'
    intro e
    linarith [hs.2, hs'.1]

/-- **The corner arc of a chart may be pushed to any depth.**  Let `ψ` be a chart of an oriented
surface at a boundary puncture and `0 < c < 3`.  There is a vertical arc of the surface, from
`ψ (0, -c)` at the height `0` to `ψ (0, c)` at the height `1`, which lies over the image under
`ψ` of the points within distance `c` of the puncture and which has the isotopy class of the
standard corner arc of `ψ` with the same labels. -/
theorem exists_isVerticalArc_class_eq {L : Type*} {c : ℝ} (hc : 0 < c) (hc3 : c < 3)
    (h : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 =>
      verticalBand (fun t => ψ (arch (fun t => 2 * t - 1) t)) (fun t => t) (1 / 4)))
    (ε₁ ε₂ : L) :
    ∃ T : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary S) L,
      T.IsVerticalArc (ψ (halfPlanePt 0 (-c)), 0) (ψ (halfPlanePt 0 c), 1) ε₁ ε₂ ∧
      (∀ p ∈ T.1.1, ∃ x : EuclideanHalfSpace 2, x ≠ 0 ∧ ‖x.1‖ ≤ c ∧ p.1 = ψ x) ∧
      (Quot.mk _ (arcTangle h ε₁ ε₂) :
        StatedTangle.Class (𝓡∂ 2) ((𝓡∂ 2).boundary S) L) = Quot.mk _ T := by
  have hj := isMarkedEmbedding h1 h2 h3 h4
  have hpc := isPlaneCoordinates
  have m0 : ((0 : ℝ), (0 : ℝ)) ∈ bandRect := ⟨⟨le_rfl, zero_le_one⟩, by norm_num, by norm_num⟩
  have m1 : ((1 : ℝ), (0 : ℝ)) ∈ bandRect := ⟨⟨zero_le_one, le_rfl⟩, by norm_num, by norm_num⟩
  -- the facts on the ribbon at the depth `d`
  have key : ∀ d : ℝ, 0 < d → d < 3 →
      IsTangleParam (𝓡∂ 2) (univ : Set disc) (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 =>
        planeBand par (fun p => curve d p.1) (fun p => 1 * p.1 + 1 / 4 * p.2)) ∧
      InjOn (fun t => par (curve d t)) (Icc 0 1) ∧
      pl (par (curve d 0)) = lowPt d ∧ pl (par (curve d 1)) = highPt d := by
    intro d hd hd3
    have harc := isArc_curve hd hd3
    have hb := harc.isPlanarBand_vertical 1 (by norm_num : (0 : ℝ) < 1 / 4)
    have hl : ‖lowPt d‖ < 3 := by rw [norm_lowPt hd]; exact hd3
    have hh : ‖highPt d‖ < 3 := by rw [norm_highPt hd]; exact hd3
    have hl0 : lowPt d 0 = 0 := by simp [lowPt]
    have hh0 : highPt d 0 = 0 := by simp [highPt]
    have hl1 : lowPt d 1 = -d := by simp [lowPt]
    have hh1 : highPt d 1 = d := by simp [highPt]
    have hlD : lowPt d ∈ {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 ∧ x ≠ 0 ∧ ‖x‖ < 3} :=
      ⟨hl0.ge, fun e => by rw [e] at hl1; have : (0 : ℝ) = -d := hl1; linarith, hl⟩
    have hhD : highPt d ∈ {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 ∧ x ≠ 0 ∧ ‖x‖ < 3} :=
      ⟨hh0.ge, fun e => by rw [e] at hh1; have : (0 : ℝ) = d := hh1; linarith, hh⟩
    have hmemD : ∀ t ∈ Icc (0 : ℝ) 1,
        curve d t ∈ {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 ∧ x ≠ 0 ∧ ‖x‖ < 3} := fun t ht =>
      IsPlaneCoordinates.band_mem hpc.subset hb hlD hhD
        (p := (t, 0)) ⟨ht, by norm_num, by norm_num⟩
    refine ⟨hpc.isTangleParam_planeBand hb hlD (fun h => (ne_of_gt h.1) hl0) hhD
      (fun h => (ne_of_gt h.1) hh0) (mem_univ _) (mem_univ _) fun _ s hs s' hs' => ?_,
      fun t ht t' ht' e => ?_, ?_, ?_⟩
    · change 1 * (0 : ℝ) + 1 / 4 * s ≠ 1 * 1 + 1 / 4 * s'
      intro e
      linarith [hs.2, hs'.1]
    · refine harc.injOn ht ht' ?_
      rw [← hpc.pl_par _ (hmemD t ht), ← hpc.pl_par _ (hmemD t' ht')]
      exact congrArg pl e
    · rw [hpc.pl_par _ (hmemD 0 ⟨le_rfl, zero_le_one⟩)]
      exact harc.start
    · rw [hpc.pl_par _ (hmemD 1 ⟨zero_le_one, le_rfl⟩)]
      exact harc.finish
  obtain ⟨ha, hinj, e0, e1⟩ := key 1 one_pos (by norm_num)
  obtain ⟨ha', hinj', e0', e1'⟩ := key c hc hc3
  have hlt : ∀ s ∈ Icc (-1 : ℝ) 1, ∀ s' ∈ Icc (-1 : ℝ) 1,
      1 * (0 : ℝ) + 1 / 4 * s < 1 * 1 + 1 / 4 * s' := fun s hs s' hs' => by
    linarith [hs.2, hs'.1]
  have hN := isTangleParam_band h1 h2 h3 h4 (c := 1) one_pos (by norm_num)
  have hN' := isTangleParam_band h1 h2 h3 h4 hc hc3
  have hcls := hpc.class_eq_of_halfDisc hj ha ha' (fun _ _ => rfl) (fun _ _ => rfl) hinj hinj'
    (by
      change pl (par (curve 1 0)) 1 < 0
      rw [e0]
      simp [lowPt])
    (by
      change 0 < pl (par (curve 1 1)) 1
      rw [e1]
      simp [highPt])
    (by
      change pl (par (curve c 0)) 1 < 0
      rw [e0']
      simpa [lowPt] using hc)
    (by
      change 0 < pl (par (curve c 1)) 1
      rw [e1']
      simpa [highPt] using hc)
    hlt hlt hN hN' ε₁ ε₂
  -- the standard corner arc is the ribbon at the depth `1`
  have hstd : arcTangle h ε₁ ε₂ = arcTangle hN ε₁ ε₂ := by
    refine IsPlaneCoordinates.arcTangle_congr h hN (fun p hp => ?_) ε₁ ε₂
    rw [band_apply ψ one_pos (by norm_num) hp]
    change (ψ (arch (fun t => 2 * t - 1) p.1), p.1 + 1 / 4 * p.2) = _
    rw [MarkedHalfPlane.arch_eq_pt, one_mul, one_mul, one_mul]
  refine ⟨arcTangle hN' ε₁ ε₂, ⟨band ψ c, hN', rfl, fun _ _ _ _ => rfl,
    fun t _ s hs s' hs' hss' => ?_, fun t ht t' ht' e => ?_, ?_, ?_⟩, fun p hp => ?_, ?_⟩
  · change 1 * t + 1 / 4 * s < 1 * t + 1 / 4 * s'
    linarith
  · exact hinj' ht ht' (hj.injective e)
  · rw [band_apply ψ hc hc3 m0]
    refine Prod.ext (congrArg ψ (ext_val ?_ ?_)) (by norm_num)
    · rw [HalfPlaneBand.pt_val_zero, halfPlanePt_val_zero]
      norm_num
    · rw [HalfPlaneBand.pt_val_one, halfPlanePt_val_one]
      norm_num
  · rw [band_apply ψ hc hc3 m1]
    refine Prod.ext (congrArg ψ (ext_val ?_ ?_)) (by norm_num)
    · rw [HalfPlaneBand.pt_val_zero, halfPlanePt_val_zero]
      norm_num
    · rw [HalfPlaneBand.pt_val_one, halfPlanePt_val_one]
      norm_num
  · rw [arcTangle_bands] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    refine ⟨(par (curve c q.1) : EuclideanHalfSpace 2), (par (curve c q.1)).2.1, ?_, rfl⟩
    have e : ((par (curve c q.1) : EuclideanHalfSpace 2)).1 = curve c q.1 := by
      rw [coe_par_curve hc hc3 hq.1]
      have h0 : 0 ≤ curve c q.1 0 := by
        rw [curve_apply_zero]
        exact mul_nonneg hc.le (mul_nonneg hq.1.1 (by linarith [hq.1.2]))
      rw [← curve_apply_zero, ← curve_apply_one, pt_val_of_nonneg h0]
    rw [e]
    exact norm_curve_le hc hq.1
  · rw [hstd]
    exact hcls

end Chart

end Skein.CornerDepth
