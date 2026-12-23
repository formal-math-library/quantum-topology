import Canon.Lemmas.RibbonTangleFunctor.MovingPoints
import Canon.Lemmas.Topology.RibbonTangle.CrossingTwist

/-!
# Steady ribbon diagrams

A ribbon diagram is steady if it has no coupons and no annular ribbons, its framing is horizontal,
and each of its strands runs up or down at the vertical speed one: its height is its parameter, or
one minus its parameter. Such a diagram is the diagram of moving points of the square.

## Main definitions

* `ComparisonTheorems.RibbonTangleFunctor.IsSteady`: steady ribbon diagrams.
* `ComparisonTheorems.RibbonTangleFunctor.IsSteady.points`: the moving points of a steady ribbon diagram.

## Main results

* `ComparisonTheorems.RibbonTangleFunctor.IsSteady.figure_points`: the figure of the moving points.
-/

open Set Topology CategoryTheory MonoidalCategory RibbonGraphB RibbonTangle
open scoped ContDiff

noncomputable section

namespace ComparisonTheorems.RibbonTangleFunctor

universe v u

/-- A smooth function on the line that is constant near the ends of `[0, 1]` stays smooth when its
restriction to `[0, 1]` is continued by constants. -/
theorem contDiff_comp_projIcc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
    (hf : ContDiff ℝ ∞ f) {δ : ℝ} (hδ : 0 < δ) (h0 : ∀ z ∈ Icc (0 : ℝ) 1, z ≤ δ → f z = f 0)
    (h1 : ∀ z ∈ Icc (0 : ℝ) 1, 1 - δ ≤ z → f z = f 1) :
    ContDiff ℝ ∞ fun z : ℝ => f (projIcc (0 : ℝ) 1 zero_le_one z) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  rcases lt_or_ge z δ with h | h
  · refine (contDiffAt_const (c := f 0)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with w hw
    refine h0 _ (projIcc 0 1 zero_le_one w).2 ?_
    rw [coe_projIcc]
    exact max_le hδ.le ((min_le_right _ _).trans (le_of_lt hw))
  rcases lt_or_ge (1 - δ) z with h' | h'
  · refine (contDiffAt_const (c := f 1)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h'] with w hw
    refine h1 _ (projIcc 0 1 zero_le_one w).2 ?_
    rw [coe_projIcc]
    exact (le_min (by linarith) (le_of_lt hw)).trans (le_max_right _ _)
  · refine hf.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (show 0 < z by linarith) (show z < 1 by linarith)] with w hw
    rw [projIcc_of_mem zero_le_one ⟨hw.1.le, hw.2.le⟩]

/-- The height of a strand that runs up or down lies in `[0, 1]`. -/
theorem stdCrossHeight_mem (d : Bool) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    stdCrossHeight d t ∈ Icc (0 : ℝ) 1 := by
  cases d
  · exact ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩
  · exact ht

/-- The parameter at the height of a parameter is the parameter. -/
theorem stdCrossHeight_stdCrossHeight (d : Bool) (t : ℝ) :
    stdCrossHeight d (stdCrossHeight d t) = t := by
  cases d <;> simp [stdCrossHeight]

/-- The height of a strand that runs up or down is a smooth function of the parameter. -/
theorem contDiff_stdCrossHeight (d : Bool) : ContDiff ℝ ∞ (stdCrossHeight d) := by
  cases d
  · exact contDiff_const.sub contDiff_id
  · exact contDiff_id

/-- The parameter at which a strand that runs up or down has the height `z`, where `z` is first
moved into `[0, 1]`. -/
def paramAt (d : Bool) (z : ℝ) : ℝ :=
  stdCrossHeight d (projIcc (0 : ℝ) 1 zero_le_one z)

/-- The parameter at a height lies in `[0, 1]`. -/
theorem paramAt_mem (d : Bool) (z : ℝ) : paramAt d z ∈ Icc (0 : ℝ) 1 :=
  stdCrossHeight_mem d (projIcc (0 : ℝ) 1 zero_le_one z).2

/-- The parameter at a height in `[0, 1]`. -/
theorem paramAt_eq (d : Bool) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    paramAt d z = stdCrossHeight d z := by
  rw [paramAt, projIcc_of_mem zero_le_one hz]

/-- The distance of a parameter from an end is the distance of the height from a level. -/
theorem abs_stdCrossHeight_sub (d top : Bool) (z : ℝ) :
    |stdCrossHeight d z - level (d == top)| = |z - level top| := by
  cases d <;> cases top <;> simp [stdCrossHeight, level, abs_sub_comm]

/-- The height at an end is a level. -/
theorem stdCrossHeight_level (d top : Bool) :
    stdCrossHeight d (level top) = level (d == top) := by
  cases d <;> cases top <;> simp [stdCrossHeight, level]

/-- A smooth function of the parameter that is constant near both ends is a smooth function of the
height, constant below and above the ends. -/
theorem contDiff_paramAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} (d : Bool)
    (hf : ContDiff ℝ ∞ f) {δ : ℝ} (hδ : 0 < δ) (hc : ∀ t ∈ Icc (0 : ℝ) 1, ∀ e,
      |t - level e| ≤ δ → f t = f (level e)) :
    ContDiff ℝ ∞ fun z => f (paramAt d z) := by
  have key : ∀ top, ∀ z ∈ Icc (0 : ℝ) 1, |z - level top| ≤ δ →
      f (stdCrossHeight d z) = f (stdCrossHeight d (level top)) := by
    intro top z hz hzδ
    rw [stdCrossHeight_level]
    exact hc _ (stdCrossHeight_mem d hz) _ (by rwa [abs_stdCrossHeight_sub])
  refine contDiff_comp_projIcc (hf.comp (contDiff_stdCrossHeight d)) hδ
    (fun z hz hzδ => key false z hz ?_) fun z hz hzδ => key true z hz ?_
  · simpa [level, abs_of_nonneg hz.1] using hzδ
  · rw [abs_sub_comm, level, if_pos rfl, abs_of_nonneg (sub_nonneg.2 hz.2)]
    linarith

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C}

/-- The diagram `D` has no coupons and no annular ribbons, its framing is horizontal, and the strand
`r` runs up, with its parameter as height, if `d r` is true, and down otherwise. -/
structure IsSteady (D : Diagram A B) (d : Fin D.graph.ribbons → Bool) : Prop where
  coupons : D.graph.coupons = 0
  annular : ∀ r, D.graph.annular r = false
  height : ∀ r, ∀ t ∈ Icc (0 : ℝ) 1, (D.strand r t).2.2 = stdCrossHeight (d r) t
  horizontal : ∀ r, ∀ t ∈ Icc (0 : ℝ) 1, (D.framing r t).2.2 = 0

namespace IsSteady

variable {D : Diagram A B} {d : Fin D.graph.ribbons → Bool} (h : IsSteady D d)
include h

/-- Both ends of a strand are free. -/
theorem isFree (b : Fin D.graph.ribbons × Bool) : D.graph.IsFree b :=
  ⟨h.annular _, fun c => (Fin.cast h.coupons c).elim0⟩

/-- Near both ends of a strand, the position in the square and the framing are constant. -/
theorem exists_const : ∃ δ > (0 : ℝ), ∀ r, ∀ t ∈ Icc (0 : ℝ) 1, ∀ e, |t - level e| ≤ δ →
    ((D.strand r t).1, (D.strand r t).2.1) =
      ((D.strand r (level e)).1, (D.strand r (level e)).2.1) ∧
      D.framing r t = D.framing r (level e) := by
  have h1 : ∀ b : Fin D.graph.ribbons × Bool, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1,
      |t - level b.2| ≤ δ → ((D.strand b.1 t).1, (D.strand b.1 t).2.1) =
        ((D.strand b.1 (level b.2)).1, (D.strand b.1 (level b.2)).2.1) ∧
          D.framing b.1 t = D.framing b.1 (level b.2) := by
    intro b
    obtain ⟨top, a, -, -, -, h2, -, h3⟩ := D.free_end b (h.isFree b)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h3
    obtain ⟨ε, hε, h4⟩ := h3
    filter_upwards [Ioo_mem_nhdsGT hε] with δ hδ t ht hte
    obtain ⟨h5, h6, h7⟩ := h4 (show dist t (level b.2) < ε from hte.trans_lt hδ.2) ht
    rw [h5, h6, h7, h2]
    exact ⟨rfl, rfl⟩
  obtain ⟨δ, hδ, hδ0⟩ := ((Filter.eventually_all.2 h1).and self_mem_nhdsWithin).exists
  exact ⟨δ, hδ0, fun r t ht e => hδ (r, e) t ht⟩

/-- The moving points of a steady diagram: at the height `z`, the points where the strands have this
height. -/
def points : MovingPoints (Fin D.graph.ribbons) C where
  pos r z := ((D.strand r (paramAt (d r) z)).1, (D.strand r (paramAt (d r) z)).2.1)
  frame r z := ((D.framing r (paramAt (d r) z)).1, (D.framing r (paramAt (d r) z)).2.1)
  colour := D.colouring.ribbon
  dir r := D.graph.dir r == d r
  pos_contDiff r := by
    obtain ⟨δ, hδ, h1⟩ := h.exists_const
    exact contDiff_paramAt (d r) ((D.strand_contDiff r).fst.prodMk (D.strand_contDiff r).snd.fst) hδ
      fun t ht e hte => (h1 r t ht e hte).1
  frame_contDiff r := by
    obtain ⟨δ, hδ, h1⟩ := h.exists_const
    exact contDiff_paramAt (d r)
      ((D.framing_contDiff r).fst.prodMk (D.framing_contDiff r).snd.fst) hδ
      fun t ht e hte => by rw [(h1 r t ht e hte).2]
  pos_mem r z := by
    by_cases hz : ∃ e, paramAt (d r) z = level e
    · obtain ⟨e, he⟩ := hz
      obtain ⟨top, a, ha, -, -, h2, -⟩ := D.free_end (r, e) (h.isFree _)
      rw [he, h2]
      cases top
      · exact A.mem_openSquare a ha
      · exact B.mem_openSquare a ha
    · exact (D.strand_mem_openCube r _ (paramAt_mem _ _) fun e _ he => hz ⟨e, he⟩).1
  frame_ne_zero r z h0 := by
    refine (D.framing_independent r _ (paramAt_mem (d r) z)).ne_zero 1 ?_
    have h1 := congrArg Prod.fst h0
    have h2 := congrArg Prod.snd h0
    exact Prod.ext h1 (Prod.ext h2 (h.horizontal r _ (paramAt_mem (d r) z)))
  pos_injective r r' z h0 := by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h0
    refine (D.strand_injective r r' _ _ (paramAt_mem (d r) z) (paramAt_mem (d r') z)
      (Prod.ext h1 (Prod.ext h2 ?_))).1
    rw [h.height r _ (paramAt_mem _ _), h.height r' _ (paramAt_mem _ _), paramAt, paramAt,
      stdCrossHeight_stdCrossHeight, stdCrossHeight_stdCrossHeight]
  const_near := by
    obtain ⟨δ, hδ, h1⟩ := h.exists_const
    have key : ∀ r z top, |(projIcc (0 : ℝ) 1 zero_le_one z : ℝ) - level top| ≤ δ →
        ((D.strand r (paramAt (d r) z)).1, (D.strand r (paramAt (d r) z)).2.1) =
          ((D.strand r (paramAt (d r) (level top))).1,
            (D.strand r (paramAt (d r) (level top))).2.1) ∧
        ((D.framing r (paramAt (d r) z)).1, (D.framing r (paramAt (d r) z)).2.1) =
          ((D.framing r (paramAt (d r) (level top))).1,
            (D.framing r (paramAt (d r) (level top))).2.1) := by
      intro r z top hz
      have h2 := h1 r _ (paramAt_mem (d r) z) (d r == top)
        (by rwa [paramAt, abs_stdCrossHeight_sub])
      have hl : level top ∈ Icc (0 : ℝ) 1 := by cases top <;> simp [level]
      rw [paramAt_eq _ hl, stdCrossHeight_level, h2.1, h2.2]
      exact ⟨rfl, rfl⟩
    refine ⟨δ, hδ, fun r z => ⟨fun hz => key r z false ?_, fun hz => key r z true ?_⟩⟩
    · rw [level, if_neg Bool.false_ne_true, sub_zero,
        abs_of_nonneg (projIcc (0 : ℝ) 1 zero_le_one z).2.1, coe_projIcc]
      exact max_le hδ.le ((min_le_right _ _).trans hz)
    · rw [level, if_pos rfl, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.2 (projIcc (0 : ℝ) 1 zero_le_one z).2.2), coe_projIcc]
      have h2 := (le_min (show 1 - δ ≤ 1 by linarith) hz).trans (le_max_right 0 (min 1 z))
      linarith

/-- At a height in `[0, 1]` the world line of a moving point is on its strand. -/
theorem points_curve (r) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    h.points.curve r z = D.strand r (stdCrossHeight (d r) z) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · show (D.strand r (paramAt (d r) z)).1 = _
    rw [paramAt_eq _ hz]
  · show (D.strand r (paramAt (d r) z)).2.1 = _
    rw [paramAt_eq _ hz]
  · rw [h.height r _ (stdCrossHeight_mem _ hz), stdCrossHeight_stdCrossHeight]
    rfl

/-- The velocity of a moving point is that of its strand, up to sign. -/
theorem points_velocity (r) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    h.points.velocity r z =
      outward (d r) • deriv (D.strand r) (stdCrossHeight (d r) z) := by
  have h1 : ∀ z, HasDerivAt (fun z => D.strand r (stdCrossHeight (d r) z))
      (outward (d r) • deriv (D.strand r) (stdCrossHeight (d r) z)) z := fun z =>
    (((D.strand_contDiff r).differentiable (by simp)) _).hasDerivAt.scomp z
      (hasDerivAt_stdCrossHeight _ _)
  rw [← (h1 z).deriv, ← MovingPoints.deriv_curve]
  exact deriv_eq_of_eqOn_Icc zero_lt_one ((h.points.contDiff_curve r).differentiable (by simp) z)
    (h1 z).differentiableAt (fun z hz => h.points_curve r hz) hz

/-- The framing vector of a moving point is that of its strand. -/
theorem points_normal (r) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    h.points.normal r z = D.framing r (stdCrossHeight (d r) z) := by
  refine Prod.ext ?_ (Prod.ext ?_ (h.horizontal r _ (stdCrossHeight_mem _ hz)).symm)
  · show (D.framing r (paramAt (d r) z)).1 = _
    rw [paramAt_eq _ hz]
  · show (D.framing r (paramAt (d r) z)).2.1 = _
    rw [paramAt_eq _ hz]

/-- **A steady diagram has the figure of its moving points.** -/
theorem figure_points : h.points.figure = D.figure := by
  have ho : ∀ r, outward (D.graph.dir r == d r) * outward (d r) = outward (D.graph.dir r) := by
    intro r
    cases D.graph.dir r <;> cases d r <;> simp [outward]
  refine Prod.ext (Set.ext fun x => ⟨?_, ?_⟩) (Eq.symm (range_eq_empty_iff.2
    ⟨fun c => (Fin.cast h.coupons c).elim0⟩))
  · rintro ⟨r, z, hz, a, ha, b, hb, c, rfl⟩
    refine ⟨r, stdCrossHeight (d r) z, stdCrossHeight_mem _ hz, a, ha, b, hb, c * outward (d r), ?_⟩
    rw [h.points_curve r hz, h.points_velocity r hz, h.points_normal r hz, smul_smul, smul_smul,
      mul_assoc, show outward (h.points.dir r) * outward (d r) = _ from ho r]
    rfl
  · rintro ⟨r, t, ht, a, ha, b, hb, c, rfl⟩
    refine ⟨r, stdCrossHeight (d r) t, stdCrossHeight_mem _ ht, a, ha, b, hb, c * outward (d r), ?_⟩
    rw [h.points_curve r (stdCrossHeight_mem _ ht), h.points_velocity r (stdCrossHeight_mem _ ht),
      h.points_normal r (stdCrossHeight_mem _ ht), smul_smul, smul_smul,
      stdCrossHeight_stdCrossHeight, mul_assoc,
      show outward (h.points.dir r) * outward (d r) = _ from ho r, mul_assoc,
      show outward (d r) * outward (d r) = 1 by cases d r <;> simp [outward], mul_one]
    rfl

end IsSteady

end ComparisonTheorems.RibbonTangleFunctor

end
