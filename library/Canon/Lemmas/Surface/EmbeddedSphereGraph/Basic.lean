/-
The discs about the vertices of a graph in the sphere and the sectors between its darts.
-/
import Canon.Lemmas.SphereArcs.Separation
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Surface.EmbeddedSphereGraph
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Discs and sectors of a graph in the sphere

In the disc about a vertex a graph is its radii, so off the centre and off the radii the disc is
cut into open sectors, one after each dart at the vertex, and each lies in one face.

## Main results

* `Surface.EmbeddedSphereGraph.chart_mem_carrier_iff`: the graph inside a disc.
* `Surface.EmbeddedSphereGraph.chart_wedge_subset_face`: a sector lies in the face beside its dart.
* `Surface.EmbeddedSphereGraph.sameCycle_of_base_eq`: the darts at a vertex form one cycle.
* `Surface.EmbeddedSphereGraph.exists_face_of_chart`: the faces that reach into a disc.
-/

noncomputable section

open Set Metric Function Complex Topology
open scoped Real

namespace Surface.EmbeddedSphereGraph

open SphereArcs (S2 planeChart)

variable {V D : Type*} (G : EmbeddedSphereGraph V D)

/-- The direction of a dart as a complex number. -/
abbrev point (d : D) : ℂ := (G.direction d : ℂ)

theorem norm_point (d : D) : ‖G.point d‖ = 1 := Circle.norm_coe _

theorem point_ne_zero (d : D) : G.point d ≠ 0 := Circle.coe_ne_zero _

theorem norm_mul_point (d : D) {r : ℝ} (hr : 0 ≤ r) : ‖(r : ℂ) * G.point d‖ = r := by
  rw [norm_mul, G.norm_point, Complex.norm_real, Real.norm_of_nonneg hr, mul_one]

theorem mul_point_mem_ball (d : D) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    (r : ℂ) * G.point d ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, G.norm_mul_point d hr.1]; exact hr.2

/-- A coordinate disc is continuous. -/
theorem continuousOn_chart (v : V) : ContinuousOn (G.chart v) (ball 0 1) :=
  Topology.IsInducing.subtypeVal.continuousOn_iff.2 (G.contDiffOn_chart v).continuousOn

/-- A coordinate disc is differentiable in space. -/
theorem differentiableAt_chart (v : V) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    DifferentiableAt ℝ (fun z => (G.chart v z : EuclideanSpace ℝ (Fin 3))) w :=
  ((G.contDiffOn_chart v).differentiableOn (by simp)).differentiableAt (isOpen_ball.mem_nhds hw)

/-- Coordinate discs carry open sets to open sets. -/
theorem isOpen_image_chart (v : V) {U : Set ℂ} (hU : IsOpen U) (hsub : U ⊆ ball 0 1) :
    IsOpen (G.chart v '' U) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨w, hw, rfl⟩
  set φ := planeChart (-G.chart v w)
  have hxs : G.chart v w ∈ φ.source :=
    SphereArcs.mem_source_of_ne (ne_neg_of_mem_unit_sphere ℝ _)
  have hc : ContinuousOn (G.chart v) U := (G.continuousOn_chart v).mono hsub
  set W := U ∩ G.chart v ⁻¹' φ.source
  have hWo : IsOpen W := hc.isOpen_inter_preimage hU φ.open_source
  have hopen := Brouwer.isOpen_image_of_injOn hWo
    (φ.continuousOn.comp (hc.mono inter_subset_left) fun z hz => hz.2)
    fun a ha b hb e => G.injOn_chart v (hsub ha.1) (hsub hb.1) (φ.injOn ha.2 hb.2 e)
  refine Filter.mem_of_superset ((φ.continuousOn.isOpen_inter_preimage φ.open_source hopen).mem_nhds
    ⟨hxs, w, ⟨hw, hxs⟩, rfl⟩) ?_
  rintro y ⟨hys, z, hz, hzy⟩
  exact ⟨z, hz.1, φ.injOn hz.2 hys hzy⟩

/-- The inverse of a coordinate disc is continuous. -/
theorem continuousOn_invFunOn_chart (v : V) :
    ContinuousOn (invFunOn (G.chart v) (ball 0 1)) (G.chart v '' ball 0 1) := by
  rw [_root_.continuousOn_iff']
  intro U hU
  refine ⟨G.chart v '' (U ∩ ball 0 1), G.isOpen_image_chart v (hU.inter isOpen_ball)
    inter_subset_right, ?_⟩
  ext x
  constructor
  · rintro ⟨hx, hxI⟩
    exact ⟨⟨_, ⟨hx, invFunOn_mem hxI⟩, invFunOn_eq hxI⟩, hxI⟩
  · rintro ⟨⟨w, ⟨hwU, hw⟩, rfl⟩, hxI⟩
    exact ⟨by rwa [mem_preimage, (G.injOn_chart v).leftInvOn_invFunOn hw], hxI⟩

/-- An arc ends at the vertex of its other dart. -/
theorem arc_one (d : D) : G.arc d 1 = G.chart (G.base (G.flip d)) 0 := by
  rw [← G.arc_zero, G.arc_flip d 0 ⟨le_rfl, zero_le_one⟩, sub_zero]

/-- An open edge misses the vertices. -/
theorem arc_ne_vertex {d : D} {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (v : V) :
    G.arc d t ≠ G.chart v 0 := fun h => by
  obtain ⟨e, -, r, hr, h0⟩ := G.mem_radius v 0 (mem_ball_self one_pos) d t ht h.symm
  exact mul_ne_zero (ofReal_ne_zero.2 hr.1.ne') (G.point_ne_zero e) h0.symm

/-- An inner point of an edge is on no other edge. -/
theorem eq_of_arc_mem {d e : D} {t s : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1)
    (h : G.arc e s = G.arc d t) : e = d ∧ s = t ∨ e = G.flip d ∧ s = 1 - t := by
  rcases eq_or_lt_of_le hs.1 with rfl | h0
  · exact absurd (h.symm.trans (G.arc_zero e)) (G.arc_ne_vertex ht _)
  rcases eq_or_lt_of_le hs.2 with rfl | h1
  · exact absurd (h.symm.trans (G.arc_one e)) (G.arc_ne_vertex ht _)
  exact G.eq_of_arc_eq ht ⟨h0, h1⟩ h.symm

/-- An edge without its far end has no double points. -/
theorem injOn_arc (d : D) : InjOn (G.arc d) (Ico 0 1) := fun a ha b hb h => by
  rcases eq_or_lt_of_le ha.1 with rfl | ha0
  · rcases eq_or_lt_of_le hb.1 with rfl | hb0
    · rfl
    · exact absurd (h.symm.trans (G.arc_zero d)) (G.arc_ne_vertex ⟨hb0, hb.2⟩ _)
  rcases G.eq_of_arc_mem ⟨ha0, ha.2⟩ (Ico_subset_Icc_self hb) h.symm with ⟨-, e⟩ | ⟨e, -⟩
  · exact e.symm
  · exact absurd e.symm (G.flip_ne d)

/-- The vertices and the closed edges make up the graph. -/
theorem carrier_eq :
    G.carrier = range (fun v => G.chart v 0) ∪ ⋃ d, G.arc d '' Icc 0 1 := by
  refine Subset.antisymm (union_subset_union_right _
    (iUnion_mono fun d => image_mono Ioo_subset_Icc_self)) (union_subset subset_union_left ?_)
  refine iUnion_subset fun d => ?_
  rintro _ ⟨t, ht, rfl⟩
  rcases eq_or_lt_of_le ht.1 with rfl | h0
  · exact Or.inl ⟨G.base d, (G.arc_zero d).symm⟩
  rcases eq_or_lt_of_le ht.2 with rfl | h1
  · exact Or.inl ⟨_, (G.arc_one d).symm⟩
  exact Or.inr (mem_iUnion.2 ⟨d, t, ⟨h0, h1⟩, rfl⟩)

/-- A finite graph is closed. -/
theorem isClosed_carrier [Finite V] [Finite D] : IsClosed G.carrier :=
  G.carrier_eq ▸ (Set.finite_range _).isClosed.union
    (isClosed_iUnion_of_finite fun d =>
      (isCompact_Icc.image_of_continuousOn (G.continuousOn_arc d)).isClosed)

theorem arc_mem_carrier (d : D) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : G.arc d t ∈ G.carrier :=
  G.carrier_eq ▸ Or.inr (mem_iUnion.2 ⟨d, t, ht, rfl⟩)

/-- A radius in the direction of a dart lies on its edge. -/
theorem chart_radius_mem_arc (d : D) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    G.chart (G.base d) (r * G.point d) ∈ G.arc d '' Ioo 0 1 := by
  obtain ⟨s, hs, he⟩ := G.exists_radius d
  exact image_mono (Ioo_subset_Ioo le_rfl hs.2) (he ▸ ⟨r, hr, rfl⟩)

/-- Inside a coordinate disc the graph is the centre and the radii of the darts there. -/
theorem chart_mem_carrier_iff {v : V} {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) (hw0 : w ≠ 0) :
    G.chart v w ∈ G.carrier ↔ ∃ d, G.base d = v ∧ w = (‖w‖ : ℝ) * G.point d := by
  constructor
  · rintro (⟨u, hu⟩ | h)
    · obtain rfl : u = v := G.disjoint_chart.eq fun hd => hd.ne_of_mem
        (mem_image_of_mem _ (mem_ball_self one_pos)) (mem_image_of_mem _ hw) hu
      exact absurd (G.injOn_chart u hw (mem_ball_self one_pos) hu.symm) hw0
    · obtain ⟨d, t, ht, he⟩ := mem_iUnion.1 h
      obtain ⟨e, heb, r, hr, rfl⟩ := G.mem_radius v w hw d t ht he.symm
      exact ⟨e, heb, by rw [G.norm_mul_point e hr.1.le]⟩
  · rintro ⟨d, rfl, hd⟩
    obtain ⟨t, ht, he⟩ := G.chart_radius_mem_arc d
      (⟨norm_pos_iff.2 hw0, mem_ball_zero_iff.1 hw⟩ : ‖w‖ ∈ Ioo (0 : ℝ) 1)
    rw [hd, ← he]
    exact G.arc_mem_carrier d (Ioo_subset_Icc_self ht)

/-- The turn to the next dart is the angle between them. -/
theorem gap_spec (d : D) : G.gap d ∈ Ioc 0 (2 * π) ∧
    G.point (G.rotation d) = exp ((G.gap d : ℝ) * I) * G.point d ∧
      ∀ e, G.base e = G.base d → ∀ φ ∈ Ioo 0 (G.gap d),
        G.point e ≠ exp ((φ : ℝ) * I) * G.point d := by
  obtain ⟨θ, hθ, hrot, hfree⟩ := G.rotation_next d
  have hcoe : ∀ φ : ℝ, ∀ e, G.direction e = Circle.exp φ * G.direction d ↔
      G.point e = exp ((φ : ℝ) * I) * G.point d := fun φ e => by
    rw [← Circle.coe_inj, Circle.coe_mul, Circle.coe_exp]
  have hgap : G.gap d = θ := by
    rw [gap, show (G.direction (G.rotation d) : ℂ) = _ from (hcoe θ _).1 hrot,
      mul_div_cancel_right₀ _ (G.point_ne_zero d), arg_exp_mul_I]
    refine (toIocMod_eq_iff _).2 ⟨by simpa using hθ, -toIocDiv Real.two_pi_pos (-π) θ, ?_⟩
    rw [← toIocMod_sub_self Real.two_pi_pos (-π) θ]
    ring
  rw [hgap]
  exact ⟨hθ, (hcoe θ _).1 hrot, fun e he φ hφ h => hfree e he φ hφ ((hcoe φ e).2 h)⟩

theorem gap_mem (d : D) : G.gap d ∈ Ioc 0 (2 * π) := (G.gap_spec d).1

theorem point_rotation (d : D) :
    G.point (G.rotation d) = exp ((G.gap d : ℝ) * I) * G.point d := (G.gap_spec d).2.1

theorem gap_free (d : D) {e : D} (he : G.base e = G.base d) {φ : ℝ} (hφ : φ ∈ Ioo 0 (G.gap d)) :
    G.point e ≠ exp ((φ : ℝ) * I) * G.point d := (G.gap_spec d).2.2 e he φ hφ

theorem base_symm (d : D) : G.base (G.rotation.symm d) = G.base d := by
  conv_rhs => rw [← G.rotation.apply_symm_apply d]
  rw [G.base_rotation]

/-- The open sector of the unit disc after a dart. -/
def wedge (d : D) : Set ℂ :=
  (fun p : ℝ × ℝ => (p.1 : ℂ) * (exp ((p.2 : ℝ) * I) * G.point d)) ''
    (Ioo 0 1 ×ˢ Ioo 0 (G.gap d))

theorem norm_of_wedge (d : D) (ρ φ : ℝ) (hρ : 0 ≤ ρ) :
    ‖(ρ : ℂ) * (exp ((φ : ℝ) * I) * G.point d)‖ = ρ := by
  rw [norm_mul, norm_mul, G.norm_point, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
    Real.norm_of_nonneg hρ, mul_one, mul_one]

theorem wedge_subset_ball (d : D) : G.wedge d ⊆ ball (0 : ℂ) 1 := by
  rintro _ ⟨⟨ρ, φ⟩, ⟨⟨hρ1, hρ2⟩, -⟩, rfl⟩
  rw [mem_ball_zero_iff, G.norm_of_wedge d ρ φ hρ1.le]; exact hρ2

/-- A sector is off the graph. -/
theorem chart_wedge_subset (d : D) : G.chart (G.base d) '' G.wedge d ⊆ G.carrierᶜ := by
  rintro _ ⟨w, hw, rfl⟩ hmem
  have hball := G.wedge_subset_ball d hw
  obtain ⟨⟨ρ, φ⟩, ⟨⟨hρ1, -⟩, hφ⟩, rfl⟩ := hw
  have hn := G.norm_of_wedge d ρ φ hρ1.le
  dsimp only at hball hmem hρ1
  obtain ⟨e, he, h⟩ := (G.chart_mem_carrier_iff hball fun h0 => by
    rw [h0, norm_zero] at hn; linarith).1 hmem
  rw [hn] at h
  exact G.gap_free d he hφ (mul_left_cancel₀ (ofReal_ne_zero.2 hρ1.ne') h).symm

/-- The middle of the sector after a dart. -/
def midSector (d : D) : S2 :=
  G.chart (G.base d) (((1 / 2 : ℝ) : ℂ) * (exp ((G.gap d / 2 : ℝ) * I) * G.point d))

theorem face_eq (d : D) : G.face d = connectedComponentIn G.carrierᶜ (G.midSector d) := by
  rw [face, midSector, Circle.coe_mul, Circle.coe_exp]

theorem midSector_mem (d : D) : G.midSector d ∈ G.chart (G.base d) '' G.wedge d :=
  mem_image_of_mem _ ⟨(1 / 2, G.gap d / 2), ⟨⟨by norm_num, by norm_num⟩,
    by linarith [(G.gap_mem d).1], by linarith [(G.gap_mem d).1]⟩, rfl⟩

theorem midSector_notMem (d : D) : G.midSector d ∉ G.carrier :=
  G.chart_wedge_subset d (G.midSector_mem d)

/-- **A sector lies in the face beside its dart.** -/
theorem chart_wedge_subset_face (d : D) : G.chart (G.base d) '' G.wedge d ⊆ G.face d := by
  rw [face_eq]
  exact (((isPreconnected_Ioo.prod isPreconnected_Ioo).image _ (by fun_prop)).image _
    ((G.continuousOn_chart _).mono (G.wedge_subset_ball d))).subset_connectedComponentIn
      (G.midSector_mem d) (G.chart_wedge_subset d)

theorem face_mem_faces (d : D) : G.face d ∈ G.faces :=
  ⟨_, G.midSector_notMem d, (G.face_eq d).symm⟩

/-- A face is the component of each of its points. -/
theorem face_eq_of_mem {d : D} {x : S2} (h : x ∈ G.face d) :
    G.face d = connectedComponentIn G.carrierᶜ x := by
  rw [face_eq] at h ⊢
  exact connectedComponentIn_eq h

/-- A face is off the graph. -/
theorem face_subset (d : D) : G.face d ⊆ G.carrierᶜ := by
  rw [face_eq]; exact connectedComponentIn_subset _ _

/-- The vertex of a dart is in the closure of the face beside it. -/
theorem vertex_mem_closure_face (d : D) : G.chart (G.base d) 0 ∈ closure (G.face d) := by
  set f : ℝ → S2 := fun ρ =>
    G.chart (G.base d) ((ρ : ℂ) * (exp ((G.gap d / 2 : ℝ) * I) * G.point d))
  have hc : ContinuousWithinAt f (Ioo 0 1) 0 := by
    refine (ContinuousAt.comp (g := G.chart (G.base d)) ?_ (by fun_prop)).continuousWithinAt
    simpa using (G.continuousOn_chart (G.base d)).continuousAt (ball_mem_nhds 0 one_pos)
  have hg := (G.gap_mem d).1
  have := hc.mem_closure_image (by rw [closure_Ioo zero_ne_one]; exact ⟨le_rfl, zero_le_one⟩)
  simp only [f, ofReal_zero, zero_mul] at this
  refine closure_mono ?_ this
  rintro _ ⟨ρ, hρ, rfl⟩
  exact G.chart_wedge_subset_face d
    ⟨_, ⟨(ρ, G.gap d / 2), ⟨hρ, by linarith, by linarith⟩, rfl⟩, rfl⟩

/-- A point just after a radius lies in the sector after its dart. -/
theorem eventually_mem_wedge_after (d : D) {r₀ : ℝ} (hr₀ : r₀ ∈ Ioo (0 : ℝ) 1) :
    ∀ᶠ w in 𝓝 ((r₀ : ℂ) * G.point d), 0 < (w / G.point d).im → w ∈ G.wedge d := by
  have hc : ContinuousAt (fun w : ℂ => (w / G.point d).arg) ((r₀ : ℂ) * G.point d) := by
    refine (continuousAt_arg ?_).comp (continuousAt_id.div_const _)
    simp only [mul_div_cancel_right₀ _ (G.point_ne_zero d)]
    exact ofReal_mem_slitPlane.2 hr₀.1
  have h0 : ((r₀ : ℂ) * G.point d / G.point d).arg = 0 := by
    rw [mul_div_cancel_right₀ _ (G.point_ne_zero d), arg_ofReal_of_nonneg hr₀.1.le]
  filter_upwards [hc.eventually (h0.symm ▸ Iio_mem_nhds (G.gap_mem d).1),
    (continuous_norm.continuousAt (x := (r₀ : ℂ) * G.point d)).eventually
      ((G.norm_mul_point d hr₀.1.le).symm ▸ Ioo_mem_nhds hr₀.1 hr₀.2)] with w hw1 hw2 him
  refine ⟨(‖w‖, (w / G.point d).arg), ⟨hw2, ?_, hw1⟩, ?_⟩
  · exact lt_of_le_of_ne (arg_nonneg_iff.2 him.le) fun e =>
      him.ne' ((arg_eq_zero_iff.1 e.symm).2)
  · show (‖w‖ : ℂ) * (exp (((w / G.point d).arg : ℝ) * I) * G.point d) = w
    have e := norm_mul_exp_arg_mul_I (w / G.point d)
    rw [norm_div, G.norm_point, div_one] at e
    rw [← mul_assoc, e, div_mul_cancel₀ _ (G.point_ne_zero d)]

/-- A point just before a radius lies in the sector after the dart before. -/
theorem eventually_mem_wedge_before (d : D) {r₀ : ℝ} (hr₀ : r₀ ∈ Ioo (0 : ℝ) 1) :
    ∀ᶠ w in 𝓝 ((r₀ : ℂ) * G.point d),
      (w / G.point d).im < 0 → w ∈ G.wedge (G.rotation.symm d) := by
  set e := G.rotation.symm d
  have hg := (G.gap_mem e).1
  have hp : G.point d = exp ((G.gap e : ℝ) * I) * G.point e := by
    rw [← G.point_rotation e, G.rotation.apply_symm_apply]
  have hc : ContinuousAt (fun w : ℂ => (w / G.point d).arg) ((r₀ : ℂ) * G.point d) := by
    refine (continuousAt_arg ?_).comp (continuousAt_id.div_const _)
    simp only [mul_div_cancel_right₀ _ (G.point_ne_zero d)]
    exact ofReal_mem_slitPlane.2 hr₀.1
  have h0 : ((r₀ : ℂ) * G.point d / G.point d).arg = 0 := by
    rw [mul_div_cancel_right₀ _ (G.point_ne_zero d), arg_ofReal_of_nonneg hr₀.1.le]
  filter_upwards [hc.eventually (h0.symm ▸ Ioi_mem_nhds (by linarith : -G.gap e < 0)),
    (continuous_norm.continuousAt (x := (r₀ : ℂ) * G.point d)).eventually
      ((G.norm_mul_point d hr₀.1.le).symm ▸ Ioo_mem_nhds hr₀.1 hr₀.2)] with w hw1 hw2 him
  have hneg : (w / G.point d).arg < 0 := arg_neg_iff.2 him
  refine ⟨(‖w‖, G.gap e + (w / G.point d).arg),
    ⟨hw2, by linarith [show -G.gap e < (w / G.point d).arg from hw1], by linarith⟩, ?_⟩
  show (‖w‖ : ℂ) * (exp (((G.gap e + (w / G.point d).arg : ℝ) : ℂ) * I) * G.point e) = w
  have e' := norm_mul_exp_arg_mul_I (w / G.point d)
  rw [norm_div, G.norm_point, div_one] at e'
  calc (‖w‖ : ℂ) * (exp (((G.gap e + (w / G.point d).arg : ℝ) : ℂ) * I) * G.point e)
      = (‖w‖ : ℂ) * exp (((w / G.point d).arg : ℝ) * I) * G.point d := by
        rw [hp, ofReal_add, add_mul, exp_add]; ring
    _ = w := by rw [e', div_mul_cancel₀ _ (G.point_ne_zero d)]

/-- Every direction is in the sector after some dart of a nonempty set that the rotation keeps. -/
theorem exists_angle [Finite D] {S : Set D} (hS : S.Nonempty)
    (hrot : ∀ d ∈ S, G.rotation d ∈ S) {w : ℂ} (hw : w ≠ 0) :
    ∃ d ∈ S, ∃ φ ∈ Ico 0 (G.gap d), w = (‖w‖ : ℂ) * (exp ((φ : ℝ) * I) * G.point d) := by
  classical
  let α : D → ℝ := fun d => toIcoMod Real.two_pi_pos 0 (w / G.point d).arg
  obtain ⟨d, hd, hmin⟩ := Set.exists_min_image S α S.toFinite hS
  have hwd : ∀ d, w = (‖w‖ : ℂ) * (exp ((α d : ℝ) * I) * G.point d) := fun d => by
    have e := norm_mul_exp_arg_mul_I (w / G.point d)
    rw [norm_div, G.norm_point, div_one] at e
    have e2 : exp ((α d : ℝ) * I) = exp (((w / G.point d).arg : ℝ) * I) := by
      obtain ⟨k, hk⟩ : ∃ k : ℤ, α d = (w / G.point d).arg - k * (2 * π) :=
        ⟨toIcoDiv Real.two_pi_pos 0 (w / G.point d).arg, by
          simp only [α, toIcoMod, zsmul_eq_mul]⟩
      rw [hk, ofReal_sub, sub_mul, exp_sub]
      push_cast
      rw [show (k : ℂ) * (2 * π) * I = k * (2 * π * I) by ring, exp_int_mul_two_pi_mul_I, div_one]
    rw [e2, ← mul_assoc, e, div_mul_cancel₀ _ (G.point_ne_zero d)]
  obtain ⟨hα0, hα2⟩ : 0 ≤ α d ∧ α d < 2 * π := by
    simpa [α] using toIcoMod_mem_Ico Real.two_pi_pos 0 (w / G.point d).arg
  refine ⟨d, hd, α d, ⟨hα0, ?_⟩, hwd d⟩
  by_contra! hge
  obtain ⟨hg0, -⟩ := G.gap_mem d
  set e := G.rotation d
  have hq : w / G.point e = (‖w‖ : ℂ) * exp (((α d - G.gap d : ℝ) : ℂ) * I) := by
    rw [div_eq_iff (G.point_ne_zero e), G.point_rotation d, mul_assoc, ← mul_assoc (exp _),
      ← exp_add, ← add_mul, ← ofReal_add, sub_add_cancel]
    exact hwd d
  have hlt : α e = α d - G.gap d := by
    simp only [α]
    rw [hq, arg_real_mul _ (norm_pos_iff.2 hw), arg_exp_mul_I, toIcoMod_toIocMod]
    exact (toIcoMod_eq_self Real.two_pi_pos).2 ⟨by linarith, by linarith⟩
  linarith [hmin e (hrot d hd)]

/-- **The darts at a vertex form one cycle of the rotation.** -/
theorem sameCycle_of_base_eq [Finite D] {d e : D} (h : G.base d = G.base e) :
    G.rotation.SameCycle d e := by
  obtain ⟨c, hc, φ, ⟨hφ0, hφ⟩, he⟩ := G.exists_angle (S := {c | G.rotation.SameCycle d c})
    ⟨d, Equiv.Perm.SameCycle.refl _ _⟩ (fun c hc => Equiv.Perm.sameCycle_apply_right.2 hc)
    (G.point_ne_zero e)
  have hcb : G.base c = G.base e := by
    obtain ⟨n, rfl⟩ := hc.exists_nat_pow_eq
    clear he hφ hc
    induction n with
    | zero => simpa using h
    | succ n ih => rwa [pow_succ', Equiv.Perm.mul_apply, G.base_rotation]
  rw [G.norm_point, ofReal_one, one_mul] at he
  rcases eq_or_lt_of_le hφ0 with rfl | h0
  · rwa [G.direction_injective hcb.symm (Subtype.ext (by simpa using he))]
  · exact absurd he (G.gap_free c hcb.symm ⟨h0, hφ⟩)

/-- A point of a disc off the graph lies in a sector there. -/
theorem exists_face_of_chart [Finite D] {v : V} (hv : ∃ d, G.base d = v) {w : ℂ}
    (hw : w ∈ ball (0 : ℂ) 1) (h : G.chart v w ∉ G.carrier) :
    ∃ d, G.base d = v ∧ G.chart v w ∈ G.face d := by
  have hw0 : w ≠ 0 := fun h0 => h (Or.inl ⟨v, by rw [h0]⟩)
  obtain ⟨d, hd, φ, ⟨hφ0, hφ⟩, he⟩ := G.exists_angle (S := {d | G.base d = v}) hv
    (fun d hd => (G.base_rotation d).trans hd) hw0
  subst hd
  refine ⟨d, rfl, G.chart_wedge_subset_face d ⟨w, ⟨(‖w‖, φ),
    ⟨⟨norm_pos_iff.2 hw0, mem_ball_zero_iff.1 hw⟩, hφ0.lt_of_ne ?_, hφ⟩, he.symm⟩, rfl⟩⟩
  rintro rfl
  exact h ((G.chart_mem_carrier_iff hw hw0).2 ⟨d, rfl, by simpa using he⟩)

end Surface.EmbeddedSphereGraph

end
