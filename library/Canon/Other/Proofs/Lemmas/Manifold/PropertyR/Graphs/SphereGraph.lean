import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.Graphs.Charts
import Canon.Other.Proofs.Lemmas.Topology.SphereArcs
import Canon.Other.Proofs.Lemmas.Topology.InvarianceOfDomain

/-!
# Fat-vertex graphs in the sphere

Disjoint discs in the two-sphere, given by positive charts, and disjoint arcs between their
rims which leave them radially. The sectors of a chart between consecutive rays lie in regions of
the complement, and the sectors on the two ends of one side of an arc lie in the same region: a
point pushed off the middle of the arc to that side can travel along it.

## Main definitions

* `Canon.PropertyR.SphereGraph`: the graph; `Canon.PropertyR.SphereGraph.sector`: the region
  after a dart.

## Main results

* `Canon.PropertyR.SphereGraph.sector_side`: the two ends of a side lie in one region.
-/

noncomputable section

open Set Filter Metric Function Complex
open scoped Topology ContDiff Real RealInnerProductSpace

namespace Canon.PropertyR

/-- Space. -/
abbrev SphereGraph.E₃ : Type := EuclideanSpace ℝ (Fin 3)

open SphereGraph (E₃)

/-- A map into the sphere read in space. -/
abbrev SphereGraph.space {α : Type*} (g : α → Sphere2) : α → E₃ := fun x => (g x : E₃)

/-- Disjoint discs in the sphere, the unit discs of positive charts, joined by disjoint arcs that
leave them along rays. A dart is an end of an arc. -/
structure SphereGraph (V D : Type*) where
  /-- The charts about the vertices. -/
  chart : V → ℂ → Sphere2
  contDiffOn_chart : ∀ v, ContDiffOn ℝ ∞ (fun w => (chart v w : E₃)) (ball 0 2)
  injOn_chart : ∀ v, InjOn (chart v) (ball 0 2)
  chartDet_pos : ∀ v, ∀ w ∈ ball (0 : ℂ) 2, 0 < chartDet (chart v) w
  disjoint_chart : Pairwise fun v v' => Disjoint (chart v '' ball 0 2) (chart v' '' ball 0 2)
  /-- The vertex of a dart. -/
  base : D → V
  /-- The point of the unit circle at which a dart leaves its vertex. -/
  point : D → ℂ
  norm_point : ∀ d, ‖point d‖ = 1
  eq_of_point_eq : ∀ {d e}, base d = base e → point d = point e → d = e
  /-- The other end of an arc. -/
  flip : Equiv.Perm D
  flip_flip : ∀ d, flip (flip d) = d
  flip_ne : ∀ d, flip d ≠ d
  /-- The next dart anticlockwise at the same vertex. -/
  rotation : Equiv.Perm D
  base_rotation : ∀ d, base (rotation d) = base d
  rotation_next : ∀ d, ∃ θ ∈ Ioc 0 (2 * π), point (rotation d) = exp (θ * I) * point d ∧
    ∀ e, base e = base d → ∀ φ ∈ Ioo 0 θ, point e ≠ exp ((φ : ℝ) * I) * point d
  /-- The arc, from the given end. -/
  arc : D → ℝ → Sphere2
  continuousOn_arc : ∀ d, ContinuousOn (arc d) (Icc 0 1)
  contDiffOn_arc : ∀ d, ContDiffOn ℝ 1 (fun t => (arc d t : E₃)) (Ioo 0 1)
  deriv_arc_ne : ∀ d, ∀ t ∈ Ioo (0 : ℝ) 1, deriv (fun t => (arc d t : E₃)) t ≠ 0
  injOn_arc : ∀ d, InjOn (arc d) (Icc 0 1)
  arc_zero : ∀ d, arc d 0 = chart (base d) (point d)
  arc_flip : ∀ d t, arc (flip d) t = arc d (1 - t)
  eq_of_arc_eq : ∀ {d e s t}, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 → arc d s = arc e t →
    e = d ∨ e = flip d
  chart_mem_arcs : ∀ v, ∀ w ∈ ball (0 : ℂ) 2, chart v w ∈ ⋃ d, arc d '' Icc 0 1 ↔
    ∃ d r, base d = v ∧ r ∈ Ico (1 : ℝ) 2 ∧ w = r * point d

namespace SphereGraph

variable {V D : Type*} (G : SphereGraph V D)

/-- The discs of the vertices and the arcs. -/
def carrier : Set Sphere2 := (⋃ v, G.chart v '' closedBall 0 1) ∪ ⋃ d, G.arc d '' Icc 0 1

theorem closedBall_subset_ball : closedBall (0 : ℂ) 1 ⊆ ball 0 2 :=
  fun w hw => by simp at hw ⊢; linarith

theorem point_ne_zero (d : D) : G.point d ≠ 0 := fun h => by simpa [h] using G.norm_point d

theorem continuousOn_chart (v : V) : ContinuousOn (G.chart v) (ball 0 2) :=
  Topology.IsInducing.subtypeVal.continuousOn_iff.2 (G.contDiffOn_chart v).continuousOn

theorem arc_one (d : D) : G.arc d 1 = G.chart (G.base (G.flip d)) (G.point (G.flip d)) := by
  rw [← G.arc_zero, G.arc_flip, sub_zero]

theorem point_mem_ball (d : D) : G.point d ∈ ball (0 : ℂ) 2 := by simp [G.norm_point d]

/-- Round a chart the sphere is filled by its image. -/
theorem isOpen_image_chart (v : V) {U : Set ℂ} (hU : IsOpen U) (hsub : U ⊆ ball 0 2) :
    IsOpen (G.chart v '' U) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨w, hw, rfl⟩
  set x := G.chart v w with hx
  set φ := Sphere2.complexChart (-x) with hφ
  have hxs : x ∈ φ.source := by
    rw [hφ, Sphere2.complexChart_source]; exact ne_neg_of_mem_unit_sphere ℝ x
  have hc : ContinuousOn (G.chart v) U := (G.continuousOn_chart v).mono hsub
  set W := U ∩ G.chart v ⁻¹' φ.source
  have hWo : IsOpen W := hc.isOpen_inter_preimage hU φ.open_source
  have hopen := isOpen_image_of_continuousOn_injOn hWo
    (φ.continuousOn.comp (hc.mono inter_subset_left) fun z hz => hz.2)
    fun a ha b hb e => G.injOn_chart v (hsub ha.1) (hsub hb.1) (φ.injOn ha.2 hb.2 e)
  refine Filter.mem_of_superset ((φ.continuousOn.isOpen_inter_preimage φ.open_source hopen).mem_nhds
    ⟨hxs, w, ⟨hw, hxs⟩, rfl⟩) ?_
  rintro y ⟨hys, z, hz, hzy⟩
  exact ⟨z, hz.1, φ.injOn hz.2 hys hzy⟩

/-- A chart point off the unit disc and off the rays is off the carrier. -/
theorem chart_notMem_carrier {v : V} {w : ℂ} (hw : w ∈ ball (0 : ℂ) 2) (h1 : 1 < ‖w‖)
    (hray : ∀ d, G.base d = v → w ≠ (‖w‖ : ℝ) * G.point d) : G.chart v w ∉ G.carrier := by
  rintro (h | h)
  · obtain ⟨v', z, hz, e⟩ := mem_iUnion.1 h
    obtain rfl : v' = v := (G.disjoint_chart.eq fun hd => hd.ne_of_mem
      (mem_image_of_mem _ (closedBall_subset_ball hz)) (mem_image_of_mem _ hw) e)
    rw [G.injOn_chart v' (closedBall_subset_ball hz) hw e] at hz
    simp at hz
    linarith
  · obtain ⟨d, r, hd, ⟨hr, -⟩, rfl⟩ := (G.chart_mem_arcs v w hw).1 h
    refine hray d hd ?_
    rw [norm_mul, G.norm_point, Complex.norm_real, Real.norm_of_nonneg (by linarith), mul_one]

/-- The angle to the next dart. -/
def gap (d : D) : ℝ := (G.rotation_next d).choose

theorem gap_mem (d : D) : G.gap d ∈ Ioc 0 (2 * π) := (G.rotation_next d).choose_spec.1

theorem gap_free (d : D) {e : D} (he : G.base e = G.base d) {φ : ℝ} (hφ : φ ∈ Ioo 0 (G.gap d)) :
    G.point e ≠ exp ((φ : ℝ) * I) * G.point d :=
  (G.rotation_next d).choose_spec.2.2 e he φ hφ

/-- The open sector after a dart, outside the disc. -/
def wedge (d : D) : Set ℂ :=
  (fun p : ℝ × ℝ => (p.1 : ℂ) * (exp ((p.2 : ℝ) * I) * G.point d)) ''
    (Ioo 1 2 ×ˢ Ioo 0 (G.gap d))

theorem isPreconnected_wedge (d : D) : IsPreconnected (G.wedge d) :=
  (isPreconnected_Ioo.prod isPreconnected_Ioo).image _ (by fun_prop)

theorem norm_of_wedge (d : D) (ρ φ : ℝ) (hρ : 0 ≤ ρ) :
    ‖(ρ : ℂ) * (exp ((φ : ℝ) * I) * G.point d)‖ = ρ := by
  rw [norm_mul, norm_mul, G.norm_point, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
    Real.norm_of_nonneg hρ, mul_one, mul_one]

theorem chart_wedge_subset (d : D) : G.chart (G.base d) '' G.wedge d ⊆ G.carrierᶜ := by
  rintro _ ⟨_, ⟨⟨ρ, φ⟩, ⟨⟨hρ1, hρ2⟩, hφ⟩, rfl⟩, rfl⟩
  have hn := G.norm_of_wedge d ρ φ (by linarith)
  refine G.chart_notMem_carrier (by rw [mem_ball_zero_iff, hn]; exact hρ2) (by rw [hn]; exact hρ1)
    fun e he h => ?_
  rw [hn] at h
  exact G.gap_free d he hφ (mul_left_cancel₀ (ofReal_ne_zero.2 (by linarith : ρ ≠ 0)) h).symm

/-- A point of the sector after a dart. -/
def sectorPoint (d : D) : Sphere2 :=
  G.chart (G.base d) ((3 / 2 : ℝ) * (exp ((G.gap d / 2 : ℝ) * I) * G.point d))

/-- The region of the sector after a dart. -/
def sector (d : D) : Set Sphere2 := connectedComponentIn G.carrierᶜ (G.sectorPoint d)

theorem sectorPoint_mem (d : D) : G.sectorPoint d ∈ G.chart (G.base d) '' G.wedge d :=
  mem_image_of_mem _ ⟨(3 / 2, G.gap d / 2), ⟨⟨by norm_num, by norm_num⟩,
    by linarith [(G.gap_mem d).1], by linarith [(G.gap_mem d).1]⟩, rfl⟩

theorem sectorPoint_notMem (d : D) : G.sectorPoint d ∉ G.carrier :=
  G.chart_wedge_subset d (G.sectorPoint_mem d)

theorem continuousOn_chart_wedge (d : D) : ContinuousOn (G.chart (G.base d)) (G.wedge d) :=
  (G.continuousOn_chart _).mono <| by
    rintro _ ⟨⟨ρ, φ⟩, ⟨⟨hρ1, hρ2⟩, -⟩, rfl⟩
    rw [mem_ball_zero_iff, G.norm_of_wedge d ρ φ (by linarith)]; exact hρ2

theorem chart_wedge_subset_sector (d : D) : G.chart (G.base d) '' G.wedge d ⊆ G.sector d :=
  ((G.isPreconnected_wedge d).image _ (G.continuousOn_chart_wedge d)).subset_connectedComponentIn
    (G.sectorPoint_mem d) (G.chart_wedge_subset d)

/-- A point just after a ray lies in the sector after its dart. -/
theorem eventually_mem_wedge_after (d : D) {r₀ : ℝ} (hr₀ : r₀ ∈ Ioo (1 : ℝ) 2) :
    ∀ᶠ w in 𝓝 ((r₀ : ℂ) * G.point d), 0 < (w / G.point d).im → w ∈ G.wedge d := by
  have hg := (G.gap_mem d).1
  have hc : ContinuousAt (fun w : ℂ => (w / G.point d).arg) ((r₀ : ℂ) * G.point d) := by
    refine (continuousAt_arg ?_).comp (continuousAt_id.div_const _)
    simp only [mul_div_cancel_right₀ _ (G.point_ne_zero d)]
    exact ofReal_mem_slitPlane.2 (by linarith [hr₀.1])
  have h0 : ((r₀ : ℂ) * G.point d / G.point d).arg = 0 := by
    rw [mul_div_cancel_right₀ _ (G.point_ne_zero d), arg_ofReal_of_nonneg (by linarith [hr₀.1])]
  have hn : ‖(r₀ : ℂ) * G.point d‖ = r₀ := by
    rw [norm_mul, G.norm_point, Complex.norm_real, Real.norm_of_nonneg (by linarith [hr₀.1]),
      mul_one]
  filter_upwards [hc.eventually (h0.symm ▸ Iio_mem_nhds hg),
    (continuous_norm.continuousAt (x := (r₀ : ℂ) * G.point d)).eventually
      (hn.symm ▸ Ioo_mem_nhds hr₀.1 hr₀.2)] with w hw1 hw2 him
  refine ⟨(‖w‖, (w / G.point d).arg), ⟨hw2, arg_pos_of_im_pos him, hw1⟩, ?_⟩
  show (‖w‖ : ℂ) * (exp (((w / G.point d).arg : ℝ) * I) * G.point d) = w
  have e := norm_mul_exp_arg_mul_I (w / G.point d)
  rw [norm_div, G.norm_point, div_one] at e
  rw [← mul_assoc, e, div_mul_cancel₀ _ (G.point_ne_zero d)]
where
  arg_pos_of_im_pos {z : ℂ} (h : 0 < z.im) : 0 < z.arg :=
    lt_of_le_of_ne (arg_nonneg_iff.2 h.le) fun e => h.ne' ((arg_eq_zero_iff.1 e.symm).2)

theorem point_rotation (d : D) :
    G.point (G.rotation d) = exp ((G.gap d : ℝ) * I) * G.point d :=
  (G.rotation_next d).choose_spec.2.1

theorem base_symm (d : D) : G.base (G.rotation.symm d) = G.base d := by
  conv_rhs => rw [← G.rotation.apply_symm_apply d]
  rw [G.base_rotation]

/-- A point just before a ray lies in the sector after the dart before. -/
theorem eventually_mem_wedge_before (d : D) {r₀ : ℝ} (hr₀ : r₀ ∈ Ioo (1 : ℝ) 2) :
    ∀ᶠ w in 𝓝 ((r₀ : ℂ) * G.point d),
      (w / G.point d).im < 0 → w ∈ G.wedge (G.rotation.symm d) := by
  set e := G.rotation.symm d
  have hg := (G.gap_mem e).1
  have hp : G.point d = exp ((G.gap e : ℝ) * I) * G.point e := by
    rw [← G.point_rotation e, G.rotation.apply_symm_apply]
  have hc : ContinuousAt (fun w : ℂ => (w / G.point d).arg) ((r₀ : ℂ) * G.point d) := by
    refine (continuousAt_arg ?_).comp (continuousAt_id.div_const _)
    simp only [mul_div_cancel_right₀ _ (G.point_ne_zero d)]
    exact ofReal_mem_slitPlane.2 (by linarith [hr₀.1])
  have h0 : ((r₀ : ℂ) * G.point d / G.point d).arg = 0 := by
    rw [mul_div_cancel_right₀ _ (G.point_ne_zero d), arg_ofReal_of_nonneg (by linarith [hr₀.1])]
  have hn : ‖(r₀ : ℂ) * G.point d‖ = r₀ := by
    rw [norm_mul, G.norm_point, Complex.norm_real, Real.norm_of_nonneg (by linarith [hr₀.1]),
      mul_one]
  filter_upwards [hc.eventually (h0.symm ▸ Ioi_mem_nhds (by linarith : -G.gap e < 0)),
    (continuous_norm.continuousAt (x := (r₀ : ℂ) * G.point d)).eventually
      (hn.symm ▸ Ioo_mem_nhds hr₀.1 hr₀.2)] with w hw1 hw2 him
  have hneg : (w / G.point d).arg < 0 := arg_neg_iff.2 him
  have hw1' : -G.gap e < (w / G.point d).arg := hw1
  refine ⟨(‖w‖, G.gap e + (w / G.point d).arg), ⟨hw2, by linarith, by linarith⟩, ?_⟩
  show (‖w‖ : ℂ) * (exp (((G.gap e + (w / G.point d).arg : ℝ) : ℂ) * I) * G.point e) = w
  have e' := norm_mul_exp_arg_mul_I (w / G.point d)
  rw [norm_div, G.norm_point, div_one] at e'
  calc (‖w‖ : ℂ) * (exp (((G.gap e + (w / G.point d).arg : ℝ) : ℂ) * I) * G.point e)
      = (‖w‖ : ℂ) * exp (((w / G.point d).arg : ℝ) * I) * G.point d := by
        rw [hp, ofReal_add, add_mul, exp_add]; ring
    _ = w := by rw [e', div_mul_cancel₀ _ (G.point_ne_zero d)]

/-! ### Along an arc -/

/-- The direction across an arc, to the left. -/
def across (d : D) (t : ℝ) : E₃ :=
  normalVector (G.arc d t : E₃) (deriv (space (G.arc d)) t)

private theorem inner_normalVector (a b c : E₃) : ⟪normalVector a b, c⟫ = Link.frameDet a b c := by
  simp [normalVector, Link.frameDet, Matrix.det_fin_three, cross_apply, PiLp.inner_apply,
    Fin.sum_univ_three]
  ring

theorem inner_arc_deriv {d : D} {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ⟪(G.arc d t : E₃), deriv (space (G.arc d)) t⟫ = 0 := by
  have hd : DifferentiableAt ℝ (space (G.arc d)) t :=
    ((G.contDiffOn_arc d).differentiableOn one_ne_zero).differentiableAt (Ioo_mem_nhds ht.1 ht.2)
  have h := hd.hasDerivAt.inner ℝ hd.hasDerivAt
  have h2 : HasDerivAt (fun s => ⟪space (G.arc d) s, space (G.arc d) s⟫) 0 t :=
    (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq <| Eventually.of_forall fun s => by
      show ⟪(G.arc d s : E₃), (G.arc d s : E₃)⟫ = 1
      rw [real_inner_self_eq_norm_sq, show ‖(G.arc d s : E₃)‖ = 1 from
        mem_sphere_zero_iff_norm.1 (G.arc d s).2]
      norm_num
  have := h.unique h2
  simp only [space] at this ⊢
  linarith [real_inner_comm (G.arc d t : E₃) (deriv (fun x => (G.arc d x : E₃)) t)]

/-- Push the arc a little to one side and back on to the sphere. -/
def pushed (d : D) (t s : ℝ) : Sphere2 :=
  ⟨(‖(G.arc d t : E₃) + s • G.across d t‖)⁻¹ • ((G.arc d t : E₃) + s • G.across d t), by
    have h : ⟪(G.arc d t : E₃), G.across d t⟫ = 0 := by
      rw [real_inner_comm, across, inner_normalVector]
      simp [Link.frameDet, Matrix.det_fin_three]; ring
    have hne : (G.arc d t : E₃) + s • G.across d t ≠ 0 := fun h0 => by
      have := congrArg (fun x => ⟪(G.arc d t : E₃), x⟫) h0
      simp only [inner_add_right, inner_smul_right, h, inner_zero_right, mul_zero, add_zero,
        real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.1 (G.arc d t).2] at this
      norm_num at this
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hne)]⟩

theorem pushed_zero (d : D) (t : ℝ) : G.pushed d t 0 = G.arc d t :=
  Subtype.ext (by simp [pushed])

theorem pushed_inner {d : D} {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (s : ℝ) :
    ⟪(G.pushed d t s : E₃), deriv (space (G.arc d)) t⟫ = 0 ∧
      (0 < s → 0 < ⟪(G.pushed d t s : E₃), G.across d t⟫) ∧
      (s < 0 → ⟪(G.pushed d t s : E₃), G.across d t⟫ < 0) := by
  set γ := (G.arc d t : E₃)
  set γ' := deriv (space (G.arc d)) t
  have h0 : ⟪γ, γ'⟫ = 0 := G.inner_arc_deriv ht
  have h1 : ⟪G.across d t, γ'⟫ = 0 := by
    rw [across, inner_normalVector]; simp [Link.frameDet, Matrix.det_fin_three]; ring
  have h2 : ⟪γ, G.across d t⟫ = 0 := by
    rw [real_inner_comm, across, inner_normalVector]
    simp [Link.frameDet, Matrix.det_fin_three]; ring
  have hn : 0 < ‖γ + s • G.across d t‖ := norm_pos_iff.2 fun h => by
    have := congrArg (fun x => ⟪γ, x⟫) h
    simp only [inner_add_right, inner_smul_right, h2, inner_zero_right, mul_zero, add_zero,
      real_inner_self_eq_norm_sq, γ, mem_sphere_zero_iff_norm.1 (G.arc d t).2] at this
    norm_num at this
  have hne : G.across d t ≠ 0 := fun h => by
    have hγ : γ ≠ 0 := fun e => by
      have := mem_sphere_zero_iff_norm.1 (G.arc d t).2
      simp only [γ] at e
      simp [e] at this
    have := Link.frameDet_normalVector_pos hγ (b := γ') fun c e => G.deriv_arc_ne d t ht <| by
      have := congrArg (fun x => ⟪γ, x⟫) e
      simp only [inner_smul_right, real_inner_self_eq_norm_sq, h0, γ,
        mem_sphere_zero_iff_norm.1 (G.arc d t).2] at this
      show γ' = 0
      rw [e, show c = 0 by simpa using this.symm, zero_smul]
    rw [← inner_normalVector] at this
    exact this.ne' (by rw [show normalVector γ γ' = G.across d t from rfl, h, inner_zero_left])
  have hpos : 0 < ⟪G.across d t, G.across d t⟫ := real_inner_self_pos.2 hne
  have hv : ⟪(G.pushed d t s : E₃), G.across d t⟫ =
      ‖γ + s • G.across d t‖⁻¹ * (s * ⟪G.across d t, G.across d t⟫) := by
    show ⟪_ • (γ + s • G.across d t), _⟫ = _
    rw [inner_smul_left, inner_add_left, inner_smul_left, h2]
    simp [γ]
  refine ⟨?_, fun hs => hv ▸ by positivity, fun hs => hv ▸ ?_⟩
  · show ⟪_ • (γ + s • G.across d t), _⟫ = _
    rw [inner_smul_left, inner_add_left, inner_smul_left, h0, h1]
    simp
  · exact mul_neg_of_pos_of_neg (inv_pos.2 hn) (mul_neg_of_neg_of_pos hs hpos)

theorem continuousOn_pushed (d : D) :
    ContinuousOn (fun p : ℝ × ℝ => G.pushed d p.1 p.2) (Ioo 0 1 ×ˢ univ) := by
  refine Topology.IsInducing.subtypeVal.continuousOn_iff.2 ?_
  have h1 : ContinuousOn (space (G.arc d)) (Ioo 0 1) := (G.contDiffOn_arc d).continuousOn
  have h2 : ContinuousOn (deriv (space (G.arc d))) (Ioo 0 1) :=
    (G.contDiffOn_arc d).continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl
  have ha : ContinuousOn (fun p : ℝ × ℝ => (G.arc d p.1 : E₃)) (Ioo 0 1 ×ˢ univ) :=
    h1.comp continuous_fst.continuousOn fun p hp => hp.1
  have hb : ContinuousOn (fun p : ℝ × ℝ => deriv (space (G.arc d)) p.1) (Ioo 0 1 ×ˢ univ) :=
    h2.comp continuous_fst.continuousOn fun p hp => hp.1
  have hc : ContinuousOn (fun p : ℝ × ℝ => (G.arc d p.1 : E₃) + p.2 • G.across d p.1)
      (Ioo 0 1 ×ˢ univ) := by
    refine ha.add (continuous_snd.continuousOn.smul ?_)
    have hn : Continuous fun q : E₃ × E₃ => normalVector q.1 q.2 := by
      simp only [normalVector, cross_apply]
      fun_prop
    exact hn.comp_continuousOn (ha.prodMk hb)
  refine (hc.norm.inv₀ fun p hp h => ?_).smul hc
  have := G.pushed d p.1 p.2 |>.2
  simp [pushed, norm_eq_zero.1 h] at this

theorem isClosed_carrier [Finite V] [Finite D] : IsClosed G.carrier :=
  (isClosed_iUnion_of_finite fun v => ((isCompact_closedBall _ _).image_of_continuousOn
    ((G.continuousOn_chart v).mono closedBall_subset_ball)).isClosed).union
  (isClosed_iUnion_of_finite fun d =>
    (isCompact_Icc.image_of_continuousOn (G.continuousOn_arc d)).isClosed)

theorem arc_mem_carrier {d : D} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : G.arc d t ∈ G.carrier :=
  Or.inr (mem_iUnion.2 ⟨d, t, ht, rfl⟩)

/-- The inside of an arc meets no disc and no other arc. -/
theorem eq_of_arc_mem {d : D} {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (∀ v, G.arc d t ∉ G.chart v '' closedBall 0 1) ∧
      ∀ e s, s ∈ Icc (0 : ℝ) 1 → G.arc e s = G.arc d t →
        (e = d ∧ s = t) ∨ (e = G.flip d ∧ 1 - s = t) := by
  have h2 : ∀ e s, s ∈ Icc (0 : ℝ) 1 → G.arc e s = G.arc d t →
      (e = d ∧ s = t) ∨ (e = G.flip d ∧ 1 - s = t) := by
    intro e s hs h
    rcases G.eq_of_arc_eq (Ioo_subset_Icc_self ht) hs h.symm with rfl | rfl
    · exact Or.inl ⟨rfl, G.injOn_arc e hs (Ioo_subset_Icc_self ht) h⟩
    · rw [G.arc_flip] at h
      exact Or.inr ⟨rfl, G.injOn_arc d ⟨by linarith [hs.2], by linarith [hs.1]⟩
        (Ioo_subset_Icc_self ht) h⟩
  refine ⟨fun v => ?_, h2⟩
  rintro ⟨w, hw, e⟩
  obtain ⟨e', r, hv, ⟨hr, -⟩, rfl⟩ := (G.chart_mem_arcs v w (closedBall_subset_ball hw)).1
    (e ▸ mem_iUnion.2 ⟨d, t, Ioo_subset_Icc_self ht, rfl⟩)
  have hr1 : r = 1 := by
    simp [G.norm_point, abs_of_nonneg (zero_le_one.trans hr)] at hw
    linarith
  subst hr1
  rw [ofReal_one, one_mul, ← hv, ← G.arc_zero] at e
  rcases h2 e' 0 ⟨le_rfl, zero_le_one⟩ e with ⟨-, h⟩ | ⟨-, h⟩
  · linarith [ht.1]
  · linarith [ht.2]

/-- Near the middle of an arc the points pushed to either side are off the carrier. -/
theorem exists_pushed_notMem [Finite V] [Finite D] (d : D) {a b : ℝ} (ha : 0 < a) (hb : b < 1) :
    ∃ δ > 0, ∀ t ∈ Icc a b, ∀ s, s ≠ 0 → |s| < δ → G.pushed d t s ∉ G.carrier := by
  by_contra! hne
  have hne' : ∀ n : ℕ, ∃ t ∈ Icc a b, ∃ s, s ≠ 0 ∧ |s| < 1 / ((n : ℝ) + 1) ∧
      G.pushed d t s ∈ G.carrier := fun n => hne _ (by positivity)
  choose t ht s hs0 hs hmem using hne'
  obtain ⟨t₀, ht₀, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq ht
  have hsub : Icc a b ⊆ Ioo 0 1 := fun x hx => ⟨ha.trans_le hx.1, hx.2.trans_lt hb⟩
  have ht₀' := hsub ht₀
  have hslim : Tendsto (fun n => s (φ n)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => (hs (φ n)).le)
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
  have hplim : Tendsto (fun n => G.pushed d (t (φ n)) (s (φ n))) atTop (𝓝 (G.arc d t₀)) := by
    have hc := ((G.continuousOn_pushed d).continuousAt
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds
        (show (t₀, (0 : ℝ)) ∈ Ioo (0 : ℝ) 1 ×ˢ univ from ⟨ht₀', trivial⟩))).tendsto.comp
      (hlim.prodMk_nhds hslim)
    simpa [comp_def, G.pushed_zero] using hc
  -- only this arc comes near
  set F := (⋃ v, G.chart v '' closedBall 0 1) ∪
    ⋃ e ∈ {e | e ≠ d ∧ e ≠ G.flip d}, G.arc e '' Icc 0 1
  have hF : IsClosed F := (isClosed_iUnion_of_finite fun v => ((isCompact_closedBall _ _
      ).image_of_continuousOn
        ((G.continuousOn_chart v).mono closedBall_subset_ball)).isClosed).union
    ((Set.toFinite _).isClosed_biUnion fun e _ =>
      (isCompact_Icc.image_of_continuousOn (G.continuousOn_arc e)).isClosed)
  have hmemF : G.arc d t₀ ∉ F := by
    rintro (h | h)
    · obtain ⟨v, hv⟩ := mem_iUnion.1 h
      exact (G.eq_of_arc_mem ht₀').1 v hv
    · obtain ⟨e, he, u, hu, h⟩ := mem_iUnion₂.1 h
      rcases (G.eq_of_arc_mem ht₀').2 e u hu h with ⟨h, -⟩ | ⟨h, -⟩
      exacts [he.1 h, he.2 h]
  have hon : ∀ᶠ n in atTop, ∃ u ∈ Icc (0 : ℝ) 1,
      G.arc d u = G.pushed d (t (φ n)) (s (φ n)) := by
    filter_upwards [hplim.eventually (hF.isOpen_compl.mem_nhds hmemF)] with n hn
    rcases hmem (φ n) with h | h
    · exact absurd (Or.inl h) hn
    · obtain ⟨e, u, hu, h⟩ := mem_iUnion.1 h
      by_cases h1 : e = d
      · exact ⟨u, hu, h1 ▸ h⟩
      by_cases h2 : e = G.flip d
      · rw [h2, G.arc_flip] at h
        exact ⟨1 - u, ⟨by linarith [hu.2], by linarith [hu.1]⟩, h⟩
      · exact absurd (Or.inr (mem_biUnion (s := {e | e ≠ d ∧ e ≠ G.flip d}) (x := e)
          (t := fun e => G.arc e '' Icc 0 1) ⟨h1, h2⟩
          ⟨u, hu, h⟩)) hn
  -- and it is crossed only once
  have h2c : ContinuousOn (deriv (space (G.arc d))) (Ioo 0 1) :=
    (G.contDiffOn_arc d).continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl
  obtain ⟨η, hη, hηpos⟩ : ∃ η > 0, ∀ u ∈ ball t₀ η, ∀ v ∈ ball t₀ η, u ∈ Ioo (0 : ℝ) 1 ∧
      0 < ⟪deriv (space (G.arc d)) u, deriv (space (G.arc d)) v⟫ := by
    have hat := h2c.continuousAt (isOpen_Ioo.mem_nhds ht₀')
    have hc : ContinuousAt (fun p : ℝ × ℝ =>
        ⟪deriv (space (G.arc d)) p.1, deriv (space (G.arc d)) p.2⟫) (t₀, t₀) :=
      ContinuousAt.inner (𝕜 := ℝ) (hat.comp_of_eq continuous_fst.continuousAt rfl)
        (hat.comp_of_eq continuous_snd.continuousAt rfl)
    obtain ⟨η, hη, h⟩ := Metric.mem_nhds_iff.1 <| Filter.inter_mem
      (prod_mem_nhds (isOpen_Ioo.mem_nhds ht₀') (isOpen_Ioo.mem_nhds ht₀'))
      (hc.preimage_mem_nhds (Ioi_mem_nhds (real_inner_self_pos.2 (G.deriv_arc_ne d t₀ ht₀'))))
    refine ⟨η, hη, fun u hu v hv => ?_⟩
    have hm := h (show (u, v) ∈ ball (t₀, t₀) η by
      rw [← ball_prod_same]; exact ⟨hu, hv⟩)
    exact ⟨hm.1.1, hm.2⟩
  set Z := G.arc d '' (Icc 0 1 \ ball t₀ η)
  have hZ : IsClosed Z := ((isCompact_Icc.diff isOpen_ball).image_of_continuousOn
    ((G.continuousOn_arc d).mono sdiff_subset)).isClosed
  have hZ' : G.arc d t₀ ∉ Z := by
    rintro ⟨u, hu, e⟩
    exact hu.2 (G.injOn_arc d hu.1 (Ioo_subset_Icc_self ht₀') e ▸ mem_ball_self hη)
  obtain ⟨n, ⟨u, hu, hue⟩, hnZ, hnt⟩ := (hon.and ((hplim.eventually
    (hZ.isOpen_compl.mem_nhds hZ')).and (hlim.eventually (ball_mem_nhds t₀ hη)))).exists
  have hu' : u ∈ ball t₀ η := by_contra fun h => hnZ ⟨u, ⟨hu, h⟩, hue⟩
  set τ := t (φ n)
  obtain ⟨hτI, -⟩ := hηpos τ hnt τ hnt
  obtain ⟨h0, hp, hm⟩ := G.pushed_inner hτI (s (φ n))
  have hderiv : ∀ x ∈ ball t₀ η, HasDerivAt
      (fun y => ⟪space (G.arc d) y, deriv (space (G.arc d)) τ⟫)
      ⟪deriv (space (G.arc d)) x, deriv (space (G.arc d)) τ⟫ x := fun x hx => by
    have hdx : DifferentiableAt ℝ (space (G.arc d)) x :=
      ((G.contDiffOn_arc d).differentiableOn one_ne_zero).differentiableAt
        (isOpen_Ioo.mem_nhds (hηpos x hx x hx).1)
    simpa using hdx.hasDerivAt.inner ℝ (hasDerivAt_const x (deriv (space (G.arc d)) τ))
  have hmono : StrictMonoOn (fun x => ⟪space (G.arc d) x, deriv (space (G.arc d)) τ⟫)
      (ball t₀ η) := by
    refine strictMonoOn_of_deriv_pos (convex_ball _ _)
      (fun x hx => (hderiv x hx).continuousAt.continuousWithinAt) fun x hx => ?_
    rw [interior_eq_iff_isOpen.2 isOpen_ball] at hx
    rw [(hderiv x hx).deriv]
    exact (hηpos x hx τ hnt).2
  have huτ : u = τ := hmono.injOn hu' hnt <| by
    show ⟪(G.arc d u : E₃), _⟫ = ⟪(G.arc d τ : E₃), _⟫
    rw [hue, h0, G.inner_arc_deriv hτI]
  have hzero : ⟪(G.arc d τ : E₃), G.across d τ⟫ = 0 := by
    rw [real_inner_comm, across, inner_normalVector]
    simp [Link.frameDet, Matrix.det_fin_three]; ring
  rw [← hue, huτ] at hp hm
  rcases (hs0 (φ n)).lt_or_gt with h | h
  · linarith [hm h]
  · linarith [hp h]

/-- Just after it leaves its vertex an arc runs out along its ray. -/
theorem exists_radial (d : D) : ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioc 0 δ,
    ∃ r ∈ Ioo (1 : ℝ) 2, G.arc d t = G.chart (G.base d) (r * G.point d) := by
  classical
  have hopen := G.isOpen_image_chart (G.base d) isOpen_ball subset_rfl
  have h0 : G.arc d 0 ∈ G.chart (G.base d) '' ball 0 2 :=
    ⟨_, G.point_mem_ball d, (G.arc_zero d).symm⟩
  have hw := (G.continuousOn_arc d 0 ⟨le_rfl, zero_le_one⟩).preimage_mem_nhdsWithin
    (hopen.mem_nhds h0)
  have hinj := G.injOn_chart (G.base d)
  -- pick a small neighbourhood of the point that meets the other rays only on this one
  obtain ⟨ε, hε, hsep⟩ : ∃ ε > 0, ∀ (e : D) (r : ℝ), G.base e = G.base d → 1 ≤ r →
      dist ((r : ℂ) * G.point e) (G.point d) < ε → e = d := by
    obtain ⟨θ₁, hθ₁⟩ : ∃ θ, θ = G.gap d := ⟨_, rfl⟩
    obtain ⟨θ₂, hθ₂⟩ : ∃ θ, θ = G.gap (G.rotation.symm d) := ⟨_, rfl⟩
    obtain ⟨δ', hδ', hafter⟩ := Metric.mem_nhds_iff.1 <|
      ((continuousAt_arg (show G.point d / G.point d ∈ slitPlane by
        rw [div_self (G.point_ne_zero d)]; exact one_mem_slitPlane)).comp_of_eq
          (continuousAt_id.div_const (G.point d)) rfl).preimage_mem_nhds
        (show Ioo (-θ₂) θ₁ ∈ 𝓝 ((id (G.point d) / G.point d).arg) by
          rw [id, div_self (G.point_ne_zero d), arg_one]
          exact Ioo_mem_nhds (by rw [hθ₂]; linarith [(G.gap_mem (G.rotation.symm d)).1])
            (hθ₁ ▸ (G.gap_mem d).1))
    refine ⟨δ', hδ', fun e r he hr hd => ?_⟩
    by_contra hne
    have hin := hafter (mem_ball.2 hd)
    change ((r : ℂ) * G.point e / G.point d).arg ∈ Ioo (-θ₂) θ₁ at hin
    have hq : ((r : ℂ) * G.point e / G.point d).arg = (G.point e / G.point d).arg := by
      rw [mul_div_assoc, arg_real_mul _ (by linarith)]
    rw [hq] at hin
    set α := (G.point e / G.point d).arg
    have hpe : G.point e = exp ((α : ℝ) * I) * G.point d := by
      have := norm_mul_exp_arg_mul_I (G.point e / G.point d)
      rw [norm_div, G.norm_point, G.norm_point, div_one, ofReal_one, one_mul] at this
      rw [show (α : ℝ) = (G.point e / G.point d).arg from rfl, this,
        div_mul_cancel₀ _ (G.point_ne_zero d)]
    rcases lt_trichotomy α 0 with h | h | h
    · refine G.gap_free (G.rotation.symm d) (he.trans (G.base_symm d).symm)
        (φ := θ₂ + α) ⟨by linarith [hin.1], by linarith⟩ ?_
      rw [hpe]
      conv_lhs => rw [← G.rotation.apply_symm_apply d, G.point_rotation]
      rw [← hθ₂, ofReal_add, add_mul, exp_add]
      ring
    · exact hne (G.eq_of_point_eq he (by rw [hpe, h]; simp))
    · exact G.gap_free d he ⟨h, hθ₁ ▸ hin.2⟩ hpe
  have hsmall := (G.continuousOn_arc d 0 ⟨le_rfl, zero_le_one⟩).preimage_mem_nhdsWithin
    ((G.isOpen_image_chart (G.base d) (isOpen_ball.inter isOpen_ball) inter_subset_left
      (U := ball 0 2 ∩ ball (G.point d) ε)).mem_nhds
      ⟨_, ⟨G.point_mem_ball d, mem_ball_self hε⟩, (G.arc_zero d).symm⟩)
  obtain ⟨u, hu, hsub⟩ := mem_nhdsWithin_iff.1 (Filter.inter_mem hw hsmall)
  refine ⟨min (u / 2) (1 / 2), ⟨by positivity, (min_le_right _ _).trans_lt (by norm_num)⟩,
    fun t ht => ?_⟩
  have ht1 : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.trans ((min_le_right _ _).trans (by norm_num))⟩
  obtain ⟨-, w, ⟨hw2, hwε⟩, hwt⟩ := hsub ⟨mem_ball_zero_iff.2 (by
    rw [Real.norm_of_nonneg ht.1.le]; linarith [ht.2, min_le_left (u / 2) (1 / 2)]), ht1⟩
  obtain ⟨e, r, he, ⟨hr1, hr2⟩, rfl⟩ :=
    (G.chart_mem_arcs _ w hw2).1 (mem_iUnion.2 ⟨d, t, ht1, hwt.symm⟩)
  obtain rfl := hsep e r he hr1 (mem_ball.1 hwε)
  refine ⟨r, ⟨lt_of_le_of_ne hr1 fun h => ?_, hr2⟩, hwt.symm⟩
  rw [← h, ofReal_one, one_mul, ← G.arc_zero] at hwt
  linarith [G.injOn_arc e ⟨le_rfl, zero_le_one⟩ ht1 hwt, ht.1]

theorem continuousOn_invFunOn_chart (v : V) :
    ContinuousOn (invFunOn (G.chart v) (ball 0 2)) (G.chart v '' ball 0 2) := by
  rw [_root_.continuousOn_iff']
  intro U hU
  refine ⟨G.chart v '' (U ∩ ball 0 2), G.isOpen_image_chart v (hU.inter isOpen_ball)
    inter_subset_right, ?_⟩
  ext x
  constructor
  · rintro ⟨hx, hxI⟩
    exact ⟨⟨_, ⟨hx, invFunOn_mem hxI⟩, invFunOn_eq hxI⟩, hxI⟩
  · rintro ⟨⟨w, ⟨hwU, hw⟩, rfl⟩, hxI⟩
    exact ⟨by rwa [mem_preimage, (G.injOn_chart v).leftInvOn_invFunOn hw], hxI⟩

theorem differentiableAt_chart (v : V) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 2) :
    DifferentiableAt ℝ (space (G.chart v)) w :=
  ((G.contDiffOn_chart v).differentiableOn (by simp)).differentiableAt (isOpen_ball.mem_nhds hw)

/-- Near its start the velocity of an arc points out along its ray. -/
theorem exists_velocity (d : D) : ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo 0 δ,
    ∃ r ∈ Ioo (1 : ℝ) 2, ∃ c > (0 : ℝ), G.arc d t = G.chart (G.base d) (r * G.point d) ∧
      deriv (space (G.arc d)) t =
        c • fderiv ℝ (space (G.chart (G.base d))) (r * G.point d) (G.point d) := by
  obtain ⟨δ, hδ, hrad⟩ := G.exists_radial d
  set C := G.chart (G.base d)
  set p := G.point d
  set R : ℝ → ℝ := fun τ => ‖invFunOn C (ball 0 2) (G.arc d τ)‖
  have hnorm : ∀ r : ℝ, 0 ≤ r → ‖(r : ℂ) * p‖ = r := fun r hr => by
    rw [norm_mul, G.norm_point, Complex.norm_real, Real.norm_of_nonneg hr, mul_one]
  have hball : ∀ r ∈ Ico (1 : ℝ) 2, (r : ℂ) * p ∈ ball (0 : ℂ) 2 := fun r hr => by
    rw [mem_ball_zero_iff, hnorm r (by linarith [hr.1])]; exact hr.2
  have hR : ∀ τ ∈ Icc 0 δ, R τ ∈ Ico (1 : ℝ) 2 ∧ G.arc d τ = C (R τ * p) := by
    intro τ hτ
    obtain ⟨r, hr, hτr⟩ : ∃ r ∈ Ico (1 : ℝ) 2, G.arc d τ = C (r * p) := by
      rcases eq_or_lt_of_le hτ.1 with rfl | h
      · exact ⟨1, by norm_num, by rw [ofReal_one, one_mul]; exact G.arc_zero d⟩
      · obtain ⟨r, hr, h'⟩ := hrad τ ⟨h, hτ.2⟩
        exact ⟨r, Ioo_subset_Ico_self hr, h'⟩
    have : R τ = r := by
      simp only [R]
      rw [hτr, (G.injOn_chart _).leftInvOn_invFunOn (hball r hr), hnorm r (by linarith [hr.1])]
    exact this.symm ▸ ⟨hr, hτr⟩
  have hRc : ContinuousOn R (Icc 0 δ) :=
    ((G.continuousOn_invFunOn_chart (G.base d)).comp
      ((G.continuousOn_arc d).mono (Icc_subset_Icc_right hδ.2.le))
      fun τ hτ => ⟨_, hball _ (hR τ hτ).1, (hR τ hτ).2.symm⟩).norm
  have hδI : Icc 0 δ ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right hδ.2.le
  have hRmono : StrictMonoOn R (Icc 0 δ) := by
    refine hRc.strictMonoOn_of_injOn_Icc hδ.1.le ?_ fun a ha b hb e => ?_
    · have h0 : R 0 = 1 := by
        simp only [R]
        rw [G.arc_zero, (G.injOn_chart _).leftInvOn_invFunOn (G.point_mem_ball d), G.norm_point]
      rw [h0]
      exact (hR δ ⟨hδ.1.le, le_rfl⟩).1.1
    · exact G.injOn_arc d (hδI ha) (hδI hb) (by rw [(hR a ha).2, (hR b hb).2, e])
  refine ⟨δ, hδ, fun t ht => ?_⟩
  have htI := Ioo_subset_Icc_self ht
  set r₀ := R t
  set L := fderiv ℝ (space C) (r₀ * p)
  have hr₀ : r₀ ∈ Ioo (1 : ℝ) 2 := by
    refine ⟨?_, (hR t htI).1.2⟩
    have h1 := hRmono ⟨le_rfl, hδ.1.le⟩ htI ht.1
    exact lt_of_le_of_lt (hR 0 ⟨le_rfl, hδ.1.le⟩).1.1 h1
  have hk : HasDerivAt (fun r : ℝ => space C (r * p)) (L p) r₀ := by
    have h1 : HasDerivAt (fun r : ℝ => (r : ℂ) * p) p r₀ := by
      simpa using (hasDerivAt_id r₀).ofReal_comp.mul_const p
    exact ((G.differentiableAt_chart _ (hball r₀ (Ioo_subset_Ico_self hr₀))).hasFDerivAt
      ).comp_hasDerivAt r₀ h1
  have hdet := G.chartDet_pos (G.base d) _ (hball r₀ (Ioo_subset_Ico_self hr₀))
  have hLp : L p ≠ 0 := fun h => by
    -- a positive chart has injective derivative
    have hp : p = (p.re : ℝ) • (1 : ℂ) + (p.im : ℝ) • I := by simp
    rw [hp, map_add, map_smul, map_smul] at h
    have e1 : Link.frameDet (C (r₀ * p) : E₃) (p.re • L 1 + p.im • L I) (L I) =
        p.re * Link.frameDet (C (r₀ * p) : E₃) (L 1) (L I) := by
      simp [Link.frameDet, Matrix.det_fin_three]; ring
    have e2 : Link.frameDet (C (r₀ * p) : E₃) (L 1) (p.re • L 1 + p.im • L I) =
        p.im * Link.frameDet (C (r₀ * p) : E₃) (L 1) (L I) := by
      simp [Link.frameDet, Matrix.det_fin_three]; ring
    rw [h] at e1 e2
    have z1 : p.re = 0 :=
      (mul_eq_zero.1 (e1.symm.trans (by simp [Link.frameDet, Matrix.det_fin_three]))).resolve_right
        hdet.ne'
    have z2 : p.im = 0 :=
      (mul_eq_zero.1 (e2.symm.trans (by simp [Link.frameDet, Matrix.det_fin_three]))).resolve_right
        hdet.ne'
    exact G.point_ne_zero d (Complex.ext z1 z2)
  have hRt : Tendsto R (𝓝[≠] t) (𝓝[≠] r₀) := by
    refine tendsto_nhdsWithin_iff.2 ⟨((hRc.continuousAt (Icc_mem_nhds ht.1 ht.2)).tendsto).mono_left
      nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)] with τ hne hτ
    exact fun e => hne (hRmono.injOn hτ htI e)
  have hslope : Tendsto (slope (space (G.arc d)) t) (𝓝[≠] t) (𝓝 (deriv (space (G.arc d)) t)) :=
    (((G.contDiffOn_arc d).differentiableOn one_ne_zero).differentiableAt
      (Ioo_mem_nhds ht.1 (ht.2.trans hδ.2))).hasDerivAt.tendsto_slope
  have hks := hk.tendsto_slope.comp hRt
  have hev : slope (space (G.arc d)) t =ᶠ[𝓝[≠] t]
      fun τ => slope R t τ • slope (fun r : ℝ => space C (r * p)) r₀ (R τ) := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)] with τ hne hτ
    have hne' : R τ - r₀ ≠ 0 := sub_ne_zero.2 fun e => hne (hRmono.injOn hτ htI e)
    simp only [slope_def_module, smul_smul, space]
    rw [(hR τ hτ).2, (hR t htI).2]
    congr 1
    rw [smul_eq_mul]
    show (τ - t)⁻¹ = (τ - t)⁻¹ * (R τ - r₀) * (R τ - r₀)⁻¹
    field_simp
  have hLL : (0 : ℝ) < ⟪L p, L p⟫ := real_inner_self_pos.2 hLp
  set c := ⟪deriv (space (G.arc d)) t, L p⟫ / ⟪L p, L p⟫
  have hcl : Tendsto (slope R t) (𝓝[≠] t) (𝓝 c) := by
    refine ((hslope.inner (tendsto_const_nhds (x := L p))).div
      (hks.inner (tendsto_const_nhds (x := L p))) hLL.ne').congr' ?_
    filter_upwards [hev, (hks.inner (tendsto_const_nhds (x := L p))).eventually
      (isOpen_ne.mem_nhds hLL.ne')] with τ he hn
    simp only [he, inner_smul_left, comp_apply, conj_trivial, Pi.div_apply]
    exact mul_div_cancel_right₀ _ hn
  have heq : deriv (space (G.arc d)) t = c • L p :=
    tendsto_nhds_unique hslope ((hcl.smul hks).congr' hev.symm)
  have hc0 : 0 ≤ c := by
    refine ge_of_tendsto hcl ?_
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)] with τ hne hτ
    rw [slope_def_field]
    rcases (Ne.lt_or_gt hne) with h | h
    · exact div_nonneg_of_nonpos (sub_nonpos.2 (hRmono hτ htI h).le) (by linarith)
    · exact div_nonneg (sub_nonneg.2 (hRmono htI hτ h).le) (by linarith)
  refine ⟨r₀, hr₀, c, lt_of_le_of_ne hc0 fun h => ?_, (hR t htI).2, heq⟩
  exact G.deriv_arc_ne d t ⟨ht.1, ht.2.trans hδ.2⟩ (heq.trans (by rw [← h, zero_smul]))

/-- To first order a point of the level of `x` is to the left of the ray exactly when it is
positive on `n`, if `x` increases along the ray and `n` across it. -/
private theorem eventually_side {C : ℂ → E₃} {L : ℂ →L[ℝ] E₃} {p : ℂ} {r : ℝ} (hp : ‖p‖ = 1)
    (hC : HasFDerivAt C L (r * p)) {x n : E₃} (hx : ⟪C (r * p), x⟫ = 0)
    (hn : ⟪C (r * p), n⟫ = 0) (hgp : ⟪L p, n⟫ = 0) (hkp : 0 < ⟪L p, x⟫)
    (hg : 0 < ⟪L (I * p), n⟫) :
    ∀ᶠ w in 𝓝 ((r : ℂ) * p), ⟪C w, x⟫ = 0 →
      (0 < ⟪C w, n⟫ → 0 < (w / p).im) ∧ (⟪C w, n⟫ < 0 → (w / p).im < 0) := by
  set w₀ := (r : ℂ) * p
  set k := ⟪L p, x⟫
  set k' := ⟪L (I * p), x⟫
  set g := ⟪L (I * p), n⟫
  set C' := 2 * |k'| / k + 1
  have hC' : 0 < C' := by positivity
  set B := max ‖n‖ ‖x‖ + 1
  have hB : 0 < B := by positivity
  set ε := min (k / 2) (g / (2 * (1 + C')))
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  filter_upwards [hC.isLittleO.def (div_pos hε hB)] with w hlin hK
  have hp0 : p ≠ 0 := fun h => by simp [h] at hp
  set a := (w / p).re - r
  set b := (w / p).im
  have hwsub : w - w₀ = a • p + b • (I * p) := by
    have e : w / p * p = w := div_mul_cancel₀ _ hp0
    have hq : w / p = ((w / p).re : ℂ) + ((w / p).im : ℂ) * I := (re_add_im _).symm
    rw [hq] at e
    simp only [Complex.real_smul, a, b, ofReal_sub, w₀]
    linear_combination (-1 : ℂ) * e
  have hh : ‖w - w₀‖ ≤ |a| + |b| := by
    rw [hwsub]
    refine (norm_add_le _ _).trans ?_
    simp [hp]
  set ρ := C w - C w₀ - L (w - w₀)
  have hres : ∀ y : E₃, ‖y‖ ≤ B → |⟪ρ, y⟫| ≤ ε * (|a| + |b|) := fun y hy => by
    refine (abs_real_inner_le_norm _ _).trans ?_
    calc ‖ρ‖ * ‖y‖ ≤ ε / B * ‖w - w₀‖ * B := mul_le_mul hlin hy (norm_nonneg _) (by positivity)
      _ = ε * ‖w - w₀‖ := by field_simp
      _ ≤ _ := by gcongr
  have hexp : ∀ y : E₃, ⟪C w₀, y⟫ = 0 →
      ⟪C w, y⟫ = a * ⟪L p, y⟫ + b * ⟪L (I * p), y⟫ + ⟪ρ, y⟫ := fun y hy => by
    have : C w = C w₀ + (a • L p + b • L (I * p)) + ρ := by
      simp only [ρ, hwsub, map_add, map_smul]; abel
    rw [this]
    simp [inner_add_left, inner_smul_left, hy]
  have hKe := hexp x hx
  have hJe := hexp n hn
  rw [hK] at hKe
  rw [hgp, mul_zero, zero_add] at hJe
  have h1 := hres x ((le_max_right ‖n‖ ‖x‖).trans (by simp [B]))
  have h2 := hres n ((le_max_left ‖n‖ ‖x‖).trans (by simp [B]))
  have hε1 : ε ≤ k / 2 := min_le_left _ _
  have hε2 : ε * (1 + C') ≤ g / 2 := by
    calc ε * (1 + C') ≤ g / (2 * (1 + C')) * (1 + C') := by gcongr; exact min_le_right _ _
      _ = g / 2 := by field_simp
  have hab : |a| ≤ C' * |b| := by
    have e1 : |a * k| ≤ |b * k'| + |⟪ρ, x⟫| := by
      rw [show a * k = -(b * k') - ⟪ρ, x⟫ by simp only [k, k']; linarith]
      exact (abs_sub _ _).trans (by rw [abs_neg])
    rw [abs_mul, abs_of_pos hkp, abs_mul] at e1
    have e2 : |a| * k ≤ (2 * |k'| + k) * |b| := by
      nlinarith [abs_nonneg a, abs_nonneg b, mul_le_mul_of_nonneg_right hε1 (abs_nonneg a),
        mul_le_mul_of_nonneg_right hε1 (abs_nonneg b)]
    rw [show C' * |b| = (2 * |k'| + k) * |b| / k by simp only [C']; field_simp,
      le_div_iff₀ hkp]
    exact e2
  have hJb : |⟪C w, n⟫ - b * g| ≤ g / 2 * |b| := by
    rw [hJe, add_sub_cancel_left]
    refine h2.trans ?_
    calc ε * (|a| + |b|) ≤ ε * ((1 + C') * |b|) := by gcongr; linarith
      _ ≤ g / 2 * |b| := by rw [← mul_assoc]; gcongr
  obtain ⟨l1, l2⟩ := abs_le.1 hJb
  constructor <;> intro hs'
  · by_contra hcon
    rw [abs_of_nonpos (not_lt.1 hcon)] at l1 l2
    linarith [mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hcon) hg.le]
  · by_contra hcon
    rw [abs_of_nonneg (not_lt.1 hcon)] at l1 l2
    linarith [mul_nonneg (not_lt.1 hcon) hg.le]

/-- The products with the vector across a curve running out along a ray. -/
private theorem inner_across_ray (L : ℂ →L[ℝ] E₃) {p : ℂ} (hp : ‖p‖ = 1) (γ : E₃) (c : ℝ) :
    ⟪L (I * p), normalVector γ (c • L p)⟫ = c * Link.frameDet γ (L 1) (L I) ∧
      ⟪L p, normalVector γ (c • L p)⟫ = 0 ∧ ⟪γ, normalVector γ (c • L p)⟫ = 0 := by
  have hLp : L p = p.re • L 1 + p.im • L I := by
    rw [← map_smul, ← map_smul, ← map_add]; congr 1; simp
  have hLip : L (I * p) = (-p.im) • L 1 + p.re • L I := by
    rw [← map_smul, ← map_smul, ← map_add]; congr 1; apply Complex.ext <;> simp
  have hnormsq : p.re ^ 2 + p.im ^ 2 = 1 := by
    rw [← sq_norm_sub_sq_re p, hp]; ring
  refine ⟨?_, ?_, ?_⟩ <;> rw [real_inner_comm, inner_normalVector]
  · rw [hLip, hLp, show c * Link.frameDet γ (L 1) (L I) =
      c * (p.re ^ 2 + p.im ^ 2) * Link.frameDet γ (L 1) (L I) by rw [hnormsq, mul_one]]
    simp [Link.frameDet, Matrix.det_fin_three]; ring
  · simp [Link.frameDet, Matrix.det_fin_three]; ring
  · simp [Link.frameDet, Matrix.det_fin_three]; ring

/-- Near its start an arc, pushed to the left, is in the sector after it and, pushed to the right,
in the sector before it. -/
theorem exists_pushed_mem_sector (d : D) : ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo 0 δ, ∃ σ > (0 : ℝ),
    ∀ s, |s| < σ → (0 < s → G.pushed d t s ∈ G.sector d) ∧
      (s < 0 → G.pushed d t s ∈ G.sector (G.rotation.symm d)) := by
  obtain ⟨δ, hδ, hvel⟩ := G.exists_velocity d
  refine ⟨δ, hδ, fun t ht => ?_⟩
  obtain ⟨r, hr, c, hc, harc, hder⟩ := hvel t ht
  have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hδ.2⟩
  set C := G.chart (G.base d)
  set p := G.point d with hp
  set w₀ := (r : ℂ) * p
  have hw₀ : w₀ ∈ ball (0 : ℂ) 2 := by
    rw [mem_ball_zero_iff, norm_mul, G.norm_point, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [hr.1]), mul_one]
    exact hr.2
  set L := fderiv ℝ (space C) w₀
  set γ := (G.arc d t : E₃)
  set γ' := deriv (space (G.arc d)) t
  set n := G.across d t
  have hn : n = normalVector γ (c • L p) := by rw [← hder]; rfl
  have hdet : 0 < Link.frameDet γ (L 1) (L I) := by
    simp only [γ, harc]; exact G.chartDet_pos _ _ hw₀
  -- the two derivatives at the point
  obtain ⟨hg', hgp, hγn⟩ := inner_across_ray L (G.norm_point d) γ c
  rw [← hn] at hg' hgp hγn
  have hg : 0 < ⟪L (I * p), n⟫ := by rw [hg']; positivity
  have hkp : 0 < ⟪L p, γ'⟫ := by
    have hne : L p ≠ 0 := fun h => G.deriv_arc_ne d t ht' (hder.trans (by rw [h, smul_zero]))
    rw [show γ' = c • L p from hder, inner_smul_right]
    exact mul_pos hc (real_inner_self_pos.2 hne)
  have hγ : (C w₀ : E₃) = γ := by simp only [γ, harc, w₀]
  have hside := eventually_side (G.norm_point d)
    (G.differentiableAt_chart (G.base d) hw₀).hasFDerivAt
    (x := γ') (n := n) (by
      show ⟪(C w₀ : E₃), γ'⟫ = 0
      rw [hγ]; exact G.inner_arc_deriv ht')
    (by show ⟪(C w₀ : E₃), n⟫ = 0
        rw [hγ]; exact hγn)
    hgp hkp hg
  obtain ⟨U, hUsub, hUo, hw₀U⟩ := _root_.mem_nhds_iff.1 <| Filter.inter_mem hside <|
    Filter.inter_mem (isOpen_ball.mem_nhds hw₀) <| Filter.inter_mem
      (G.eventually_mem_wedge_after d hr) (G.eventually_mem_wedge_before d hr)
  have himg : G.arc d t ∈ C '' U := ⟨w₀, hw₀U, harc.symm⟩
  have hcont : ContinuousAt (fun s => G.pushed d t s) 0 :=
    ContinuousAt.comp (g := fun q : ℝ × ℝ => G.pushed d q.1 q.2) (f := fun s : ℝ => (t, s))
      ((G.continuousOn_pushed d).continuousAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds
        (show (t, (0 : ℝ)) ∈ Ioo (0 : ℝ) 1 ×ˢ univ from ⟨ht', trivial⟩)))
      (continuousAt_const.prodMk continuousAt_id)
  obtain ⟨σ, hσ, hσU⟩ := Metric.mem_nhds_iff.1 (hcont.preimage_mem_nhds
    ((G.isOpen_image_chart _ hUo fun w hw => (hUsub hw).2.1).mem_nhds
      (by rwa [G.pushed_zero])))
  refine ⟨σ, hσ, fun s hs => ?_⟩
  obtain ⟨w, hwU, hw⟩ := hσU (show s ∈ ball (0 : ℝ) σ by simpa using hs)
  obtain ⟨hsd, -, hafter, hbefore⟩ := hUsub hwU
  obtain ⟨hK0, hJpos, hJneg⟩ := G.pushed_inner ht' s
  replace hw : C w = G.pushed d t s := hw
  rw [← hw] at hK0 hJpos hJneg
  rw [← hw]
  refine ⟨fun hs' => G.chart_wedge_subset_sector d
    (mem_image_of_mem _ (hafter ((hsd hK0).1 (hJpos hs')))), fun hs' => ?_⟩
  have := G.chart_wedge_subset_sector (G.rotation.symm d)
    (mem_image_of_mem _ (hbefore ((hsd hK0).2 (hJneg hs'))))
  rwa [G.base_symm] at this

theorem pushed_flip {d : D} {t : ℝ} (s : ℝ) :
    G.pushed (G.flip d) t s = G.pushed d (1 - t) (-s) := by
  have hd : deriv (space (G.arc (G.flip d))) t = -deriv (space (G.arc d)) (1 - t) := by
    rw [show space (G.arc (G.flip d)) = fun u => space (G.arc d) (1 - u) from
      funext fun u => by simp only [space, G.arc_flip]]
    exact deriv_comp_const_sub (f := space (G.arc d)) 1 t
  have ha : G.across (G.flip d) t = -G.across d (1 - t) := by
    simp only [across, hd, G.arc_flip, normalVector]
    rw [WithLp.ofLp_neg, map_neg, WithLp.toLp_neg]
  simp only [pushed, ha, G.arc_flip, smul_neg, neg_smul]

/-- The sector after a dart and the sector before the other end of its arc lie in one region. -/
theorem sector_side [Finite V] [Finite D] (d : D) :
    G.sector d = G.sector (G.rotation.symm (G.flip d)) := by
  obtain ⟨δ₁, hδ₁, h₁⟩ := G.exists_pushed_mem_sector d
  obtain ⟨δ₂, hδ₂, h₂⟩ := G.exists_pushed_mem_sector (G.flip d)
  set a := min δ₁ δ₂ / 3
  have ha : 0 < a := by have := hδ₁.1; have := hδ₂.1; positivity
  have ha' : a < δ₁ ∧ a < δ₂ ∧ a < 1 - a := by
    have := min_le_left δ₁ δ₂; have := min_le_right δ₁ δ₂
    refine ⟨?_, ?_, ?_⟩ <;> simp only [a] <;> linarith [hδ₁.1, hδ₁.2, hδ₂.1]
  obtain ⟨σ₁, hσ₁, k₁⟩ := h₁ a ⟨ha, ha'.1⟩
  obtain ⟨σ₂, hσ₂, k₂⟩ := h₂ a ⟨ha, ha'.2.1⟩
  obtain ⟨δ, hδ, hoff⟩ := G.exists_pushed_notMem d ha (by linarith : (1 - a) < 1)
  set s := min (min σ₁ σ₂) δ / 2
  have hs : 0 < s := by positivity
  have hs' : s < σ₁ ∧ s < σ₂ ∧ s < δ := by
    have := min_le_left (min σ₁ σ₂) δ; have := min_le_right (min σ₁ σ₂) δ
    have := min_le_left σ₁ σ₂; have := min_le_right σ₁ σ₂
    refine ⟨?_, ?_, ?_⟩ <;> simp only [s] <;> linarith
  have hpre : IsPreconnected ((fun u => G.pushed d u s) '' Icc a (1 - a)) :=
    isPreconnected_Icc.image _ (ContinuousOn.comp (g := fun q : ℝ × ℝ => G.pushed d q.1 q.2)
      (f := fun u : ℝ => (u, s)) (G.continuousOn_pushed d) (by fun_prop)
      fun u hu => ⟨⟨ha.trans_le hu.1, by linarith [hu.2]⟩, trivial⟩)
  have hsub := hpre.subset_connectedComponentIn (mem_image_of_mem _ ⟨le_rfl, ha'.2.2.le⟩)
    (F := G.carrierᶜ) (by
      rintro _ ⟨u, hu, rfl⟩
      exact hoff u hu s hs.ne' (by rw [abs_of_pos hs]; exact hs'.2.2))
  have e₁ := (k₁ s (by rw [abs_of_pos hs]; exact hs'.1)).1 hs
  have e₂ := (k₂ (-s) (by rw [abs_neg, abs_of_pos hs]; exact hs'.2.1)).2 (neg_neg_iff_pos.2 hs)
  rw [G.pushed_flip, neg_neg] at e₂
  have := hsub (mem_image_of_mem _ ⟨ha'.2.2.le, le_rfl⟩)
  rw [sector, sector, connectedComponentIn_eq e₁, connectedComponentIn_eq e₂]
  exact connectedComponentIn_eq this

end SphereGraph

end Canon.PropertyR

end
