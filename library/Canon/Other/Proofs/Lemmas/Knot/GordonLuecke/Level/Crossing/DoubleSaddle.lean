import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Level.Crossing.SaddleJoins
import Canon.Other.Proofs.Lemmas.Topology.OneManifoldBoundary
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# A fibre through two saddles

A map to the plane on a compact set of a metric space has, at one value, two saddles: in
coordinates `(u, v, w)` about each of them it reads `(u, f u ± v w)` up to that value. Everywhere
else on the fibre the map has a coordinate completing it, up to the frontier. So outside two boxes
about the saddles the fibre is a compact one-manifold with boundary: its arcs join the eight exits
of the boxes in pairs, or to ends on the frontier.

## Main definitions

* `Canon.GordonLuecke.DoubleSaddle`, `Canon.GordonLuecke.DoubleSaddle.next`
* `Canon.GordonLuecke.DoubleSaddle.IsEndOf`

## Main results

* `Canon.GordonLuecke.DoubleSaddle.exists_isEndOf`
-/

noncomputable section

open Set Metric Filter Topology Function

namespace Canon.GordonLuecke

/-- The sign with which the product of the two coordinates enters at a saddle. -/
def saddleSign (c : Bool) : ℝ := bif c then -1 else 1

/-- Boxes about two saddles of a map to the plane on one fibre in a compact set, and coordinates
completing the map at the other points of that fibre. -/
structure DoubleSaddle (X : Type*) [MetricSpace X] where
  /-- The map. -/
  map : X → ℝ × ℝ
  /-- The value with two saddles over it. -/
  value : ℝ × ℝ
  /-- The compact set. -/
  domain : Set X
  /-- The coordinates about the saddles. -/
  chart : Bool → OpenPartialHomeomorph X (ℝ × ℝ × ℝ)
  /-- The second value on the curve of each fold, by the first. -/
  fold : Bool → ℝ → ℝ
  /-- The size of the boxes. -/
  radius : ℝ
  isCompact_domain : IsCompact domain
  continuousOn_map : ContinuousOn map domain
  fold_zero : ∀ c, fold c 0 = 0
  radius_pos : 0 < radius
  cube_subset : ∀ c, closedBall 0 radius ⊆ (chart c).target
  map_chart : ∀ c, ∀ t ∈ (chart c).target, map ((chart c).symm t) =
    (value.1 + t.1, value.2 + fold c t.1 + saddleSign c * (t.2.1 * t.2.2))
  box_subset : ∀ c, (chart c).symm '' closedBall 0 radius ⊆ interior domain
  disjoint_box : Disjoint ((chart false).symm '' closedBall 0 radius)
    ((chart true).symm '' closedBall 0 radius)
  interior_chart : ∀ z ∈ interior domain, map z = value →
    (∀ c, z ∉ (chart c).symm '' ball 0 radius) →
      ∃ e : OpenPartialHomeomorph X ((ℝ × ℝ) × ℝ),
        z ∈ e.source ∧ ∀ x ∈ e.source, (e x).1 = map x
  frontier_chart : ∀ z ∈ frontier domain, map z = value →
    ∃ e : OpenPartialHomeomorph X ((ℝ × ℝ) × ℝ), z ∈ e.source ∧
      (∀ x ∈ e.source, (e x).1 = map x) ∧ ∀ x ∈ e.source, x ∈ domain ↔ 0 ≤ (e x).2

namespace DoubleSaddle

variable {X : Type*} [MetricSpace X] (J : DoubleSaddle X)

/-- The closed box about a saddle. -/
def box (c : Bool) : Set X := (J.chart c).symm '' closedBall 0 J.radius

/-- The open box about a saddle. -/
def openBox (c : Bool) : Set X := (J.chart c).symm '' ball 0 J.radius

/-- The coordinates of the exit at a half edge. -/
def exitCoord (h : HalfEdge) : ℝ × ℝ × ℝ :=
  (0, ![((J.radius, 0) : ℝ × ℝ), (0, J.radius), (-J.radius, 0), (0, -J.radius)] h.2)

/-- The exit at a half edge: where it leaves the box about its saddle. -/
def exit (h : HalfEdge) : X := (J.chart h.1).symm (J.exitCoord h)

/-- The fibre outside the open boxes. -/
def cut : Set X := {x ∈ J.domain | J.map x = J.value ∧ ∀ c, x ∉ J.openBox c}

/-- The fibre on the frontier: the ends. -/
def ends : Set X := {x ∈ frontier J.domain | J.map x = J.value}

theorem isClosed_domain : IsClosed J.domain := J.isCompact_domain.isClosed

theorem isCompact_box (c : Bool) : IsCompact (J.box c) :=
  (isCompact_closedBall _ _).image_of_continuousOn
    ((J.chart c).continuousOn_symm.mono (J.cube_subset c))

theorem isOpen_openBox (c : Bool) : IsOpen (J.openBox c) :=
  (J.chart c).isOpen_image_symm_of_subset_target isOpen_ball
    (ball_subset_closedBall.trans (J.cube_subset c))

theorem openBox_subset_box (c : Bool) : J.openBox c ⊆ J.box c :=
  image_mono ball_subset_closedBall

theorem disjoint_boxes {c c' : Bool} (h : c ≠ c') : Disjoint (J.box c) (J.box c') := by
  cases c <;> cases c'
  exacts [absurd rfl h, J.disjoint_box, J.disjoint_box.symm, absurd rfl h]

theorem mem_box_iff {c : Bool} {x : X} :
    x ∈ J.box c ↔ x ∈ (J.chart c).source ∧ ‖J.chart c x‖ ≤ J.radius := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    have hT := J.cube_subset c ht
    exact ⟨(J.chart c).map_target hT, by
      rw [(J.chart c).right_inv hT]; exact mem_closedBall_zero_iff.1 ht⟩
  · rintro ⟨hs, hn⟩
    exact ⟨_, mem_closedBall_zero_iff.2 hn, (J.chart c).left_inv hs⟩

theorem mem_openBox_iff {c : Bool} {x : X} :
    x ∈ J.openBox c ↔ x ∈ (J.chart c).source ∧ ‖J.chart c x‖ < J.radius := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    have hT := J.cube_subset c (ball_subset_closedBall ht)
    exact ⟨(J.chart c).map_target hT, by
      rw [(J.chart c).right_inv hT]; exact mem_ball_zero_iff.1 ht⟩
  · rintro ⟨hs, hn⟩
    exact ⟨_, mem_ball_zero_iff.2 hn, (J.chart c).left_inv hs⟩

/-- On the fibre the coordinates about a saddle have no first part and one of the others zero. -/
theorem coord_of_map_eq {c : Bool} {x : X} (hs : x ∈ (J.chart c).source) (hx : J.map x = J.value) :
    (J.chart c x).1 = 0 ∧ ((J.chart c x).2.1 = 0 ∨ (J.chart c x).2.2 = 0) := by
  have h := J.map_chart c _ ((J.chart c).map_source hs)
  rw [(J.chart c).left_inv hs, hx] at h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  have h1' : (J.chart c x).1 = 0 := by linarith
  refine ⟨h1', ?_⟩
  simp only [h1', J.fold_zero, add_zero] at h2
  have : saddleSign c ≠ 0 := by cases c <;> simp [saddleSign]
  exact mul_eq_zero.1 ((mul_eq_zero.1 (by linarith :
    saddleSign c * ((J.chart c x).2.1 * (J.chart c x).2.2) = 0)).resolve_left this)

theorem norm_exitCoord (h : HalfEdge) : ‖J.exitCoord h‖ = J.radius := by
  obtain ⟨c, i⟩ := h
  have := J.radius_pos.le
  fin_cases i <;> simp [exitCoord, Prod.norm_def, abs_of_pos J.radius_pos, this]

theorem chart_exit (h : HalfEdge) : J.chart h.1 (J.exit h) = J.exitCoord h :=
  (J.chart h.1).right_inv (J.cube_subset _ (mem_closedBall_zero_iff.2 (J.norm_exitCoord h).le))

theorem exit_mem_box (h : HalfEdge) : J.exit h ∈ J.box h.1 :=
  mem_image_of_mem _ (mem_closedBall_zero_iff.2 (J.norm_exitCoord h).le)

/-- The exit is on the fibre. -/
theorem map_exit (h : HalfEdge) : J.map (J.exit h) = J.value := by
  rw [exit, J.map_chart _ _ (J.cube_subset _ (mem_closedBall_zero_iff.2 (J.norm_exitCoord h).le))]
  obtain ⟨c, i⟩ := h
  fin_cases i <;> simp [exitCoord, J.fold_zero]

theorem exit_injective : Injective J.exit := by
  intro h h' he
  have hc : h.1 = h'.1 := by
    by_contra hne
    exact disjoint_left.1 (J.disjoint_boxes hne) (J.exit_mem_box h) (he ▸ J.exit_mem_box h')
  have := J.chart_exit h
  rw [he, hc, J.chart_exit h'] at this
  obtain ⟨c, i⟩ := h
  obtain ⟨c', i'⟩ := h'
  obtain rfl : c = c' := hc
  have hr := J.radius_pos.ne'
  fin_cases i <;> fin_cases i' <;>
    simp [exitCoord, hr] at this ⊢ <;> linarith [J.radius_pos]

theorem exit_mem_cut (h : HalfEdge) : J.exit h ∈ J.cut := by
  refine ⟨interior_subset (J.box_subset _ (J.exit_mem_box h)), J.map_exit h, fun c hc => ?_⟩
  rcases eq_or_ne c h.1 with rfl | hne
  · have := (J.mem_openBox_iff.1 hc).2
    rw [J.chart_exit, J.norm_exitCoord] at this
    exact lt_irrefl _ this
  · exact disjoint_left.1 (J.disjoint_boxes hne) (J.openBox_subset_box c hc) (J.exit_mem_box h)

/-- The fibre meets the closed box outside the open one in the exits alone. -/
theorem eq_exit_of_mem_cut_box {c : Bool} {x : X} (hx : x ∈ J.cut) (hb : x ∈ J.box c) :
    ∃ i, x = J.exit (c, i) := by
  obtain ⟨hs, hn⟩ := J.mem_box_iff.1 hb
  obtain ⟨hu, hvw⟩ := J.coord_of_map_eq hs hx.2.1
  have hr : ‖J.chart c x‖ = J.radius :=
    le_antisymm hn (not_lt.1 fun h => hx.2.2 c (J.mem_openBox_iff.2 ⟨hs, h⟩))
  suffices ∃ i, J.chart c x = J.exitCoord (c, i) by
    obtain ⟨i, hi⟩ := this
    exact ⟨i, by rw [exit, ← hi, (J.chart c).left_inv hs]⟩
  generalize J.chart c x = y at hu hvw hr ⊢
  obtain ⟨u, v, w⟩ := y
  obtain rfl : u = 0 := hu
  replace hvw : v = 0 ∨ w = 0 := hvw
  replace hr : max |v| |w| = J.radius := by
    simpa [Prod.norm_def, max_eq_right (le_max_of_le_left (abs_nonneg v))] using hr
  rcases hvw with rfl | rfl
  · simp only [abs_zero, max_eq_right (abs_nonneg w)] at hr
    rcases abs_eq J.radius_pos.le |>.1 hr with rfl | rfl
    exacts [⟨1, rfl⟩, ⟨3, rfl⟩]
  · simp only [abs_zero, max_eq_left (abs_nonneg v)] at hr
    rcases abs_eq J.radius_pos.le |>.1 hr with rfl | rfl
    exacts [⟨0, rfl⟩, ⟨2, rfl⟩]

theorem isCompact_fibre : IsCompact (J.domain ∩ J.map ⁻¹' {J.value}) :=
  J.isCompact_domain.of_isClosed_subset
    (J.continuousOn_map.preimage_isClosed_of_isClosed J.isClosed_domain isClosed_singleton)
    inter_subset_left

theorem isCompact_cut : IsCompact J.cut := by
  have : J.cut = (J.domain ∩ J.map ⁻¹' {J.value}) ∩ ⋂ c, (J.openBox c)ᶜ := by
    ext x
    simp only [cut, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_singleton_iff, mem_iInter,
      mem_compl_iff]
    tauto
  rw [this]
  exact J.isCompact_fibre.inter_right
    (isClosed_iInter fun c => (J.isOpen_openBox c).isClosed_compl)

instance : CompactSpace J.cut := isCompact_iff_compactSpace.1 J.isCompact_cut

theorem mem_cut_of_mem_ends {x : X} (hx : x ∈ J.ends) : x ∈ J.cut :=
  ⟨J.isClosed_domain.frontier_subset hx.1, hx.2,
    fun c hc => hx.1.2 (J.box_subset c (J.openBox_subset_box c hc))⟩

theorem notMem_box_of_mem_frontier {x : X} (hx : x ∈ frontier J.domain) (c : Bool) :
    x ∉ J.box c := fun hb => hx.2 (J.box_subset c hb)

theorem isClosed_ends : IsClosed J.ends := by
  have : J.ends = frontier J.domain ∩ (J.domain ∩ J.map ⁻¹' {J.value}) := by
    ext x
    exact ⟨fun h => ⟨h.1, J.isClosed_domain.frontier_subset h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  rw [this]
  exact isClosed_frontier.inter J.isCompact_fibre.isClosed

/-- The boundary of the cut fibre: the exits and the ends. -/
def marks : Set X := range J.exit ∪ J.ends

/-- The distance to the exits and ends, on the cut fibre. -/
def markDist (x : J.cut) : ℝ := infDist (x : X) J.marks

theorem markDist_eq_zero {x : J.cut} : J.markDist x = 0 ↔ (x : X) ∈ J.marks :=
  ((finite_range J.exit).isClosed.union J.isClosed_ends).mem_iff_infDist_zero
    ⟨J.exit (false, 0), Or.inl (mem_range_self _)⟩ |>.symm

theorem markDist_pos {x : J.cut} (h : (x : X) ∉ J.marks) : 0 < J.markDist x :=
  infDist_nonneg.lt_of_ne fun e => h (J.markDist_eq_zero.1 e.symm)

/-- A coordinate line that is the cut fibre near one of its points gives an arc there. -/
private theorem exists_arc {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {e : OpenPartialHomeomorph X Y} {z : J.cut} {d : Y} (hd : d ≠ 0) {W : Set X} (hW : IsOpen W)
    (hzW : (z : X) ∈ W) (hWs : W ⊆ e.source) {P : Set ℝ} (hP : (0 : ℝ) ∈ P)
    (hiff : ∀ x ∈ W, x ∈ J.cut ↔ ∃ t ∈ P, e x = e z + t • d)
    (hmarks : ∀ x ∈ W, x ∈ J.marks → x = z) (hcone : ∀ t ∈ P, ∀ c > (0 : ℝ), c * t ∈ P) :
    ∃ g : ℝ → J.cut, ContinuousOn g (P ∩ Icc (-1) 1) ∧ InjOn g (P ∩ Icc (-1) 1) ∧ g 0 = z ∧
      IsOpen (g '' (P ∩ Ioo (-1) 1)) ∧
      ∀ t ∈ P ∩ Icc (-1 : ℝ) 1, t ≠ 0 → 0 < J.markDist (g t) := by
  classical
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1
    (e.isOpen_image_of_subset_source hW hWs) _ (mem_image_of_mem e hzW)
  set δ := ρ / (2 * ‖d‖)
  have hd' : 0 < ‖d‖ := norm_pos_iff.2 hd
  have hδ : 0 < δ := by positivity
  set l : ℝ → Y := fun t => e z + (δ * t) • d
  have hl : ∀ t ∈ Icc (-1 : ℝ) 1, l t ∈ e '' W := fun t ht => hball <| by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_mul,
      abs_of_pos hδ]
    have h1 : |t| ≤ 1 := abs_le.2 ht
    have h2 : δ * |t| * ‖d‖ ≤ δ * 1 * ‖d‖ := by gcongr
    have h3 : δ * 1 * ‖d‖ = ρ / 2 := by simp only [δ]; field_simp
    linarith
  have hmem : ∀ t ∈ P ∩ Icc (-1 : ℝ) 1,
      e.symm (l t) ∈ W ∧ e (e.symm (l t)) = l t ∧ e.symm (l t) ∈ J.cut := fun t ht => by
    obtain ⟨x, hx, hxe⟩ := hl t ht.2
    have hsx : e.symm (l t) = x := by rw [← hxe, e.left_inv (hWs hx)]
    rw [hsx]
    exact ⟨hx, hxe, (hiff x hx).2 ⟨δ * t, hcone t ht.1 δ hδ, hxe⟩⟩
  let g : ℝ → J.cut := fun t => if h : e.symm (l t) ∈ J.cut then ⟨_, h⟩ else z
  have hg : ∀ t ∈ P ∩ Icc (-1 : ℝ) 1, (g t : X) = e.symm (l t) := fun t ht => by
    simp only [g, dif_pos (hmem t ht).2.2]
  have hzl : e.symm (l 0) = z := by simp [l, e.left_inv (hWs hzW)]
  refine ⟨g, ?_, ?_, Subtype.ext ((hg 0 ⟨hP, by norm_num⟩).trans hzl), ?_, ?_⟩
  · refine continuousOn_iff_continuous_domRestrict.2 ((continuous_induced_rng).2 ?_)
    refine Continuous.congr (ContinuousOn.comp_continuous e.continuousOn_symm
      (f := fun t : (P ∩ Icc (-1 : ℝ) 1 : Set ℝ) => l t) (by fun_prop) fun t => ?_)
      fun t => (hg t t.2).symm
    obtain ⟨x, hx, hxe⟩ := hl t t.2.2
    exact hxe ▸ e.map_source (hWs hx)
  · intro s hs t ht h
    have h' := congrArg (fun x : J.cut => e x) h
    simp only [hg s hs, hg t ht, (hmem s hs).2.1, (hmem t ht).2.1, l, add_right_inj] at h'
    exact mul_left_cancel₀ hδ.ne' (smul_left_injective ℝ hd h')
  · have heq : g '' (P ∩ Ioo (-1) 1) =
        (Subtype.val : J.cut → X) ⁻¹' (W ∩ e ⁻¹' ball (e z) (δ * ‖d‖)) := by
      ext x
      constructor
      · rintro ⟨t, ht, rfl⟩
        have ht' : t ∈ P ∩ Icc (-1 : ℝ) 1 := ⟨ht.1, Ioo_subset_Icc_self ht.2⟩
        rw [mem_preimage, hg t ht']
        refine ⟨(hmem t ht').1, ?_⟩
        rw [mem_preimage, (hmem t ht').2.1, mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_eq_abs, abs_mul, abs_of_pos hδ]
        have : |t| < 1 := abs_lt.2 ht.2
        have : δ * |t| < δ * 1 := by gcongr
        exact mul_lt_mul_of_pos_right (by linarith) hd'
      · rintro ⟨hxW, hxb⟩
        obtain ⟨s, hs, hse⟩ := (hiff _ hxW).1 x.2
        rw [mem_preimage, hse, mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_eq_abs] at hxb
        have hsd : |s| < δ := lt_of_mul_lt_mul_right hxb hd'.le
        have ht : s / δ ∈ P ∩ Ioo (-1 : ℝ) 1 := by
          refine ⟨?_, abs_lt.1 ?_⟩
          · rw [div_eq_inv_mul]; exact hcone s hs _ (inv_pos.2 hδ)
          · rw [abs_div, abs_of_pos hδ, div_lt_one hδ]; exact hsd
        refine ⟨s / δ, ht, Subtype.ext ?_⟩
        rw [hg _ ⟨ht.1, Ioo_subset_Icc_self ht.2⟩]
        simp only [l, mul_div_cancel₀ s hδ.ne', ← hse, e.left_inv (hWs hxW)]
    rw [heq]
    exact ((e.continuousOn.mono hWs).isOpen_inter_preimage hW isOpen_ball).preimage
      continuous_subtype_val
  · intro t ht h0
    refine J.markDist_pos fun hm => h0 ?_
    rw [hg t ht] at hm
    have h := congrArg e (hmarks _ (hmem t ht).1 hm)
    rw [(hmem t ht).2.1, add_eq_left, smul_eq_zero] at h
    exact (mul_eq_zero.1 (h.resolve_right hd)).resolve_left hδ.ne'

/-- Near an exit the cut fibre is the ray going out. -/
private theorem ray_iff {r : ℝ} (hr : 0 < r) (i : Fin 4) {y : ℝ × ℝ}
    (hy : ‖y - ![((r, 0) : ℝ × ℝ), (0, r), (-r, 0), (0, -r)] i‖ < r) :
    (y.1 * y.2 = 0 ∧ r ≤ ‖y‖) ↔
      ∃ t ∈ Ici (0 : ℝ), y = ![((r, 0) : ℝ × ℝ), (0, r), (-r, 0), (0, -r)] i +
        t • ![((r, 0) : ℝ × ℝ), (0, r), (-r, 0), (0, -r)] i := by
  obtain ⟨v, w⟩ := y
  have key : ∀ a b : ℝ, |a - r| < r →
      ((a * b = 0 ∧ r ≤ max |a| |b|) ↔ ∃ t ∈ Ici (0 : ℝ), a = r + t * r ∧ b = 0) := by
    intro a b ha
    obtain ⟨h1, h2⟩ := abs_lt.1 ha
    have hpos : 0 < a := by linarith
    constructor
    · rintro ⟨h0, hn⟩
      obtain rfl : b = 0 := (mul_eq_zero.1 h0).resolve_left hpos.ne'
      rw [abs_zero, max_eq_left (abs_nonneg a), abs_of_pos hpos] at hn
      refine ⟨a / r - 1, ?_, by field_simp; ring, rfl⟩
      rw [mem_Ici, sub_nonneg, one_le_div hr]
      exact hn
    · rintro ⟨t, ht, rfl, rfl⟩
      exact ⟨mul_zero _, le_max_of_le_left
        (le_abs.2 (Or.inl (by linarith [mul_nonneg (mem_Ici.1 ht) hr.le])))⟩
  fin_cases i <;> simp [Prod.norm_def] at hy
  · simpa [Prod.norm_def, Prod.ext_iff] using key v w hy.1
  · have := key w v hy.2
    simpa [Prod.norm_def, Prod.ext_iff, mul_comm v, max_comm |v|, and_comm] using this
  · have := key (-v) w (by rw [← abs_neg]; simpa [sub_eq_add_neg, add_comm] using hy.1)
    simpa [Prod.norm_def, Prod.ext_iff, neg_eq_iff_eq_neg, neg_add_rev, add_comm] using this
  · have := key (-w) v (by rw [← abs_neg]; simpa [sub_eq_add_neg, add_comm] using hy.2)
    simpa [Prod.norm_def, Prod.ext_iff, mul_comm v, max_comm |v|, and_comm, neg_eq_iff_eq_neg,
      neg_add_rev, add_comm] using this

/-- The cut fibre is a one-manifold whose boundary is the exits and ends. -/
theorem oneManifoldBoundary_cut : OneManifoldBoundary J.markDist := by
  have hboxes : IsOpen (⋂ c, (J.box c)ᶜ) :=
    isOpen_iInter_of_finite fun c => (J.isCompact_box c).isClosed.isOpen_compl
  refine ⟨(continuous_infDist_pt _).comp continuous_subtype_val, fun x => infDist_nonneg,
    fun x hx => ?_, fun x hx => ?_⟩
  · have hm : (x : X) ∉ J.marks := fun h => hx.ne' (J.markDist_eq_zero.2 h)
    have hnb : ∀ c, (x : X) ∉ J.box c := fun c hb => hm <| by
      obtain ⟨i, hi⟩ := J.eq_exit_of_mem_cut_box x.2 hb
      exact Or.inl ⟨_, hi.symm⟩
    have hint : (x : X) ∈ interior J.domain := by
      by_contra h
      exact hm (Or.inr ⟨⟨subset_closure x.2.1, h⟩, x.2.2.1⟩)
    obtain ⟨e, hz, he⟩ := J.interior_chart x hint x.2.2.1 x.2.2.2
    set W := e.source ∩ interior J.domain ∩ ⋂ c, (J.box c)ᶜ
    have hfst : (e x).1 = J.value := (he x hz).trans x.2.2.1
    have hiff : ∀ y ∈ W, y ∈ J.cut ↔
        ∃ t ∈ (univ : Set ℝ), e y = e x + t • (((0, 0), 1) : (ℝ × ℝ) × ℝ) := by
      intro y hy
      constructor
      · intro h
        refine ⟨(e y).2 - (e x).2, trivial, Prod.ext ?_ (by simp)⟩
        simp [hfst, (he y hy.1.1).trans h.2.1]
      · rintro ⟨t, -, ht⟩
        refine ⟨interior_subset hy.1.2, ?_, fun c h =>
          mem_iInter.1 hy.2 c (J.openBox_subset_box c h)⟩
        rw [← he y hy.1.1, ht]
        simpa [Prod.ext_iff] using hfst
    have hmk : ∀ y ∈ W, y ∈ J.marks → y = (x : X) := by
      intro y hy hy'
      rcases hy' with ⟨h, rfl⟩ | h
      · exact absurd (J.exit_mem_box h) (mem_iInter.1 hy.2 h.1)
      · exact absurd hy.1.2 h.1.2
    obtain ⟨g, hgc, hgi, hg0, hgo, hgp⟩ := J.exists_arc (e := e) (z := x)
      (d := ((0, 0), 1)) (by simp) (W := W) ((e.open_source.inter isOpen_interior).inter hboxes)
      ⟨⟨hz, hint⟩, mem_iInter.2 hnb⟩ (fun y hy => hy.1.1) (P := univ) trivial hiff
      hmk (fun _ _ _ _ => trivial)
    refine ⟨g, by simpa using hgc, by simpa using hgi, hg0, by simpa using hgo, fun t ht => ?_⟩
    rcases eq_or_ne t 0 with rfl | h0
    · rwa [hg0]
    · exact hgp t ⟨trivial, Ioo_subset_Icc_self ht⟩ h0
  · rcases J.markDist_eq_zero.1 hx with ⟨⟨c, i⟩, hci⟩ | hend
    · set co := ![((J.radius, 0) : ℝ × ℝ), (0, J.radius), (-J.radius, 0), (0, -J.radius)] i
      have hco : J.exitCoord (c, i) = (0, co) := rfl
      set e := J.chart c
      have hz : (x : X) ∈ e.source :=
        hci ▸ (J.mem_box_iff.1 (J.exit_mem_box (c, i))).1
      have hex : e x = (0, co) := by rw [← hci, ← hco]; exact J.chart_exit (c, i)
      have hco0 : co ≠ 0 := fun h => by
        have := J.norm_exitCoord (c, i)
        rw [hco, h] at this
        simp at this
        exact J.radius_pos.ne this
      set W := (e.source ∩ e ⁻¹' ball (e x) J.radius) ∩ interior J.domain ∩ (J.box !c)ᶜ
      have hray : ∀ y ∈ W, y ∈ J.cut ↔
          ∃ t ∈ Ici (0 : ℝ), e y = e x + t • ((0, co) : ℝ × ℝ × ℝ) := by
        rintro y ⟨⟨⟨hys, hyb⟩, hyi⟩, hyo⟩
        rw [mem_preimage, hex, mem_ball, dist_eq_norm, Prod.norm_def, max_lt_iff] at hyb
        rw [hex]
        constructor
        · intro h
          obtain ⟨hu, hvw⟩ := J.coord_of_map_eq hys h.2.1
          have hn : J.radius ≤ ‖(e y).2‖ := by
            by_contra! hlt
            refine h.2.2 c (J.mem_openBox_iff.2 ⟨hys, ?_⟩)
            rw [Prod.norm_def, hu, norm_zero, max_lt_iff]
            exact ⟨J.radius_pos, hlt⟩
          obtain ⟨t, ht, he⟩ := (ray_iff J.radius_pos i hyb.2).1 ⟨mul_eq_zero.2 hvw, hn⟩
          exact ⟨t, ht, Prod.ext (by simpa using hu) (by simpa using he)⟩
        · rintro ⟨t, ht, he⟩
          have h2 : (e y).2 = co + t • co := by rw [he]; simp
          have h1 : (e y).1 = 0 := by rw [he]; simp
          obtain ⟨hvw, hn⟩ := (ray_iff J.radius_pos i hyb.2).2 ⟨t, ht, h2⟩
          refine ⟨interior_subset hyi, ?_, fun c' hc' => ?_⟩
          · have hm := J.map_chart c _ (e.map_source hys)
            rw [e.left_inv hys] at hm
            rw [hm, h1, hvw, J.fold_zero]
            simp
          · rcases Bool.eq_or_eq_not c' c with rfl | rfl
            · have := (J.mem_openBox_iff.1 hc').2
              rw [Prod.norm_def] at this
              exact (max_lt_iff.1 this).2.not_ge hn
            · exact hyo (J.openBox_subset_box _ hc')
      have hmk : ∀ y ∈ W, y ∈ J.marks → y = (x : X) := by
        intro y hy hm
        rcases hm with ⟨h', rfl⟩ | h'
        · rcases eq_or_ne h'.1 c with hc' | hne
          · obtain ⟨t, ht, he⟩ := (hray _ hy).1 (J.exit_mem_cut h')
            have hn := congrArg (fun q : ℝ × ℝ × ℝ => ‖q‖) he
            subst hc'
            simp only [show e (J.exit h') = J.exitCoord h' from J.chart_exit h', hex,
              J.norm_exitCoord] at hn
            rw [show ((0, co) : ℝ × ℝ × ℝ) + t • (0, co) = (1 + t) • (0, co) by
                rw [add_smul, one_smul], norm_smul, ← hco, J.norm_exitCoord,
              Real.norm_eq_abs, abs_of_nonneg (by linarith [mem_Ici.1 ht])] at hn
            have h0 : t = 0 := by nlinarith [J.radius_pos]
            rw [h0, zero_smul, add_zero] at he
            exact e.injOn hy.1.1.1 hz he
          · exact absurd ((Bool.eq_not.2 hne) ▸ J.exit_mem_box h') hy.2
        · exact absurd hy.1.2 h'.1.2
      obtain ⟨g, hgc, hgi, hg0, hgo, hgp⟩ := J.exists_arc (e := e) (z := x)
        (d := ((0, co) : ℝ × ℝ × ℝ)) (by simp [hco0]) (W := W)
        (((e.continuousOn.isOpen_inter_preimage e.open_source isOpen_ball).inter
          isOpen_interior).inter (J.isCompact_box _).isClosed.isOpen_compl)
        ⟨⟨⟨hz, mem_ball_self J.radius_pos⟩, hci ▸ J.box_subset c (J.exit_mem_box (c, i))⟩,
          fun h => disjoint_left.1 (J.disjoint_boxes (Bool.not_ne_self c).symm)
            (J.exit_mem_box (c, i)) (hci ▸ h)⟩
        (fun y hy => hy.1.1.1) (P := Ici 0) self_mem_Ici hray hmk
        (fun t ht k hk => mul_nonneg hk.le ht)
      have hi : Ici (0 : ℝ) ∩ Icc (-1) 1 = Icc 0 1 := by ext; simp; intros; linarith
      have ho : Ici (0 : ℝ) ∩ Ioo (-1) 1 = Ico 0 1 := by ext; simp; intros; linarith
      rw [hi] at hgc hgi hgp
      rw [ho] at hgo
      exact ⟨g, hgc, hgi, hg0, hgo, fun t ht => hgp t (Ioc_subset_Icc_self ht) ht.1.ne'⟩
    · obtain ⟨e, hz, he, hdom⟩ := J.frontier_chart x hend.1 hend.2
      have hsnd : ∀ y ∈ e.source, y ∈ frontier J.domain → (e y).2 = 0 := by
        intro y hys hyf
        refine le_antisymm (not_lt.1 fun h => hyf.2 ?_)
          ((hdom y hys).1 (J.isClosed_domain.frontier_subset hyf))
        exact mem_interior.2 ⟨e.source ∩ e ⁻¹' {q | 0 < q.2}, fun v hv => (hdom v hv.1).2 hv.2.le,
          e.continuousOn.isOpen_inter_preimage e.open_source
            (isOpen_lt continuous_const continuous_snd), hys, h⟩
      set W := e.source ∩ ⋂ c, (J.box c)ᶜ
      have hex : e x = (J.value, 0) := Prod.ext ((he x hz).trans hend.2) (hsnd x hz hend.1)
      have hiff : ∀ y ∈ W, y ∈ J.cut ↔
          ∃ t ∈ Ici (0 : ℝ), e y = e x + t • (((0, 0), 1) : (ℝ × ℝ) × ℝ) := by
        intro y hy
        rw [hex]
        constructor
        · intro h
          refine ⟨(e y).2, (hdom y hy.1).1 h.1, Prod.ext ?_ (by simp)⟩
          simp [(he y hy.1).trans h.2.1]
        · rintro ⟨t, ht, heq⟩
          refine ⟨(hdom y hy.1).2 (by rw [heq]; simpa using ht), ?_,
            fun c h => mem_iInter.1 hy.2 c (J.openBox_subset_box c h)⟩
          rw [← he y hy.1, heq]
          simp
      have hmk : ∀ y ∈ W, y ∈ J.marks → y = (x : X) := by
        intro y hy hm
        rcases hm with ⟨h', rfl⟩ | h'
        · exact absurd (J.exit_mem_box h') (mem_iInter.1 hy.2 h'.1)
        · refine e.injOn hy.1 hz ?_
          rw [hex]
          exact Prod.ext ((he y hy.1).trans h'.2) (hsnd y hy.1 h'.1)
      obtain ⟨g, hgc, hgi, hg0, hgo, hgp⟩ := J.exists_arc (e := e) (z := x)
        (d := ((0, 0), 1)) (by simp) (W := W) (e.open_source.inter hboxes)
        ⟨hz, mem_iInter.2 (J.notMem_box_of_mem_frontier hend.1)⟩ (fun y hy => hy.1)
        (P := Ici 0) self_mem_Ici hiff hmk
        (fun t ht k hk => mul_nonneg hk.le ht)
      have hi : Ici (0 : ℝ) ∩ Icc (-1) 1 = Icc 0 1 := by ext; simp; intros; linarith
      have ho : Ici (0 : ℝ) ∩ Ioo (-1) 1 = Ico 0 1 := by ext; simp; intros; linarith
      rw [hi] at hgc hgi hgp
      rw [ho] at hgo
      exact ⟨g, hgc, hgi, hg0, hgo, fun t ht => hgp t (Ioc_subset_Icc_self ht) ht.1.ne'⟩

/-- The exit, in the cut fibre. -/
def cutExit (h : HalfEdge) : J.cut := ⟨J.exit h, J.exit_mem_cut h⟩

theorem exit_mem_marks (h : HalfEdge) : J.markDist (J.cutExit h) = 0 :=
  J.markDist_eq_zero.2 (Or.inl (mem_range_self h))

/-- A component of the cut fibre has two exits and ends at most. -/
theorem eq_or_eq_or_eq_of_marks {a b c : J.cut} (ha : J.markDist a = 0) (hb : J.markDist b = 0)
    (hc : J.markDist c = 0) (hab : b ∈ connectedComponent a) (hac : c ∈ connectedComponent a) :
    a = b ∨ a = c ∨ b = c := by
  rcases J.oneManifoldBoundary_cut.arc_or_circle a with ⟨e, he⟩ | ⟨-, hpos⟩
  · obtain ⟨ta, hta⟩ := e.surjective ⟨a, mem_connectedComponent⟩
    obtain ⟨tb, htb⟩ := e.surjective ⟨b, hab⟩
    obtain ⟨tc, htc⟩ := e.surjective ⟨c, hac⟩
    have h1 := (he ta).1 (by rw [hta]; exact ha)
    have h2 := (he tb).1 (by rw [htb]; exact hb)
    have h3 := (he tc).1 (by rw [htc]; exact hc)
    have key : ∀ {s t : Icc (0 : ℝ) 1} {u v : connectedComponent a}, e s = u → e t = v →
        s.1 = t.1 → u.1 = v.1 := fun hs ht h => by rw [← hs, ← ht, Subtype.ext h]
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
    all_goals first
      | exact Or.inl (key hta htb (h1.trans h2.symm))
      | exact Or.inr (Or.inl (key hta htc (h1.trans h3.symm)))
      | exact Or.inr (Or.inr (key htb htc (h2.trans h3.symm)))
  · exact absurd ha (hpos a mem_connectedComponent).ne'

/-- A component of the cut fibre with an exit or an end has a second one. -/
theorem exists_ne_mem_marks {a : J.cut} (ha : J.markDist a = 0) :
    ∃ b ∈ connectedComponent a, b ≠ a ∧ J.markDist b = 0 := by
  rcases J.oneManifoldBoundary_cut.arc_or_circle a with ⟨e, he⟩ | ⟨-, hpos⟩
  · obtain ⟨ta, hta⟩ := e.surjective ⟨a, mem_connectedComponent⟩
    have h01 : ta.1 = 0 ∨ ta.1 = 1 := (he ta).1 (by rw [hta]; exact ha)
    refine ⟨(e ⟨1 - ta.1, by rcases h01 with h | h <;> simp [h]⟩).1, Subtype.prop _,
      fun h => ?_, (he _).2 ?_⟩
    · have := congrArg Subtype.val (e.injective (Subtype.ext (h.trans
        (congrArg Subtype.val hta).symm)))
      rcases h01 with h' | h' <;> simp [h'] at this
    · rcases h01 with h' | h' <;> simp [h']
  · exact absurd ha (hpos a mem_connectedComponent).ne'

open Classical in
/-- The exit on the same arc of the cut fibre, if there is one. -/
def next (h : HalfEdge) : Option HalfEdge :=
  if hx : ∃ h', h' ≠ h ∧ J.cutExit h' ∈ connectedComponent (J.cutExit h) then some hx.choose
  else none

theorem next_eq_some_iff {h h' : HalfEdge} :
    J.next h = some h' ↔ h' ≠ h ∧ J.cutExit h' ∈ connectedComponent (J.cutExit h) := by
  rw [next]
  constructor
  · intro e
    split_ifs at e with hx
    obtain rfl := Option.some.inj e
    exact hx.choose_spec
  · intro hh
    rw [dif_pos ⟨h', hh⟩]
    have hs := (⟨h', hh⟩ : ∃ k, k ≠ h ∧ J.cutExit k ∈ connectedComponent (J.cutExit h)).choose_spec
    have hinj : Injective J.cutExit := fun _ _ e => J.exit_injective (congrArg Subtype.val e)
    rcases J.eq_or_eq_or_eq_of_marks (J.exit_mem_marks h) (J.exit_mem_marks _)
      (J.exit_mem_marks h') hs.2 hh.2 with e | e | e
    exacts [absurd (hinj e).symm hs.1, absurd (hinj e).symm hh.1, congrArg some (hinj e)]

theorem next_symm {a b : HalfEdge} (h : J.next a = some b) : J.next b = some a := by
  rw [next_eq_some_iff] at h ⊢
  exact ⟨h.1.symm, connectedComponent_eq h.2 ▸ mem_connectedComponent⟩

theorem next_irrefl (a : HalfEdge) : J.next a ≠ some a := fun h =>
  (J.next_eq_some_iff.1 h).1 rfl

/-- The end on the frontier to which the arc from a half edge runs. -/
def IsEndOf (h : HalfEdge) (e : X) : Prop :=
  e ∈ J.ends ∧ ∃ b : J.cut, (b : X) = e ∧ b ∈ connectedComponent (J.cutExit h)

/-- A half edge without a next one runs to an end. -/
theorem exists_isEndOf {h : HalfEdge} (hn : J.next h = none) : ∃ e, J.IsEndOf h e := by
  obtain ⟨b, hb, hne, hb0⟩ := J.exists_ne_mem_marks (J.exit_mem_marks h)
  rcases J.markDist_eq_zero.1 hb0 with ⟨h', hh'⟩ | he
  · have hb' : b = J.cutExit h' := Subtype.ext hh'.symm
    subst hb'
    have := J.next_eq_some_iff.2 ⟨fun e => hne (congrArg J.cutExit e), hb⟩
    rw [hn] at this
    exact absurd this (by simp)
  · exact ⟨b, he, b, rfl, hb⟩

end DoubleSaddle

end Canon.GordonLuecke

end
