import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.Graphs.SphereGraphRegions
import Canon.Other.Proofs.Lemmas.Topology.ArcCycles
import Canon.Other.Proofs.Lemmas.Topology.CircleLift
import Canon.Other.Proofs.Lemmas.Topology.Plane.JordanSchoenflies
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The disc of a face of a fat-vertex graph in the sphere

If the sectors of a region follow each other along a walk that runs along no arc twice, the arcs of
the walk and the corners between them on the rims form a Jordan curve, and the region is the inside
of an embedded closed disc with that curve as rim, on which each arc is an interval.

## Main definitions

* `Canon.PropertyR.SphereGraph.corner`: the part of a rim beside a sector.
* `Canon.PropertyR.SphereGraph.walkCurve`: the arcs and corners of a walk.

## Main results

* `Canon.PropertyR.SphereGraph.exists_regionDisc`
-/

noncomputable section

open Set Filter Metric Function Complex
open scoped Topology Real

namespace Canon.PropertyR.SphereGraph

variable {V D : Type*} (G : SphereGraph V D)

/-- The point of the rim at an angle after a dart. -/
def cornerPoint (c : D) (φ : ℝ) : Sphere2 :=
  G.chart (G.base c) (exp ((φ : ℝ) * I) * G.point c)

/-- The part of the rim between a dart and the next one. -/
def corner (c : D) : Set Sphere2 := G.cornerPoint c '' Icc 0 (G.gap c)

theorem cornerPoint_zero (c : D) : G.cornerPoint c 0 = G.arc c 0 := by
  simp [cornerPoint, G.arc_zero]

theorem cornerPoint_gap (c : D) : G.cornerPoint c (G.gap c) = G.arc (G.rotation c) 0 := by
  rw [cornerPoint, ← G.point_rotation, G.arc_zero, G.base_rotation]

theorem norm_cornerPoint (c : D) (φ : ℝ) : ‖exp ((φ : ℝ) * I) * G.point c‖ = 1 := by
  rw [norm_mul, G.norm_point, norm_exp_ofReal_mul_I, one_mul]

theorem cornerPoint_mem_disc (c : D) (φ : ℝ) :
    G.cornerPoint c φ ∈ G.chart (G.base c) '' closedBall 0 1 :=
  mem_image_of_mem _ (by simp [G.norm_point, norm_exp_ofReal_mul_I])

theorem continuous_cornerPoint (c : D) : Continuous (G.cornerPoint c) :=
  (G.continuousOn_chart _).comp_continuous (by fun_prop) fun φ =>
    closedBall_subset_ball (mem_closedBall_zero_iff.2 (G.norm_cornerPoint c φ).le)

theorem eq_of_cornerPoint_eq {c c' : D} {φ φ' : ℝ}
    (h : G.cornerPoint c φ = G.cornerPoint c' φ') :
    G.base c = G.base c' ∧ exp ((φ : ℝ) * I) * G.point c = exp ((φ' : ℝ) * I) * G.point c' := by
  have hin : ∀ e (ψ : ℝ), exp ((ψ : ℝ) * I) * G.point e ∈ ball (0 : ℂ) 2 := fun e ψ =>
    closedBall_subset_ball (mem_closedBall_zero_iff.2 (G.norm_cornerPoint e ψ).le)
  have hb : G.base c = G.base c' := G.disjoint_chart.eq fun hd =>
    hd.ne_of_mem (mem_image_of_mem _ (hin c φ)) (mem_image_of_mem _ (hin c' φ')) h
  refine ⟨hb, G.injOn_chart (G.base c) (hin c φ) (hin c' φ') ?_⟩
  unfold cornerPoint at h
  rwa [← hb] at h

/-- Corners meet only at their ends. -/
theorem eq_of_cornerPoint_eq_Ioc {c c' : D} {φ φ' : ℝ} (hφ : φ ∈ Ioc 0 (G.gap c))
    (hφ' : φ' ∈ Ioc 0 (G.gap c')) (h : G.cornerPoint c φ = G.cornerPoint c' φ') :
    c = c' ∧ φ = φ' := by
  obtain ⟨hb, hp⟩ := G.eq_of_cornerPoint_eq h
  wlog hle : φ ≤ φ' generalizing c c' φ φ'
  · exact (this hφ' hφ h.symm hb.symm hp.symm (le_of_not_ge hle)).imp Eq.symm Eq.symm
  have hc : G.point c = exp (((φ' - φ : ℝ) : ℂ) * I) * G.point c' := by
    rw [ofReal_sub, sub_mul, exp_sub, div_mul_eq_mul_div, eq_div_iff (exp_ne_zero _), ← hp]
    ring
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact ⟨G.eq_of_point_eq hb (by simpa using hc), rfl⟩
  · exact absurd hc (G.gap_free c' hb ⟨by linarith, by linarith [hφ.1, hφ'.2]⟩)

/-- A corner meets an arc from its own vertex only at its two ends. -/
theorem rotation_eq_of_cornerPoint_eq {c e : D} {φ : ℝ} (hφ : φ ∈ Ioc 0 (G.gap c))
    (h : G.cornerPoint c φ = G.arc e 0) : e = G.rotation c ∧ φ = G.gap c := by
  rw [← G.cornerPoint_zero] at h
  obtain ⟨hb, hp⟩ := G.eq_of_cornerPoint_eq h
  rw [ofReal_zero, zero_mul, exp_zero, one_mul] at hp
  rcases eq_or_lt_of_le hφ.2 with rfl | hlt
  · exact ⟨G.eq_of_point_eq (hb.symm.trans (G.base_rotation c).symm)
      (hp.symm.trans (G.point_rotation c).symm), rfl⟩
  · exact absurd hp.symm (G.gap_free c hb.symm ⟨hφ.1, hlt⟩)

/-- The arcs and corners of a walk. -/
def walkCurve {ι : Type*} (d : ι → D) : Set Sphere2 :=
  ⋃ k, G.arc (d k) '' Icc 0 1 ∪ G.corner (d k)

variable [Finite V] [Finite D] {p : ℕ} [NeZero p] {d : ZMod p → D}

omit [Finite V] [Finite D] [NeZero p] in
theorem walkCurve_subset_carrier : G.walkCurve d ⊆ G.carrier :=
  iUnion_subset fun k => union_subset
    (subset_union_of_subset_right (subset_iUnion (fun d => G.arc d '' Icc 0 1) (d k)) _)
    (image_subset_iff.2 fun φ _ => Or.inl (mem_iUnion.2 ⟨_, G.cornerPoint_mem_disc _ φ⟩))

omit [Finite V] [Finite D] in
/-- The curve of a walk is a circle. -/
theorem exists_walkCircle (hinj : Injective d) (hne : ∀ j k, G.flip (d j) ≠ d k)
    (hstep : ∀ k, G.sideStep (d k) = d (k + 1)) :
    ∃ γ : Circle → Sphere2, Continuous γ ∧ Injective γ ∧ range γ = G.walkCurve d := by
  classical
  set J := G.walkCurve d
  have hrot : ∀ k, G.rotation (d (k + 1)) = G.flip (d k) := fun k => by
    rw [← hstep, sideStep_apply, G.rotation.apply_symm_apply]
  let ρ : Equiv.Perm (ZMod p × Bool) :=
    { toFun := fun x => if x.2 then (x.1 + 1, false) else (x.1, true)
      invFun := fun x => if x.2 then (x.1, false) else (x.1 - 1, true)
      left_inv := fun ⟨k, b⟩ => by cases b <;> simp
      right_inv := fun ⟨k, b⟩ => by cases b <;> simp }
  let point : ZMod p × Bool → J := fun x => ⟨G.arc (d x.1) (if x.2 then 1 else 0),
    mem_iUnion.2 ⟨x.1, Or.inl ⟨_, by cases x.2 <;> simp, rfl⟩⟩⟩
  let arcPath : ∀ k : ZMod p, Path (point (k, false)) (point (k, true)) := fun k =>
    { toFun := fun t => ⟨G.arc (d k) t, mem_iUnion.2 ⟨k, Or.inl ⟨t, t.2, rfl⟩⟩⟩
      continuous_toFun := ((G.continuousOn_arc (d k)).comp_continuous continuous_subtype_val
        fun t => t.2).subtype_mk _
      source' := rfl
      target' := rfl }
  let cornerPath : ∀ k : ZMod p, Path (point (k, true)) (point (k + 1, false)) := fun k =>
    { toFun := fun t => ⟨G.cornerPoint (d (k + 1)) ((1 - t) * G.gap (d (k + 1))),
        mem_iUnion.2 ⟨k + 1, Or.inr ⟨_, ⟨mul_nonneg (by linarith [t.2.2]) (G.gap_mem _).1.le,
          mul_le_of_le_one_left (G.gap_mem _).1.le (by linarith [t.2.1])⟩, rfl⟩⟩⟩
      continuous_toFun := ((G.continuous_cornerPoint _).comp (by fun_prop)).subtype_mk _
      source' := Subtype.ext <| by
        simp only [point, if_true, Icc.coe_zero, sub_zero, one_mul]
        rw [G.cornerPoint_gap, hrot, G.arc_one, G.arc_zero]
      target' := Subtype.ext <| by
        simp [point, G.cornerPoint_zero] }
  let P : ArcCycles ρ J :=
    { point := point
      arc := fun x => match x with
        | (k, false) => arcPath k
        | (k, true) => cornerPath k
      eq_of_eq := by
        have hψ : ∀ (k : ZMod p) (t : unitInterval), (t : ℝ) < 1 →
            (1 - (t : ℝ)) * G.gap (d (k + 1)) ∈ Ioc 0 (G.gap (d (k + 1))) := fun k t ht =>
          ⟨mul_pos (by linarith) (G.gap_mem _).1,
            mul_le_of_le_one_left (G.gap_mem _).1.le (by linarith [t.2.1])⟩
        -- an arc and a corner do not meet before their ends
        have mixed : ∀ (j k : ZMod p) (s t : unitInterval), (s : ℝ) < 1 → (t : ℝ) < 1 →
            G.arc (d j) s ≠ G.cornerPoint (d (k + 1)) ((1 - (t : ℝ)) * G.gap (d (k + 1))) := by
          intro j k s t hs ht h
          rcases eq_or_lt_of_le s.2.1 with h0 | h0
          · rw [← h0] at h
            obtain ⟨he, -⟩ := G.rotation_eq_of_cornerPoint_eq (hψ k t ht) h.symm
            exact hne k j (hrot k ▸ he.symm)
          · exact (G.eq_of_arc_mem ⟨h0, hs⟩).1 _ (h ▸ G.cornerPoint_mem_disc _ _)
        rintro ⟨j, _ | _⟩ ⟨k, _ | _⟩ s t hs ht h
        · have h' : G.arc (d j) s = G.arc (d k) t := congrArg Subtype.val h
          rcases G.eq_of_arc_eq s.2 t.2 h' with e | e
          · obtain rfl := hinj e
            exact ⟨rfl, Subtype.ext (G.injOn_arc _ s.2 t.2 h')⟩
          · exact absurd e.symm (hne j k)
        · exact (mixed j k s t hs ht (congrArg Subtype.val h)).elim
        · exact (mixed k j t s ht hs (congrArg Subtype.val h).symm).elim
        · obtain ⟨e, e'⟩ := G.eq_of_cornerPoint_eq_Ioc (hψ j s hs) (hψ k t ht)
            (congrArg Subtype.val h)
          obtain rfl := add_right_cancel (hinj e)
          refine ⟨rfl, Subtype.ext ?_⟩
          have := mul_right_cancel₀ (G.gap_mem (d (j + 1))).1.ne' e'
          linarith
      exists_eq := by
        rintro ⟨y, hy⟩
        obtain ⟨k, ⟨t, ht, rfl⟩ | ⟨φ, hφ, rfl⟩⟩ := mem_iUnion.1 hy
        · exact ⟨(k, false), ⟨t, ht⟩, rfl⟩
        · have hg := (G.gap_mem (d k)).1
          have hdiv : φ / G.gap (d k) ∈ Icc (0 : ℝ) 1 :=
            ⟨div_nonneg hφ.1 hg.le, (div_le_one hg).2 hφ.2⟩
          refine ⟨(k - 1, true),
            ⟨1 - φ / G.gap (d k), ⟨by linarith [hdiv.2], by linarith [hdiv.1]⟩⟩,
            Subtype.ext ?_⟩
          show G.cornerPoint (d (k - 1 + 1))
            ((1 - (1 - φ / G.gap (d k))) * G.gap (d (k - 1 + 1))) = _
          rw [sub_add_cancel, sub_sub_cancel, div_mul_cancel₀ _ hg.ne'] }
  set a : ZMod p × Bool := (0, false)
  have hcyc : ∀ b, ρ.SameCycle a b := by
    have hk : ∀ n : ℕ, ρ.SameCycle a ((n : ZMod p), false) := fun n => by
      induction n with
      | zero => rw [Nat.cast_zero]
      | succ n ih =>
        rw [show (((n + 1 : ℕ) : ZMod p), false) = ρ (ρ ((n : ZMod p), false)) by simp [ρ]]
        exact ih.apply_right.apply_right
    rintro ⟨k, _ | _⟩
    · simpa using hk k.val
    · rw [show (k, true) = ρ (k, false) by simp [ρ]]
      simpa using (hk k.val).apply_right
  have hpos : ((minimalPeriod ρ a : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (ArcCycles.size_pos (ρ := ρ) a).ne'
  refine ⟨fun u => (P.circle a ((AddCircle.homeomorphCircle hpos).symm u) : Sphere2),
    continuous_subtype_val.comp ((P.circle a).continuous.comp (Homeomorph.continuous _)),
    fun u v h => (AddCircle.homeomorphCircle hpos).symm.injective
      (P.injective_circle a (Subtype.ext h)), Subset.antisymm ?_ fun y hy => ?_⟩
  · rintro _ ⟨u, rfl⟩
    exact Subtype.mem _
  · obtain ⟨b, t, hbt⟩ := P.exists_eq ⟨y, hy⟩
    obtain ⟨u, hu⟩ : P.arc b t ∈ range (P.circle a) := P.mem_range_circle.2 (Or.inl (hcyc b))
    exact ⟨AddCircle.homeomorphCircle hpos u, by simp [hu, hbt]⟩

theorem frontier_sector_subset (hbase : Surjective G.base)
    (hall : ∀ e, G.sector e = G.sector (d 0) → e ∈ range d) :
    closure (G.sector (d 0)) \ G.sector (d 0) ⊆ G.walkCurve d := by
  rintro z ⟨hz, hzR⟩
  set R := G.sector (d 0)
  have hzc : z ∈ G.carrier := by_contra fun hc => hzR
    (closure_connectedComponentIn_inter_subset_of_isOpen G.isClosed_carrier.isOpen_compl _
      ⟨hz, hc⟩)
  have hdisc : ∀ v w, w ∈ closedBall (0 : ℂ) 1 → G.chart v w = z → z ∈ G.walkCurve d := by
    rintro v w hw rfl
    set B := G.chart v '' ball 0 (3 / 2)
    have hB : IsOpen B := G.isOpen_image_chart v isOpen_ball (ball_subset_ball (by norm_num))
    have hwB : G.chart v w ∈ B :=
      mem_image_of_mem _ (closedBall_subset_ball' (by simp; norm_num) hw)
    -- the closed parts of the wedges near the rim
    set par : D → ℝ × ℝ → ℂ := fun c q => (q.1 : ℂ) * (exp ((q.2 : ℝ) * I) * G.point c)
    set K : D → Set Sphere2 := fun c =>
      G.chart v '' (par c '' (Icc 1 (3 / 2) ×ˢ Icc 0 (G.gap c)))
    have hpar : ∀ c q, q ∈ Icc (1 : ℝ) (3 / 2) ×ˢ Icc 0 (G.gap c) →
        ‖par c q‖ = q.1 ∧ par c q ∈ ball (0 : ℂ) 2 := fun c q hq => by
      have := G.norm_of_wedge c q.1 q.2 (by linarith [hq.1.1])
      exact ⟨this, mem_ball_zero_iff.2 (by linarith [hq.1.2])⟩
    have hK : IsClosed (⋃ c ∈ {c | c ∈ range d ∧ G.base c = v}, K c) :=
      (Set.toFinite _).isClosed_biUnion fun c _ => (((isCompact_Icc.prod isCompact_Icc).image
        (by fun_prop)).image_of_continuousOn ((G.continuousOn_chart v).mono
          (by rintro _ ⟨q, hq, rfl⟩; exact (hpar c q hq).2))).isClosed
    have hmem : G.chart v w ∈ ⋃ c ∈ {c | c ∈ range d ∧ G.base c = v}, K c := by
      refine closure_minimal (s := B ∩ R) ?_ hK (hB.inter_closure ⟨hwB, hz⟩)
      rintro _ ⟨⟨w', hw', rfl⟩, hR⟩
      have hw2 : w' ∈ ball (0 : ℂ) 2 := ball_subset_ball (by norm_num) hw'
      have hoff : G.chart v w' ∉ G.carrier := connectedComponentIn_subset _ _ hR
      have h1 : 1 < ‖w'‖ := by
        by_contra! hle
        exact hoff (Or.inl (mem_iUnion.2 ⟨v, w', mem_closedBall_zero_iff.2 hle, rfl⟩))
      obtain ⟨c, hc, hwc⟩ := G.exists_mem_wedge (hbase v) hw2 h1 fun e he hwe => hoff <|
          Or.inr ((G.chart_mem_arcs v w' hw2).2
            ⟨e, ‖w'‖, he, ⟨h1.le, mem_ball_zero_iff.1 hw2⟩, hwe⟩)
      subst hc
      have hsec : G.sector c = R := by
        have hc' := G.chart_wedge_subset_sector c (mem_image_of_mem _ hwc)
        exact (connectedComponentIn_eq hc').trans (connectedComponentIn_eq hR).symm
      refine mem_biUnion ⟨hall c hsec, rfl⟩ ⟨w', ?_, rfl⟩
      obtain ⟨q, ⟨hq1, hq2⟩, rfl⟩ := hwc
      refine ⟨q, ⟨⟨hq1.1.le, ?_⟩, Ioo_subset_Icc_self hq2⟩, rfl⟩
      have := G.norm_of_wedge c q.1 q.2 (by linarith [hq1.1])
      rw [mem_ball_zero_iff, this] at hw'
      exact hw'.le
    obtain ⟨c, ⟨⟨k, rfl⟩, rfl⟩, _, ⟨q, hq, rfl⟩, hqw⟩ := mem_iUnion₂.1 hmem
    have he := G.injOn_chart _ (hpar _ q hq).2 (closedBall_subset_ball hw) hqw
    have hq1 : q.1 = 1 := le_antisymm
      ((hpar _ q hq).1 ▸ he ▸ mem_closedBall_zero_iff.1 hw) hq.1.1
    refine mem_iUnion.2 ⟨k, Or.inr ⟨q.2, hq.2, ?_⟩⟩
    rw [← hqw]
    simp [cornerPoint, par, hq1]
  rcases hzc with h | h
  · obtain ⟨v, w, hw, hwz⟩ := mem_iUnion.1 h
    exact hdisc v w hw hwz
  obtain ⟨e, t, ht, rfl⟩ := mem_iUnion.1 h
  rcases eq_or_lt_of_le ht.1 with rfl | h0
  · exact hdisc _ _ (by simp [G.norm_point]) (G.arc_zero e).symm
  rcases eq_or_lt_of_le ht.2 with rfl | h1
  · exact hdisc _ _ (by simp [G.norm_point]) (G.arc_one e).symm
  have hs : ∀ c, G.sectorPoint (d 0) ∈ G.sector c → G.sector c = R := fun c h =>
    connectedComponentIn_eq h
  rcases (G.arc_mem_closure ⟨h0, h1⟩).2.2 _ (G.sectorPoint_notMem (d 0)) hz with h' | h'
  · obtain ⟨k, hk⟩ := hall e (hs e h')
    exact mem_iUnion.2 ⟨k, Or.inl ⟨t, ht, by rw [hk]⟩⟩
  · have hflip : G.sector (G.flip e) = G.sector (G.rotation.symm e) := by
      rw [G.sector_side (G.flip e), G.flip_flip]
    obtain ⟨k, hk⟩ := hall _ (hflip.trans (hs _ h'))
    exact mem_iUnion.2 ⟨k, Or.inl (by rw [hk, G.image_arc_flip]; exact mem_image_of_mem _ ht)⟩

/-- **The disc of a face**: a region whose sectors follow each other along a walk that runs along no
arc twice is the inside of a closed disc whose rim is the curve of the walk, each arc of which is
the image of an interval of angles. -/
theorem exists_regionDisc (hbase : Surjective G.base) (hinj : Injective d)
    (hne : ∀ j k, G.flip (d j) ≠ d k) (hstep : ∀ k, G.sideStep (d k) = d (k + 1))
    (hall : ∀ e, G.sector e = G.sector (d 0) → e ∈ range d) :
    ∃ g : ℂ → Sphere2, ContinuousOn g (closedBall 0 1) ∧ InjOn g (closedBall 0 1) ∧
      g '' ball 0 1 = G.sector (d 0) ∧ g '' sphere 0 1 = G.walkCurve d ∧
      ∀ k, ∃ α β : ℝ, g (Circle.exp α : ℂ) = G.arc (d k) 0 ∧
        g (Circle.exp β : ℂ) = G.arc (d k) 1 ∧
        ∀ t ∈ uIcc α β, g (Circle.exp t : ℂ) ∈ G.arc (d k) '' Icc 0 1 := by
  obtain ⟨γ, hγ, hγi, hγr⟩ := G.exists_walkCircle hinj hne hstep
  set J := G.walkCurve d
  set R := G.sector (d 0)
  have hRJ : R ⊆ Jᶜ :=
    (connectedComponentIn_subset _ _).trans (compl_subset_compl.2 G.walkCurve_subset_carrier)
  have hJc : IsClosed J := hγr ▸ (isCompact_range hγ).isClosed
  have hfr := G.frontier_sector_subset hbase hall
  -- a point away from both
  set v := G.chart (G.base (d 0)) 0
  have hvc : v ∈ G.carrier := Or.inl (mem_iUnion.2 ⟨_, 0, by simp, rfl⟩)
  have hvJ : v ∉ J := by
    intro h
    obtain ⟨k, ⟨t, ht, e⟩ | ⟨φ, -, e⟩⟩ := mem_iUnion.1 h
    · obtain ⟨c, r, -, hr, h0⟩ := (G.chart_mem_arcs _ 0 (by simp)).1
        (mem_iUnion.2 ⟨d k, t, ht, e⟩)
      simp [G.point_ne_zero c] at h0
      linarith [hr.1]
    · have hin : exp ((φ : ℝ) * I) * G.point (d k) ∈ ball (0 : ℂ) 2 :=
        closedBall_subset_ball (mem_closedBall_zero_iff.2 (G.norm_cornerPoint _ φ).le)
      have hb : G.base (d k) = G.base (d 0) := G.disjoint_chart.eq fun hd =>
        hd.ne_of_mem (mem_image_of_mem _ hin) (mem_image_of_mem _ (mem_ball_self two_pos)) e
      have := G.injOn_chart _ hin (mem_ball_self two_pos) (by
        rw [cornerPoint] at e; rw [e, hb])
      simpa [this] using G.norm_cornerPoint (d k) φ
  have hvR : v ∉ closure R := fun h =>
    hvJ (hfr ⟨h, fun hR => connectedComponentIn_subset _ _ hR hvc⟩)
  set χ := Sphere2.complexChart v
  have hs : ∀ {S : Set Sphere2}, v ∉ S → S ⊆ χ.source := fun hS x hx => by
    rw [Sphere2.complexChart_source]; exact fun h => hS ((mem_singleton_iff.1 h) ▸ hx)
  have hJs : J ⊆ χ.source := hs hvJ
  have hcl : closure R ⊆ χ.source := hs hvR
  set Ω := χ '' R
  have hrange : range (χ ∘ γ) = χ '' J := by rw [range_comp, hγr]
  have hΩJ : Ω ⊆ (range (χ ∘ γ))ᶜ := by
    rintro _ ⟨x, hx, rfl⟩ h
    obtain ⟨y, hy, e⟩ := hrange ▸ h
    exact hRJ hx (χ.injOn (hJs hy) (hcl (subset_closure hx)) e ▸ hy)
  have hclΩ : closure Ω ⊆ χ '' closure R := closure_minimal (image_mono subset_closure)
    (isClosed_closure.isCompact.image_of_continuousOn (χ.continuousOn.mono hcl)).isClosed
  set a := χ (G.sectorPoint (d 0))
  have haΩ : a ∈ Ω := mem_image_of_mem _ (G.sectorPoint_mem_sector _)
  have hΩc : IsPreconnected Ω := isPreconnected_connectedComponentIn.image _
    (χ.continuousOn.mono (subset_closure.trans hcl))
  have hcomp : connectedComponentIn (range (χ ∘ γ))ᶜ a = Ω := by
    refine Subset.antisymm ?_ (hΩc.subset_connectedComponentIn haΩ hΩJ)
    refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset
      (χ.isOpen_image_of_subset_source G.isClosed_carrier.isOpen_compl.connectedComponentIn
        (subset_closure.trans hcl)) ⟨a, mem_connectedComponentIn (hΩJ haΩ), haΩ⟩ ?_
    rintro y ⟨hy, hyC⟩
    obtain ⟨x, hx, rfl⟩ := hclΩ hy
    by_cases hxR : x ∈ R
    · exact mem_image_of_mem _ hxR
    · exact absurd (hrange ▸ mem_image_of_mem _ (hfr ⟨hx, hxR⟩))
        (connectedComponentIn_subset _ _ hyC)
  have hγs : ∀ u, γ u ∈ χ.source := fun u => hJs (hγr ▸ mem_range_self u)
  obtain ⟨F, hFc, hFi, hFS, hFo, -⟩ := exists_jordan_disc_of_isBounded
    (χ.continuousOn.comp_continuous hγ hγs)
    (fun x y h => hγi (χ.injOn (hγs x) (hγs y) h)) (hΩJ haΩ)
    (hcomp ▸ ((isClosed_closure.isCompact.image_of_continuousOn
      (χ.continuousOn.mono hcl)).isBounded.subset (image_mono subset_closure)))
  rw [hcomp] at hFo
  rw [hrange] at hFS
  have hback : ∀ {S : Set Sphere2}, S ⊆ χ.source → χ.symm '' (χ '' S) = S := fun hS => by
    rw [← image_comp]
    exact (image_congr fun x hx => χ.left_inv (hS hx)).trans (image_id _)
  refine ⟨χ.symm ∘ F, χ.continuousOn_symm.comp hFc fun x _ => by
      rw [Sphere2.complexChart_target]; trivial,
    fun x hx y hy h => hFi hx hy (χ.symm.injOn (by simp [χ, Sphere2.complexChart_target])
      (by simp [χ, Sphere2.complexChart_target]) h), ?_, ?_, fun k => ?_⟩
  · rw [image_comp, hFo, hback (subset_closure.trans hcl)]
  · rw [image_comp, hFS, hback hJs]
  -- the angles along an arc
  set g := χ.symm ∘ F
  have hsph : g '' sphere 0 1 = J := by rw [image_comp, hFS, hback hJs]
  let e : Circle → Sphere2 := fun u => g u
  have hec : Continuous e := (χ.continuousOn_symm.comp hFc fun x _ => by
    rw [Sphere2.complexChart_target]; trivial).comp_continuous continuous_subtype_val
      fun u => mem_closedBall_zero_iff.2 (Circle.norm_coe u).le
  have hei : Injective e := fun u w h => Circle.coe_injective
    (hFi (mem_closedBall_zero_iff.2 (Circle.norm_coe u).le)
      (mem_closedBall_zero_iff.2 (Circle.norm_coe w).le)
      (χ.symm.injOn (by simp [χ, Sphere2.complexChart_target])
        (by simp [χ, Sphere2.complexChart_target]) h))
  let h := (hec.isClosedEmbedding hei).isEmbedding.toHomeomorph
  have hmem : ∀ t : unitInterval, G.arc (d k) t ∈ range e := fun t => by
    have : G.arc (d k) t ∈ J := mem_iUnion.2 ⟨k, Or.inl ⟨t, t.2, rfl⟩⟩
    obtain ⟨z, hz, hzt⟩ := hsph ▸ this
    exact ⟨⟨z, hz⟩, hzt⟩
  obtain ⟨L, hLc, hL⟩ := exists_circleExp_lift
    ((h.symm.continuous.comp (((G.continuousOn_arc (d k)).comp_continuous continuous_subtype_val
      fun t : unitInterval => t.2).subtype_mk hmem)).comp
        (continuous_projIcc (h := zero_le_one' ℝ))) 0
  have hval : ∀ t : ℝ, g (Circle.exp (2 * π * L t) : ℂ) =
      G.arc (d k) (projIcc 0 1 zero_le_one t) := fun t => by
    rw [hL]
    exact congrArg Subtype.val (h.apply_symm_apply ⟨_, hmem _⟩)
  refine ⟨2 * π * L 0, 2 * π * L 1, by rw [hval, projIcc_left],
    by rw [hval, projIcc_right], fun s hs => ?_⟩
  obtain ⟨t, rfl⟩ := (isPreconnected_range (f := fun t => 2 * π * L t)
    (by fun_prop)).ordConnected.uIcc_subset (mem_range_self 0) (mem_range_self 1) hs
  exact ⟨_, (projIcc 0 1 zero_le_one t).2, (hval t).symm⟩

end Canon.PropertyR.SphereGraph

end
