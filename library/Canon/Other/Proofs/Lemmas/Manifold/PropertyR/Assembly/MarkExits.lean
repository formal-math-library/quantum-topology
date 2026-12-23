import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.Assembly.Cycle
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.SettingSurgery
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.TypeTorsion.GraphFaces

/-!
# The labels leave the positive marks

On the drawing of a good level on the surgery sphere no face is bounded by a Scharlemann cycle, as
such a face is a disc all whose corners have one value for every type. So there is no great web:
if the trace is split into a part about the positive marks and a connected part about the negative
ones, then at least as many arcs leave the first part at the positive marks as there are labels.

## Main results

* `Canon.PropertyR.SphereGraph.isPreconnected_compl_of_cycle`
* `Canon.PropertyR.SurgerySphere.GoodLevel.Drawing.not_scharlemannCycle_markMap`
* `Canon.PropertyR.SurgerySphere.GoodLevel.Drawing.card_points_le_ncard_exits`
-/

noncomputable section

open Set Metric Function Topology Relation

attribute [local instance] finrank_real_complex_fact'

namespace Canon.PropertyR

/-- The face of a Scharlemann cycle has connected complement. -/
theorem SphereGraph.isPreconnected_compl_of_cycle {V : Type} [Finite V] {m : ℕ} [NeZero m]
    {Γ : LabelledGraph V m} (G : SphereGraph V (GraphDart V m)) (hbase : ∀ d, G.base d = d.1)
    (hflip : ∀ d, G.flip d = Γ.edge d) (hrot : ∀ d, Γ.before (G.rotation d) = Γ.after d)
    (hm : 1 < m) {p : ℕ} [NeZero p] {v : ZMod p → V} {i : ZMod m} (hv : Injective v)
    (hsign : ∀ k, Γ.sign (v k) = Γ.sign (v 0))
    (hedge : ∀ k, Γ.edge (v k, i + 1) = (v (k + 1), i))
    (hface : ∀ c, G.cornerRegion Γ c = G.cornerRegion Γ (v 0, i) ↔ ∃ k, c = (v k, i)) :
    IsPreconnected (G.cornerRegion Γ (v 0, i) : Set Sphere2)ᶜ := by
  classical
  obtain ⟨g, hgc, hgi, hball, -, -⟩ :=
    G.exists_disc_of_cycle hbase hflip hrot hm hv hsign hedge hface
  set R : Set Sphere2 := (G.cornerRegion Γ (v 0, i) : Set Sphere2)
  have : LocallyConnectedSpace Sphere2 :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
  have : PreconnectedSpace Sphere2 := Subtype.preconnectedSpace
    (isPreconnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp)) 0 1)
  have hRo : IsOpen R := G.isClosed_carrier.isOpen_compl.connectedComponentIn
  -- the rim of the disc lies outside and is connected
  have hout : g '' sphere 0 1 ⊆ Rᶜ := by
    rintro _ ⟨w, hw, rfl⟩ hR
    rw [← hball] at hR
    obtain ⟨w', hw', he⟩ := hR
    obtain rfl := hgi (ball_subset_closedBall hw') (sphere_subset_closedBall hw) he
    exact (mem_ball.1 hw').ne (mem_sphere.1 hw)
  have hrim : IsPreconnected (g '' sphere 0 1) :=
    (isPreconnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp)) 0 1).image _
      (hgc.mono sphere_subset_closedBall)
  refine isPreconnected_of_forall_constant fun f hf x hx y hy => ?_
  have hone : (g 1) ∈ g '' sphere 0 1 := mem_image_of_mem _ (by simp)
  -- a map constant on the rim is constant on the closed disc
  let F : Sphere2 → Bool := fun z => if z ∈ R then f (g 1) else f z
  have hcl : ContinuousOn F (g '' closedBall 0 1) := by
    refine (continuousOn_const (c := f (g 1))).congr fun z hz => ?_
    by_cases hzR : z ∈ R
    · exact if_pos hzR
    · rw [show F z = f z from if_neg hzR]
      obtain ⟨w, hw, rfl⟩ := hz
      refine hrim.constant (hf.mono hout) (mem_image_of_mem _ ?_) hone
      rcases (mem_closedBall.1 hw).lt_or_eq with h | h
      · exact absurd (hball ▸ mem_image_of_mem g (mem_ball.2 h)) hzR
      · exact mem_sphere.2 h
  have hF : Continuous F := continuousOn_univ.1 <| by
    have hR : ContinuousOn F Rᶜ := hf.congr fun z hz => if_neg hz
    have := hcl.union_of_isClosed hR ((isCompact_closedBall _ _).image_of_continuousOn hgc).isClosed
      hRo.isClosed_compl
    rwa [show g '' closedBall 0 1 ∪ Rᶜ = univ from eq_univ_of_forall fun z => by
      by_cases hz : z ∈ R
      · exact Or.inl (image_mono ball_subset_closedBall (hball.symm ▸ hz))
      · exact Or.inr hz] at this
  simpa [F, show x ∉ R from hx, show y ∉ R from hy] using
    (isPreconnected_univ (α := Sphere2)).constant hF.continuousOn (mem_univ x) (mem_univ y)

namespace SurgerySphere.GoodLevel.Drawing

variable {K : Knot} {S : SurgerySphere K} {L : S.GoodLevel} (D : L.Drawing)
  [NeZero S.marks.card] [NeZero L.points.card]

/-- There is no Scharlemann cycle on the surgery sphere at marks of one sign. -/
theorem not_scharlemannCycle_markMap {p : ℕ} [NeZero p] {v : ZMod p → ZMod S.marks.card}
    {i : ZMod L.points.card} (hv : Injective v) (hsign : ∀ k, D.markSide (v k) = D.markSide (v 0))
    (hedge : ∀ k, D.markMap.edge (v k, i + 1) = (v (k + 1), i)) :
    ¬ ∀ c, D.markDraw.cornerRegion D.markMap c = D.markDraw.cornerRegion D.markMap (v 0, i) ↔
      ∃ k, c = (v k, i) := fun hface => by
  classical
  have hm : 1 < L.points.card := by
    refine lt_of_le_of_ne (NeZero.one_le (n := L.points.card)) fun h => ?_
    have : Subsingleton (ZMod L.points.card) := h ▸ inferInstanceAs (Subsingleton (ZMod 1))
    have hp := D.markMap.parity_rule (v 0, i + 1)
    rw [hedge, Subsingleton.elim (i + 1) i] at hp
    exact hp (by simp [hsign 1])
  have : Fintype (range D.markDraw.sector) := Fintype.ofFinite _
  obtain ⟨τ, hτ⟩ := D.exists_type_not_constant {D.markDraw.cornerRegion D.markMap (v 0, i)}
    fun x hx => hx ▸ D.markDraw.isPreconnected_compl_of_cycle D.base_markDraw (fun _ => rfl)
      D.before_rotation_markDraw hm hv hsign hedge hface
  obtain ⟨d, d', hd, hd', hne⟩ := hτ _ rfl
  obtain ⟨k, rfl⟩ := (hface d).1 hd
  obtain ⟨k', rfl⟩ := (hface d').1 hd'
  exact hne (by simp [LabelledGraph.value, hsign k, hsign k'])

omit [NeZero S.marks.card] [NeZero L.points.card] in
/-- Near its centre a chart on the surgery sphere shows the meridian disc over its mark. -/
theorem exists_map_tube_eq_chart (i : ZMod S.marks.card) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 2)
    (h0 : w ≠ 0) : ∃ z : Circle, ∃ r ∈ Ioo (0 : ℝ) 1,
      S.map (S.tube (z, (r : ℂ) * D.mark i)) = S.collar (D.markDraw.chart i w, 0) := by
  set w' := mirror (D.markSide i) w
  have hn : ‖w'‖ = ‖w‖ := norm_mirror _ _
  have hr : 0 < ‖w'‖ / 2 := by rw [hn]; positivity
  have hw2 : ‖w'‖ < 2 := by rw [hn]; exact mem_ball_zero_iff.1 hw
  refine ⟨Circle.exp (w' / 2).arg, ‖w'‖ / 2, ⟨hr, by linarith⟩, ?_⟩
  have hc := D.collar_markDraw i w' (mem_ball_zero_iff.2 hw2)
  rw [mirror_mirror] at hc
  rw [hc, S.map_tube _ _ hr]
  refine congrArg S.newTube (Prod.ext rfl ?_)
  have := Complex.norm_mul_exp_arg_mul_I (w' / 2)
  rwa [norm_div, Complex.norm_two, ← Circle.coe_exp] at this

omit [NeZero S.marks.card] [NeZero L.points.card] in
/-- The point of the trace over the start of an arc. -/
theorem collar_arc_zero (d : GraphDart (ZMod S.marks.card) L.points.card) :
    L.collar (D.pointDraw.arc d.swap 0, 0) =
      S.tube (D.knotPoint d.2, ((1 / 2 : ℝ) : ℂ) * D.mark d.1) := by
  rw [D.pointDraw.arc_zero, D.base_pointDraw, D.point_pointDraw]
  exact (D.collar_pointDraw d.2 _ (by simp)).trans
    (congrArg S.tube (Prod.ext rfl (by simp [mark]; ring)))

/-- **The labels leave the positive marks.** Let two disjoint parts of the trace contain the
meridian discs at the positive and at the negative marks, the second connected, and let some mark
be positive. Then there are at least as many ends of arcs at positive marks whose arc does not
stay in the first part as there are points of the knot on the level. -/
theorem card_points_le_ncard_exits {W O : Set SphereThree}
    (hpos : ∃ i, S.markSign (D.mark i) = 1) (hdisj : Disjoint W O) (hO : IsPreconnected O)
    (hOsub : O ⊆ S.planar)
    (hW : ∀ u ∈ S.marks, S.markSign u = 1 → ∀ z, ∀ r ∈ Ioo (0 : ℝ) 1,
      S.tube (z, (r : ℂ) * u) ∈ W)
    (hneg : ∀ u ∈ S.marks, S.markSign u = -1 → ∀ z, ∀ r ∈ Ioo (0 : ℝ) 1,
      S.tube (z, (r : ℂ) * u) ∈ O) :
    L.points.card ≤ {d : GraphDart (ZMod S.marks.card) L.points.card |
      S.markSign (D.mark d.1) = 1 ∧
        ¬ ∀ t ∈ Icc (0 : ℝ) 1, L.collar (D.pointDraw.arc d.swap t, 0) ∈ W}.ncard := by
  classical
  by_contra hlt
  rw [not_le] at hlt
  set G := D.markDraw
  set Γ := D.markMap
  let Pos : Set (ZMod S.marks.card) := {i | S.markSign (D.mark i) = 1}
  let A : Set (GraphDart (ZMod S.marks.card) L.points.card) :=
    {d | d.1 ∈ Pos ∧ ∀ t ∈ Icc (0 : ℝ) 1, L.collar (D.pointDraw.arc d.swap t, 0) ∈ W}
  -- an arc in the first part runs between positive marks
  have hA : ∀ d ∈ A, Γ.edge d ∈ A := by
    intro d hd
    have hq : ∀ t, D.pointDraw.arc (Γ.edge d).swap t = D.pointDraw.arc d.swap (1 - t) := by
      intro t
      rw [← D.pointDraw.arc_flip, D.flip_swap, Prod.swap_swap]
      rfl
    have hall : ∀ t ∈ Icc (0 : ℝ) 1,
        L.collar (D.pointDraw.arc (Γ.edge d).swap t, 0) ∈ W := fun t ht => by
      rw [hq]
      exact hd.2 _ ⟨by linarith [ht.2], by linarith [ht.1]⟩
    refine ⟨?_, hall⟩
    refine (Int.units_eq_one_or _).resolve_right fun hn => ?_
    exact hdisj.ne_of_mem (hall 0 (left_mem_Icc.2 zero_le_one))
      (hneg _ (D.mark_mem _) hn (D.knotPoint (Γ.edge d).2) (1 / 2)
        ⟨by norm_num, by norm_num⟩) (D.collar_arc_zero _)
  have hsign : ∀ v ∈ Pos, ∀ w ∈ Pos, Γ.sign v = Γ.sign w := fun v hv w hw =>
    (D.markSide_eq_iff v w).2 (hv.trans hw.symm)
  have hreg : ∀ d, G.cornerRegion Γ (Γ.after d) = G.cornerRegion Γ (Γ.before (Γ.edge d)) :=
    fun d => Subtype.ext <| by
      rw [G.cornerRegion_after, G.cornerRegion_before D.before_rotation_markDraw]
      exact G.sector_side d
  have hexit : {d : GraphDart (ZMod S.marks.card) L.points.card | d.1 ∈ Pos ∧ d ∉ A}.ncard <
      L.points.card := by
    refine lt_of_le_of_lt (ncard_le_ncard fun d hd => ?_) hlt
    exact ⟨hd.1, fun h => hd.2 ⟨hd.1, h⟩⟩
  -- the second part, seen on the surgery sphere
  let J : Sphere2 → S.surgered.carrier := fun y => S.collar (y, 0)
  have hJ : IsEmbedding J :=
    S.collar_isOpenEmbedding.isEmbedding.comp (isEmbedding_prodMkLeft (0 : ℝ))
  set C₀ := J ⁻¹' (S.map '' O)
  have hC₀ : IsPreconnected C₀ := by
    rw [← hJ.isInducing.isPreconnected_image, image_preimage_eq_of_subset]
    · exact hO.image _ fun x hx =>
        (S.isLocalDiffeomorphAt_map (hOsub hx).1).contMDiffAt.continuousAt.continuousWithinAt
    · rintro _ ⟨x, hx, rfl⟩
      exact (hOsub hx).2
  have htube : ∀ i z, ∀ r ∈ Ioo (0 : ℝ) 1,
      S.tube (z, (r : ℂ) * D.mark i) ∈ (coreCircle S.tube)ᶜ := fun i z r hr =>
    ((S.tube_mem_planar_iff z _ hr.1).2 (D.mark_mem i)).1
  -- it avoids the discs of the positive marks
  have hdisc : ∀ i ∈ Pos, ∀ w ∈ closedBall (0 : ℂ) 1, G.chart i w ∉ C₀ := by
    rintro i hi w hw ⟨x, hx, hxw : S.map x = S.collar (G.chart i w, 0)⟩
    have hw2 := SphereGraph.closedBall_subset_ball hw
    rcases eq_or_ne w 0 with rfl | h0
    · have hc := D.collar_markDraw i 0 (mem_ball_self two_pos)
      rw [map_zero, zero_div] at hc
      exact S.image_map.subset (mem_image_of_mem _ (hOsub hx).1)
        ⟨D.mark i, (hxw.trans hc).symm⟩
    · obtain ⟨z, r, hr, he⟩ := D.exists_map_tube_eq_chart i hw2 h0
      exact hdisj.ne_of_mem (hW _ (D.mark_mem i) hi z r hr) hx
        (S.injOn_map (htube i z r hr) (hOsub hx).1 (he.trans hxw.symm))
  -- and the arcs of the first
  have harc : ∀ d ∈ A, ∀ t ∈ Icc (0 : ℝ) 1, G.arc d t ∉ C₀ := by
    rintro d hd t ht ⟨x, hx, hxw : S.map x = S.collar (G.arc d t, 0)⟩
    have hmap := D.map_arc d.swap t ht
    rw [Prod.swap_swap] at hmap
    exact hdisj.ne_of_mem (hd.2 t ht) hx
      (S.injOn_map (D.arc_mem_planar d.swap t ht).1 (hOsub hx).1 (hmap.trans hxw.symm))
  have hbaseC : ∀ e, e.1 ∉ Pos → G.sectorPoint e ∈ C₀ := by
    intro e he
    obtain ⟨w, hw, hwe⟩ := G.sectorPoint_mem e
    obtain ⟨⟨ρ, φ⟩, ⟨hρ, -⟩, rfl⟩ := hw
    have hn := G.norm_of_wedge e ρ φ (by linarith [hρ.1])
    obtain ⟨z, r, hr, hz⟩ := D.exists_map_tube_eq_chart e.1
      (w := (ρ : ℂ) * (Complex.exp ((φ : ℝ) * Complex.I) * G.point e))
      (mem_ball_zero_iff.2 (hn.trans_lt hρ.2))
      (norm_pos_iff.1 (by rw [hn]; linarith [hρ.1]))
    exact ⟨_, hneg _ (D.mark_mem _) ((Int.units_eq_one_or _).resolve_left he) z r hr,
      by rw [hz, ← hwe, D.base_markDraw]⟩
  -- it links the regions at the negative marks across the other edges
  have hgreat : ∀ c c' : GraphDart (ZMod S.marks.card) L.points.card, c.1 ∉ Pos → c'.1 ∉ Pos →
      ReflTransGen (Γ.Cross (G.cornerRegion Γ) Aᶜ) (G.cornerRegion Γ c)
        (G.cornerRegion Γ c') := by
    intro c c' hc hc'
    by_contra hcc
    let Q : GraphDart (ZMod S.marks.card) L.points.card → Prop := fun e =>
      ReflTransGen (Γ.Cross (G.cornerRegion Γ) Aᶜ) (G.cornerRegion Γ c)
        (G.cornerRegion Γ (Γ.after e))
    have hQ : ∀ {e e'}, G.sector e = G.sector e' → (Q e ↔ Q e') := fun {e e'} h => by
      simp only [Q, show G.cornerRegion Γ (Γ.after e) = G.cornerRegion Γ (Γ.after e') from
        Subtype.ext (by rw [G.cornerRegion_after, G.cornerRegion_after, h])]
    have hstep : ∀ e ∉ A, Q e ↔ Q (G.rotation.symm e) := by
      intro e he
      have hb : Γ.after (G.rotation.symm e) = Γ.before e := by
        rw [← D.before_rotation_markDraw, G.rotation.apply_symm_apply]
      simp only [Q, hb]
      exact ⟨fun h => h.tail ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩, fun h => h.tail ⟨e, he, Or.inr ⟨rfl, rfl⟩⟩⟩
    -- round a negative mark
    have hround : ∀ e, e.1 ∉ Pos → (Q e ↔ Q (e.1, 0)) := by
      rintro ⟨v, j⟩ hv
      have hsucc : ∀ k : ZMod L.points.card, Q (v, k) ↔ Q (v, k + 1) := by
        intro k
        cases hs : D.markSide v with
        | true =>
          have h := hstep (G.rotation (v, k)) fun h => hv (by
            have h1 := h.1
            rwa [show (G.rotation (v, k)).1 = v from
              congrArg Prod.fst (D.rotation_markDraw _)] at h1)
          rw [G.rotation.symm_apply_apply, D.rotation_markDraw] at h
          simpa [hs] using h.symm
        | false =>
          have h := hstep (G.rotation (v, k + 1)) fun h => hv (by
            have h1 := h.1
            rwa [show (G.rotation (v, k + 1)).1 = v from
              congrArg Prod.fst (D.rotation_markDraw _)] at h1)
          rw [G.rotation.symm_apply_apply, D.rotation_markDraw] at h
          simpa [hs] using h
      have hnat : ∀ n : ℕ, Q (v, (n : ZMod L.points.card)) ↔ Q (v, 0) := fun n => by
        induction n with
        | zero => simp
        | succ n ih => rw [Nat.cast_succ, ← hsucc, ih]
      simpa using hnat j.val
    let discs : (GraphDart (ZMod S.marks.card) L.points.card → Prop) → Set Sphere2 := fun q =>
      (⋃ e ∈ {e | q e}, closure (G.sector e)) ∪
        ⋃ v ∈ {v | v ∉ Pos ∧ q (v, 0)}, G.chart v '' closedBall 0 1
    have hcl : ∀ q, IsClosed (discs q) := fun q =>
      ((toFinite _).isClosed_biUnion fun _ _ => isClosed_closure).union
        ((toFinite _).isClosed_biUnion fun v _ =>
          ((isCompact_closedBall _ _).image_of_continuousOn
            ((G.continuousOn_chart v).mono SphereGraph.closedBall_subset_ball)).isClosed)
    have hsurj : Surjective G.base := fun v => ⟨(v, 0), D.base_markDraw _⟩
    -- the cover of the second part
    have hcover : C₀ ⊆ discs Q ∪ discs fun e => ¬ Q e := by
      intro y hy
      by_cases hyd : y ∈ ⋃ v, G.chart v '' closedBall 0 1
      · obtain ⟨v, hv⟩ := mem_iUnion.1 hyd
        have hvP : v ∉ Pos := fun hP => by
          obtain ⟨w, hw, rfl⟩ := hv
          exact hdisc v hP w hw hy
        by_cases hq : Q (v, 0)
        · exact Or.inl (Or.inr (mem_biUnion (x := v) ⟨hvP, hq⟩ hv))
        · exact Or.inr (Or.inr (mem_biUnion (x := v) ⟨hvP, hq⟩ hv))
      obtain ⟨e, he⟩ : ∃ e, y ∈ closure (G.sector e) := by
        by_cases hyc : y ∈ G.carrier
        · obtain ⟨e, t, ht, rfl⟩ := mem_iUnion.1 (hyc.resolve_left hyd)
          refine ⟨e, (G.arc_mem_closure ⟨ht.1.lt_of_ne fun h => hyd (mem_iUnion.2 ?_),
            ht.2.lt_of_ne fun h => hyd (mem_iUnion.2 ?_)⟩).1⟩
          · exact ⟨_, G.point e, by simp [G.norm_point], by rw [← h, G.arc_zero]⟩
          · exact ⟨_, G.point (G.flip e), by simp [G.norm_point], by rw [h, G.arc_one]⟩
        · obtain ⟨e, he⟩ := G.exists_sector_eq hsurj hyc
          exact ⟨e, subset_closure (he ▸ mem_connectedComponentIn hyc)⟩
      by_cases hq : Q e
      · exact Or.inl (Or.inl (mem_biUnion (x := e) hq he))
      · exact Or.inr (Or.inl (mem_biUnion (x := e) hq he))
    -- at a point of a negative disc all regions there have the same answer
    have hat : ∀ {y v}, y ∈ G.chart v '' closedBall 0 1 → v ∉ Pos →
        ∀ e, y ∈ closure (G.sector e) → (Q e ↔ Q (v, 0)) := by
      intro y v hy hv e he
      obtain ⟨_, ⟨w, hw, rfl⟩, hwe⟩ := mem_closure_iff_nhds.1 he _
        ((G.isOpen_image_chart v isOpen_ball subset_rfl).mem_nhds
          (image_mono SphereGraph.closedBall_subset_ball hy))
      obtain ⟨d, hdv, hd⟩ := G.exists_sector_of_chart hsurj hw (connectedComponentIn_subset _ _ hwe)
      rw [D.base_markDraw] at hdv
      subst hdv
      rw [hQ (show G.sector e = G.sector d from
        (connectedComponentIn_eq hwe).trans (connectedComponentIn_eq hd).symm)]
      exact hround d hv
    obtain ⟨y, hy, hy₁, hy₂⟩ := isPreconnected_closed_iff.1 hC₀ _ _ (hcl Q) (hcl _) hcover
      ⟨_, hbaseC (Γ.after.symm c) hc, Or.inl (mem_biUnion (x := Γ.after.symm c)
        (show Q (Γ.after.symm c) from by
          simp only [Q, Equiv.apply_symm_apply]; exact ReflTransGen.refl)
        (subset_closure (G.sectorPoint_mem_sector _)))⟩
      ⟨_, hbaseC (Γ.after.symm c') hc', Or.inl (mem_biUnion (x := Γ.after.symm c')
        (show ¬ Q _ by simpa [Q] using hcc) (subset_closure (G.sectorPoint_mem_sector _)))⟩
    by_cases hyd : y ∈ ⋃ v, G.chart v '' closedBall 0 1
    · obtain ⟨v, hv⟩ := mem_iUnion.1 hyd
      have hvP : v ∉ Pos := fun hP => by
        obtain ⟨w, hw, rfl⟩ := hv
        exact hdisc v hP w hw hy
      have huniq : ∀ v', y ∈ G.chart v' '' closedBall 0 1 → v' = v := fun v' hv' =>
        G.disjoint_chart.eq fun hd => hd.ne_of_mem
          (image_mono SphereGraph.closedBall_subset_ball hv')
          (image_mono SphereGraph.closedBall_subset_ball hv) rfl
      have key : ∀ q : GraphDart (ZMod S.marks.card) L.points.card → Prop,
          (∀ e, y ∈ closure (G.sector e) → (q e ↔ q (v, 0))) → y ∈ discs q → q (v, 0) := by
        rintro q hq (h | h)
        · obtain ⟨e, he, hye⟩ := mem_iUnion₂.1 h
          exact (hq e hye).1 he
        · obtain ⟨v', ⟨-, hv'⟩, hyv'⟩ := mem_iUnion₂.1 h
          exact huniq v' hyv' ▸ hv'
      exact key (fun e => ¬ Q e) (fun e he => not_congr (hat hv hvP e he)) hy₂
        (key Q (hat hv hvP) hy₁)
    obtain ⟨e₁, he₁, hye₁⟩ := mem_iUnion₂.1 (hy₁.resolve_right fun h => by
      obtain ⟨v, -, hv⟩ := mem_iUnion₂.1 h
      exact hyd (mem_iUnion.2 ⟨v, hv⟩))
    obtain ⟨e₂, he₂, hye₂⟩ := mem_iUnion₂.1 (hy₂.resolve_right fun h => by
      obtain ⟨v, -, hv⟩ := mem_iUnion₂.1 h
      exact hyd (mem_iUnion.2 ⟨v, hv⟩))
    by_cases hyc : y ∈ G.carrier
    · obtain ⟨e, t, ht, rfl⟩ := mem_iUnion.1 (hyc.resolve_left hyd)
      have ht' : t ∈ Ioo (0 : ℝ) 1 := by
        refine ⟨ht.1.lt_of_ne fun h => hyd (mem_iUnion.2 ?_),
          ht.2.lt_of_ne fun h => hyd (mem_iUnion.2 ?_)⟩
        · exact ⟨_, G.point e, by simp [G.norm_point], by rw [← h, G.arc_zero]⟩
        · exact ⟨_, G.point (G.flip e), by simp [G.norm_point], by rw [h, G.arc_one]⟩
      have heA : e ∉ A := fun h => harc e h t ht hy
      have key : ∀ x, G.arc e t ∈ closure (G.sector x) → (Q x ↔ Q e) := fun x hx => by
        rcases (G.arc_mem_closure ht').2.2 _ (G.sectorPoint_notMem x) hx with h | h
        · exact hQ (connectedComponentIn_eq h).symm
        · exact (hQ (connectedComponentIn_eq h).symm).trans (hstep e heA).symm
      exact he₂ ((key e₂ hye₂).2 ((key e₁ hye₁).1 he₁))
    · have key : ∀ x, y ∈ closure (G.sector x) → G.sector x = connectedComponentIn G.carrierᶜ y :=
        fun x hx => connectedComponentIn_eq (closure_connectedComponentIn_inter_subset_of_isOpen
          G.isClosed_carrier.isOpen_compl _ ⟨hx, hyc⟩)
      exact he₂ ((hQ ((key e₁ hye₁).trans (key e₂ hye₂).symm)).1 he₁)
  have : Finite (range G.sector) := Finite.Set.finite_range _
  obtain ⟨p, _, v, i, hv, hvL, hedge, hface⟩ :=
    LabelledGraph.exists_scharlemann_cycle_of_inner
      (G.cyclesSeparate D.before_rotation_markDraw D.base_markDraw fun _ => rfl) hreg
      (G.reflTransGen_cross D.before_rotation_markDraw D.base_markDraw)
      hpos hsign hA (fun d hd => hd.1) hexit hgreat
  exact D.not_scharlemannCycle_markMap hv (fun k => hsign _ (hvL k) _ (hvL 0)) hedge hface

end SurgerySphere.GoodLevel.Drawing

end Canon.PropertyR

end
