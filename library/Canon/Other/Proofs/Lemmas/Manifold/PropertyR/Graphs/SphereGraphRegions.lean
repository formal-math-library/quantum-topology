import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.Graphs.SphereGraph

/-!
# The regions at the darts of a fat-vertex graph in the sphere

The darts at a vertex form one cycle of the rotation, and their sectors fill the chart outside the
disc off the rays. So every region of the complement is the region of some sector, and the only
regions at an inner point of an arc are the two at the sectors on either side of it.

## Main results

* `Canon.PropertyR.SphereGraph.sameCycle_of_base_eq`: one cycle at each vertex.
* `Canon.PropertyR.SphereGraph.arc_mem_closure`: the regions at the inside of an arc.
* `Canon.PropertyR.SphereGraph.exists_sector_eq`: every region has a sector.
-/

noncomputable section

open Set Filter Metric Function Complex
open scoped Topology Real

namespace Canon.PropertyR.SphereGraph

variable {V D : Type*} (G : SphereGraph V D)

/-- From a sector to the sector at the other end of its side. -/
def sideStep : Equiv.Perm D := G.rotation.symm * G.flip

@[simp] theorem sideStep_apply (d : D) : G.sideStep d = G.rotation.symm (G.flip d) := rfl

theorem sector_sideStep [Finite V] [Finite D] (d : D) : G.sector (G.sideStep d) = G.sector d :=
  (G.sector_side d).symm

/-- Every direction is in the sector after some dart of a given nonempty set that the rotation
preserves. -/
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

/-- The darts at a vertex form one cycle of the rotation. -/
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
  · rwa [G.eq_of_point_eq hcb.symm (by simpa using he)]
  · exact absurd he (G.gap_free c hcb.symm ⟨h0, hφ⟩)

/-- A point of a chart off the disc and off the rays is in a wedge. -/
theorem exists_mem_wedge [Finite D] {v : V} (hv : ∃ d, G.base d = v) {w : ℂ}
    (hw : w ∈ ball (0 : ℂ) 2) (h1 : 1 < ‖w‖)
    (hray : ∀ d, G.base d = v → w ≠ (‖w‖ : ℝ) * G.point d) :
    ∃ d, G.base d = v ∧ w ∈ G.wedge d := by
  obtain ⟨d, hd, φ, ⟨hφ0, hφ⟩, he⟩ := G.exists_angle (S := {d | G.base d = v}) hv
    (fun d hd => (G.base_rotation d).trans hd) (norm_pos_iff.1 (zero_lt_one.trans h1))
  refine ⟨d, hd, (‖w‖, φ), ⟨⟨h1, mem_ball_zero_iff.1 hw⟩, hφ0.lt_of_ne ?_, hφ⟩, he.symm⟩
  rintro rfl
  exact hray d hd (by simpa using he)

/-- A point off the carrier that a chart reaches lies in a wedge there. -/
theorem exists_sector_of_chart [Finite D] (hbase : Surjective G.base) {v : V} {w : ℂ}
    (hw : w ∈ ball (0 : ℂ) 2) (h : G.chart v w ∉ G.carrier) :
    ∃ d, G.base d = v ∧ G.chart v w ∈ G.sector d := by
  have h1 : 1 < ‖w‖ := by
    by_contra! hle
    exact h (Or.inl (mem_iUnion.2 ⟨v, w, mem_closedBall_zero_iff.2 hle, rfl⟩))
  obtain ⟨d, hd, hwd⟩ := G.exists_mem_wedge (hbase v) hw h1 fun d hd hwd => h <| Or.inr <|
    (G.chart_mem_arcs v w hw).2 ⟨d, ‖w‖, hd, ⟨h1.le, mem_ball_zero_iff.1 hw⟩, hwd⟩
  subst hd
  exact ⟨d, rfl, G.chart_wedge_subset_sector d (mem_image_of_mem _ hwd)⟩

/-- The carrier without one arc. -/
def carrierWithout (d : D) : Set Sphere2 :=
  (⋃ v, G.chart v '' closedBall 0 1) ∪ ⋃ e ∈ {e | e ≠ d ∧ e ≠ G.flip d}, G.arc e '' Icc 0 1

theorem image_arc_flip (d : D) : G.arc (G.flip d) '' Icc 0 1 = G.arc d '' Icc 0 1 := by
  refine Subset.antisymm ?_ ?_ <;> rintro _ ⟨t, ht, rfl⟩
  · exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, (G.arc_flip d t).symm⟩
  · exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by rw [G.arc_flip, sub_sub_cancel]⟩

theorem carrierWithout_union (d : D) :
    G.carrierWithout d ∪ G.arc d '' Icc 0 1 = G.carrier := by
  refine Subset.antisymm (union_subset (union_subset_union_right _
    (iUnion₂_subset fun e _ => subset_iUnion (fun e => G.arc e '' Icc 0 1) e))
    (subset_union_of_subset_right (subset_iUnion (fun e => G.arc e '' Icc 0 1) d) _)) ?_
  rintro x (h | h)
  · exact Or.inl (Or.inl h)
  obtain ⟨e, he⟩ := mem_iUnion.1 h
  by_cases h1 : e = d
  · exact Or.inr (h1 ▸ he)
  by_cases h2 : e = G.flip d
  · exact Or.inr (G.image_arc_flip d ▸ h2 ▸ he)
  exact Or.inl (Or.inr (mem_biUnion (x := e) ⟨h1, h2⟩ he))

theorem arc_notMem_carrierWithout {d : D} {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    G.arc d t ∉ G.carrierWithout d := by
  rintro (h | h)
  · obtain ⟨v, hv⟩ := mem_iUnion.1 h
    exact (G.eq_of_arc_mem ht).1 v hv
  · obtain ⟨e, he, u, hu, h⟩ := mem_iUnion₂.1 h
    rcases (G.eq_of_arc_mem ht).2 e u hu h with ⟨h, -⟩ | ⟨h, -⟩
    exacts [he.1 h, he.2 h]

theorem sectorPoint_mem_sector (d : D) : G.sectorPoint d ∈ G.sector d :=
  mem_connectedComponentIn (G.sectorPoint_notMem d)

variable [Finite V] [Finite D]

theorem isChord_carrierWithout (d : D) : Sphere2.IsChord (G.carrierWithout d) (G.arc d) where
  isClosed := (isClosed_iUnion_of_finite fun v => ((isCompact_closedBall _ _).image_of_continuousOn
    ((G.continuousOn_chart v).mono closedBall_subset_ball)).isClosed).union
    ((Set.toFinite _).isClosed_biUnion fun e _ =>
      (isCompact_Icc.image_of_continuousOn (G.continuousOn_arc e)).isClosed)
  continuousOn := G.continuousOn_arc d
  injOn := G.injOn_arc d
  left_mem := Or.inl (mem_iUnion.2 ⟨G.base d, G.point d, by simp [G.norm_point],
    (G.arc_zero d).symm⟩)
  right_mem := Or.inl (mem_iUnion.2 ⟨G.base (G.flip d), G.point (G.flip d), by simp [G.norm_point],
    (G.arc_one d).symm⟩)
  notMem _ ht := G.arc_notMem_carrierWithout ht

omit [Finite V] [Finite D] in
/-- Some inner point of an arc has only the two sectors beside it near it, and is in their
closures. -/
theorem exists_arc_nhds (d : D) : ∃ t ∈ Ioo (0 : ℝ) 1, ∃ N ∈ 𝓝 (G.arc d t),
    N \ G.carrier ⊆ G.sector d ∪ G.sector (G.rotation.symm d) ∧
      G.arc d t ∈ closure (G.sector d) ∧ G.arc d t ∈ closure (G.sector (G.rotation.symm d)) := by
  obtain ⟨δ, hδ, hrad⟩ := G.exists_radial d
  obtain ⟨r, hr, harc⟩ := hrad δ ⟨hδ.1, le_rfl⟩
  set p := G.point d
  set C := G.chart (G.base d)
  set w₀ := (r : ℂ) * p
  have hw₀ : w₀ ∈ ball (0 : ℂ) 2 := by
    rw [mem_ball_zero_iff, norm_mul, G.norm_point, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [hr.1]), mul_one]
    exact hr.2
  obtain ⟨U, hUsub, hUo, hw₀U⟩ := _root_.mem_nhds_iff.1 <| Filter.inter_mem
    (isOpen_ball.mem_nhds hw₀) <| Filter.inter_mem (G.eventually_mem_wedge_after d hr)
      (G.eventually_mem_wedge_before d hr)
  have hpos : ∀ᶠ w in 𝓝 w₀, 0 < (w / p).re :=
    (continuous_re.comp (continuous_id.div_const p)).continuousAt.eventually
      (lt_mem_nhds (by simp [w₀, p, G.point_ne_zero d]; linarith [hr.1]))
  obtain ⟨W, hWsub, hWo, hw₀W⟩ := _root_.mem_nhds_iff.1
    (Filter.inter_mem (hUo.mem_nhds hw₀U) hpos)
  refine ⟨δ, hδ, C '' W, (G.isOpen_image_chart _ hWo fun w hw => (hUsub (hWsub hw).1).1).mem_nhds
    ⟨w₀, hw₀W, harc.symm⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨⟨w, hw, rfl⟩, hoff⟩
    obtain ⟨hwU, hre⟩ := hWsub hw
    obtain ⟨hw2, hafter, hbefore⟩ := hUsub hwU
    rcases lt_trichotomy (w / p).im 0 with h | h | h
    · refine Or.inr ?_
      have := G.chart_wedge_subset_sector (G.rotation.symm d) (mem_image_of_mem _ (hbefore h))
      rwa [G.base_symm] at this
    · have hwr : w = ((w / p).re : ℝ) * p := by
        conv_lhs => rw [← div_mul_cancel₀ w (G.point_ne_zero d), ← re_add_im (w / p), h]
        simp [p]
      have hn : ‖w‖ = (w / p).re := by
        conv_lhs => rw [hwr]
        rw [norm_mul, G.norm_point, mul_one, Complex.norm_real, Real.norm_of_nonneg hre.le]
      refine absurd ?_ hoff
      by_cases h1 : 1 ≤ ‖w‖
      · exact Or.inr ((G.chart_mem_arcs _ w hw2).2
          ⟨d, ‖w‖, rfl, ⟨h1, mem_ball_zero_iff.1 hw2⟩, hn ▸ hwr⟩)
      · exact Or.inl (mem_iUnion.2 ⟨_, w, mem_closedBall_zero_iff.2 (not_le.1 h1).le, rfl⟩)
    · exact Or.inl (G.chart_wedge_subset_sector d (mem_image_of_mem _ (hafter h)))
  all_goals rw [harc]
  · have hc : ContinuousWithinAt (fun φ : ℝ => C (r * (exp ((φ : ℝ) * I) * p)))
        (Ioo 0 (G.gap d)) 0 := by
      refine (ContinuousAt.comp (g := C) ?_ (by fun_prop)).continuousWithinAt
      simpa [w₀] using (G.continuousOn_chart (G.base d)).continuousAt (isOpen_ball.mem_nhds hw₀)
    have := hc.mem_closure_image
      (by rw [closure_Ioo (G.gap_mem d).1.ne]; exact ⟨le_rfl, (G.gap_mem d).1.le⟩)
    simp only [ofReal_zero, zero_mul, exp_zero, one_mul] at this
    refine closure_mono ?_ this
    rintro _ ⟨φ, hφ, rfl⟩
    exact G.chart_wedge_subset_sector d ⟨_, ⟨(r, φ), ⟨hr, hφ⟩, rfl⟩, rfl⟩
  · set e := G.rotation.symm d
    have hpe : p = exp ((G.gap e : ℝ) * I) * G.point e := by
      rw [← G.point_rotation e, G.rotation.apply_symm_apply]
    have hbe : G.base e = G.base d := G.base_symm d
    have hc : ContinuousWithinAt (fun φ : ℝ => C (r * (exp ((φ : ℝ) * I) * G.point e)))
        (Ioo 0 (G.gap e)) (G.gap e) := by
      refine (ContinuousAt.comp (g := C) ?_ (by fun_prop)).continuousWithinAt
      simpa [← hpe] using (G.continuousOn_chart (G.base d)).continuousAt (isOpen_ball.mem_nhds hw₀)
    have := hc.mem_closure_image
      (by rw [closure_Ioo (G.gap_mem e).1.ne]; exact ⟨(G.gap_mem e).1.le, le_rfl⟩)
    rw [← hpe] at this
    refine closure_mono ?_ this
    rintro _ ⟨φ, hφ, rfl⟩
    have := G.chart_wedge_subset_sector e
      (mem_image_of_mem _ (show _ ∈ G.wedge e from ⟨(r, φ), ⟨hr, hφ⟩, rfl⟩))
    rwa [hbe] at this

/-- A region with one inner point of an arc in its closure has all of them. -/
theorem arc_mem_closure_of_mem {d : D} {x : Sphere2} (hx : x ∉ G.carrier) {t s : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) (hs : s ∈ Ioo (0 : ℝ) 1)
    (h : G.arc d t ∈ closure (connectedComponentIn G.carrierᶜ x)) :
    G.arc d s ∈ closure (connectedComponentIn G.carrierᶜ x) := by
  have hch := G.isChord_carrierWithout d
  set X := G.carrierWithout d
  set R := connectedComponentIn G.carrierᶜ x
  have hsub : R ∪ {G.arc d t} ⊆ Xᶜ := union_subset
    ((connectedComponentIn_subset _ _).trans
      (compl_subset_compl.2 (G.carrierWithout_union d ▸ subset_union_left)))
    (singleton_subset_iff.2 (G.arc_notMem_carrierWithout ht))
  have hpre : IsPreconnected (R ∪ {G.arc d t}) :=
    isPreconnected_connectedComponentIn.subset_closure subset_union_left
      (union_subset subset_closure (singleton_subset_iff.2 h))
  have hxR : x ∈ R := mem_connectedComponentIn hx
  have hx' : x ∈ Sphere2.chordRegion X (G.arc d) \ G.arc d '' Icc 0 1 := by
    refine ⟨?_, fun h' => hx (G.carrierWithout_union d ▸ Or.inr h')⟩
    rw [Sphere2.chordRegion, connectedComponentIn_eq (hch.apply_mem_chordRegion ht)]
    exact hpre.subset_connectedComponentIn (Or.inr rfl) hsub (Or.inl hxR)
  simpa [R, X, G.carrierWithout_union] using hch.apply_mem_closure hx' hs

/-- **The regions at an arc**: its inner points are in the closures of the sectors beside it, and
every other region stays away from them. -/
theorem arc_mem_closure {d : D} {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    G.arc d t ∈ closure (G.sector d) ∧ G.arc d t ∈ closure (G.sector (G.rotation.symm d)) ∧
      ∀ x ∉ G.carrier, G.arc d t ∈ closure (connectedComponentIn G.carrierᶜ x) →
        x ∈ G.sector d ∨ x ∈ G.sector (G.rotation.symm d) := by
  obtain ⟨t₀, ht₀, N, hN, hNsub, h₁, h₂⟩ := G.exists_arc_nhds d
  refine ⟨G.arc_mem_closure_of_mem (G.sectorPoint_notMem d) ht₀ ht h₁,
    G.arc_mem_closure_of_mem (G.sectorPoint_notMem _) ht₀ ht h₂, fun x hx h => ?_⟩
  obtain ⟨y, hyN, hy⟩ := mem_closure_iff_nhds.1 (G.arc_mem_closure_of_mem hx ht ht₀ h) N hN
  have key : ∀ e, y ∈ G.sector e → x ∈ G.sector e := fun e he => by
    rw [sector, connectedComponentIn_eq he, ← connectedComponentIn_eq hy]
    exact mem_connectedComponentIn hx
  exact (hNsub ⟨hyN, connectedComponentIn_subset _ _ hy⟩).imp (key d) (key _)

/-- Every region contains a sector, if every vertex has a dart. -/
theorem exists_sector_eq [Nonempty V] (hbase : Surjective G.base) {x : Sphere2}
    (hx : x ∉ G.carrier) : ∃ d, connectedComponentIn G.carrierᶜ x = G.sector d := by
  set R := connectedComponentIn G.carrierᶜ x with hR
  have hRo : IsOpen R := G.isClosed_carrier.isOpen_compl.connectedComponentIn
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨z, hz, hzR⟩ : ∃ z ∈ closure R, z ∉ R := by
    by_contra! h
    refine connectedComponentIn_subset _ _
      (isPreconnected_univ.subset_of_closure_inter_subset hRo
        ⟨x, trivial, mem_connectedComponentIn hx⟩ (fun z hz => h z hz.1)
        (mem_univ (G.chart v₀ 0))) (Or.inl (mem_iUnion.2 ⟨v₀, 0, by simp, rfl⟩))
  have key : ∀ {e}, (R ∩ G.sector e).Nonempty → R = G.sector e := fun {e} ⟨y, hy, hye⟩ => by
    rw [hR, connectedComponentIn_eq hy, sector, connectedComponentIn_eq hye]
  have hzc : z ∈ G.carrier := by_contra fun hc => hzR
    (closure_connectedComponentIn_inter_subset_of_isOpen G.isClosed_carrier.isOpen_compl x
      ⟨hz, hc⟩)
  rcases hzc with h | h
  · obtain ⟨v, w, hw, rfl⟩ := mem_iUnion.1 h
    obtain ⟨_, ⟨w', hw', rfl⟩, hy⟩ := mem_closure_iff_nhds.1 hz _
      ((G.isOpen_image_chart v isOpen_ball subset_rfl).mem_nhds
        (mem_image_of_mem _ (closedBall_subset_ball hw)))
    obtain ⟨d, -, hd⟩ := G.exists_sector_of_chart hbase hw' (connectedComponentIn_subset _ _ hy)
    exact ⟨d, key ⟨_, hy, hd⟩⟩
  · obtain ⟨d, t, ht, rfl⟩ := mem_iUnion.1 h
    by_cases ht' : t ∈ Ioo (0 : ℝ) 1
    · rcases (G.arc_mem_closure ht').2.2 x hx hz with h | h <;>
        exact ⟨_, key ⟨x, mem_connectedComponentIn hx, h⟩⟩
    · have hend : ∃ v w, w ∈ closedBall (0 : ℂ) 1 ∧ G.arc d t = G.chart v w := by
        rcases eq_or_lt_of_le ht.1 with rfl | h0
        · exact ⟨_, _, by simp [G.norm_point], G.arc_zero d⟩
        · obtain rfl : t = 1 := le_antisymm ht.2 (not_lt.1 fun h => ht' ⟨h0, h⟩)
          exact ⟨_, _, by simp [G.norm_point], G.arc_one d⟩
      obtain ⟨v, w, hw, he⟩ := hend
      rw [he] at hz
      obtain ⟨_, ⟨w', hw', rfl⟩, hy⟩ := mem_closure_iff_nhds.1 hz _
        ((G.isOpen_image_chart v isOpen_ball subset_rfl).mem_nhds
          (mem_image_of_mem _ (closedBall_subset_ball hw)))
      obtain ⟨e, -, hd⟩ := G.exists_sector_of_chart hbase hw' (connectedComponentIn_subset _ _ hy)
      exact ⟨e, key ⟨_, hy, hd⟩⟩

end Canon.PropertyR.SphereGraph

end
