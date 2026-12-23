import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.LeafExists
import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.LeafShape
import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.RadialJoin
import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.Zigzag
import Canon.Other.Proofs.Lemmas.Topology.SuperlevelConnected
import Mathlib.Analysis.Normed.Module.Connected

/-!
# A colour that no join lowers is connected above every level

In the coordinates before placing, the two colours are the inside and the outside of the unit
sphere and the directed height of a position is a function on space, whose only critical point is
the point placed at the origin. If at every join the height rises into one colour, the part of
that colour above any level is connected: the colour can only be cut in two where two parts of the
sphere above a level meet from the other side.

## Main definitions

* `Canon.BridgeSphere.colour`: the inside or the outside of the unit sphere.

## Main statements

* `Canon.BridgeSphere.isPreconnected_colour_above`.
-/

noncomputable section

open scoped ContDiff Topology RealInnerProductSpace
open Set Filter Function

namespace Canon.BridgeSphere

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The outside (`o = 1`) or the inside (`o = -1`) of the unit sphere. -/
def colour (o : ℝ) : Set E := {x | o < o * ‖x‖ ^ 2}

/-- A colour is open. -/
lemma isOpen_colour (o : ℝ) : IsOpen (colour o) :=
  isOpen_lt continuous_const (continuous_const.mul (continuous_norm.pow 2))

/-- The closure of a colour is on its side of the sphere. -/
lemma le_of_mem_closure_colour {o : ℝ} {x : E} (hx : x ∈ closure (colour o)) :
    o ≤ o * ‖x‖ ^ 2 :=
  closure_minimal (fun y (hy : o < o * ‖y‖ ^ 2) => hy.le)
    (isClosed_le continuous_const (continuous_const.mul (continuous_norm.pow 2))) hx

/-- A point in the closure of a colour and off it is on the sphere. -/
lemma norm_of_mem_closure_colour {o : ℝ} (ho : o = 1 ∨ o = -1) {x : E}
    (hx : x ∈ closure (colour o)) (hn : x ∉ colour o) : ‖x‖ = 1 := by
  have h1 := le_of_mem_closure_colour hx
  have h2 : ¬ o < o * ‖x‖ ^ 2 := hn
  have : ‖x‖ ^ 2 = 1 := by rcases ho with rfl | rfl <;> linarith [not_lt.1 h2]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg x) two_ne_zero).1 this

/-- A colour is connected. -/
lemma isPreconnected_colour {o : ℝ} (ho : o = 1 ∨ o = -1) : IsPreconnected (colour o) := by
  rcases ho with rfl | rfl
  · have hs : IsPreconnected (Metric.sphere (0 : E) 1) :=
      isPreconnected_sphere (Module.lt_rank_of_lt_finrank
        (show (1 : ℕ) < Module.finrank ℝ E by simp)) _ _
    convert (isPreconnected_Ioi (a := (1 : ℝ))).prod hs |>.image (fun p : ℝ × E => p.1 • p.2)
      (by fun_prop)
    ext x
    constructor
    · intro hx
      have h1 : 1 < ‖x‖ := by
        have : (1 : ℝ) < 1 * ‖x‖ ^ 2 := hx
        nlinarith [norm_nonneg x]
      have hx0 : x ≠ 0 := norm_pos_iff.1 (one_pos.trans h1)
      exact ⟨(‖x‖, ‖x‖⁻¹ • x), ⟨h1, by simpa using norm_smul_inv_norm (𝕜 := ℝ) hx0⟩,
        by simp [smul_smul, hx0]⟩
    · rintro ⟨⟨r, u⟩, ⟨hr, hu⟩, rfl⟩
      change (1 : ℝ) < 1 * ‖r • u‖ ^ 2
      have hu' : ‖u‖ = 1 := by simpa using hu
      rw [norm_smul, hu', Real.norm_eq_abs, mul_one, sq_abs, one_mul]
      exact one_lt_pow₀ hr two_ne_zero
  · convert (convex_ball (0 : E) 1).isPreconnected
    ext x
    simp [colour]

/-- A function rises along the segments in a direction along which its derivative is positive. -/
lemma lt_apply_add_smul {f : E → ℝ} (hf : Differentiable ℝ f) {S : Set E} (hS : Convex ℝ S)
    {q e : E} {s : ℝ} (hs : 0 < s) (hq : q ∈ S) (hqs : q + s • e ∈ S) (h : ∀ p ∈ S, 0 < fderiv ℝ f p e) :
    f q < f (q + s • e) := by
  have hd : ∀ t, HasDerivAt (fun t : ℝ => f (q + t • e)) (fderiv ℝ f (q + t • e) e) t := fun t => by
    simpa [Function.comp_def] using (hf _).hasFDerivAt.comp_hasDerivAt t
      (((hasDerivAt_id t).smul_const e).const_add q)
  have hm : ∀ t ∈ Icc 0 s, q + t • e ∈ S := fun t ht => by
    have := hS.add_smul_mem hq (y := s • e) hqs
      ⟨div_nonneg ht.1 hs.le, (div_le_one hs).2 ht.2⟩
    rwa [smul_smul, div_mul_cancel₀ _ hs.ne'] at this
  have := strictMonoOn_of_deriv_pos (convex_Icc 0 s)
    (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t ht => by
      rw [(hd t).deriv]; exact h _ (hm t (interior_subset ht)))
    (left_mem_Icc.2 hs.le) (right_mem_Icc.2 hs.le) hs
  simpa using this

/-- In a convex set on which the direction `e` leads away from the sphere on the side of the
colour, steps along `e` from the closure of the colour end in it. -/
lemma add_smul_mem_colour {o : ℝ} {S : Set E} (hS : Convex ℝ S) {q e : E}
    (hq : q ∈ closure (colour o)) (hqS : q ∈ S) {s : ℝ} (hs : 0 < s) (hqs : q + s • e ∈ S)
    (h : ∀ p ∈ S, 0 < o * ⟪p, e⟫) : q + s • e ∈ colour o := by
  have hN : ∀ p, HasFDerivAt (fun p : E => o * ‖p‖ ^ 2) (o • 2 • innerSL ℝ p) p := fun p => by
    simpa [Function.comp_def] using ((hasFDerivAt_id p).norm_sq).const_mul o
  refine (le_of_mem_closure_colour hq).trans_lt
    (lt_apply_add_smul (fun p => (hN p).differentiableAt) hS hs hqS hqs fun p hp => ?_)
  rw [(hN p).fderiv]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul]
  push_cast
  linarith [h p hp]

/-- Short steps from near the centre of a ball stay in it. -/
lemma add_smul_mem_ball {z q e : E} {η s : ℝ} (hq : q ∈ Metric.ball z (η / 2)) (hs : 0 ≤ s)
    (hse : s * ‖e‖ ≤ η / 2) : q + s • e ∈ Metric.ball z η := by
  rw [Metric.mem_ball, dist_eq_norm] at hq ⊢
  calc ‖q + s • e - z‖ = ‖(q - z) + s • e‖ := by rw [add_sub_right_comm]
    _ ≤ ‖q - z‖ + ‖s • e‖ := norm_add_le _ _
    _ < η / 2 + η / 2 := add_lt_add_of_lt_of_le hq
        (by rwa [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs])
    _ = η := add_halves η

/-- Near a point from which a direction leads up the function and stays in the colour, the part of
the colour above the level lies in one component, and what is not below the level is in its
closure. -/
lemma exists_nhds_of_push {g : E → ℝ} (hg : ContDiff ℝ ∞ g) {o : ℝ} {z e : E}
    (hz : z ∈ closure (colour o)) (hdg : 0 < fderiv ℝ g z e)
    (hde : z ∈ colour o ∨ 0 < o * ⟪z, e⟫) :
    ∃ N ∈ 𝓝 z, (∀ a ∈ colour o ∩ {x | g z < g x} ∩ N, ∀ b ∈ colour o ∩ {x | g z < g x} ∩ N,
        b ∈ connectedComponentIn (colour o ∩ {x | g z < g x}) a) ∧
      ∀ w ∈ N ∩ closure (colour o), g z ≤ g w → w ∈ closure (colour o ∩ {x | g z < g x}) := by
  set W := colour o ∩ {x | g z < g x}
  have hgd : Differentiable ℝ g := hg.differentiable (by simp)
  have hcont : Continuous fun p => fderiv ℝ g p e :=
    ((hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (hcont.continuousAt.eventually (lt_mem_nhds hdg))
  obtain ⟨η', hη', hη'η, hside⟩ : ∃ η' > 0, η' ≤ η ∧
      (Metric.ball z η' ⊆ colour o ∨ ∀ p ∈ Metric.ball z η', 0 < o * ⟪p, e⟫) := by
    rcases hde with h | h
    · obtain ⟨r, hr, hr'⟩ := Metric.isOpen_iff.1 (isOpen_colour o) z h
      exact ⟨min r η, lt_min hr hη, min_le_right _ _,
        Or.inl ((Metric.ball_subset_ball (min_le_left _ _)).trans hr')⟩
    · obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff_ball.1
        ((continuous_const.mul (continuous_id.inner continuous_const)).continuousAt.eventually
          (lt_mem_nhds h) : ∀ᶠ p in 𝓝 z, 0 < o * ⟪p, e⟫)
      exact ⟨min r η, lt_min hr hη, min_le_right _ _,
        Or.inr fun p hp => hr' p (Metric.ball_subset_ball (min_le_left _ _) hp)⟩
  have hstep : ∀ q ∈ closure (colour o), q ∈ Metric.ball z η' → g z ≤ g q → ∀ s > (0 : ℝ),
      q + s • e ∈ Metric.ball z η' → q + s • e ∈ W := by
    intro q hq hqb hle s hs hsb
    refine ⟨?_, hle.trans_lt (lt_apply_add_smul hgd (convex_ball z η') hs hqb hsb fun p hp =>
      hball p (Metric.ball_subset_ball hη'η hp))⟩
    exact hside.elim (fun h => h hsb) (add_smul_mem_colour (convex_ball z η') hq hqb hs hsb)
  have he : 0 < ‖e‖ := norm_pos_iff.2 fun h => by simp [h] at hdg
  set δ := η' / 2 / ‖e‖
  have hδ : 0 < δ := by positivity
  have hmove : ∀ q ∈ Metric.ball z (η' / 2), ∀ s ∈ Icc 0 δ, q + s • e ∈ Metric.ball z η' :=
    fun q hq s hs => add_smul_mem_ball hq hs.1 ((le_div_iff₀ he).1 hs.2)
  have hzm : z + δ • e ∈ W := hstep z hz (Metric.mem_ball_self hη') le_rfl δ hδ
    (hmove z (Metric.mem_ball_self (half_pos hη')) δ (right_mem_Icc.2 hδ.le))
  obtain ⟨r, hr, hr'⟩ := Metric.isOpen_iff.1
    ((isOpen_colour o).inter (isOpen_lt continuous_const hg.continuous)) _ hzm
  have hr₀ : 0 < min r (η' / 2) := lt_min hr (half_pos hη')
  obtain ⟨N, hN, hpair⟩ := exists_nhds_component_of_push (W := W) hr₀ hδ.le
    ((Metric.ball_subset_ball (min_le_left _ _)).trans hr') fun q hq s hs => by
      rcases hs.1.eq_or_lt with rfl | hs0
      · simpa using hq.1
      · exact hstep q (subset_closure hq.1.1) (Metric.ball_subset_ball
          ((min_le_right _ _).trans (by linarith)) hq.2) (le_of_lt hq.1.2) s hs0
          (hmove q (Metric.ball_subset_ball (min_le_right _ _) hq.2) s hs)
  refine ⟨N ∩ Metric.ball z (η' / 2), inter_mem hN (Metric.ball_mem_nhds z (half_pos hη')),
    fun a ha b hb => hpair a ⟨ha.1, ha.2.1⟩ b ⟨hb.1, hb.2.1⟩, fun w hw hle => ?_⟩
  have h0 : (0 : ℝ) ∈ closure (Ioc 0 δ) := by simp [closure_Ioc hδ.ne, hδ.le]
  refine closure_mono ?_ (by
    simpa using ((continuous_const.add (continuous_id.smul continuous_const) :
      Continuous fun s : ℝ => w + s • e).continuousWithinAt (s := Ioc 0 δ) (x := 0)
        ).mem_closure_image h0)
  rintro _ ⟨s, hs, rfl⟩
  exact hstep w hw.2 (Metric.ball_subset_ball (by linarith) hw.1.2) hle s hs.1
    (hmove w hw.1.2 s (Ioc_subset_Icc_self hs))

/-- At the colour's side of the sphere the radial direction leads into the colour. -/
lemma inner_smul_self_pos {o : ℝ} (ho : o = 1 ∨ o = -1) {x : E} (hx : ‖x‖ = 1) :
    0 < o * ⟪x, o • x⟫ := by
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hx]
  rcases ho with rfl | rfl <;> norm_num

/-- A point of the sphere is in the closure of either colour. -/
lemma mem_closure_colour {o : ℝ} (ho : o = 1 ∨ o = -1) {x : E} (hx : ‖x‖ = 1) :
    x ∈ closure (colour o) := by
  have h0 : (0 : ℝ) ∈ closure (Ioc 0 (1 / 2)) := by norm_num [closure_Ioc]
  refine closure_mono ?_ (by
    simpa using ((continuous_const.add (continuous_id.smul continuous_const) :
      Continuous fun s : ℝ => x + s • o • x).continuousWithinAt (s := Ioc 0 (1 / 2)) (x := 0)
        ).mem_closure_image h0)
  rintro _ ⟨s, hs, rfl⟩
  change o < o * ‖x + s • o • x‖ ^ 2
  rw [smul_smul, show x + (s * o) • x = (1 + s * o) • x by rw [add_smul, one_smul], norm_smul,
    hx, mul_one, Real.norm_eq_abs, sq_abs]
  rcases ho with rfl | rfl <;> nlinarith [hs.1, hs.2]

/-- Near a point of its closure a colour is connected inside every open set around it. -/
lemma exists_nhds_colour {o : ℝ} (ho : o = 1 ∨ o = -1) {z : E} (hz : z ∈ closure (colour o))
    {U : Set E} (hU : U ∈ 𝓝 z) : ∃ N ∈ 𝓝 z, ∀ a ∈ colour o ∩ U ∩ N, ∀ b ∈ colour o ∩ U ∩ N,
      b ∈ connectedComponentIn (colour o ∩ U) a := by
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
  by_cases hzA : z ∈ colour o
  · obtain ⟨r, hr, hr'⟩ := Metric.isOpen_iff.1 (isOpen_colour o) z hzA
    refine ⟨Metric.ball z (min r ε), Metric.ball_mem_nhds z (lt_min hr hε), fun a ha b hb => ?_⟩
    exact (convex_ball z (min r ε)).isPreconnected.subset_connectedComponentIn ha.2
      (subset_inter ((Metric.ball_subset_ball (min_le_left _ _)).trans hr')
        ((Metric.ball_subset_ball (min_le_right _ _)).trans hεU)) hb.2
  have hn := norm_of_mem_closure_colour ho hz hzA
  set e : E := o • z
  obtain ⟨η, hη, hηε, hside⟩ : ∃ η > 0, η ≤ ε ∧ ∀ p ∈ Metric.ball z η, 0 < o * ⟪p, e⟫ := by
    obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff_ball.1
      ((continuous_const.mul (continuous_id.inner continuous_const)).continuousAt.eventually
        (lt_mem_nhds (inner_smul_self_pos ho hn)) : ∀ᶠ p in 𝓝 z, 0 < o * ⟪p, e⟫)
    exact ⟨min r ε, lt_min hr hε, min_le_right _ _,
      fun p hp => hr' p (Metric.ball_subset_ball (min_le_left _ _) hp)⟩
  have hstep : ∀ q ∈ closure (colour o), q ∈ Metric.ball z η → ∀ s > (0 : ℝ),
      q + s • e ∈ Metric.ball z η → q + s • e ∈ colour o := fun q hq hqb s hs hsb =>
    add_smul_mem_colour (convex_ball z η) hq hqb hs hsb hside
  have he : ‖e‖ = 1 := by
    rw [norm_smul, hn, mul_one, Real.norm_eq_abs]; rcases ho with rfl | rfl <;> simp
  have hmove : ∀ q ∈ Metric.ball z (η / 2), ∀ s ∈ Icc 0 (η / 2),
      q + s • e ∈ Metric.ball z η := fun q hq s hs =>
    add_smul_mem_ball hq hs.1 (by rw [he, mul_one]; exact hs.2)
  have hη4 : η / 4 ∈ Icc 0 (η / 2) := ⟨by positivity, by linarith⟩
  obtain ⟨r, hr, hr'⟩ := Metric.isOpen_iff.1 ((isOpen_colour o).inter Metric.isOpen_ball) _
    (⟨hstep z hz (Metric.mem_ball_self hη) _ (by positivity)
        (hmove z (Metric.mem_ball_self (half_pos hη)) _ hη4),
      hmove z (Metric.mem_ball_self (half_pos hη)) _ hη4⟩ :
        z + (η / 4) • e ∈ colour o ∩ Metric.ball z η)
  have hsub : Metric.ball z η ⊆ U := (Metric.ball_subset_ball hηε).trans hεU
  obtain ⟨N, hN, hpair⟩ := exists_nhds_component_of_push (W := colour o ∩ U) (z := z) (e := e)
    (lt_min hr (half_pos hη)) hη4.1
    ((Metric.ball_subset_ball (min_le_left _ _)).trans
      (hr'.trans (inter_subset_inter_right _ hsub)))
    fun q hq s hs => by
      have hq2 := Metric.ball_subset_ball (min_le_right r _) hq.2
      have hsb := hmove q hq2 s ⟨hs.1, hs.2.trans hη4.2⟩
      refine ⟨?_, hsub hsb⟩
      rcases hs.1.eq_or_lt with rfl | hs0
      · simpa using hq.1.1
      · exact hstep q (subset_closure hq.1.1) (Metric.ball_subset_ball (by linarith) hq2) s hs0 hsb
  exact ⟨N, hN, hpair⟩

/-- In the part of a colour above a level, connected pieces of the sphere above it are next to
one component. -/
lemma mem_closure_component_of_preconnected {g : E → ℝ} (hg : Continuous g) {o : ℝ}
    (ho : o = 1 ∨ o = -1) {t : ℝ} {V : Set E} (hV : IsPreconnected V)
    (hVs : ∀ x ∈ V, ‖x‖ = 1 ∧ t < g x) {a x y : E} (hx : x ∈ V) (hy : y ∈ V)
    (hxa : x ∈ closure (connectedComponentIn (colour o ∩ {w | t < g w}) a)) :
    y ∈ closure (connectedComponentIn (colour o ∩ {w | t < g w}) a) := by
  set W := colour o ∩ {w | t < g w}
  set C := connectedComponentIn W a
  have hloc : ∀ v ∈ V, v ∈ closure C → closure C ∈ 𝓝[V] v := by
    intro v hv hvC
    have hgo : {w | t < g w} ∈ 𝓝 v := (isOpen_lt continuous_const hg).mem_nhds (hVs v hv).2
    obtain ⟨N, hN, hpair⟩ := exists_nhds_colour ho (mem_closure_colour ho (hVs v hv).1) hgo
    obtain ⟨b, hbN, hbC⟩ := mem_closure_iff_nhds.1 hvC N hN
    refine mem_nhdsWithin.2 ⟨interior N, isOpen_interior, mem_interior_iff_mem_nhds.2 hN,
      fun w ⟨hwN, hwV⟩ => ?_⟩
    have hw : w ∈ closure ((interior N ∩ {w | t < g w}) ∩ colour o) :=
      (isOpen_interior.inter (isOpen_lt continuous_const hg)).inter_closure
        ⟨⟨hwN, (hVs w hwV).2⟩, mem_closure_colour ho (hVs w hwV).1⟩
    refine closure_mono ?_ hw
    rintro u ⟨⟨huN, hut⟩, huo⟩
    change u ∈ connectedComponentIn W a
    rw [connectedComponentIn_eq hbC]
    exact hpair b ⟨connectedComponentIn_subset _ _ hbC, hbN⟩ u ⟨⟨huo, hut⟩, interior_subset huN⟩
  by_contra hy'
  obtain ⟨v, hv, hvu, hvw⟩ := hV (interior (closure C ∪ Vᶜ)) (closure C)ᶜ isOpen_interior
    isClosed_closure.isOpen_compl (fun v hv => (em (v ∈ closure C)).imp (fun h =>
      mem_interior_iff_mem_nhds.2 (by
        obtain ⟨O, hO, hvO, hsub⟩ := mem_nhdsWithin.1 (hloc v hv h)
        exact mem_of_superset (hO.mem_nhds hvO) fun u hu =>
          (em (u ∈ V)).imp (fun huV => hsub ⟨hu, huV⟩) id)) id)
    ⟨x, hx, mem_interior_iff_mem_nhds.2 (by
      obtain ⟨O, hO, hvO, hsub⟩ := mem_nhdsWithin.1 (hloc x hx hxa)
      exact mem_of_superset (hO.mem_nhds hvO) fun u hu =>
        (em (u ∈ V)).imp (fun huV => hsub ⟨hu, huV⟩) id)⟩
    ⟨y, hy, hy'⟩
  exact hvw ((interior_subset hvu).resolve_right fun h => h hv)

/-- Two components of the part of a colour above a level next to one point of the sphere above
it are one. -/
lemma component_eq_of_mem_closure {g : E → ℝ} (hg : Continuous g) {o : ℝ} (ho : o = 1 ∨ o = -1)
    {t : ℝ} {a b x : E} (hx : ‖x‖ = 1) (hxt : t < g x)
    (ha : x ∈ closure (connectedComponentIn (colour o ∩ {w | t < g w}) a))
    (hb : x ∈ closure (connectedComponentIn (colour o ∩ {w | t < g w}) b)) :
    connectedComponentIn (colour o ∩ {w | t < g w}) a =
      connectedComponentIn (colour o ∩ {w | t < g w}) b := by
  obtain ⟨N, hN, hpair⟩ := exists_nhds_colour ho (mem_closure_colour ho hx)
    ((isOpen_lt continuous_const hg).mem_nhds hxt : {w | t < g w} ∈ 𝓝 x)
  obtain ⟨u, huN, hu⟩ := mem_closure_iff_nhds.1 ha N hN
  obtain ⟨v, hvN, hv⟩ := mem_closure_iff_nhds.1 hb N hN
  rw [connectedComponentIn_eq hu, connectedComponentIn_eq hv]
  exact connectedComponentIn_eq (hpair u ⟨connectedComponentIn_subset _ _ hu, huN⟩ v
    ⟨connectedComponentIn_subset _ _ hv, hvN⟩)

/-- The directed height is smooth. -/
lemma contDiff_directedHeight (down : Bool) (φ : AmbientIsotopy) :
    ContDiff ℝ ∞ (directedHeight down φ) :=
  contDiff_const.mul (contDiff_radialHeight φ)

/-- The differential of the directed height. -/
lemma fderiv_directedHeight_apply (down : Bool) (φ : AmbientIsotopy) (x v : E) :
    fderiv ℝ (directedHeight down φ) x v = sign down * fderiv ℝ (radialHeight φ) x v := by
  have h := fderiv_const_mul ((contDiff_radialHeight φ).differentiable (by simp) x) (sign down)
  rw [show directedHeight down φ = fun y => sign down * radialHeight φ y from rfl, h]
  simp

/-- Off the point placed at the origin the directed height has a differential. -/
lemma exists_fderiv_directedHeight_pos {down : Bool} {φ : AmbientIsotopy} {x : E}
    (hx : φ.toFun 1 x ≠ 0) : ∃ v, 0 < fderiv ℝ (directedHeight down φ) x v := by
  obtain ⟨u, hu⟩ := surjective_fderiv_toFun φ x (φ.toFun 1 x)
  refine ⟨sign down • u, ?_⟩
  rw [fderiv_directedHeight_apply, map_smul, smul_eq_mul, ← mul_assoc, sign_mul_self, one_mul,
    fderiv_radialHeight_apply, hu, real_inner_self_eq_norm_sq]
  positivity

/-- At a critical point on the sphere the height changes across it. -/
lemma fderiv_directedHeight_self_ne_zero {down : Bool} {φ : AmbientIsotopy} {x : E}
    (hx : φ.toFun 1 x ≠ 0) (hc : x ∈ sphereCritical (directedHeight down φ)) :
    fderiv ℝ (directedHeight down φ) x x ≠ 0 := by
  obtain ⟨hn, hperp⟩ := (mem_sphereCritical_iff
    ((contDiff_directedHeight down φ).differentiable (by simp))).1 hc
  obtain ⟨v, hv⟩ := exists_fderiv_directedHeight_pos (down := down) hx
  intro h0
  have h1 := hperp (v - ⟪x, v⟫ • x) (by simp [inner_sub_right, real_inner_smul_right, hn])
  rw [map_sub, map_smul, h0, smul_zero, sub_zero] at h1
  exact hv.ne' h1

/-- Near a critical point of the sphere, a point of the part above its level reaches it inside a
component of that part on the sphere. -/
lemma exists_nhds_component {M : Knot} {φ : AmbientIsotopy} (h : IsPosition M φ) (down : Bool)
    {z : E} (hz : z ∈ sphereCritical (directedHeight down φ)) :
    ∃ N ∈ 𝓝 z, ∀ x ∈ N, ‖x‖ = 1 → directedHeight down φ z < directedHeight down φ x →
      z ∈ closure (connectedComponentIn
        {w | ‖w‖ = 1 ∧ directedHeight down φ z < directedHeight down φ w} x) := by
  set g := directedHeight down φ
  set V := {w : E | ‖w‖ = 1 ∧ g z < g w}
  by_cases hzV : z ∈ closure V
  swap
  · exact ⟨(closure V)ᶜ, isClosed_closure.isOpen_compl.mem_nhds hzV,
      fun x hx hn hlt => absurd (subset_closure (show x ∈ V from ⟨hn, hlt⟩)) hx⟩
  have hz1 : z ∈ Metric.sphere (0 : E) 1 := by simpa using norm_of_mem_sphereCritical hz
  have hsimple := isSimpleHeight (contDiff_radialHeight φ) h.morse h.injOn
  have hab : Sphere2.HasSimpleUpperSides (fun x : Sphere2 => g x)
      {x : Sphere2 | (x : E) ∈ sphereCritical (radialHeight φ)} := by
    cases down
    · simpa [g, directedHeight, sign] using hsimple.above
    · simpa [g, directedHeight, sign, Pi.neg_def] using hsimple.below
  have hset : Subtype.val '' {w : Sphere2 | g z < g w} = V := by
    ext x
    exact ⟨fun ⟨w, hw, e⟩ => e ▸ ⟨mem_sphere_zero_iff_norm.1 w.2, hw⟩,
      fun ⟨hn, hx⟩ => ⟨⟨x, mem_sphere_zero_iff_norm.2 hn⟩, hx, rfl⟩⟩
  obtain ⟨N, hN, -, hside⟩ := hab.nhds ⟨z, hz1⟩ (closure_subtype.2 (by rw [hset]; exact hzV))
  obtain ⟨N', hN', hsub⟩ := (mem_nhds_subtype _ _ _).1 hN
  refine ⟨N', hN', fun x hxN hn hlt => ?_⟩
  have := closure_subtype.1 (hside ⟨x, mem_sphere_zero_iff_norm.2 hn⟩ (hsub hxN) hlt)
  rwa [Sphere2.upper, image_val_connectedComponentIn (show (⟨x, _⟩ : Sphere2) ∈
    {w : Sphere2 | g z < g w} from hlt), hset] at this

/-- At a critical point where the height falls into the colour and that is no join, the part of the
colour above its level lies in one component nearby and comes back to the level. -/
lemma exists_nhds_of_falls {M : Knot} {φ : AmbientIsotopy} (h : IsPosition M φ) {down : Bool}
    {o : ℝ} (ho : o = 1 ∨ o = -1) {z : E} (hz : z ∈ sphereCritical (directedHeight down φ))
    (hfall : o * fderiv ℝ (directedHeight down φ) z z < 0)
    (hj : ¬ IsJoin (directedHeight down φ) z)
    (hback : ∀ w ∈ closure (colour o), ‖w‖ = 1 →
      w ∉ sphereCritical (directedHeight down φ) → ∀ t, t ≤ directedHeight down φ w →
      w ∈ closure (colour o ∩ {x | t < directedHeight down φ x}))
    (hzc : z ∈ closure (colour o ∩ {x | directedHeight down φ z < directedHeight down φ x})) :
    ∃ N ∈ 𝓝 z,
      (∀ a ∈ colour o ∩ {x | directedHeight down φ z < directedHeight down φ x} ∩ N,
        ∀ b ∈ colour o ∩ {x | directedHeight down φ z < directedHeight down φ x} ∩ N,
        b ∈ connectedComponentIn
          (colour o ∩ {x | directedHeight down φ z < directedHeight down φ x}) a) ∧
      ∀ w ∈ N ∩ closure (colour o), directedHeight down φ z ≤ directedHeight down φ w →
        w ∈ closure (colour o ∩ {x | directedHeight down φ z < directedHeight down φ x}) := by
  set g := directedHeight down φ
  set W := colour o ∩ {x | g z < g x}
  have hgs : ContDiff ℝ ∞ g := contDiff_directedHeight down φ
  have hgc : Continuous g := hgs.continuous
  have hn := norm_of_mem_sphereCritical hz
  have hz0 : z ≠ 0 := fun e => by simp [e] at hn
  have hD : Continuous fun p => o * fderiv ℝ g p p :=
    continuous_const.mul
      (((hgs.fderiv_right (m := ∞) (by simp)).continuous).clm_apply continuous_id)
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((hD.continuousAt.eventually (gt_mem_nhds hfall)).and
      (continuousAt_id.eventually_ne hz0 : ∀ᶠ p in 𝓝 z, p ≠ 0))
  obtain ⟨N₁, hN₁, hcomp⟩ := exists_nhds_component h down hz
  have hfin : (sphereCritical g \ {z}).Finite := by
    refine Set.Finite.subset ?_ sdiff_subset
    rw [sphereCritical_directedHeight]
    exact h.morse.finite_sphereCritical (contDiff_radialHeight φ)
  have hproj : ContinuousAt (fun p : E => ‖p‖⁻¹ • p) z :=
    (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.2 hz0)).smul continuousAt_id
  have hpz : ‖z‖⁻¹ • z = z := by simp [hn]
  have hN₁' : ∀ᶠ p in 𝓝 z, ‖p‖⁻¹ • p ∈ N₁ ∩ Metric.ball z η :=
    hproj.preimage_mem_nhds (by rw [hpz]; exact inter_mem hN₁ (Metric.ball_mem_nhds z hη))
  set N := Metric.ball z η ∩ {p | ‖p‖⁻¹ • p ∈ N₁ ∩ Metric.ball z η} ∩ (sphereCritical g \ {z})ᶜ
  have hN : N ∈ 𝓝 z := inter_mem (inter_mem (Metric.ball_mem_nhds z hη) hN₁')
    (hfin.isClosed.isOpen_compl.mem_nhds fun e => e.2 rfl)
  -- the way to the sphere
  have key : ∀ q ∈ W ∩ N, ‖q‖⁻¹ • q ∈ closure (connectedComponentIn W q) ∧
      ‖‖q‖⁻¹ • q‖ = 1 ∧ g z < g (‖q‖⁻¹ • q) ∧ ‖q‖⁻¹ • q ∈ N₁ := by
    intro q hq
    obtain ⟨⟨hqo, hqt⟩, ⟨hqb, hqN, hqb'⟩, -⟩ := hq
    have hq0 : q ≠ 0 := (hball q hqb).2
    set s₀ := ‖q‖⁻¹
    have hs₀ : 0 < s₀ := inv_pos.2 (norm_pos_iff.2 hq0)
    have hon : 0 < o * (s₀ - 1) * -1 := by
      have hqo' : o < o * ‖q‖ ^ 2 := hqo
      rcases ho with rfl | rfl
      · have : 1 < ‖q‖ := by nlinarith [norm_nonneg q]
        have := inv_lt_one_of_one_lt₀ this
        linarith
      · have : ‖q‖ < 1 := by nlinarith [norm_nonneg q]
        have := one_lt_inv_iff₀.2 ⟨norm_pos_iff.2 hq0, this⟩
        linarith
    have hseg : ∀ τ ∈ Icc (0 : ℝ) 1, (1 + τ * (s₀ - 1)) • q ∈ Metric.ball z η := fun τ hτ => by
      have := (convex_ball z η).add_smul_sub_mem hqb hqb' hτ
      rwa [show q + τ • (s₀ • q - q) = (1 + τ * (s₀ - 1)) • q by
        rw [add_smul, one_smul, smul_sub, smul_smul, mul_sub, mul_one, sub_smul]] at this
    have hup : ∀ τ ∈ Ioc (0 : ℝ) 1, g q < g ((1 + τ * (s₀ - 1)) • q) := fun τ hτ => by
      have := lt_along_radial_segment (f := fun p => -g p) hgs.neg (s := -o) (u := q) (r := 1)
        (r' := 1 + τ * (s₀ - 1))
        (by nlinarith [mul_pos hτ.1 hon])
        (fun σ hσ => by
          have hm := hseg (σ * τ) ⟨mul_nonneg hσ.1 hτ.1.le,
            mul_le_one₀ hσ.2 hτ.1.le hτ.2⟩
          rw [show (1 : ℝ) + σ * (1 + τ * (s₀ - 1) - 1) = 1 + σ * τ * (s₀ - 1) by ring,
            fderiv_fun_neg]
          simp only [neg_apply, neg_mul_neg]
          exact (hball _ hm).1)
        (fun σ hσ => by
          have hστ : σ * τ ∈ Icc (0 : ℝ) 1 :=
            ⟨mul_nonneg hσ.1 hτ.1.le, mul_le_one₀ hσ.2 hτ.1.le hτ.2⟩
          have := convex_Ioi (0 : ℝ) |>.add_smul_sub_mem (mem_Ioi.2 (zero_lt_one' ℝ))
            (show s₀ ∈ Ioi 0 from hs₀) hστ
          simp only [smul_eq_mul, mem_Ioi] at this
          linarith)
      simpa using this
    have hlast : g q < g (s₀ • q) := by simpa using hup 1 (right_mem_Ioc.2 one_pos)
    refine ⟨?_, norm_smul_inv_norm (𝕜 := ℝ) hq0, hqt.trans hlast, hqN⟩
    have hc : Continuous fun τ : ℝ => (1 + τ * (s₀ - 1)) • q := by fun_prop
    have h1 : (1 : ℝ) ∈ closure (Ico (0 : ℝ) 1) := by simp [closure_Ico]
    have himg : (fun τ : ℝ => (1 + τ * (s₀ - 1)) • q) '' Ico 0 1 ⊆ connectedComponentIn W q := by
      refine (isPreconnected_Ico.image _ hc.continuousOn).subset_connectedComponentIn
        ⟨0, left_mem_Ico.2 one_pos, by simp⟩ ?_
      rintro _ ⟨τ, hτ, rfl⟩
      rcases hτ.1.eq_or_lt with rfl | hτ0
      · simpa using ⟨hqo, hqt⟩
      refine ⟨?_, lt_trans hqt (hup τ ⟨hτ0, hτ.2.le⟩)⟩
      change o < o * ‖(1 + τ * (s₀ - 1)) • q‖ ^ 2
      have hval : (1 + τ * (s₀ - 1)) * ‖q‖ = (1 - τ) * ‖q‖ + τ := by
        rw [show s₀ = ‖q‖⁻¹ from rfl]
        field_simp
        ring
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← mul_pow, hval]
      have hqo' : o < o * ‖q‖ ^ 2 := hqo
      rcases ho with rfl | rfl
      · have : 1 < ‖q‖ := by nlinarith [norm_nonneg q]
        have : 1 < (1 - τ) * ‖q‖ + τ := by nlinarith [hτ.2]
        nlinarith
      · have : ‖q‖ < 1 := by nlinarith [norm_nonneg q]
        have h' : (1 - τ) * ‖q‖ + τ < 1 := by nlinarith [hτ.2]
        have : 0 ≤ (1 - τ) * ‖q‖ + τ :=
          add_nonneg (mul_nonneg (by linarith [hτ.2]) (norm_nonneg q)) hτ0.le
        nlinarith
    refine closure_mono himg ?_
    simpa using (hc.continuousWithinAt (s := Ico (0 : ℝ) 1) (x := 1)).mem_closure_image h1
  refine ⟨N, hN, fun a ha b hb => ?_, fun w hw hle => ?_⟩
  · obtain ⟨ha1, ha2, ha3, ha4⟩ := key a ha
    obtain ⟨hb1, hb2, hb3, hb4⟩ := key b hb
    set V := {x : E | ‖x‖ = 1 ∧ g z < g x}
    have hab : ‖b‖⁻¹ • b ∈ connectedComponentIn V (‖a‖⁻¹ • a) := by
      by_contra hne
      exact hj ⟨hz, _, _, hne, hcomp _ ha4 ha2 ha3, hcomp _ hb4 hb2 hb3⟩
    have := mem_closure_component_of_preconnected hgc ho isPreconnected_connectedComponentIn
      (fun x hx => connectedComponentIn_subset V _ hx)
      (mem_connectedComponentIn (F := V) ⟨ha2, ha3⟩) hab ha1
    change b ∈ connectedComponentIn W a
    rw [component_eq_of_mem_closure hgc ho hb2 hb3 this hb1]
    exact mem_connectedComponentIn hb.1
  · rcases hle.lt_or_eq with hlt | heq
    · exact closure_mono (show {x | g z < g x} ∩ colour o ⊆ W from fun x hx => ⟨hx.2, hx.1⟩)
        ((isOpen_lt continuous_const hgc).inter_closure ⟨hlt, hw.2⟩)
    rcases eq_or_ne w z with rfl | hwz
    · exact hzc
    by_cases hwo : w ∈ colour o
    · have hw0 : φ.toFun 1 w ≠ 0 := by
        intro e
        have : fderiv ℝ g w w = 0 := by
          rw [fderiv_directedHeight_apply, fderiv_radialHeight_apply, e]; simp
        have hb' := (hball w hw.1.1.1).1
        rw [this, mul_zero] at hb'
        exact hb'.false
      obtain ⟨v, hv⟩ := exists_fderiv_directedHeight_pos (down := down) hw0
      obtain ⟨N', hN', -, hN''⟩ := exists_nhds_of_push hgs hw.2 hv (Or.inl hwo)
      have h' := hN'' w ⟨mem_of_mem_nhds hN', hw.2⟩ le_rfl
      rwa [← heq] at h'
    · exact hback w hw.2 (norm_of_mem_closure_colour ho hw.2 hwo)
        (fun hc => hw.1.2 ⟨hc, hwz⟩) _ hle

/-- If at every join the height rises into a colour, the part of that colour above any level is
connected. -/
theorem isPreconnected_colour_above {M : Knot} {φ : AmbientIsotopy} (h : IsPosition M φ)
    {down : Bool} {o : ℝ} (ho : o = 1 ∨ o = -1)
    (hj : ∀ σ, IsJoin (directedHeight down φ) σ → 0 < o * fderiv ℝ (directedHeight down φ) σ σ)
    (c : ℝ) : IsPreconnected (colour o ∩ {x | c < directedHeight down φ x}) := by
  set g := directedHeight down φ with hgdef
  rcases (colour o ∩ {x | c < g x}).eq_empty_or_nonempty with he | ⟨x₀, -, hx₀⟩
  · rw [he]; exact isPreconnected_empty
  have hgs : ContDiff ℝ ∞ g := contDiff_directedHeight down φ
  have hsphere : ∀ w ∈ closure (colour o), ‖w‖ = 1 → w ∉ sphereCritical g →
      ∃ e, 0 < fderiv ℝ g w e ∧ 0 < o * ⟪w, e⟫ := by
    intro w _ hn hc
    rw [mem_sphereCritical_iff (hgs.differentiable (by simp))] at hc
    push Not at hc
    obtain ⟨v, hv, hne⟩ := hc hn
    obtain ⟨v, hv, hpos⟩ : ∃ v, ⟪w, v⟫ = 0 ∧ 0 < fderiv ℝ g w v := by
      rcases hne.lt_or_gt with h1 | h1
      · exact ⟨-v, by simp [hv], by simpa using h1⟩
      · exact ⟨v, hv, h1⟩
    set k := fderiv ℝ g w v / (2 * (|fderiv ℝ g w w| + 1))
    have hk : 0 < k := by positivity
    refine ⟨v + k • o • w, ?_, ?_⟩
    · have hk2 : k * (2 * (|fderiv ℝ g w w| + 1)) = fderiv ℝ g w v :=
        div_mul_cancel₀ _ (by positivity)
      simp only [map_add, map_smul, smul_eq_mul]
      rcases ho with rfl | rfl <;>
        nlinarith [neg_abs_le (fderiv ℝ g w w), le_abs_self (fderiv ℝ g w w)]
    · rw [inner_add_right, hv, real_inner_smul_right, zero_add, mul_left_comm]
      exact mul_pos hk (inner_smul_self_pos ho hn)
  have hback : ∀ w ∈ closure (colour o), ‖w‖ = 1 → w ∉ sphereCritical g → ∀ t, t ≤ g w →
      w ∈ closure (colour o ∩ {x | t < g x}) := by
    intro w hw hn hc t ht
    obtain ⟨e, he, he'⟩ := hsphere w hw hn hc
    obtain ⟨N, hN, -, hN'⟩ := exists_nhds_of_push hgs hw he (Or.inr he')
    exact closure_mono (inter_subset_inter_right _ fun x hx => ht.trans_lt hx)
      (hN' w ⟨mem_of_mem_nhds hN, hw⟩ le_rfl)
  refine isPreconnected_inter_superlevel (isOpen_colour o) (isPreconnected_colour ho)
    hgs.continuous (fun z hz U hU _ => exists_nhds_colour ho hz hU) (fun t ht z hz hgz hzU => ?_)
    fun p hp q hq _ _ => ?_
  · subst hgz
    by_cases hzA : z ∈ colour o
    · by_cases hz0 : φ.toFun 1 z = 0
      · have hg0 : g z = 0 := by simp [hgdef, directedHeight, radialHeight, hz0]
        have hdown : down = false := by
          cases down
          · rfl
          · have h0 : g x₀ ≤ 0 := by simp [hgdef, directedHeight, sign, radialHeight]
            exact absurd (show c < g x₀ from hx₀) (by linarith)
        have hsub : ∀ w, w ≠ z → g z < g w := fun w hw => by
          have hne : φ.toFun 1 w ≠ 0 := fun e => hw (by
            rw [← φ.left_inv 1 w, e, ← hz0, φ.left_inv])
          rw [hg0]
          simp [hgdef, hdown, directedHeight, sign, radialHeight, hne]
        obtain ⟨r, hr, hr'⟩ := Metric.isOpen_iff.1 (isOpen_colour o) z hzA
        have hball : IsPreconnected (Metric.ball z r \ {z}) := by
          have hs : IsPreconnected (Metric.sphere (0 : E) 1) :=
            isPreconnected_sphere (Module.lt_rank_of_lt_finrank
              (show (1 : ℕ) < Module.finrank ℝ E by simp)) _ _
          convert ((isPreconnected_Ioo (a := (0 : ℝ)) (b := r)).prod hs).image
            (fun p : ℝ × E => z + p.1 • p.2) (by fun_prop)
          ext x
          constructor
          · rintro ⟨hx, hxz⟩
            have hx0 : x - z ≠ 0 := sub_ne_zero.2 hxz
            exact ⟨(‖x - z‖, ‖x - z‖⁻¹ • (x - z)),
              ⟨⟨norm_pos_iff.2 hx0, by rwa [← dist_eq_norm]⟩,
                by simpa using norm_smul_inv_norm (𝕜 := ℝ) hx0⟩, by simp [smul_smul, hx0]⟩
          · rintro ⟨⟨s, u⟩, ⟨hs, hu⟩, rfl⟩
            have hu' : ‖u‖ = 1 := by simpa using hu
            refine ⟨by simpa [norm_smul, hu', abs_of_pos hs.1] using hs.2, fun e => ?_⟩
            have h0 : s • u = 0 := by simpa using e
            rcases smul_eq_zero.1 h0 with h1 | h1
            · exact hs.1.ne' h1
            · simp [h1] at hu'
        refine ⟨Metric.ball z r, Metric.ball_mem_nhds z hr, fun a ha b hb => ?_, fun w hw _ => ?_⟩
        · exact hball.subset_connectedComponentIn ⟨ha.2, fun (e : a = z) =>
              (show g z < g a from ha.1.2).ne' (by rw [e])⟩
            (show Metric.ball z r \ {z} ⊆ colour o ∩ {x | g z < g x} from
              fun x hx => ⟨hr' hx.1, hsub x hx.2⟩) ⟨hb.2, fun (e : b = z) =>
              (show g z < g b from hb.1.2).ne' (by rw [e])⟩
        · rcases eq_or_ne w z with rfl | hwz
          · exact hzU
          · exact subset_closure ⟨hr' hw.1, hsub w hwz⟩
      · obtain ⟨v, hv⟩ := exists_fderiv_directedHeight_pos (down := down) hz0
        exact exists_nhds_of_push hgs hz hv (Or.inl hzA)
    have hn := norm_of_mem_closure_colour ho hz hzA
    by_cases hc : z ∈ sphereCritical g
    · rcases (mul_ne_zero (by rcases ho with rfl | rfl <;> norm_num : o ≠ 0)
        (fderiv_directedHeight_self_ne_zero (h.ne_zero z hn) hc)).lt_or_gt with hneg | hpos
      · exact exists_nhds_of_falls h ho hc hneg (fun hJ => (hj z hJ).not_gt hneg) hback hzU
      · exact exists_nhds_of_push hgs hz (e := o • z) (by simpa using hpos)
          (Or.inr (inner_smul_self_pos ho hn))
    · obtain ⟨e, he, he'⟩ := hsphere z hz hn hc
      exact exists_nhds_of_push hgs hz he (Or.inr he')
  · -- the part placed in a large ball, and the push into it
    obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn
      (φ.smooth_at 1).continuous.continuousOn
    set R := |B| + ‖φ.toFun 1 p‖ + ‖φ.toFun 1 q‖ + |c| + 2
    have hR : 0 < R := by positivity
    let clamp : E → E := fun y => (R / max R ‖y‖) • y
    have hclamp : Continuous clamp :=
      (continuous_const.div (continuous_const.max continuous_norm)
        fun y => (lt_max_of_lt_left hR).ne').smul continuous_id
    have hsmall : ∀ y, ‖y‖ ≤ R → clamp y = y := fun y hy => by
      simp [clamp, max_eq_left hy, hR.ne']
    have hbig : ∀ y, R ≤ ‖y‖ → ‖clamp y‖ = R := fun y hy => by
      have hy0 : 0 < ‖y‖ := hR.trans_le hy
      simp [clamp, max_eq_right hy, norm_smul, abs_of_pos hR]
      field_simp
    refine ⟨φ.invFun 1 '' Metric.closedBall 0 R, fun x => φ.invFun 1 (clamp (φ.toFun 1 x)),
      (isCompact_closedBall _ _).image (φ.smooth_inv_at 1).continuous,
      (φ.smooth_inv_at 1).continuous.comp (hclamp.comp (φ.smooth_at 1).continuous),
      ?_, ?_, fun x hx => ?_⟩
    · have hp' : ‖φ.toFun 1 p‖ ≤ R := by
        simp only [R]
        linarith [abs_nonneg B, abs_nonneg c, norm_nonneg (φ.toFun 1 q)]
      simp only
      rw [hsmall _ hp', φ.left_inv]
    · have hq' : ‖φ.toFun 1 q‖ ≤ R := by
        simp only [R]
        linarith [abs_nonneg B, abs_nonneg c, norm_nonneg (φ.toFun 1 p)]
      simp only
      rw [hsmall _ hq', φ.left_inv]
    rcases le_or_gt ‖φ.toFun 1 x‖ R with hle | hlt
    · simp only
      rw [hsmall _ hle, φ.left_inv]
      exact ⟨⟨hx, _, by simpa using hle, φ.left_inv 1 x⟩, min_le_left _ _⟩
    have hout : ∀ u, ‖φ.toFun 1 u‖ ≥ R → 1 < ‖u‖ := fun u hu => by
      by_contra! hle
      have h1 := hB u (by simpa using hle)
      have h2 : B < R := by
        simp only [R]
        linarith [le_abs_self B, norm_nonneg (φ.toFun 1 p), norm_nonneg (φ.toFun 1 q), abs_nonneg c]
      linarith
    have ho1 : o = 1 := ho.resolve_right fun e => by
      have hx' : o < o * ‖x‖ ^ 2 := hx
      nlinarith [hout x hlt.le]
    set u := φ.invFun 1 (clamp (φ.toFun 1 x))
    have hu : φ.toFun 1 u = clamp (φ.toFun 1 x) := φ.right_inv 1 _
    have hun : ‖φ.toFun 1 u‖ = R := by rw [hu]; exact hbig _ hlt.le
    refine ⟨⟨?_, _, by simp [hbig _ hlt.le], rfl⟩, ?_⟩
    · show o < o * ‖u‖ ^ 2
      rw [ho1, one_mul]
      exact one_lt_pow₀ (hout u hun.ge) two_ne_zero
    change min (g x) (c + 1) ≤ g u
    simp only [hgdef, directedHeight, radialHeight]
    rw [hun]
    cases down
    · refine (min_le_right _ _).trans ?_
      simp only [sign, Bool.false_eq_true, if_false, one_mul]
      have : |c| + 2 ≤ R := by
        simp only [R]
        linarith [abs_nonneg B, norm_nonneg (φ.toFun 1 p), norm_nonneg (φ.toFun 1 q)]
      nlinarith [le_abs_self c, abs_nonneg c]
    · refine (min_le_left _ _).trans ?_
      simp only [sign, if_true, neg_one_mul, neg_le_neg_iff]
      exact pow_le_pow_left₀ hR.le hlt.le 2

end Canon.BridgeSphere

end
