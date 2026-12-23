/-
No arc of good levels cuts off a disc of its sphere.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.SpherePair.Graphs.Maps
import Canon.Lemmas.Jordan.CurveInDisc
import Canon.Lemmas.Jordan.HalfDiscs
import Canon.Lemmas.Links5.Proofs.LevelGraph.Setting
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.Graphs.SphereGraphRegions

/-!
# Innermost arcs

An arc that cuts off a disc of a level sphere may have other arcs in this disc. They end on the part
of the rim that belongs to the knot, so an innermost one cuts off a disc that no arc enters. Good
levels have no such arc, and so no arc of them cuts off a disc.

## Main definitions and results

* `Links5.LevelGraph.IsFlap`: a disc that an arc of a fat-vertex graph cuts off the sphere.
* `Links5.LevelGraph.IsFlap.exists_free`: an innermost arc cuts off a disc that no arc enters.
* `Links5.LevelGraph.not_isCutOff`: no arc of good levels cuts off a disc.
-/

open Set Function Metric Filter Topology Jordan
open Canon (Sphere2 coreCircle)
open Canon.PropertyR (SphereGraph mirror mirror_mirror)
open Canon.SpherePair (Gluing)
open Complex (normSq_apply abs_re_le_norm I)
open scoped Real Manifold

attribute [local instance] finrank_real_complex_fact'

noncomputable section

namespace Links5.LevelGraph

/-- Two points of the lower half circle are the ends of an arc there. -/
theorem exists_isArc_lowerHalfCircle {a b : ℂ} (ha : ‖a‖ = 1 ∧ a.im ≤ 0) (hb : ‖b‖ = 1 ∧ b.im ≤ 0)
    (hab : a ≠ b) : ∃ Q, IsArc Q a b ∧ (∀ z ∈ Q, ‖z‖ = 1 ∧ z.im ≤ 0) ∧
      ∀ z ∈ Q, z ∉ ({a, b} : Set ℂ) → z.im < 0 := by
  have him : ∀ z : ℂ, ‖z‖ = 1 → z.im ≤ 0 → z.im = -√(1 - z.re ^ 2) := fun z hz h => by
    have hn : z.re * z.re + z.im * z.im = 1 := by
      rw [← normSq_apply, ← Complex.sq_norm, hz, one_pow]
    rw [show 1 - z.re ^ 2 = z.im ^ 2 by linarith, Real.sqrt_sq_eq_abs, abs_of_nonpos h, neg_neg]
  have hre : a.re ≠ b.re := fun h =>
    hab (Complex.ext h (by rw [him a ha.1 ha.2, him b hb.1 hb.2, h]))
  have hbd : ∀ z : ℂ, ‖z‖ = 1 → z.re ∈ Icc (-1 : ℝ) 1 := fun z hz =>
    abs_le.1 ((abs_re_le_norm z).trans hz.le)
  set x : ℝ → ℝ := fun t => (1 - t) * a.re + t * b.re
  set γ : ℝ → ℂ := fun t => (x t : ℂ) - (√(1 - x t ^ 2) : ℝ) * I
  have hγr : ∀ t, (γ t).re = x t := fun t => by simp [γ]
  have hγi : ∀ t, (γ t).im = -√(1 - x t ^ 2) := fun t => by simp [γ]
  have hγ0 : γ 0 = a := Complex.ext (by simp [hγr, x]) (by simp [hγi, x, him a ha.1 ha.2])
  have hγ1 : γ 1 = b := Complex.ext (by simp [hγr, x]) (by simp [hγi, x, him b hb.1 hb.2])
  have hinj : InjOn γ (Icc 0 1) := fun s _ t _ h => by
    have h1 : x s = x t := by rw [← hγr, h, hγr]
    have h2 : (s - t) * (b.re - a.re) = 0 := by simp only [x] at h1; linarith
    exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right (sub_ne_zero.2 hre.symm))
  obtain ⟨ha1, ha2⟩ := hbd a ha.1
  obtain ⟨hb1, hb2⟩ := hbd b hb.1
  refine ⟨γ '' Icc 0 1, ⟨γ, by fun_prop, hinj, rfl, hγ0, hγ1⟩, ?_, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    have hx : x t ∈ Icc (-1 : ℝ) 1 := by
      constructor <;> simp only [x] <;> nlinarith [ht.1, ht.2]
    refine ⟨?_, by rw [hγi]; exact neg_nonpos.2 (Real.sqrt_nonneg _)⟩
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, Complex.sq_norm, normSq_apply, hγr,
      hγi, neg_mul_neg, Real.mul_self_sqrt (by nlinarith [hx.1, hx.2])]
    ring
  · rintro _ ⟨t, ht, rfl⟩ hne
    have ht0 : 0 < t := ht.1.lt_of_ne fun h => hne (Or.inl (h ▸ hγ0))
    have ht1 : t < 1 := ht.2.lt_of_ne fun h => hne (Or.inr (h ▸ hγ1))
    have hx : x t ∈ Ioo (-1 : ℝ) 1 := by
      rcases hre.lt_or_gt with h | h <;> constructor <;> simp only [x] <;> nlinarith
    rw [hγi, neg_lt_zero]
    exact Real.sqrt_pos.2 (by nlinarith [hx.1, hx.2])

/-- A crosscut of the unit disc between two points of the lower half circle cuts off a disc
there. -/
theorem exists_disc_of_crosscut {γ : ℝ → ℂ} (hγ : ContinuousOn γ (Icc 0 1))
    (hinj : InjOn γ (Icc 0 1)) (hball : MapsTo γ (Ioo 0 1) (ball 0 1))
    (h0 : ‖γ 0‖ = 1 ∧ (γ 0).im ≤ 0) (h1 : ‖γ 1‖ = 1 ∧ (γ 1).im ≤ 0) :
    ∃ E : ℂ → ℂ, ContinuousOn E (closedBall 0 1) ∧ InjOn E (closedBall 0 1) ∧
      MapsTo E (closedBall 0 1) (closedBall 0 1) ∧ MapsTo E (ball 0 1) (ball 0 1) ∧
      (∀ w, ‖w‖ = 1 → 0 < w.im → E w ∈ γ '' Ioo 0 1) ∧
      (∀ w, ‖w‖ = 1 → w.im ≤ 0 → ‖E w‖ = 1 ∧ (E w).im ≤ 0) ∧
      ∀ w, ‖w‖ = 1 → w.im < 0 → (E w).im < 0 ∧ E w ≠ γ 0 := by
  have hne : γ 0 ≠ γ 1 := fun h =>
    zero_ne_one (hinj (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) h)
  obtain ⟨Q, hQ, hQ1, hQ2⟩ := exists_isArc_lowerHalfCircle h0 h1 hne
  set P := γ '' Icc 0 1
  have hP : IsArc P (γ 0) (γ 1) := ⟨γ, hγ, hinj, rfl, rfl, rfl⟩
  have hends : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∉ ({γ 0, γ 1} : Set ℂ) → t ∈ Ioo (0 : ℝ) 1 :=
    fun t ht h => ⟨ht.1.lt_of_ne fun e => h (Or.inl (e ▸ rfl)),
      ht.2.lt_of_ne fun e => h (Or.inr (e ▸ rfl))⟩
  have hPQ : P ∩ Q = {γ 0, γ 1} := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨t, ht, rfl⟩, hz⟩
      by_contra h
      exact (mem_ball_zero_iff.1 (hball (hends t ht h))).ne (hQ1 _ hz).1
    · rintro _ (rfl | rfl)
      exacts [⟨hP.left_mem, hQ.left_mem⟩, ⟨hP.right_mem, hQ.right_mem⟩]
  have hsub : P ∪ Q ⊆ closedBall 0 1 := by
    rintro z (⟨t, ht, rfl⟩ | hz)
    · by_cases h : γ t ∈ ({γ 0, γ 1} : Set ℂ)
      · rcases h with h | h <;> rw [h] <;> simp [h0.1, h1.1]
      · exact ball_subset_closedBall (hball (hends t ht h))
    · exact mem_closedBall_zero_iff.2 (hQ1 z hz).1.le
  obtain ⟨E, hc, hi, hcell, hin, hup, hlow, hoff⟩ := exists_disc_of_arcs hP hQ hPQ
  have hJ := (hP.isJordanCurve_union hQ.symm hPQ).inside_subset_ball hsub
  refine ⟨E, hc, hi, fun z hz => (hcell hz).elim (fun h => ball_subset_closedBall (hJ h)) (@hsub _),
    fun z hz => hJ (hin hz), fun w hw h => ?_, fun w hw h => hQ1 _ (hlow w hw h), fun w hw h =>
      ⟨hQ2 _ (hlow w hw h.le) (hoff w hw h.ne), fun e => hoff w hw h.ne (Or.inl e)⟩⟩
  obtain ⟨t, ht, he⟩ := hup w hw h.le
  exact ⟨t, hends t ht (he ▸ hoff w hw h.ne'), he⟩

/-- A continuous injective map of an open part of the plane into the sphere is open. -/
theorem isOpen_image_sphere {U : Set ℂ} (hU : IsOpen U) {e : ℂ → Sphere2} (hc : ContinuousOn e U)
    (hi : InjOn e U) : IsOpen (e '' U) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨w, hw, rfl⟩
  set φ := Sphere2.complexChart (-(e w)) with hφ
  have hxs : e w ∈ φ.source := by
    rw [hφ, Sphere2.complexChart_source]
    exact ne_neg_of_mem_unit_sphere ℝ (e w)
  set W := U ∩ e ⁻¹' φ.source
  have hW : IsOpen W := hc.isOpen_inter_preimage hU φ.open_source
  have hopen := Canon.isOpen_image_of_continuousOn_injOn hW
    (φ.continuousOn.comp (hc.mono inter_subset_left) fun z hz => hz.2)
    fun a ha b hb h => hi ha.1 hb.1 (φ.injOn ha.2 hb.2 h)
  refine mem_of_superset ((φ.continuousOn.isOpen_inter_preimage φ.open_source hopen).mem_nhds
    ⟨hxs, w, ⟨hw, hxs⟩, rfl⟩) ?_
  rintro y ⟨hys, z, hz, hzy⟩
  exact ⟨z, hz.1, φ.injOn hz.2 hys hzy⟩

/-- A point of the unit circle has small neighbourhoods with a connected part off the unit disc. -/
theorem exists_nhds_outside {u : ℂ} (hu : ‖u‖ = 1) {N : Set ℂ} (hN : N ∈ 𝓝 u) :
    ∃ W ⊆ N, W ∈ 𝓝 u ∧ IsPreconnected (W ∩ {z | 1 < ‖z‖}) := by
  set p : ℝ × ℝ → ℂ := fun q => (q.1 : ℂ) * Complex.exp (q.2 * Complex.I) * u
  have hp : Continuous p := by fun_prop
  have hp0 : p (1, 0) = u := by simp [p]
  have hu0 : u ≠ 0 := fun h => by simp [h] at hu
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.1 (hp.continuousAt.preimage_mem_nhds (hp0.symm ▸ hN))
  set δ := min η 1
  have hδ : 0 < δ := lt_min hη one_pos
  set R := Ioo (1 - δ) (1 + δ) ×ˢ Ioo (-δ) δ
  have hRN : p '' R ⊆ N := by
    rintro _ ⟨q, hq, rfl⟩
    refine hball ?_
    rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero, abs_lt, abs_lt]
    have := min_le_left η 1
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [hq.1.1, hq.1.2, hq.2.1, hq.2.2]
  have hnorm : ∀ q ∈ R, ‖p q‖ = q.1 := fun q hq => by
    have := min_le_right η 1
    simp only [p, norm_mul, hu, mul_one, Complex.norm_exp_ofReal_mul_I, Complex.norm_real]
    exact Real.norm_of_nonneg (by linarith [hq.1.1])
  refine ⟨p '' R, hRN, ?_, ?_⟩
  · have harg : ContinuousAt (fun z : ℂ => (z / u).arg) u := by
      refine (Complex.continuousAt_arg ?_).comp (continuousAt_id.div_const _)
      simp [hu0, Complex.slitPlane]
    have h1 : (u / u).arg = 0 := by simp [hu0]
    filter_upwards [(continuous_norm.continuousAt (x := u)).eventually
        (hu.symm ▸ Ioo_mem_nhds (by linarith : 1 - δ < 1) (by linarith : 1 < 1 + δ)),
      harg.eventually (h1.symm ▸ Ioo_mem_nhds (by linarith : -δ < 0) hδ)] with z hz hz'
    rw [hu] at hz
    refine ⟨(‖z‖, (z / u).arg), ⟨hz, hz'⟩, ?_⟩
    have h := Complex.norm_mul_exp_arg_mul_I (z / u)
    rw [norm_div, hu, div_one] at h
    simp only [p]
    rw [h, div_mul_cancel₀ _ hu0]
  · have he : p '' R ∩ {z | 1 < ‖z‖} = p '' (Ioo 1 (1 + δ) ×ˢ Ioo (-δ) δ) := by
      ext z
      constructor
      · rintro ⟨⟨q, hq, rfl⟩, h⟩
        rw [mem_ofPred_eq, hnorm q hq] at h
        exact ⟨q, ⟨⟨h, hq.1.2⟩, hq.2⟩, rfl⟩
      · rintro ⟨q, hq, rfl⟩
        have hq' : q ∈ R := ⟨⟨by linarith [hq.1.1], hq.1.2⟩, hq.2⟩
        exact ⟨⟨q, hq', rfl⟩, by rw [mem_ofPred_eq, hnorm q hq']; exact hq.1.1⟩
    rw [he]
    exact (isPreconnected_Ioo.prod isPreconnected_Ioo).image _ hp.continuousOn

variable {V D : Type*} [Finite V] [Finite D] (G : SphereGraph V D)

/-- The map `e` is a disc in the sphere whose closed lower half circle is its part in the vertices
of the graph, and whose open upper half circle is in `A`. -/
structure IsFlap (A : Set Sphere2) (e : ℂ → Sphere2) : Prop where
  continuousOn : ContinuousOn e (closedBall 0 1)
  injOn : InjOn e (closedBall 0 1)
  mem_iff : ∀ w ∈ closedBall (0 : ℂ) 1,
    (∃ v, e w ∈ G.chart v '' closedBall 0 1) ↔ ‖w‖ = 1 ∧ w.im ≤ 0
  upper : ∀ w, ‖w‖ = 1 → 0 < w.im → e w ∈ A

namespace IsFlap

variable {G} {A : Set Sphere2} {e : ℂ → Sphere2} (he : IsFlap G A e)
  (hcirc : IsClosed (A \ G.carrier)) {d : D} {w₀ : ℂ} (hw₀ : ‖w₀‖ = 1) (him : w₀.im < 0)
  (hd : e w₀ = G.arc d 0)
include he hcirc hw₀ him hd

/-- An arc that starts on the lower half circle of a disc does not meet its rim again between its
ends. -/
theorem rim_ne_arc {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) {w : ℂ} (hw : ‖w‖ = 1) :
    e w ≠ G.arc d t := by
  obtain ⟨hc, hi, hmem, hup⟩ := he
  intro he
  rcases le_or_gt w.im 0 with h | h
  · obtain ⟨v, hv⟩ := (hmem w (by simp [hw])).2 ⟨hw, h⟩
    exact (G.eq_of_arc_mem ht).1 v (he ▸ hv)
  have hcb : ∀ s : ℝ, Complex.exp (s * Complex.I) ∈ closedBall (0 : ℂ) 1 := fun s =>
    mem_closedBall_zero_iff.2 (Complex.norm_exp_ofReal_mul_I s).le
  have hce : Continuous fun s : ℝ => e (Complex.exp (s * Complex.I)) :=
    hc.comp_continuous (by fun_prop) hcb
  set U : Set Sphere2 := (fun s : ℝ => e (Complex.exp (s * Complex.I))) '' Ioo 0 π
  have hpos : ∀ s ∈ Ioo (0 : ℝ) π, 0 < (Complex.exp (s * Complex.I)).im := fun s hs => by
    rw [Complex.exp_ofReal_mul_I_im]
    exact Real.sin_pos_of_mem_Ioo hs
  have hX := (G.isChord_carrierWithout d).isClosed
  have hK := (G.isChord_carrierWithout d).isClosed_image
  have hwU : e w ∈ U := by
    refine ⟨w.arg, ⟨?_, ?_⟩, congrArg e ?_⟩
    · exact (Complex.arg_nonneg_iff.2 h.le).lt_of_ne fun h0 =>
        h.ne' (Complex.arg_eq_zero_iff.1 h0.symm).2
    · exact (Complex.arg_le_pi w).lt_of_ne fun h0 => h.ne' (Complex.arg_eq_pi_iff.1 h0).2
    · have := Complex.norm_mul_exp_arg_mul_I w
      rwa [hw, Complex.ofReal_one, one_mul] at this
  have hoff : ∀ x ∈ U, ∀ v, x ∉ G.chart v '' closedBall 0 1 := by
    rintro _ ⟨s, hs, rfl⟩ v hv
    exact (hpos s hs).not_ge ((hmem _ (hcb s)).1 ⟨v, hv⟩).2
  have hinner : ∀ s ∈ Icc (0 : ℝ) 1, (∀ v, G.arc d s ∉ G.chart v '' closedBall 0 1) →
      s ∈ Ioo (0 : ℝ) 1 := fun s hs h => by
    refine ⟨hs.1.lt_of_ne ?_, hs.2.lt_of_ne ?_⟩
    · rintro rfl
      exact h _ ⟨G.point d, by simp [G.norm_point], (G.arc_zero d).symm⟩
    · rintro rfl
      exact h _ ⟨G.point (G.flip d), by simp [G.norm_point], (G.arc_one d).symm⟩
  -- the whole open upper half circle runs along the arc
  have hU : U ⊆ G.arc d '' Icc 0 1 := by
    refine (isPreconnected_iff_subset_of_disjoint_closed.1
      (isPreconnected_Ioo.image _ hce.continuousOn) _ (G.carrierWithout d ∪ A \ G.carrier) hK
      (hX.union hcirc) ?_ ?_).resolve_right fun h => ?_
    · rintro _ ⟨s, hs, rfl⟩
      have hA := hup _ (Complex.norm_exp_ofReal_mul_I s) (hpos s hs)
      by_cases hG : e (Complex.exp (s * Complex.I)) ∈ G.carrier
      · exact (G.carrierWithout_union d ▸ hG).elim (fun h => Or.inr (Or.inl h)) Or.inl
      · exact Or.inr (Or.inr ⟨hA, hG⟩)
    · refine eq_empty_of_forall_notMem ?_
      rintro _ ⟨hx, ⟨s, hs, rfl⟩, h | h⟩
      · exact G.arc_notMem_carrierWithout (hinner s hs (hoff _ hx)) h
      · exact h.2 (G.arc_mem_carrier hs)
    · rcases h hwU with h | h
      · exact G.arc_notMem_carrierWithout ht (he ▸ h)
      · exact h.2 (he ▸ G.arc_mem_carrier (Ioo_subset_Icc_self ht))
  -- so its ends are those of the arc, but one of them is another point of the circle
  have hend : ∀ s ∈ Icc (0 : ℝ) π, ∃ t ∈ Icc (0 : ℝ) 1,
      G.arc d t = e (Complex.exp (s * Complex.I)) := fun s hs => by
    have h := closure_minimal hU hK (hce.continuousWithinAt.mem_closure_image
      (closure_Ioo Real.pi_pos.ne ▸ hs))
    exact h
  have hone : ∀ z : ℂ, ‖z‖ = 1 → z.im = 0 → (∃ t ∈ Icc (0 : ℝ) 1, G.arc d t = e z) →
      e z = G.arc d 1 := by
    rintro z hz h0 ⟨s, hs, hse⟩
    have hzb : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hz.le
    obtain ⟨v, hv⟩ := (hmem z hzb).2 ⟨hz, h0.le⟩
    rcases hs.1.eq_or_lt with rfl | hs0
    · have := hi hzb (mem_closedBall_zero_iff.2 hw₀.le) (hse.symm.trans hd.symm)
      rw [this] at h0
      exact absurd h0 him.ne
    rcases hs.2.eq_or_lt with rfl | hs1
    · exact hse.symm
    · exact absurd (hse ▸ hv) ((G.eq_of_arc_mem ⟨hs0, hs1⟩).1 v)
  have h1 := hone 1 (by simp) (by simp) (by simpa using hend 0 ⟨le_rfl, Real.pi_pos.le⟩)
  have h2 := hone (-1) (by simp) (by simp)
    (by simpa [Complex.exp_pi_mul_I] using hend π ⟨Real.pi_pos.le, le_rfl⟩)
  have := congrArg Complex.re (hi (by simp) (by simp) (h1.trans h2.symm))
  norm_num at this

/-- An arc that starts on the lower half circle of a disc stays in the disc. -/
theorem mapsTo_arc : MapsTo (G.arc d) (Ioo 0 1) (e '' ball 0 1) := by
  have hrim := fun t ht w hw => he.rim_ne_arc hcirc hw₀ him hd (t := t) ht (w := w) hw
  obtain ⟨hc, hi, hmem, hup⟩ := he
  have hO : IsOpen (e '' ball 0 1) := isOpen_image_sphere isOpen_ball
    (hc.mono ball_subset_closedBall) (hi.mono ball_subset_closedBall)
  have hF : IsOpen (e '' closedBall 0 1)ᶜ :=
    ((isCompact_closedBall _ _).image_of_continuousOn hc).isClosed.isOpen_compl
  have hdisj : Disjoint (e '' ball 0 1) (e '' closedBall 0 1)ᶜ :=
    disjoint_compl_right_iff_subset.2 (image_mono ball_subset_closedBall)
  -- what misses the rim lies in the open disc or off the disc
  have hcover : ∀ S : Set Sphere2, (∀ w, ‖w‖ = 1 → e w ∉ S) →
      S ⊆ e '' ball 0 1 ∪ (e '' closedBall 0 1)ᶜ := fun S hS x hx => by
    by_cases h : x ∈ e '' closedBall 0 1
    · obtain ⟨w, hw, rfl⟩ := h
      rcases (mem_closedBall_zero_iff.1 hw).lt_or_eq with h | h
      · exact Or.inl ⟨w, mem_ball_zero_iff.2 h, rfl⟩
      · exact absurd hx (hS w h)
    · exact Or.inr h
  refine mapsTo_iff_image_subset.2 (((isPreconnected_Ioo (a := (0 : ℝ)) (b := 1)).image _
    ((G.continuousOn_arc d).mono Ioo_subset_Icc_self)).subset_left_of_subset_union hO hF hdisj
    (hcover _ ?_) ?_)
  · rintro w hw ⟨t, ht, he⟩
    exact hrim t ht w hw he.symm
  -- near its start the arc is in the disc
  set v := G.base d
  set u := G.point d
  have hw₀b : w₀ ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hw₀.le
  have hu : ‖u‖ = 1 := G.norm_point d
  have hdu : e w₀ = G.chart v u := hd.trans (G.arc_zero d)
  set H := e '' {w | ‖w‖ = 1 ∧ 0 ≤ w.im}
  have hH : IsClosed H := by
    refine (IsCompact.image_of_continuousOn ?_
      (hc.mono fun w hw => mem_closedBall_zero_iff.2 hw.1.le)).isClosed
    exact (isCompact_sphere (0 : ℂ) 1).of_isClosed_subset
      ((isClosed_eq continuous_norm continuous_const).inter
        (isClosed_le continuous_const Complex.continuous_im))
      fun w hw => mem_sphere_zero_iff_norm.2 hw.1
  have hwH : G.chart v u ∉ H := by
    rintro ⟨w, hw, he⟩
    have := hi (mem_closedBall_zero_iff.2 hw.1.le) hw₀b (he.trans hdu.symm)
    exact him.not_ge (this ▸ hw.2)
  have hN : ball 0 2 ∩ G.chart v ⁻¹' Hᶜ ∈ 𝓝 u :=
    ((G.continuousOn_chart v).isOpen_inter_preimage isOpen_ball hH.isOpen_compl).mem_nhds
      ⟨G.point_mem_ball d, hwH⟩
  obtain ⟨W, hWN, hW, hpre⟩ := exists_nhds_outside hu hN
  have hW2 : W ⊆ ball 0 2 := fun z hz => (hWN hz).1
  have hWn : G.chart v '' W ∈ 𝓝 (e w₀) := by
    obtain ⟨W', hW'W, hW'o, huW'⟩ := _root_.mem_nhds_iff.1 hW
    exact mem_of_superset ((G.isOpen_image_chart v hW'o (hW'W.trans hW2)).mem_nhds
      (hdu ▸ mem_image_of_mem _ huW')) (image_mono hW'W)
  have hdisc : ∀ z, (∀ v', G.chart v z ∉ G.chart v' '' closedBall 0 1) → 1 < ‖z‖ := fun z h => by
    by_contra! hle
    exact h v ⟨z, mem_closedBall_zero_iff.2 hle, rfl⟩
  have hS : G.chart v '' (W ∩ {z | 1 < ‖z‖}) ⊆ e '' ball 0 1 := by
    refine (hpre.image _ ((G.continuousOn_chart v).mono
      (inter_subset_left.trans hW2))).subset_left_of_subset_union hO hF hdisj (hcover _ ?_) ?_
    · rintro w hw ⟨z, ⟨hz, hz1⟩, he⟩
      rcases le_or_gt 0 w.im with h | h
      · exact (hWN hz).2 (he ▸ mem_image_of_mem e ⟨hw, h⟩)
      · obtain ⟨v', z', hz', he'⟩ := (hmem w (mem_closedBall_zero_iff.2 hw.le)).2 ⟨hw, h.le⟩
        have hz2 := SphereGraph.closedBall_subset_ball hz'
        obtain rfl : v' = v := G.disjoint_chart.eq fun h => h.ne_of_mem
          (mem_image_of_mem _ hz2) (mem_image_of_mem _ (hW2 hz)) (he'.trans he.symm)
        rw [G.injOn_chart _ hz2 (hW2 hz) (he'.trans he.symm)] at hz'
        exact hz1.not_ge (mem_closedBall_zero_iff.1 hz')
    · obtain ⟨_, ⟨z, hz, rfl⟩, w, hw, he⟩ := mem_closure_iff_nhds.1
        (((hc w₀ hw₀b).mono ball_subset_closedBall).mem_closure_image
          (by rwa [closure_ball _ one_ne_zero])) _ hWn
      refine ⟨_, ⟨z, ⟨hz, hdisc z fun v' hv' => ?_⟩, rfl⟩, w, hw, he⟩
      exact (mem_ball_zero_iff.1 hw).ne ((hmem w (ball_subset_closedBall hw)).1 ⟨v', he ▸ hv'⟩).1
  obtain ⟨_, ⟨z, hz, rfl⟩, t, ht, he⟩ := mem_closure_iff_nhds.1
    (((G.continuousOn_arc d 0 ⟨le_rfl, zero_le_one⟩).mono Ioo_subset_Icc_self).mem_closure_image
      (by rw [closure_Ioo zero_ne_one]; exact ⟨le_rfl, zero_le_one⟩)) _ (hd ▸ hWn)
  exact ⟨_, ⟨t, ht, rfl⟩, hS ⟨z, ⟨hz, hdisc z fun v' hv' =>
    (G.eq_of_arc_mem ht).1 v' (he ▸ hv')⟩, he.symm⟩⟩

omit he hcirc hw₀ him hd in
/-- An innermost arc cuts off a disc that no arc enters. -/
theorem exists_free (hcirc : IsClosed (A \ G.carrier)) (harc : ∀ d, MapsTo (G.arc d) (Icc 0 1) A)
    (hrim : ∀ v u, ‖u‖ = 1 → G.chart v u ∈ A → ∃ d, G.chart v u = G.arc d 0) (he : IsFlap G A e) :
    ∃ e', IsFlap G A e' ∧ ∀ w, ‖w‖ = 1 → w.im < 0 → e' w ∉ A := by
  induction h : {d | ∃ w, ‖w‖ = 1 ∧ w.im < 0 ∧ e w = G.arc d 0}.ncard using Nat.strong_induction_on
    generalizing e with
  | _ n ih =>
  by_contra! hne
  obtain ⟨w₀, hw₀, him, hA⟩ := hne e he
  have hw₀b : w₀ ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hw₀.le
  -- an arc starts there
  obtain ⟨d, hd⟩ : ∃ d, e w₀ = G.arc d 0 := by
    obtain ⟨v, u, hu, hue⟩ := (he.mem_iff w₀ hw₀b).2 ⟨hw₀, him.le⟩
    rcases (mem_closedBall_zero_iff.1 hu).lt_or_eq with h | h
    · obtain ⟨_, ⟨z, hz, rfl⟩, w, hw, hwz⟩ := mem_closure_iff_nhds.1
        (((he.continuousOn w₀ hw₀b).mono ball_subset_closedBall).mem_closure_image
          (by rwa [closure_ball _ one_ne_zero])) _
        ((G.isOpen_image_chart v isOpen_ball (ball_subset_ball one_le_two)).mem_nhds
          (hue ▸ mem_image_of_mem _ (mem_ball_zero_iff.2 h)))
      exact absurd ((he.mem_iff w (ball_subset_closedBall hw)).1
        ⟨v, hwz ▸ mem_image_of_mem _ (ball_subset_closedBall hz)⟩).1 (mem_ball_zero_iff.1 hw).ne
    · obtain ⟨d, hd⟩ := hrim v u h (hue ▸ hA)
      exact ⟨d, hue ▸ hd⟩
  have hin := he.mapsTo_arc hcirc hw₀ him hd
  -- it is a crosscut of the disc
  have hall : ∀ t ∈ Icc (0 : ℝ) 1, ∃ w ∈ closedBall (0 : ℂ) 1, e w = G.arc d t := by
    have := (hin.mono_right (image_mono ball_subset_closedBall)).closure_of_continuousOn
      (by rw [closure_Ioo zero_ne_one]; exact G.continuousOn_arc d)
    rwa [closure_Ioo zero_ne_one, IsClosed.closure_eq
      ((isCompact_closedBall _ _).image_of_continuousOn he.continuousOn).isClosed] at this
  choose! γ hγb hγe using hall
  replace hγb := fun {t} => hγb t
  replace hγe := fun {t} => hγe t
  have hγc : ContinuousOn γ (Icc 0 1) := by
    have hΔ := (he.continuousOn.domRestrict.isClosedEmbedding he.injOn.injective).isInducing
    refine continuousOn_iff_continuous_domRestrict.2 (continuous_subtype_val.comp
      (f := fun t : Icc (0 : ℝ) 1 => (⟨γ t, hγb t.2⟩ : closedBall (0 : ℂ) 1))
      (hΔ.continuous_iff.2 ?_))
    exact (continuousOn_iff_continuous_domRestrict.1 (G.continuousOn_arc d)).congr fun t =>
      (hγe t.2).symm
  have hγi : InjOn γ (Icc 0 1) := fun s hs t ht h =>
    G.injOn_arc d hs ht (by rw [← hγe hs, h, hγe ht])
  have h0 := left_mem_Icc.2 (zero_le_one (α := ℝ))
  have h1 := right_mem_Icc.2 (zero_le_one (α := ℝ))
  have hγ0 : γ 0 = w₀ := he.injOn (hγb h0) hw₀b ((hγe h0).trans hd.symm)
  have hγo : MapsTo γ (Ioo 0 1) (ball 0 1) := fun t ht => by
    obtain ⟨w, hw, hwt⟩ := hin ht
    rwa [he.injOn (hγb (Ioo_subset_Icc_self ht)) (ball_subset_closedBall hw)
      ((hγe (Ioo_subset_Icc_self ht)).trans hwt.symm)]
  obtain ⟨E, hEc, hEi, hEb, hEo, hEup, hElow, hEst⟩ := exists_disc_of_crosscut hγc hγi hγo
    (hγ0 ▸ ⟨hw₀, him.le⟩) ((he.mem_iff _ (hγb h1)).1 ⟨G.base (G.flip d), G.point (G.flip d), by
      simp [G.norm_point], by rw [hγe h1, G.arc_one]⟩)
  have hflap : IsFlap G A (e ∘ E) :=
    { continuousOn := he.continuousOn.comp hEc hEb
      injOn := he.injOn.comp hEi hEb
      mem_iff := fun w hw => (he.mem_iff _ (hEb hw)).trans ⟨fun h => by
        have hw1 : ‖w‖ = 1 := (mem_closedBall_zero_iff.1 hw).eq_of_not_lt fun hlt =>
          (mem_ball_zero_iff.1 (hEo (mem_ball_zero_iff.2 hlt))).ne h.1
        refine ⟨hw1, not_lt.1 fun hpos => ?_⟩
        obtain ⟨t, ht, hE⟩ := hEup w hw1 hpos
        exact (mem_ball_zero_iff.1 (hγo ht)).ne (hE ▸ h.1), fun h => hElow w h.1 h.2⟩
      upper := fun w hw hpos => by
        obtain ⟨t, ht, hE⟩ := hEup w hw hpos
        show e (E w) ∈ A
        rw [← hE, hγe (Ioo_subset_Icc_self ht)]
        exact harc d (Ioo_subset_Icc_self ht) }
  have hlt : {d | ∃ w, ‖w‖ = 1 ∧ w.im < 0 ∧ (e ∘ E) w = G.arc d 0}.ncard < n := by
    rw [← h]
    refine ncard_lt_ncard ⟨?_, fun hsub => ?_⟩ (toFinite _)
    · rintro d' ⟨w, hw, hwi, hwe⟩
      exact ⟨E w, (hElow w hw hwi.le).1, (hEst w hw hwi).1, hwe⟩
    · obtain ⟨w, hw, hwi, hwe⟩ := hsub ⟨w₀, hw₀, him, hd⟩
      exact (hEst w hw hwi).2 (hγ0 ▸ he.injOn (hEb (mem_closedBall_zero_iff.2 hw.le)) hw₀b
        (hwe.trans hd.symm))
  obtain ⟨e', he', hfree⟩ := ih _ hlt hflap rfl
  obtain ⟨w, hw, hwi, hwA⟩ := hne e' he'
  exact hfree w hw hwi hwA

end IsFlap

/-- A point of the rim of a meridian disc, by its angle. -/
theorem mirror_div_two (b : Bool) {u : ℂ} (hu : ‖u‖ = 1) :
    mirror b u / 2 = ((1 / 2 : ℝ) : ℂ) * Circle.exp (mirror b u).arg := by
  have h := Complex.norm_mul_exp_arg_mul_I (mirror b u)
  rw [Canon.PropertyR.norm_mirror, hu, Complex.ofReal_one, one_mul] at h
  rw [Circle.coe_exp, h]
  push_cast
  ring

variable {S : Gluing} {L : S.GoodLevels}

/-- The vertices of a drawing are the part of the level in the tube of radius one half. -/
theorem mem_knotDraw_iff (C : L.Drawing) (y : Sphere2) :
    (∃ v, y ∈ C.knotDraw.chart v '' closedBall 0 1) ↔
      L.level.collar (y, 0) ∈ S.tube '' (univ ×ˢ closedBall 0 (1 / 2)) := by
  constructor
  · rintro ⟨v, w, hw, rfl⟩
    rw [mem_closedBall_zero_iff] at hw
    have h := C.collar_knotDraw v (mirror (C.knotSide v) w) (by simp; linarith)
    rw [mirror_mirror] at h
    refine ⟨(_, mirror (C.knotSide v) w / 2), ⟨mem_univ _, ?_⟩, h.symm⟩
    simp
    linarith
  · rintro ⟨⟨z, w⟩, ⟨-, hw⟩, h⟩
    rw [mem_closedBall_zero_iff] at hw
    have hz : z ∈ L.level.points := (L.level.tube_mem_iff z w (by linarith)).1
      ((L.level.side_eq_zero_iff _).2 ⟨y, h.symm⟩)
    obtain ⟨j, rfl⟩ := C.knot_lift.range_exp.symm.subset hz
    obtain ⟨l, hl⟩ : ∃ l : ZMod L.level.points.card, (j : ZMod L.level.points.card) = l := ⟨_, rfl⟩
    have hj : Circle.exp (C.knotAngle j) = Circle.exp (C.knotAngle l.val) :=
      C.knot_lift.exp_eq_iff.2 (by simp [hl])
    have h' := C.collar_knotDraw l (2 * w) (by simp; linarith)
    rw [mul_div_cancel_left₀ w two_ne_zero, ← hj] at h'
    refine ⟨l, mirror (C.knotSide l) (2 * w), by simp; linarith, ?_⟩
    exact congrArg Prod.fst (L.level.collar_isOpenEmbedding.injective (h'.trans h))

/-- On the rim of a vertex the other level meets its level in the ends of arcs. -/
theorem exists_eq_arc_zero (C : L.Drawing) (l : ZMod L.level.points.card) {u : ℂ} (hu : ‖u‖ = 1)
    (h : C.knotDraw.chart l u ∈ L.knotZeros) : ∃ d, C.knotDraw.chart l u = C.knotDraw.arc d 0 := by
  have hx0 := h.2
  have hc := C.collar_knotDraw l (mirror (C.knotSide l) u) (by simp [hu])
  rw [mirror_mirror, mirror_div_two _ hu] at hc
  rw [hc, S.map_tube_exp _ _ (by norm_num), L.dualLevel.tube_mem_iff _ _ (by
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real]; norm_num)] at hx0
  obtain ⟨j, hj⟩ := C.dual_lift.exists_windingPoint_eq (neg_ne_zero.2 S.framing_ne_zero)
    (C.knotAngle l.val) hx0
  refine ⟨(l, (j : ZMod _)), ?_⟩
  rw [C.knotDraw.arc_zero, C.base_knotDraw, C.point_knotDraw,
    (C.dual_lift.windingPoint_eq_iff (neg_ne_zero.2 S.framing_ne_zero) _ (k := j)).2 (by simp), hj,
    Circle.coe_exp]
  have h' := Complex.norm_mul_exp_arg_mul_I (mirror (C.knotSide l) u)
  rw [Canon.PropertyR.norm_mirror, hu, Complex.ofReal_one, one_mul] at h'
  rw [h', mirror_mirror]

/-- **No arc of good levels cuts off a disc**, even one that other arcs enter. -/
theorem not_isCutOff (L : S.GoodLevels) (D : ℂ → Sphere2) : ¬ IsCutOff L.level
    ((coreCircle S.tube)ᶜ ∩ {x | L.dualLevel.side (S.map x) = 0}) D := by
  intro hD
  obtain ⟨C⟩ := L.nonempty_drawing
  have hflap : IsFlap C.knotDraw L.knotZeros D :=
    { continuousOn := hD.continuousOn
      injOn := hD.injOn
      mem_iff := fun w hw => (mem_knotDraw_iff C _).trans (hD.mem_tube_iff w hw)
      upper := hD.upper }
  obtain ⟨e, he, hfree⟩ := hflap.exists_free C.isClosed_knotCircles
    (fun d t ht => ⟨C.arc_notMem d t ht, by
      obtain ⟨d, rfl⟩ := C.pair.surjective d
      exact (L.dualLevel.side_eq_zero_iff _).2 ⟨_, (C.map_arc d t ht).symm⟩⟩)
    fun v u hu => exists_eq_arc_zero C v hu
  exact L.no_trivialArc e
    { continuousOn := he.continuousOn
      injOn := he.injOn
      mem_tube_iff := fun w hw => (mem_knotDraw_iff C _).symm.trans (he.mem_iff w hw)
      upper := he.upper
      lower := hfree }

end Links5.LevelGraph

end
