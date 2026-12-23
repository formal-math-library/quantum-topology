/-
The crossings of a curve diagram: there are finitely many, and each can be resolved.
-/
import Canon.MarkedSurface.CurveDiagram
import Canon.Lemmas.MarkedSurface.StarRigidity
import Canon.Lemmas.MarkedSurface.ResolutionCharts

/-!
# The crossings of a curve diagram

A curve diagram on a marked surface has finitely many crossings
(`MarkedSurface.IsCurveDiagram.finite_crossings`): near each of its points the diagram is a
star, a line or a cross in a chart, and then the centre of the chart is the only point of the
chart that can be a crossing.  If the marked points form a closed set, every crossing can be
resolved (`MarkedSurface.IsCrossing.exists_resolution`), and on a Hausdorff space the two
resolutions are curve diagrams whose crossings are the other crossings of the diagram
(`MarkedSurface.IsCurveDiagram.exists_resolution`).  So a diagram is reduced to diagrams without
crossings by resolving its crossings one at a time.
-/

open Topology Set

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S]

/-! ### Lines, crosses and stars in a chart -/

/-- A subset that is a line in a planar chart at a point is not a cross in a planar chart at
that point. -/
theorem PlanarAt.not_cross {K : Set S} {p : S} (h : PlanarAt K p {z | z.im = 0}) :
    ¬ PlanarAt K p cross := by
  rintro ⟨e₂, h₂, h₂0, h₂K⟩
  obtain ⟨e₁, h₁, h₁0, h₁K⟩ := h
  exact not_line_and_cross e₁ e₂ h₁ h₁0 h₁K h₂ h₂0 h₂K

/-- If a chart carries `K` to the cross, then `K` is a line in a planar chart at each of its
points in the chart other than the centre. -/
theorem planarAt_line_of_cross {K : Set S} (e : OpenPartialHomeomorph S ℂ)
    (hK : e '' (K ∩ e.source) = cross ∩ e.target) {q : S} (hq : q ∈ e.source) (hqK : q ∈ K)
    (hq0 : e q ≠ 0) : PlanarAt K q {z | z.im = 0} := by
  rw [image_inter_source_eq_iff] at hK
  have hw : e q ∈ cross := (hK q hq).1 hqK
  set w := e q with hw_def
  have hV : IsOpen (Metric.ball w ‖w‖) := Metric.isOpen_ball
  have hwV : w ∈ Metric.ball w ‖w‖ := Metric.mem_ball_self (norm_pos_iff.2 hq0)
  rcases hw with hre | him
  · -- `w` is on the imaginary axis, and the ball around it misses the real axis
    have key : ∀ z ∈ Metric.ball w ‖w‖, z.im ≠ 0 := by
      intro z hz hz0
      rw [Metric.mem_ball, Complex.dist_eq] at hz
      have h1 : |(z - w).im| ≤ ‖z - w‖ := Complex.abs_im_le_norm _
      have h2 : ‖w‖ = |w.im| := by
        rw [← Complex.re_add_im w, hre]
        simp
      rw [Complex.sub_im, hz0, zero_sub, abs_neg] at h1
      linarith
    obtain ⟨e', h1, h2, h3⟩ := exists_chart_of_forall e hq hV hwV
      ((Homeomorph.addRight (-w)).trans (Homeomorph.mulRight₀ Complex.I Complex.I_ne_zero))
      (K := K) (A := {z : ℂ | z.im = 0}) fun y hy hyV => by
        rw [hK y hy]
        change (e y).re = 0 ∨ (e y).im = 0 ↔ ((e y + -w) * Complex.I).im = 0
        have : ((e y + -w) * Complex.I).im = (e y).re := by simp [hre]
        rw [this]
        exact ⟨fun h => h.resolve_right (key _ hyV), Or.inl⟩
    refine ⟨e', h1, h2.trans ?_, h3⟩
    change (w + -w) * Complex.I = 0
    simp
  · -- `w` is on the real axis, and the ball around it misses the imaginary axis
    have key : ∀ z ∈ Metric.ball w ‖w‖, z.re ≠ 0 := by
      intro z hz hz0
      rw [Metric.mem_ball, Complex.dist_eq] at hz
      have h1 : |(z - w).re| ≤ ‖z - w‖ := Complex.abs_re_le_norm _
      have h2 : ‖w‖ = |w.re| := by
        rw [← Complex.re_add_im w, him]
        simp
      rw [Complex.sub_re, hz0, zero_sub, abs_neg] at h1
      linarith
    obtain ⟨e', h1, h2, h3⟩ := exists_chart_of_forall e hq hV hwV (Homeomorph.addRight (-w))
      (K := K) (A := {z : ℂ | z.im = 0}) fun y hy hyV => by
        rw [hK y hy]
        change (e y).re = 0 ∨ (e y).im = 0 ↔ (e y + -w).im = 0
        have : (e y + -w).im = (e y).im := by simp [him]
        rw [this]
        exact ⟨fun h => h.resolve_left (key _ hyV), Or.inr⟩
    refine ⟨e', h1, h2.trans ?_, h3⟩
    change w + -w = 0
    simp

/-- The ray from the origin in the direction `u ≠ 0` consists of the points `z` for which
`z / u` is a nonnegative real number. -/
theorem mem_star_singleton {u z : ℂ} (hu : u ≠ 0) :
    z ∈ star {u} ↔ (z / u).im = 0 ∧ 0 ≤ (z / u).re := by
  constructor
  · rintro ⟨v, hv, t, ht, rfl⟩
    rw [Finset.mem_singleton] at hv
    subst hv
    rw [mul_div_cancel_right₀ _ hu]
    exact ⟨Complex.ofReal_im t, by simpa using ht⟩
  · rintro ⟨him, hre⟩
    refine ⟨u, Finset.mem_singleton_self u, (z / u).re, hre, ?_⟩
    have h : ((z / u).re : ℂ) = z / u := Complex.ext (by simp) (by simp [him])
    rw [h, div_mul_cancel₀ _ hu]

/-- A star whose directions are nonzero is closed in the plane. -/
theorem isClosed_star_of_ne_zero {D : Finset ℂ} (hD : ∀ u ∈ D, u ≠ 0) : IsClosed (star D) := by
  have h : star D = ⋃ u ∈ D, star {u} := by
    ext z
    simp only [mem_iUnion, exists_prop]
    constructor
    · rintro ⟨u, hu, t, ht, rfl⟩
      exact ⟨u, hu, u, Finset.mem_singleton_self u, t, ht, rfl⟩
    · rintro ⟨u, hu, v, hv, t, ht, rfl⟩
      rw [Finset.mem_singleton] at hv
      subst hv
      exact ⟨v, hu, t, ht, rfl⟩
  rw [h]
  refine D.finite_toSet.isClosed_biUnion fun u hu => ?_
  have h' : star {u} = {z : ℂ | (z / u).im = 0 ∧ 0 ≤ (z / u).re} :=
    Set.ext fun z => mem_star_singleton (hD u hu)
  rw [h']
  exact (isClosed_eq (Complex.continuous_im.comp (continuous_id.div_const u))
    continuous_const).inter
    (isClosed_le continuous_const (Complex.continuous_re.comp (continuous_id.div_const u)))

/-- If a chart carries `K` to a star with directions of norm one, then `K` is a line in a planar
chart at each of its points in the chart other than the centre. -/
theorem planarAt_line_of_star {K : Set S} {dirs : Finset ℂ} (hdirs : ∀ u ∈ dirs, ‖u‖ = 1)
    (e : OpenPartialHomeomorph S ℂ) (hK : ∀ x ∈ e.source, (x ∈ K ↔ e x ∈ star dirs)) {q : S}
    (hq : q ∈ e.source) (hqK : q ∈ K) (hq0 : e q ≠ 0) : PlanarAt K q {z | z.im = 0} := by
  classical
  obtain ⟨u, hu, t, ht, hw⟩ := (hK q hq).1 hqK
  have hu0 : u ≠ 0 := fun h => by
    have := hdirs u hu
    rw [h, norm_zero] at this
    exact zero_ne_one this
  have ht0 : 0 < t := lt_of_le_of_ne ht fun h => hq0 (by rw [hw, ← h]; simp)
  have hne : ∀ v ∈ dirs.erase u, v ≠ 0 := fun v hv h => by
    have := hdirs v (Finset.mem_of_mem_erase hv)
    rw [h, norm_zero] at this
    exact zero_ne_one this
  -- the point `e q` is on no other ray
  have hnot : e q ∉ star (dirs.erase u) := by
    rintro ⟨v, hv, s, hs, hsv⟩
    have hvu : v ≠ u := Finset.ne_of_mem_erase hv
    have hnorm : t = s := by
      have h1 : ‖(t : ℂ) * u‖ = ‖(s : ℂ) * v‖ := by rw [← hw, hsv]
      rw [norm_mul, norm_mul, hdirs u hu, hdirs v (Finset.mem_of_mem_erase hv), mul_one, mul_one,
        Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ht, Real.norm_of_nonneg hs] at h1
      exact h1
    apply hvu
    have h2 : (t : ℂ) * u = (t : ℂ) * v := by rw [← hw, hsv, hnorm]
    exact (mul_left_cancel₀ (by exact_mod_cast ht0.ne') h2).symm
  have hV : IsOpen (Metric.ball (e q) t ∩ (star (dirs.erase u))ᶜ) :=
    Metric.isOpen_ball.inter (isClosed_star_of_ne_zero hne).isOpen_compl
  obtain ⟨e', h1, h2, h3⟩ := exists_chart_of_forall e hq hV ⟨Metric.mem_ball_self ht0, hnot⟩
    ((Homeomorph.addRight (-(e q))).trans (Homeomorph.mulRight₀ u⁻¹ (inv_ne_zero hu0)))
    (K := K) (A := {z : ℂ | z.im = 0}) fun y hy hyV => by
      rw [hK y hy]
      change e y ∈ star dirs ↔ ((e y + -(e q)) * u⁻¹).im = 0
      constructor
      · rintro ⟨v, hv, s, hs, hsv⟩
        have hvu : v = u := by
          by_contra hvu
          exact hyV.2 ⟨v, Finset.mem_erase.2 ⟨hvu, hv⟩, s, hs, hsv⟩
        rw [hsv, hw, hvu]
        have : ((s : ℂ) * u + -((t : ℂ) * u)) * u⁻¹ = ((s - t : ℝ) : ℂ) := by
          rw [← neg_mul, ← add_mul, mul_inv_cancel_right₀ hu0]
          push_cast
          ring
        rw [this]
        exact Complex.ofReal_im _
      · intro him
        set r : ℝ := ((e y + -(e q)) * u⁻¹).re with hr
        have hr' : ((r : ℝ) : ℂ) = (e y + -(e q)) * u⁻¹ :=
          Complex.ext (by simp [hr]) (by simp [him])
        have hy' : e y = ((t + r : ℝ) : ℂ) * u := by
          have : e y = e q + (e y + -(e q)) * u⁻¹ * u := by
            rw [inv_mul_cancel_right₀ hu0]
            ring
          rw [this, ← hr', hw]
          push_cast
          ring
        refine ⟨u, hu, t + r, ?_, hy'⟩
        have hdist : ‖e y - e q‖ < t := by
          have := hyV.1
          rwa [Metric.mem_ball, Complex.dist_eq] at this
        have habs : |r| = ‖e y - e q‖ := by
          have h4 : e y - e q = (r : ℂ) * u := by
            rw [hr', inv_mul_cancel_right₀ hu0]
            ring
          rw [h4, norm_mul, hdirs u hu, mul_one, Complex.norm_real, Real.norm_eq_abs]
        have := abs_lt.1 (habs ▸ hdist)
        linarith [this.1]
  refine ⟨e', h1, h2.trans ?_, h3⟩
  change (e q + -(e q)) * u⁻¹ = 0
  simp

/-! ### Finitely many crossings -/

/-- Each point of a curve diagram has an open neighbourhood in which no other point is a
crossing of the diagram. -/
theorem IsCurveDiagram.exists_isOpen_forall_isCrossing_eq {M K : Set S}
    (h : IsCurveDiagram M K) {p : S} (hp : p ∈ K) :
    ∃ U : Set S, IsOpen U ∧ p ∈ U ∧ ∀ q ∈ U, IsCrossing M K q → q = p := by
  by_cases hpM : p ∈ M
  · obtain ⟨dirs, -, hnorm, ⟨e, he, he0, heK⟩ | ⟨hpos, e, he, he0, heK⟩⟩ := h.marked p hp hpM
    · refine ⟨e.source, e.open_source, he, fun q hq hcr => ?_⟩
      by_contra hqp
      exact (planarAt_line_of_star hnorm e ((image_inter_source_eq_iff e).1 heK) hq hcr.1
        fun h0 => hqp (e.injOn hq he (h0.trans he0.symm))).not_cross hcr.2.2
    · -- a marked point on the boundary: the other points of the chart have planar charts
      have hV : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
      have hVX : {w : ℂ | 0 < w.im} ⊆ halfPlane := fun w hw => (le_of_lt hw : 0 ≤ w.im)
      refine ⟨e.source, e.open_source, he, fun q hq hcr => ?_⟩
      by_contra hqp
      have hK' := (image_inter_source_eq_iff e).1 heK
      have hmem : (e q : ℂ) ∈ star dirs := (hK' q hq).1 hcr.1
      have hne : (e q : ℂ) ≠ 0 := fun h0 =>
        hqp (e.injOn hq he (Subtype.ext (h0.trans he0.symm)))
      have him : 0 < (e q : ℂ).im := by
        obtain ⟨u, hu, t, ht, htu⟩ := hmem
        have ht0 : 0 < t := lt_of_le_of_ne ht fun h => hne (by rw [htu, ← h]; simp)
        rw [htu]
        simpa using mul_pos ht0 (hpos u hu)
      have h0 : (0 : ℂ) ∈ halfPlane := (le_refl _ : (0 : ℝ) ≤ (0 : ℂ).im)
      set e' := e.trans (subtypeChart halfPlane hV hVX ⟨0, h0⟩) with he'
      have hsrc : ∀ x, x ∈ e'.source ↔ x ∈ e.source ∧ 0 < (e x : ℂ).im := fun x => Iff.rfl
      exact (planarAt_line_of_star hnorm e' (fun x hx => hK' x ((hsrc x).1 hx).1)
        ((hsrc q).2 ⟨hq, him⟩) hcr.1 hne).not_cross hcr.2.2
  · rcases h.unmarked p hp hpM with ⟨e, he, he0, heK⟩ | ⟨e, he, he0, heK⟩
    · refine ⟨e.source, e.open_source, he, fun q hq hcr => ?_⟩
      have hK' := (image_inter_source_eq_iff e).1 heK
      have him : (e q).im = 0 := (hK' q hq).1 hcr.1
      obtain ⟨e', h1, h2, h3⟩ := exists_chart_of_forall e hq isOpen_univ (mem_univ _)
        (Homeomorph.addRight (-(e q))) (K := K) (A := {z : ℂ | z.im = 0}) fun y hy _ => by
          rw [hK' y hy]
          change (e y).im = 0 ↔ (e y + -(e q)).im = 0
          simp [him]
      exact (PlanarAt.not_cross ⟨e', h1, h2.trans (add_neg_cancel (e q)), h3⟩ hcr.2.2).elim
    · refine ⟨e.source, e.open_source, he, fun q hq hcr => ?_⟩
      by_contra hqp
      exact (planarAt_line_of_cross e heK hq hcr.1
        fun h0 => hqp (e.injOn hq he (h0.trans he0.symm))).not_cross hcr.2.2

/-- The crossings of a curve diagram form a finite set. -/
theorem IsCurveDiagram.finite_crossings {M K : Set S} (h : IsCurveDiagram M K) :
    {p : S | IsCrossing M K p}.Finite := by
  choose U hU hpU hcr using fun p (hp : p ∈ K) => h.exists_isOpen_forall_isCrossing_eq hp
  obtain ⟨t, ht⟩ := h.isCompact.elim_nhds_subcover' U fun p hp => (hU p hp).mem_nhds (hpU p hp)
  refine (t.finite_toSet.image Subtype.val).subset fun q hq => ?_
  obtain ⟨x, hx, hqx⟩ := mem_iUnion₂.1 (ht hq.1)
  exact ⟨x, hx, (hcr x x.2 q hqx hq).symm⟩

/-! ### Resolving a crossing -/

/-- Replacing a cross by a smoothing in a chart removes the crossing at the centre of the chart
and creates no crossing.  Let `S` be Hausdorff, let the chart `e` at `p`, whose target contains
the closed square `|re z| + |im z| ≤ 1`, carry `K` to the cross and `N` to a smoothing of the
cross, let `N` agree with `K` outside the chart and let the marked points in the chart lie
outside the closed square.  Then the crossings of `N` are the crossings of `K` other than
`p`. -/
theorem isCrossing_iff_of_smoothing [T2Space S] {M K N : Set S} {p : S} {ε : ℝ} (hε : ε ≠ 0)
    (e : OpenPartialHomeomorph S ℂ) (hp : p ∈ e.source) (hp0 : e p = 0)
    (hD : {z : ℂ | |z.re| + |z.im| ≤ 1} ⊆ e.target)
    (hM : ∀ x ∈ e.source ∩ M, 1 < |(e x).re| + |(e x).im|)
    (hK : e '' (K ∩ e.source) = cross ∩ e.target)
    (hN : e '' (N ∩ e.source) = smoothing ε ∩ e.target)
    (hout : N \ e.source = K \ e.source) (q : S) :
    IsCrossing M N q ↔ IsCrossing M K q ∧ q ≠ p := by
  have hclosed : IsClosed (e.symm '' {z : ℂ | |z.re| + |z.im| ≤ 1}) :=
    (isCompact_square.image_of_continuousOn (e.continuousOn_symm.mono hD)).isClosed
  have hnot : ∀ x : S, x ∉ e.source → x ∉ e.symm '' {z : ℂ | |z.re| + |z.im| ≤ 1} := by
    rintro _ hx ⟨z, hz, rfl⟩
    exact hx (e.map_target (hD hz))
  constructor
  · rintro ⟨hqN, hqM, hcr⟩
    by_cases hqs : q ∈ e.source
    · exact (PlanarAt.not_cross (exists_line_chart_of_resolution hε e hN hqN hqs) hcr).elim
    · have hqD := hnot q hqs
      obtain ⟨e', h1, h2, h3⟩ := hcr
      refine ⟨⟨(mem_resolution_iff_of_notMem e hK hN hout hqD).1 hqN, hqM,
        e'.restrOpen _ hclosed.isOpen_compl, ⟨h1, hqD⟩, h2, ?_⟩, ?_⟩
      · rw [image_inter_source_eq_iff]
        rintro y ⟨hy, hyD⟩
        exact (mem_resolution_iff_of_notMem e hK hN hout hyD).symm.trans
          ((image_inter_source_eq_iff e').1 h3 y hy)
      · rintro rfl
        exact hqs hp
  · rintro ⟨⟨hqK, hqM, hcr⟩, hqp⟩
    have hqs : q ∉ e.source := fun hqs =>
      (planarAt_line_of_cross e hK hqs hqK fun h0 =>
        hqp (e.injOn hqs hp (h0.trans hp0.symm))).not_cross hcr
    have hqN : q ∈ N := by
      have : q ∈ N \ e.source := hout.symm ▸ ⟨hqK, hqs⟩
      exact this.1
    obtain ⟨-, htr⟩ := mem_and_exists_chart_of_resolution (T := ℂ) e hD hM hK hN hout hqN
      (Or.inl hqs)
    obtain ⟨e', h1, h2, h3⟩ := hcr
    obtain ⟨e'', g1, g2, g3⟩ := htr e' _ h1 h3
    exact ⟨hqN, hqM, e'', g1, g2.trans h2, g3⟩

/-- On a Hausdorff space, the crossings of the first resolution of `K` at the crossing `p` are
the crossings of `K` other than `p`. -/
theorem IsResolution.isCrossing_left [T2Space S] {M K K₁ K₂ : Set S} {p : S}
    (h : IsResolution M K p K₁ K₂) (q : S) : IsCrossing M K₁ q ↔ IsCrossing M K q ∧ q ≠ p := by
  obtain ⟨e, hp, hp0, hD, hM, hKe, hK₁e, -, hout, -⟩ := h
  exact isCrossing_iff_of_smoothing one_ne_zero e hp hp0 hD hM hKe hK₁e hout q

/-- On a Hausdorff space, the crossings of the second resolution of `K` at the crossing `p` are
the crossings of `K` other than `p`. -/
theorem IsResolution.isCrossing_right [T2Space S] {M K K₁ K₂ : Set S} {p : S}
    (h : IsResolution M K p K₁ K₂) (q : S) : IsCrossing M K₂ q ↔ IsCrossing M K q ∧ q ≠ p := by
  obtain ⟨e, hp, hp0, hD, hM, hKe, -, hK₂e, -, hout⟩ := h
  exact isCrossing_iff_of_smoothing (neg_ne_zero.2 one_ne_zero) e hp hp0 hD hM hKe hK₂e hout q

/-- If the marked points form a closed set, every crossing `p` of `K` has a pair of
resolutions: a chart that carries `K` to the cross near `p` is rescaled until the closed square
lies in its target and misses the images of the marked points, and then the cross is replaced
by its two smoothings inside the chart. -/
theorem IsCrossing.exists_resolution {M K : Set S} {p : S} (hM : IsClosed M)
    (h : IsCrossing M K p) : ∃ K₁ K₂ : Set S, IsResolution M K p K₁ K₂ := by
  obtain ⟨-, hpM, e, hpe, hp0, hK⟩ := h
  -- the part of the chart that avoids the marked points
  have hV : IsOpen (e '' (e.source \ M)) :=
    e.isOpen_image_of_subset_source (e.open_source.sdiff hM) sdiff_subset
  have h0V : (0 : ℂ) ∈ e '' (e.source \ M) := ⟨p, ⟨hpe, hpM⟩, hp0⟩
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hV 0 h0V
  have hr : (0 : ℝ) < ρ / 2 := by positivity
  have hrc : ((ρ / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  -- a point of the square of size `ρ / 2` is the image of a point that is not marked
  have hsq : ∀ z : ℂ, |z.re| + |z.im| ≤ 1 →
      ((ρ / 2 : ℝ) : ℂ) * z ∈ e '' (e.source \ M) := by
    intro z hz
    refine hball ?_
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    have h1 : ‖z‖ ≤ 1 := (Complex.norm_le_abs_re_add_abs_im z).trans hz
    nlinarith
  -- the rescaled chart
  let φ : ℂ ≃ₜ ℂ := (Homeomorph.mulLeft₀ ((ρ / 2 : ℝ) : ℂ) hrc).symm
  have hφ : ∀ z : ℂ, ((ρ / 2 : ℝ) : ℂ) * φ z = z := fun z =>
    (Homeomorph.mulLeft₀ ((ρ / 2 : ℝ) : ℂ) hrc).apply_symm_apply z
  have hφcross : ∀ z : ℂ, φ z ∈ cross ↔ z ∈ cross := by
    intro z
    have hz : z = ((ρ / 2 : ℝ) : ℂ) * φ z := (hφ z).symm
    constructor
    · rintro (h1 | h1)
      · left
        rw [hz, Complex.re_ofReal_mul, h1, mul_zero]
      · right
        rw [hz, Complex.im_ofReal_mul, h1, mul_zero]
    · rintro (h1 | h1)
      · left
        rw [hz, Complex.re_ofReal_mul] at h1
        exact (mul_eq_zero.1 h1).resolve_left hr.ne'
      · right
        rw [hz, Complex.im_ofReal_mul] at h1
        exact (mul_eq_zero.1 h1).resolve_left hr.ne'
  let e' : OpenPartialHomeomorph S ℂ := e.transHomeomorph φ
  have hsource : e'.source = e.source := rfl
  have htarget : ∀ z : ℂ, z ∈ e'.target ↔ ((ρ / 2 : ℝ) : ℂ) * z ∈ e.target := fun z => Iff.rfl
  have hval : ∀ x : S, e' x = φ (e x) := fun x => rfl
  have hK' : ∀ x ∈ e'.source, (x ∈ K ↔ e' x ∈ cross) := by
    intro x hx
    rw [hval, hφcross]
    exact (image_inter_source_eq_iff e).1 hK x hx
  -- the resolutions
  have key : ∀ ε : ℝ, ∃ K₁ : Set S, e' '' (K₁ ∩ e'.source) = smoothing ε ∩ e'.target ∧
      K₁ \ e'.source = K \ e'.source := by
    intro ε
    refine ⟨(K \ e'.source) ∪ e'.symm '' (smoothing ε ∩ e'.target), ?_, ?_⟩
    · rw [image_inter_source_eq_iff]
      intro x hx
      constructor
      · rintro (⟨-, hx'⟩ | ⟨z, ⟨hz, hzt⟩, rfl⟩)
        · exact absurd hx hx'
        · rwa [e'.right_inv hzt]
      · intro hxs
        exact Or.inr ⟨e' x, ⟨hxs, e'.map_source hx⟩, e'.left_inv hx⟩
    · ext x
      constructor
      · rintro ⟨hx | ⟨z, ⟨-, hzt⟩, rfl⟩, hx'⟩
        · exact hx
        · exact absurd (e'.map_target hzt) hx'
      · exact fun hx => ⟨Or.inl hx, hx.2⟩
  obtain ⟨K₁, hK₁, hK₁'⟩ := key 1
  obtain ⟨K₂, hK₂, hK₂'⟩ := key (-1)
  refine ⟨K₁, K₂, e', hpe, ?_, ?_, ?_, (image_inter_source_eq_iff e').2 hK', hK₁, hK₂, hK₁', hK₂'⟩
  · rw [hval, hp0]
    have := hφ 0
    exact (mul_eq_zero.1 this).resolve_left hrc
  · intro z hz
    rw [htarget]
    obtain ⟨x, ⟨hx, -⟩, hxz⟩ := hsq z hz
    rw [← hxz]
    exact e.map_source hx
  · rintro x ⟨hx, hxM⟩
    by_contra hle
    obtain ⟨y, ⟨hy, hyM⟩, hyx⟩ := hsq (e' x) (not_lt.1 hle)
    rw [hval, hφ] at hyx
    exact hyM (e.injOn hy hx hyx ▸ hxM)

/-- On a Hausdorff space with a closed set of marked points, each crossing `p` of a curve
diagram `K` has a pair of resolutions that are curve diagrams and whose crossings are the
crossings of `K` other than `p`. -/
theorem IsCurveDiagram.exists_resolution [T2Space S] {M K : Set S} {p : S} (hM : IsClosed M)
    (hK : IsCurveDiagram M K) (hp : IsCrossing M K p) :
    ∃ K₁ K₂ : Set S, IsResolution M K p K₁ K₂ ∧ IsCurveDiagram M K₁ ∧ IsCurveDiagram M K₂ ∧
      (∀ q, IsCrossing M K₁ q ↔ IsCrossing M K q ∧ q ≠ p) ∧
      ∀ q, IsCrossing M K₂ q ↔ IsCrossing M K q ∧ q ≠ p := by
  obtain ⟨K₁, K₂, h⟩ := hp.exists_resolution hM
  exact ⟨K₁, K₂, h, h.isCurveDiagram_left hK, h.isCurveDiagram_right hK, h.isCrossing_left,
    h.isCrossing_right⟩

end MarkedSurface
