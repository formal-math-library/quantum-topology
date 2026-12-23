/-
The short horizontal prongs and the marked initial pieces of the vertical prongs.
-/
import Canon.Lemmas.StandardForms.CurveGraph.Prongs
import Canon.Lemmas.Surface.FlatCover.Quadrilateral
import Canon.Lemmas.Surface.FlatCover.Star

/-!
# The marked vertical pieces

The short set consists of the horizontal prongs up to length one.  A point of a vertical prong is
marked when the prong has not met the short set before it; the marked point in the short set is
the endpoint of the prong.  When there are finitely many prongs up to deck transformations, the
prongs avoid each other near the special points, the marked pieces have bounded length, and near
a value of a natural map the marked points lie on the vertical line through it.

* `StandardForms.CurveGraph.shortSet`, `marked`.
* `StandardForms.CurveGraph.exists_endpoint`, `exists_param_le`, `eventually_marked_vertical`,
  `eventually_marked_vert`, `finite_marked_inter`, `stretch_mem_marked`.
-/

open Complex Filter Topology Set
open Surface Surface.FlatCover

namespace StandardForms.CurveGraph

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X] {D : FlatCover G X}

/-- The points of horizontal prongs up to length one. -/
def shortSet (D : FlatCover G X) : Set X :=
  {x | ∃ h, IsHProng D h ∧ ∃ t ∈ Ioc (0 : ℝ) 1, h t = x}

/-- The points of vertical prongs before which the prong has not met the short set. -/
def marked (D : FlatCover G X) : Set X :=
  {x | ∃ v, IsVProng D v ∧ ∃ t : ℝ, 0 < t ∧ v t = x ∧ ∀ s ∈ Ioo 0 t, v s ∉ shortSet D}

/-- The short set is invariant. -/
theorem smul_mem_shortSet {γ : G} {x : X} : γ • x ∈ shortSet D ↔ x ∈ shortSet D := by
  suffices key : ∀ (γ : G) x, x ∈ shortSet D → γ • x ∈ shortSet D from
    ⟨fun h => by simpa using key γ⁻¹ _ h, key γ x⟩
  rintro γ x ⟨h, hh, t, ht, rfl⟩
  exact ⟨_, isHProng_smul hh γ, t, ht, rfl⟩

/-- The marked set is invariant. -/
theorem smul_mem_marked {γ : G} {x : X} : γ • x ∈ marked D ↔ x ∈ marked D := by
  suffices key : ∀ (γ : G) x, x ∈ marked D → γ • x ∈ marked D from
    ⟨fun h => by simpa using key γ⁻¹ _ h, key γ x⟩
  rintro γ x ⟨v, hv, t, ht, rfl, hs⟩
  exact ⟨_, isVProng_smul hv γ, t, ht, rfl, fun s hst => fun h => hs s hst (smul_mem_shortSet.1 h)⟩

variable [T2Space X]

/-- A point of a vertical prong is marked exactly when none before it is short. -/
theorem vprong_mem_marked (hns : D.rotate.NoSaddle) {v : ℝ → X} (hv : IsVProng D v) {t : ℝ}
    (ht : 0 < t) : v t ∈ marked D ↔ ∀ s ∈ Ioo 0 t, v s ∉ shortSet D := by
  refine ⟨?_, fun h => ⟨v, hv, t, ht, rfl, h⟩⟩
  rintro ⟨v', hv', t', ht', e, h⟩ s hs
  obtain ⟨rfl, heq⟩ := vprong_eqOn_of_meet hns hv' hv ht' ht e
  rw [← heq hs.1]
  exact h s hs

/-- **A horizontal segment keeps away from the small stars.** -/
theorem exists_outsideStars_hseg {g : ℝ → X} {a b : ℝ} (hg : D.IsHSeg g (Icc a b)) :
    ∃ s ∈ Ioc 0 D.radius, ∀ t ∈ Icc a b, D.OutsideStars s (g t) := by
  rcases lt_or_ge b a with hab | hab
  · exact ⟨D.radius, ⟨D.radius_pos, le_rfl⟩, fun t ht => absurd (ht.1.trans ht.2) hab.not_ge⟩
  obtain ⟨δ, hδ, F, hF, hFg⟩ := hg.exists_strip hab
  refine ⟨min δ D.radius, ⟨lt_min hδ D.radius_pos, min_le_right _ _⟩, fun t ht => ?_⟩
  rw [← hFg t ht]
  refine outsideStars_of_isNatural (hF.mono fun z hz => ?_) hδ (min_le_left _ _) (min_le_right _ _)
  rw [Metric.mem_ball, Complex.dist_eq] at hz
  have h1 := abs_lt.1 ((abs_re_le_norm _).trans_lt hz)
  have h2 := (abs_im_le_norm _).trans_lt hz
  simp only [sub_re, ofReal_re, sub_im, ofReal_im, sub_zero] at h1 h2
  exact ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, h2⟩

/-- A compact set of regular points meets finitely many prongs up to a given length, if there are
finitely many orbits of prongs. -/
theorem exists_finite_prongs (hns : D.NoSaddle) {κ : Type*} [Finite κ] {r : κ → ℝ → X}
    (hr : IsProngBasis D r) {K : Set X} (hK : IsCompact K) {s : ℝ} (hs : 0 < s)
    (hKs : ∀ x ∈ K, D.OutsideStars s x) (R : ℝ) :
    {p : κ × G | ∃ t ∈ Ioc 0 R, p.2 • r p.1 t ∈ K}.Finite := by
  set ρ := min s D.radius / 2
  have hρ : 0 < ρ := half_pos (lt_min hs D.radius_pos)
  have h1 : ∀ i γ, ∀ t ∈ Ioc 0 R, γ • r i t ∈ K → ρ ≤ t := fun i γ t ht hm => by
    by_contra! hlt
    have h' : IsHProng D fun t => γ • r i t := isHProng_smul (hr.1 i) γ
    obtain ⟨q, j, hq⟩ := hprong_eqOn_quarter hns h'
    have hts : t < min s D.radius := hlt.trans (half_lt_self (lt_min hs D.radius_pos))
    refine (hKs _ hm).2 q (2 * j) t (ofReal_mem_quarterDisc ⟨ht.1, hts.trans_le (min_le_left _ _)⟩)
      (hq t ⟨ht.1, hts.trans_le (min_le_right _ _)⟩).symm
  have hC : ∀ i, IsCompact (r i '' Icc ρ R) := fun i =>
    isCompact_Icc.image_of_continuousOn
      ((hr.1 i).1.continuousOn.mono fun t ht => hρ.trans_le ht.1)
  refine ((Set.finite_iUnion fun i => (D.finite_smul_inter _ ((hC i).union hK)).image
    (Prod.mk i)).subset ?_)
  rintro ⟨i, γ⟩ ⟨t, ht, hm⟩
  refine mem_iUnion.2 ⟨i, γ, ⟨_, ⟨r i t, Or.inl ?_, rfl⟩, Or.inr hm⟩, rfl⟩
  exact mem_image_of_mem _ ⟨h1 i γ t ht hm, ht.2⟩

omit [T2Space X] in
/-- A prong and its representative have the same points. -/
theorem exists_rep {κ : Type*} {r : κ → ℝ → X} (hr : IsProngBasis D r) {h : ℝ → X}
    (hh : IsHProng D h) : ∃ p : κ × G, ∀ t : ℝ, 0 < t → h t = p.2 • r p.1 t :=
  let ⟨i, γ, he⟩ := hr.2.1 h hh
  ⟨(i, γ), fun _ ht => he ht⟩

/-- **The prongs keep away from each other near the special points.** -/
theorem exists_short_disjoint_start (P : D.IsIrreducible) {κ : Type*} [Finite κ] {r : κ → ℝ → X}
    (hr : IsProngBasis D r) :
    ∃ η > 0, ∀ v, IsVProng D v → ∀ t ∈ Ioo 0 η, v t ∉ shortSet D := by
  classical
  have := Fintype.ofFinite κ
  choose s hs hout using fun i => exists_outsideStars_hseg ((hr.1 i).1.mono (s' := Icc
    (D.radius / 2) (max 1 (D.radius / 2))) fun t ht => (half_pos D.radius_pos).trans_le ht.1)
  set S := insert (D.radius / 2) (Finset.univ.image s)
  refine ⟨S.min' (Finset.insert_nonempty _ _), ?_, fun v hv t ht => ?_⟩
  · rw [gt_iff_lt, Finset.lt_min'_iff]
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact half_pos D.radius_pos
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      exact (hs i).1
  rintro ⟨h, hh, u, hu, e⟩
  obtain ⟨⟨i, γ⟩, hγ⟩ := exists_rep hr hh
  obtain ⟨q, j, hq⟩ := vprong_eqOn_quarter P.noSaddle_rotate hv
  have htS := fun x (hx : x ∈ S) => ht.2.trans_le (S.min'_le x hx)
  have htr : t < D.radius := (htS _ (Finset.mem_insert_self _ _)).trans
    (half_lt_self D.radius_pos)
  have htd : (t : ℂ) ∈ quarterDisc D.radius := ofReal_mem_quarterDisc ⟨ht.1, htr⟩
  rcases lt_or_ge u (D.radius / 2) with hlt | hge
  · obtain ⟨q', j', hq'⟩ := hprong_eqOn_quarter P.noSaddle hh
    have hur : u < D.radius := hlt.trans (half_lt_self D.radius_pos)
    rw [hq' u ⟨hu.1, hur⟩, hq t ⟨ht.1, htr⟩] at e
    obtain ⟨-, -, hdvd⟩ := D.quarter_injective _ _ _ _ _ _
      (ofReal_mem_quarterDisc ⟨hu.1, hur⟩) htd (by simpa using hu.1) (by simpa using ht.1) e
    obtain ⟨m, hm⟩ := D.even_period q'
    obtain ⟨k, hk⟩ := hdvd
    rw [hm] at hk
    push_cast at hk
    have : (2 : ℤ) ∣ 1 := ⟨(m : ℤ) * k - (j - j'), by linear_combination hk⟩
    omega
  · rw [hγ u hu.1] at e
    have h1 := (hout i u ⟨hge, hu.2.trans (le_max_left _ _)⟩).smul (hs i).2 γ
    rw [e] at h1
    exact h1.2 q (2 * j + 1) t (ofReal_mem_quarterDisc
      ⟨ht.1, htS _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem s (Finset.mem_univ i)))⟩)
      (hq t ⟨ht.1, htr⟩).symm

variable [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]

/-- A compact piece of a vertical segment meets finitely many points of horizontal prongs up to
a given length. -/
theorem finite_prong_inter (P : D.IsIrreducible) {κ : Type*} [Finite κ] {r : κ → ℝ → X}
    (hr : IsProngBasis D r) {g : ℝ → X} {a b : ℝ} (hg : D.IsVSeg g (Icc a b)) (R : ℝ) :
    {u ∈ Icc a b | ∃ h, IsHProng D h ∧ ∃ t ∈ Ioc 0 R, h t = g u}.Finite := by
  obtain ⟨s, hs, hout⟩ := exists_outsideStars_hseg (D := D.rotate)
    (isHSeg_rotate_iff_isVSeg.2 hg)
  have hfin := exists_finite_prongs P.noSaddle hr
    (isCompact_Icc.image_of_continuousOn hg.continuousOn) hs.1
    (forall_mem_image.2 fun u hu => outsideStars_rotate.1 (hout u hu)) R
  have hsing : ∀ p : κ × G,
      {u ∈ Icc a b | ∃ t ∈ Ioc 0 R, p.2 • r p.1 t = g u}.Subsingleton := by
    rintro p u ⟨hu, t, ht, e⟩ u' ⟨hu', t', ht', e'⟩
    exact (meet_unique P ordConnected_Ioi ordConnected_Icc (isHProng_smul (hr.1 p.1) p.2).1 hg
      (show t ∈ Ioi (0 : ℝ) from ht.1) ht'.1 hu hu' e e').2
  refine ((hfin.biUnion fun p _ => (hsing p).finite).subset ?_)
  rintro u ⟨hu, h, hh, t, ht, e⟩
  obtain ⟨p, hp⟩ := exists_rep hr hh
  rw [hp t ht.1] at e
  exact mem_biUnion ⟨t, ht, e ▸ mem_image_of_mem g hu⟩ ⟨hu, t, ht, e⟩

/-- A compact piece of a vertical segment meets the short set in finitely many points. -/
theorem finite_short_inter (P : D.IsIrreducible) {κ : Type*} [Finite κ] {r : κ → ℝ → X}
    (hr : IsProngBasis D r) {g : ℝ → X} {a b : ℝ} (hg : D.IsVSeg g (Icc a b)) :
    {u ∈ Icc a b | g u ∈ shortSet D}.Finite :=
  (finite_prong_inter P hr hg 1).subset fun _ hu => hu

omit [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] in
/-- **Every vertical prong soon meets the short set.** -/
theorem exists_short_le (P : D.IsIrreducible) [Nonempty D.Special] :
    ∃ R > 0, ∀ v, IsVProng D v → ∃ t ∈ Ioc 0 R, v t ∈ shortSet D := by
  obtain ⟨q⟩ := ‹Nonempty D.Special›
  obtain ⟨p, hp, hpq⟩ := exists_prong P.noSaddle q 0
  have hp' : IsHProng D p := ⟨hp, q, 0, by
    filter_upwards [Ioo_mem_nhdsGT D.radius_pos] with t ht using hpq t ht⟩
  obtain ⟨H, hH, hmin⟩ := P.isMinimal_rotate (1 / 2) (by norm_num)
  refine ⟨H + 1, by linarith, fun v hv => ?_⟩
  obtain ⟨γ, s, hs, t, ht, e⟩ := hmin (fun s => v (s + 1)) (fun t => p (t + 1 / 4))
    ((isVProng_iff_rotate.1 hv).1.comp_add_const 1 fun s hs => show 0 < s + 1 by linarith [hs.1])
    (isVSeg_rotate.2 (hp.comp_add_const _ fun t ht => show 0 < t + 1 / 4 by linarith [ht.1]))
  exact ⟨s + 1, ⟨by linarith [hs.1], by linarith [hs.2]⟩, _, isHProng_smul hp' γ, t + 1 / 4,
    ⟨by linarith [ht.1], by linarith [ht.2]⟩, e.symm⟩

omit [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] in
/-- **The marked pieces have bounded length.** -/
theorem exists_param_le (P : D.IsIrreducible) [Nonempty D.Special] :
    ∃ R > 0, ∀ v, IsVProng D v → ∀ t > 0, v t ∈ marked D → t ≤ R := by
  obtain ⟨R, hR, h⟩ := exists_short_le P
  refine ⟨R, hR, fun v hv t ht hm => le_of_not_gt fun hlt => ?_⟩
  obtain ⟨s, hs, hss⟩ := h v hv
  exact (vprong_mem_marked P.noSaddle_rotate hv ht).1 hm s ⟨hs.1, hs.2.trans_lt hlt⟩ hss

/-- **The endpoint**: the first point of a vertical prong in the short set. -/
theorem exists_endpoint (P : D.IsIrreducible) [Nonempty D.Special] {κ : Type*} [Finite κ]
    {r : κ → ℝ → X} (hr : IsProngBasis D r) {v : ℝ → X} (hv : IsVProng D v) :
    ∃ e > 0, v e ∈ shortSet D ∧ v e ∈ marked D ∧ ∀ s ∈ Ioo 0 e, v s ∉ shortSet D := by
  obtain ⟨η, hη, hstart⟩ := exists_short_disjoint_start P hr
  obtain ⟨R, -, hR⟩ := exists_short_le P
  obtain ⟨t, ht, hts⟩ := hR v hv
  set S := {u ∈ Icc η R | v u ∈ shortSet D}
  have hS : S.Finite := finite_short_inter P hr (hv.1.mono fun u hu => hη.trans_le hu.1)
  have htS : t ∈ S := ⟨⟨not_lt.1 fun h => hstart v hv t ⟨ht.1, h⟩ hts, ht.2⟩, hts⟩
  obtain ⟨e, heS, hmin⟩ := exists_min_image S id hS ⟨t, htS⟩
  have hfirst : ∀ s ∈ Ioo 0 e, v s ∉ shortSet D := fun s hs hss =>
    (hmin s ⟨⟨not_lt.1 fun h => hstart v hv s ⟨hs.1, h⟩ hss, hs.2.le.trans heS.1.2⟩, hss⟩).not_gt
      hs.2
  have he : 0 < e := hη.trans_le heS.1.1
  exact ⟨e, he, heS.2, (vprong_mem_marked P.noSaddle_rotate hv he).2 hfirst, hfirst⟩

/-- **A horizontal segment meets finitely many marked points.** -/
theorem finite_marked_inter (P : D.IsIrreducible) [Nonempty D.Special] {κ : Type*} [Finite κ]
    {w : κ → ℝ → X} (hw : IsProngBasis D.rotate w) {g : ℝ → X} {a b : ℝ}
    (hg : D.IsHSeg g (Icc a b)) : {u ∈ Icc a b | g u ∈ marked D}.Finite := by
  obtain ⟨R, -, hR⟩ := exists_param_le P
  refine (finite_prong_inter P.rotate hw (isVSeg_rotate.2 hg) R).subset ?_
  rintro u ⟨hu, v, hv, t, ht, e, hs⟩
  exact ⟨hu, v, isVProng_iff_rotate.1 hv, t, ⟨ht, hR v hv t ht ⟨v, hv, t, ht, rfl, hs⟩⟩, e⟩

omit [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] in
/-- **Near a value of a natural map the marked points lie on its vertical line**, and the value is
marked if they come near. -/
theorem eventually_marked_vertical (P : D.IsIrreducible) [Nonempty D.Special] {κ : Type*}
    [Finite κ] {w : κ → ℝ → X} (hw : IsProngBasis D.rotate w) {F : ℂ → X} {U : Set ℂ}
    (hU : IsOpen U) (hF : IsNatural D.charts F U) {z : ℂ} (hz : z ∈ U) :
    ∀ᶠ u in 𝓝 z, F u ∈ marked D → u.re = z.re ∧ F z ∈ marked D := by
  obtain ⟨R, -, hR⟩ := exists_param_le P
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU z hz
  set K := F '' Metric.closedBall z (ε / 4)
  have hsub : ∀ u ∈ Metric.closedBall z (ε / 4), Metric.ball u (ε / 2) ⊆ U := fun u hu =>
    (Metric.ball_subset_ball' (by linarith [Metric.mem_closedBall.1 hu])).trans hεU
  have hK : IsCompact K := (isCompact_closedBall _ _).image_of_continuousOn
    (hF.continuousOn.mono fun u hu => hsub u hu (Metric.mem_ball_self (half_pos hε)))
  have hKs : ∀ x ∈ K, D.rotate.OutsideStars (min (ε / 2) D.radius) x :=
    forall_mem_image.2 fun u hu => outsideStars_rotate.2 (outsideStars_of_isNatural
      (hF.mono (hsub u hu)) (half_pos hε) (min_le_left _ _) (min_le_right _ _))
  have hfin := exists_finite_prongs P.noSaddle_rotate hw hK (lt_min (half_pos hε) D.radius_pos)
    hKs R
  suffices key : ∀ p : κ × G, ∀ᶠ u in 𝓝 z, ∀ t ∈ Ioc 0 R, p.2 • w p.1 t = F u →
      (∀ s ∈ Ioo 0 t, p.2 • w p.1 s ∉ shortSet D) → u.re = z.re ∧ F z ∈ marked D by
    filter_upwards [(eventually_all_finite hfin).2 fun p _ => key p,
      Metric.closedBall_mem_nhds z (show (0 : ℝ) < ε / 4 by positivity)] with u hu huK hm
    obtain ⟨v, hv, t, ht, e, hs⟩ := hm
    have htR : t ≤ R := hR v hv t ht ⟨v, hv, t, ht, rfl, hs⟩
    obtain ⟨p, hp⟩ := exists_rep hw (isVProng_iff_rotate.1 hv)
    rw [hp t ht] at e
    refine hu p ⟨t, ⟨ht, htR⟩, e ▸ mem_image_of_mem F huK⟩ t ⟨ht, htR⟩ e fun s hst => ?_
    rw [← hp s hst.1]
    exact hs s hst
  intro p
  set v := fun t => p.2 • w p.1 t
  have hv : IsVProng D v := isVProng_iff_rotate.2 (isHProng_smul (hw.1 p.1) p.2)
  -- the points of one prong near the value
  obtain ⟨q, j, hq⟩ := vprong_eqOn_quarter P.noSaddle_rotate hv
  set s₀ := min (ε / 2) D.radius
  have hs₀ : 0 < s₀ := lt_min (half_pos hε) D.radius_pos
  have hlow : ∀ u ∈ Metric.closedBall z (ε / 4), ∀ t, 0 < t → v t = F u → s₀ / 2 ≤ t :=
    fun u hu t ht e => by
      by_contra! hlt
      exact (outsideStars_rotate.1 (hKs _ (mem_image_of_mem F hu))).2 q (2 * j + 1) t
        (ofReal_mem_quarterDisc ⟨ht, hlt.trans (half_lt_self hs₀)⟩)
        ((hq t ⟨ht, (hlt.trans (half_lt_self hs₀)).trans_le (min_le_right _ _)⟩).symm.trans e)
  have hseg : D.IsVSeg v (Icc (s₀ / 2) R) := hv.1.mono fun t ht => (half_pos hs₀).trans_le ht.1
  have hloc : ∀ t₀ ∈ Icc (s₀ / 2) R, ∀ᶠ x : ℂ × ℝ in 𝓝 z ×ˢ 𝓝[Icc (s₀ / 2) R] t₀,
      v x.2 = F x.1 → (∀ s ∈ Ioo 0 x.2, v s ∉ shortSet D) →
        x.1.re = z.re ∧ F z ∈ marked D := fun t₀ ht₀ => by
    by_cases he : v t₀ = F z
    · obtain ⟨ch, hch, σ, c, hsrc, hev⟩ := hF.eventually_nhds hU hz
      obtain ⟨σ', d, hev'⟩ := D.exists_reading hseg (mem_image_of_mem _ ht₀) hch
        (show v ((t₀ : ℂ) * I).im ∈ ch.source by simpa [he] using hsrc)
      rw [nhdsWithin_imaginary, eventually_map] at hev'
      simp only [mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero] at hev'
      have h0 : ((σ : ℤ) : ℂ) * z + c = ((σ' : ℤ) : ℂ) * (t₀ * I) + d := by
        rw [← hev.self_of_nhds.2, ← (hev'.self_of_nhdsWithin ht₀).2, he]
      have hlast : ∀ᶠ t in 𝓝[Icc (s₀ / 2) R] t₀,
          (∀ s ∈ Ioo 0 t, v s ∉ shortSet D) → F z ∈ marked D := by
        by_cases hm : F z ∈ marked D
        · exact Eventually.of_forall fun _ _ => hm
        · obtain ⟨s, hs, hss⟩ : ∃ s ∈ Ioo 0 t₀, v s ∈ shortSet D := by
            by_contra! h
            exact hm ⟨v, hv, t₀, (half_pos hs₀).trans_le ht₀.1, he, h⟩
          filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hs.2)] with t (ht : s < t) h
          exact absurd hss (h s ⟨hs.1, ht⟩)
      filter_upwards [hev.prod_inl _, hev'.prod_inr _, hlast.prod_inr _] with x h1 h2 h3 e hs
      refine ⟨?_, h3 hs⟩
      have h4 : ((σ : ℤ) : ℂ) * x.1 + c = ((σ' : ℤ) : ℂ) * (x.2 * I) + d := by
        rw [← h1.2, ← h2.2, e]
      have h5 := congrArg re (show ((σ : ℤ) : ℂ) * (x.1 - z) =
        ((σ' : ℤ) : ℂ) * ((x.2 - t₀ : ℝ) * I) by push_cast; linear_combination h4 - h0)
      simp at h5
      linarith
    · obtain ⟨A, B, hA, hB, hzA, htB, hd⟩ := t2_separation (Ne.symm he)
      filter_upwards [((hF.continuousOn.continuousAt (hU.mem_nhds hz)).eventually
          (hA.mem_nhds hzA)).prod_inl _,
        ((hseg.continuousOn t₀ ht₀).eventually (hB.mem_nhds htB)).prod_inr _] with x h1 h2 e
      exact absurd (e ▸ h2) (disjoint_left.1 hd h1)
  have hcpt := isCompact_Icc.induction_on (s := Icc (s₀ / 2) R)
    (p := fun T => ∀ᶠ u in 𝓝 z, ∀ t ∈ T, v t = F u → (∀ s ∈ Ioo 0 t, v s ∉ shortSet D) →
      u.re = z.re ∧ F z ∈ marked D)
    (Eventually.of_forall fun _ _ h => h.elim)
    (fun A B hAB hB => hB.mono fun u hu t ht => hu t (hAB ht))
    (fun A B hA hB => (hA.and hB).mono fun u hu t ht => ht.elim (hu.1 t) (hu.2 t))
    fun t₀ ht₀ => by
      obtain ⟨A, hA, B, hB, hAB⟩ := mem_prod_iff.1 (hloc t₀ ht₀)
      exact ⟨B, hB, mem_of_superset hA fun u hu t ht => hAB (show (u, t) ∈ A ×ˢ B from ⟨hu, ht⟩)⟩
  filter_upwards [hcpt, Metric.closedBall_mem_nhds z (show (0 : ℝ) < ε / 4 by positivity)]
    with u hu huK t ht e
  exact hu t ⟨hlow u huK t ht.1 e, ht.2⟩ e

/-- **Near a marked point off the short set its vertical line is marked and off the short set.** -/
theorem eventually_marked_vert (P : D.IsIrreducible) [Nonempty D.Special] {κ : Type*} [Finite κ]
    {r : κ → ℝ → X} (hr : IsProngBasis D r) {F : ℂ → X} {U : Set ℂ} (hU : IsOpen U)
    (hF : IsNatural D.charts F U) {z : ℂ} (hz : z ∈ U) (hm : F z ∈ marked D)
    (hnot : F z ∉ shortSet D) :
    ∀ᶠ y : ℝ in 𝓝 0, F (z + y * I) ∈ marked D ∧ F (z + y * I) ∉ shortSet D := by
  obtain ⟨v, hv, t, ht, e, hfirst⟩ := hm
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU z hz
  have hg : D.IsVSeg (fun y : ℝ => F (z + y * I)) (Ioo (-ε) ε) := by
    refine ((isVSeg_comp hF 1 z (s := Ioo (-ε) ε) fun y hy => hεU ?_)).congr fun y _ => ?_
    · simpa [Complex.dist_eq, abs_lt] using hy
    · simp [add_comm]
  obtain ⟨σ, hσ⟩ := vprong_reparam hv hg isPreconnected_Ioo
    (t₀ := 0) ⟨neg_lt_zero.2 hε, hε⟩ ht (by simpa using e.symm)
  -- no short point within some distance of the parameter
  have hfin : {u ∈ Icc (t / 2) (2 * t) | v u ∈ shortSet D}.Finite :=
    finite_short_inter P hr (hv.1.mono fun u hu => (half_pos ht).trans_le hu.1)
  have hev : ∀ᶠ u in 𝓝 t, 0 < u ∧ (v u ∉ shortSet D) ∧ ∀ s ∈ Ioo 0 u, v s ∉ shortSet D := by
    have h1 : ∀ᶠ u in 𝓝 t, ∀ s ∈ {u ∈ Icc (t / 2) (2 * t) | v u ∈ shortSet D}, u < s ∨ s < u := by
      refine (eventually_all_finite hfin).2 fun s hs => ?_
      have hst : t ≠ s := fun h => hnot (e ▸ h ▸ hs.2)
      exact (eventually_ne_nhds hst).mono fun u hu => lt_or_gt_of_ne hu
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 h1
    filter_upwards [Metric.ball_mem_nhds t (lt_min hδ (half_pos ht))] with u hu
    rw [Metric.mem_ball, Real.dist_eq, lt_min_iff] at hu
    have hu2 := abs_lt.1 hu.2
    have hno : ∀ s, t ≤ s → s ≤ max t u → v s ∉ shortSet D := fun s hs1 hs2 hss => by
      have hdist : dist s t < δ := by
        rw [Real.dist_eq, abs_of_nonneg (by linarith)]
        rcases max_cases t u with ⟨h, -⟩ | ⟨h, -⟩ <;>
          linarith [le_abs_self (u - t), hu.1, h ▸ hs2]
      rcases hball hdist s ⟨⟨by linarith, by
        rcases max_cases t u with ⟨h, -⟩ | ⟨h, -⟩ <;> linarith [h ▸ hs2]⟩, hss⟩ with h | h <;>
        exact lt_irrefl _ h
    refine ⟨by linarith, fun hus => ?_, fun s hs => ?_⟩
    · rcases le_total t u with h | h
      · exact hno u h (le_max_right _ _) hus
      · rcases h.eq_or_lt with rfl | h'
        · exact hnot (e ▸ hus)
        · exact hfirst u ⟨by linarith, h'⟩ hus
    · rcases lt_or_ge s t with h | h
      · exact hfirst s ⟨hs.1, h⟩
      · exact hno s h (hs.2.le.trans (le_max_right _ _))
  have hlim : Tendsto (fun y : ℝ => ((σ : ℤ) : ℝ) * (y - 0) + t) (𝓝 0) (𝓝 t) :=
    Continuous.tendsto' (by fun_prop) 0 t (by simp)
  filter_upwards [hlim.eventually hev, Ioo_mem_nhds (neg_lt_zero.2 hε) hε] with y ⟨h0, h1, h2⟩ hy
  rw [(hσ y hy).2]
  exact ⟨⟨v, hv, _, h0, rfl, h2⟩, h1⟩

omit [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] in
/-- A stretch map carries marked points to marked points. -/
theorem stretch_mem_marked {Φ : X ≃ₜ X} {θ : G ≃* G} {c : ℝ} (hc : 1 ≤ c)
    (hΦ : D.IsStretch Φ θ c) (hΦ' : D.IsStretch Φ.symm θ.symm c⁻¹) {x : X}
    (hx : x ∈ marked D) : Φ x ∈ marked D := by
  have hc0 : 0 < c := one_pos.trans_le hc
  obtain ⟨v, hv, t, ht, rfl, hfirst⟩ := hx
  refine ⟨_, isVProng_stretch hc0 hΦ hΦ' hv, t / c, div_pos ht hc0, by
    simp [hc0.ne'], ?_⟩
  rintro s hs ⟨h, hh, u, hu, e⟩
  refine hfirst (s * c) ⟨mul_pos hs.1 hc0, by simpa [lt_div_iff₀ hc0] using hs.2⟩ ⟨_,
    isHProng_stretch (inv_pos.2 hc0) hΦ' (by simpa using hΦ) hh, u / c,
    ⟨div_pos hu.1 hc0, ((div_le_one hc0).2 (hu.2.trans hc))⟩, ?_⟩
  simp [hc0.ne', e]

omit [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] in
/-- A complete horizontal leaf misses the short set. -/
theorem notMem_shortSet_of_leaf {l : ℝ → X} (hl : D.IsHSeg l univ) (t : ℝ) :
    l t ∉ shortSet D := fun ⟨_, hh, _, hu, e⟩ =>
  hprong_notMem_range hh hl hu.1 (e ▸ mem_range_self t)

end StandardForms.CurveGraph
