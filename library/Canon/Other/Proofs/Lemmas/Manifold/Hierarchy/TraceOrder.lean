import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.TriangleCoords
import Canon.Other.Proofs.Lemmas.Topology.Plane.DiscArcCrossing
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Disjoint arcs across a triangle do not interleave their ends

An arc across a triangle separates the part of the boundary between its ends from the rest: a path
in the triangle from one part to the other meets it. The ends are on two sides.

## Main results

* `Canon.exists_meet_of_separated`: ends on two sides.
-/

open Set Metric Complex
open scoped Real

namespace Canon

/-- The standard triangle, moved to have its centre at `0`. -/
private def centred (q : ℝ × ℝ) : ℂ := ⟨3 * q.1 - 1, 3 * q.2 - 1⟩

/-- The size of a point measured by the centred triangle. -/
private noncomputable def size (z : ℂ) : ℝ := max (max (-z.re) (-z.im)) (z.re + z.im)

/-- The radial map of the centred triangle onto the disc. -/
private noncomputable def toDisc (q : ℝ × ℝ) : ℂ :=
  (size (centred q) / ‖centred q‖) • centred q

private lemma size_pos {z : ℂ} (hz : z ≠ 0) : 0 < size z := by
  by_contra! h
  simp only [size, max_le_iff] at h
  exact hz (Complex.ext (by simp; linarith) (by simp; linarith))

private lemma norm_toDisc (q : ℝ × ℝ) : ‖toDisc q‖ = size (centred q) := by
  rcases eq_or_ne (centred q) 0 with h | h
  · simp [toDisc, h, size]
  · rw [toDisc, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos (size_pos h) (norm_pos_iff.2 h)),
      div_mul_cancel₀ _ (norm_ne_zero_iff.2 h)]

private lemma continuous_toDisc : Continuous toDisc := by
  have hc : Continuous centred := by
    have : centred = fun q : ℝ × ℝ =>
        ((3 * q.1 - 1 : ℝ) : ℂ) + ((3 * q.2 - 1 : ℝ) : ℂ) * I := by
      funext q
      apply Complex.ext <;> simp [centred]
    rw [this]
    fun_prop
  refine continuous_iff_continuousAt.2 fun q => ?_
  have hs : Continuous fun q => size (centred q) := by
    unfold size
    fun_prop
  rcases eq_or_ne (centred q) 0 with h | h
  · have h0 : toDisc q = 0 := by simp [toDisc, h]
    rw [ContinuousAt, h0, tendsto_zero_iff_norm_tendsto_zero]
    simpa [norm_toDisc, h, size] using hs.tendsto q
  · exact ((hs.continuousAt.div hc.norm.continuousAt (norm_ne_zero_iff.2 h)).smul hc.continuousAt)

private lemma toDisc_injective : Function.Injective toDisc := by
  intro p q h
  have hn : size (centred p) = size (centred q) := by rw [← norm_toDisc, h, norm_toDisc]
  have hcen : centred p = centred q := by
    rcases eq_or_ne (centred p) 0 with hp | hp
    · by_contra hne
      refine (size_pos (z := centred q) fun e => hne (hp.trans e.symm)).ne ?_
      rw [← hn, hp]
      simp [size]
    · have hq : centred q ≠ 0 := fun e => (size_pos hp).ne' (by rw [hn, e]; simp [size])
      set k := ‖centred p‖ / ‖centred q‖ with hk
      have hk0 : 0 < k := div_pos (norm_pos_iff.2 hp) (norm_pos_iff.2 hq)
      have e : centred p = k • centred q := by
        rw [toDisc, toDisc, hn] at h
        have hs := (hn ▸ size_pos hp : 0 < size (centred q))
        calc centred p
            = (‖centred p‖ / size (centred q)) •
              ((size (centred q) / ‖centred p‖) • centred p) := by
              rw [smul_smul, div_mul_div_comm, mul_comm, div_self
                (mul_ne_zero hs.ne' (norm_ne_zero_iff.2 hp)), one_smul]
          _ = k • centred q := by
              rw [h, smul_smul, hk]
              congr 1
              field_simp
      have hsize : size (centred p) = k * size (centred q) := by
        rw [e]
        simp only [size, Complex.smul_re, Complex.smul_im, smul_eq_mul,
          mul_max_of_nonneg _ _ hk0.le, mul_neg, mul_add]
      have hk1 : k = 1 := by
        rw [hn] at hsize
        exact mul_right_cancel₀ (hn ▸ size_pos hp).ne' (hsize.symm.trans (one_mul _).symm)
      rw [e, hk1, one_smul]
  simp only [centred, Complex.mk.injEq] at hcen
  exact Prod.ext (by linarith [hcen.1]) (by linarith [hcen.2])

private lemma size_centred_le {q : ℝ × ℝ} (hq : q ∈ stdCorner) : size (centred q) ≤ 1 := by
  obtain ⟨h1, h2, h3⟩ := hq
  simp only [size, centred, max_le_iff]
  exact ⟨⟨by linarith, by linarith⟩, by linarith⟩

private lemma size_centred_eq_one {q : ℝ × ℝ} (hq : q ∈ stdCorner) :
    size (centred q) = 1 ↔ q.1 = 0 ∨ q.2 = 0 ∨ q.1 + q.2 = 1 := by
  obtain ⟨h1, h2, h3⟩ := hq
  constructor
  · intro h
    by_contra! hne
    refine h.not_lt ?_
    have := hne.2.2.lt_of_le h3
    simp only [size, centred, max_lt_iff]
    exact ⟨⟨by linarith [hne.1.symm.lt_of_le h1], by linarith [hne.2.1.symm.lt_of_le h2]⟩,
      by linarith⟩
  · intro h
    refine le_antisymm (size_centred_le ⟨h1, h2, h3⟩) ?_
    simp only [size, centred, le_max_iff]
    rcases h with h | h | h
    · exact Or.inl (Or.inl (by linarith))
    · exact Or.inl (Or.inr (by linarith))
    · exact Or.inr (by linarith)

/-- The two sides at the corner `(1, 0)`, run through once. -/
private def cornerPath (t : ℝ) : ℝ × ℝ := (min t (2 - t), max 0 (t - 1))

private lemma cornerPath_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2) :
    cornerPath t ∈ stdCorner ∧
      ((cornerPath t).2 = 0 ∨ (cornerPath t).1 + (cornerPath t).2 = 1) := by
  obtain ⟨h0, h2⟩ := ht
  rcases le_total t 1 with h | h
  · simp only [cornerPath, min_eq_left (show t ≤ 2 - t by linarith),
      max_eq_left (show t - 1 ≤ 0 by linarith)]
    exact ⟨⟨h0, le_rfl, by linarith⟩, by simp⟩
  · simp only [cornerPath, min_eq_right (show 2 - t ≤ t by linarith),
      max_eq_right (show 0 ≤ t - 1 by linarith)]
    exact ⟨⟨by linarith, by linarith, by linarith⟩, Or.inr (by ring)⟩

private lemma cornerPath_injOn : InjOn cornerPath (Icc 0 2) := by
  intro s _ t _ h
  simp only [cornerPath, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  rcases le_total s 1 with hs | hs <;> rcases le_total t 1 with ht | ht
  all_goals
    first
      | rw [min_eq_left (show s ≤ 2 - s by linarith)] at h1
      | rw [min_eq_right (show 2 - s ≤ s by linarith)] at h1
    first
      | rw [min_eq_left (show t ≤ 2 - t by linarith)] at h1
      | rw [min_eq_right (show 2 - t ≤ t by linarith)] at h1
    first
      | rw [max_eq_left (show s - 1 ≤ 0 by linarith)] at h2
      | rw [max_eq_right (show 0 ≤ s - 1 by linarith)] at h2
    first
      | rw [max_eq_left (show t - 1 ≤ 0 by linarith)] at h2
      | rw [max_eq_right (show 0 ≤ t - 1 by linarith)] at h2
    linarith

/-- The angle of a point of the two sides, increasing along them. -/
private lemma strictMonoOn_angle :
    ContinuousOn (fun t => arg (toDisc (cornerPath t))) (Icc 0 2) ∧
      StrictMonoOn (fun t => arg (toDisc (cornerPath t))) (Icc 0 2) := by
  have hc : Continuous cornerPath := by unfold cornerPath; fun_prop
  have hscale : ∀ t ∈ Icc (0 : ℝ) 2, ∃ k > 0,
      (toDisc (cornerPath t)).re = k * (3 * (cornerPath t).1 - 1) ∧
      (toDisc (cornerPath t)).im = k * (3 * (cornerPath t).2 - 1) := by
    intro t ht
    obtain ⟨hm, hb⟩ := cornerPath_mem ht
    have h1 : size (centred (cornerPath t)) = 1 := (size_centred_eq_one hm).2 (Or.inr hb)
    have hne : centred (cornerPath t) ≠ 0 := fun e => by simp [e, size] at h1
    exact ⟨1 / ‖centred (cornerPath t)‖, div_pos one_pos (norm_pos_iff.2 hne),
      by rw [toDisc, h1, Complex.smul_re, smul_eq_mul]; rfl,
      by rw [toDisc, h1, Complex.smul_im, smul_eq_mul]; rfl⟩
  have hcont : ContinuousOn (fun t => arg (toDisc (cornerPath t))) (Icc 0 2) := by
    intro t ht
    refine ((continuousAt_arg ?_).comp
      (continuous_toDisc.comp hc).continuousAt).continuousWithinAt
    obtain ⟨k, hk, hre, him⟩ := hscale t ht
    obtain ⟨hm, hb⟩ := cornerPath_mem ht
    rw [Function.comp_apply, mem_slitPlane_iff, hre, him]
    by_cases h : (cornerPath t).2 = 1 / 3
    · refine Or.inl (mul_pos hk ?_)
      rcases hb with hb | hb
      · rw [hb] at h; norm_num at h
      · linarith
    · exact Or.inr (mul_ne_zero hk.ne' fun e => h (by linarith))
  have hinj : InjOn (fun t => arg (toDisc (cornerPath t))) (Icc 0 2) := by
    intro s hs t ht h
    refine cornerPath_injOn hs ht (toDisc_injective (ext_norm_arg ?_ h))
    rw [norm_toDisc, norm_toDisc, (size_centred_eq_one (cornerPath_mem hs).1).2
      (Or.inr (cornerPath_mem hs).2), (size_centred_eq_one (cornerPath_mem ht).1).2
      (Or.inr (cornerPath_mem ht).2)]
  refine ⟨hcont, hcont.strictMonoOn_of_injOn_Icc zero_le_two ?_ hinj⟩
  obtain ⟨k, hk, -, h₀⟩ := hscale 0 ⟨le_rfl, zero_le_two⟩
  obtain ⟨l, hl, -, h₂⟩ := hscale 2 ⟨zero_le_two, le_rfl⟩
  refine (arg_neg_iff.2 ?_).le.trans (arg_nonneg_iff.2 ?_)
  · rw [h₀]
    simp [cornerPath, hk]
  · rw [h₂]
    simp [cornerPath]
    positivity

/-- The crossing lemma in coordinates. -/
private lemma exists_meet_corner {u v : ℝ → ℝ × ℝ} (hu : ContinuousOn u (Icc 0 1))
    (hui : InjOn u (Icc 0 1)) (hum : MapsTo u (Icc 0 1) stdCorner)
    (huo : ∀ t ∈ Ioo (0 : ℝ) 1, (u t).1 ≠ 0 ∧ (u t).2 ≠ 0 ∧ (u t).1 + (u t).2 ≠ 1) {t₀ t₁ : ℝ}
    (ht₀ : t₀ ∈ Icc (0 : ℝ) 2) (ht₁ : t₁ ∈ Icc (0 : ℝ) 2) (hlt : t₀ < t₁)
    (hu₀ : u 0 = cornerPath t₀) (hu₁ : u 1 = cornerPath t₁) (hv : ContinuousOn v (Icc 0 1))
    (hvm : MapsTo v (Icc 0 1) stdCorner)
    (hv₁b : (v 1).1 = 0 ∨ (v 1).2 = 0 ∨ (v 1).1 + (v 1).2 = 1)
    (hv₀ : v 0 ∈ cornerPath '' Icc t₀ t₁) (hv₁ : v 1 ∉ cornerPath '' Icc t₀ t₁) :
    ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, u s = v t := by
  obtain ⟨hθc, hθm⟩ := strictMonoOn_angle
  set θ := fun t => arg (toDisc (cornerPath t))
  have hsub : Icc t₀ t₁ ⊆ Icc 0 2 := Icc_subset_Icc ht₀.1 ht₁.2
  obtain ⟨t, ht, htv⟩ := hv₀
  rcases eq_or_lt_of_le ht.1 with rfl | h₀
  · exact ⟨0, left_mem_Icc.2 zero_le_one, 0, left_mem_Icc.2 zero_le_one, hu₀.trans htv⟩
  rcases eq_or_lt_of_le ht.2 with rfl | h₁
  · exact ⟨1, right_mem_Icc.2 zero_le_one, 0, left_mem_Icc.2 zero_le_one, hu₁.trans htv⟩
  have hnorm : ∀ t ∈ Icc (0 : ℝ) 2, ‖toDisc (cornerPath t)‖ = 1 := fun t ht => by
    rw [norm_toDisc]
    exact (size_centred_eq_one (cornerPath_mem ht).1).2 (Or.inr (cornerPath_mem ht).2)
  have hexp : ∀ z : ℂ, ‖z‖ = 1 → (Circle.exp (arg z) : ℂ) = z := fun z hz => by
    have := norm_mul_exp_arg_mul_I z
    rwa [hz, ofReal_one, one_mul, ← Circle.coe_exp] at this
  have harc : IsDiscArc (toDisc ∘ u) := by
    refine ⟨continuous_toDisc.comp_continuousOn hu, toDisc_injective.comp_injOn hui, ?_, ?_,
      fun s hs => ?_⟩
    · rw [Function.comp_apply, hu₀, hnorm t₀ ht₀]
    · rw [Function.comp_apply, hu₁, hnorm t₁ ht₁]
    · rw [mem_ball_zero_iff, Function.comp_apply, norm_toDisc]
      refine (size_centred_le (hum (Ioo_subset_Icc_self hs))).lt_of_ne fun e => ?_
      obtain ⟨a, b, c⟩ := huo s hs
      rcases (size_centred_eq_one (hum (Ioo_subset_Icc_self hs))).1 e with h | h | h
      exacts [a h, b h, c h]
  have hv1n : ‖toDisc (v 1)‖ = 1 := by
    rw [norm_toDisc]
    exact (size_centred_eq_one (hvm (right_mem_Icc.2 zero_le_one))).2 hv₁b
  set δ := toIcoMod Real.two_pi_pos (θ t₀) (arg (toDisc (v 1)))
  have hδ : δ ∈ Ico (θ t₀) (θ t₀ + 2 * π) := toIcoMod_mem_Ico _ _ _
  have hδe : (Circle.exp δ : ℂ) = toDisc (v 1) := by
    simp only [δ]
    rw [← self_sub_toIcoDiv_zsmul, Circle.periodic_exp.sub_zsmul_eq, hexp _ hv1n]
  have hδβ : θ t₁ < δ := by
    by_contra! hle
    obtain ⟨r, hr, hre⟩ := intermediate_value_Icc hlt.le (hθc.mono hsub) ⟨hδ.1, hle⟩
    refine hv₁ ⟨r, hr, toDisc_injective ?_⟩
    rw [← hδe, ← hre, hexp _ (hnorm r (hsub hr))]
  obtain ⟨s, hs, r, hr, he⟩ := exists_mem_discArc_of_separated harc
    (show (Circle.exp (θ t₀) : ℂ) = (toDisc ∘ u) 0 by
      rw [hexp _ (hnorm t₀ ht₀), Function.comp_apply, hu₀])
    (show (Circle.exp (θ t₁) : ℂ) = (toDisc ∘ u) 1 by
      rw [hexp _ (hnorm t₁ ht₁), Function.comp_apply, hu₁])
    (γ := θ t) ⟨hθm ht₀ (hsub ht) h₀, hθm (hsub ht) ht₁ h₁⟩ ⟨hδβ, hδ.2⟩
    (v := toDisc ∘ v) (continuous_toDisc.comp_continuousOn hv)
    (fun r hr => mem_closedBall_zero_iff.2 ((norm_toDisc _).trans_le (size_centred_le (hvm hr))))
    (by rw [Function.comp_apply, ← htv, hexp _ (hnorm t (hsub ht))]) hδe.symm
  exact ⟨r, hr, s, hs, toDisc_injective he⟩

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {p q r : V}

/-- Coordinates on an independent triangle have a continuous inverse. -/
private lemma exists_inverse [FiniteDimensional ℝ V] [DecidableEq V] (hpq : p ≠ q)
    (hpr : p ≠ r) (hqr : q ≠ r)
    (hind : AffineIndependent ℝ
      ((↑) : ({p, q, r} : Finset (V)) → V)) :
    ∃ M : V → ℝ × ℝ, Continuous M ∧
      ∀ x, M (triangleMap p q r x) = x := by
  have hinj : Function.Injective (triangleMapLinear p q r).toLinearMap := fun x y h =>
    triangleMap_injective hpq hpr hqr hind
      (by rw [triangleMap_eq, triangleMap_eq]; exact congrArg _ h)
  obtain ⟨M, hM⟩ := (triangleMapLinear p q r).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 hinj)
  exact ⟨fun x => M (x - p), M.continuous_of_finiteDimensional.comp (by fun_prop), fun x => by
    simp only [triangleMap_eq, add_sub_cancel_left]
    exact LinearMap.congr_fun hM x⟩

/-- The crossing lemma in space, the ends being given on the two sides at `q`. -/
private lemma exists_meet_of_path [FiniteDimensional ℝ V] [DecidableEq V] (hpq : p ≠ q)
    (hpr : p ≠ r) (hqr : q ≠ r)
    (hind : AffineIndependent ℝ
      ((↑) : ({p, q, r} : Finset (V)) → V))
    {u v : ℝ → V} (hu : ContinuousOn u (Icc 0 1))
    (hui : InjOn u (Icc 0 1)) (hum : MapsTo u (Icc 0 1) (convexHull ℝ {p, q, r}))
    (huo : ∀ t ∈ Ioo (0 : ℝ) 1,
      u t ∉ segment ℝ p q ∧ u t ∉ segment ℝ q r ∧ u t ∉ segment ℝ p r) {t₀ t₁ : ℝ}
    (ht₀ : t₀ ∈ Icc (0 : ℝ) 2) (ht₁ : t₁ ∈ Icc (0 : ℝ) 2) (hlt : t₀ < t₁)
    (hu₀ : u 0 = triangleMap p q r (cornerPath t₀)) (hu₁ : u 1 = triangleMap p q r (cornerPath t₁))
    (hv : ContinuousOn v (Icc 0 1)) (hvm : MapsTo v (Icc 0 1) (convexHull ℝ {p, q, r}))
    (hv₁b : v 1 ∈ segment ℝ p q ∨ v 1 ∈ segment ℝ q r ∨ v 1 ∈ segment ℝ p r)
    (hv₀ : v 0 ∈ triangleMap p q r '' (cornerPath '' Icc t₀ t₁))
    (hv₁ : v 1 ∉ triangleMap p q r '' (cornerPath '' Icc t₀ t₁)) :
    ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, u s = v t := by
  have hinj := triangleMap_injective hpq hpr hqr hind
  obtain ⟨M, hMc, hM⟩ := exists_inverse hpq hpr hqr hind
  have hback : ∀ w ∈ convexHull ℝ ({p, q, r} : Set (V)),
      M w ∈ stdCorner ∧ triangleMap p q r (M w) = w := by
    intro w hw
    rw [← image_triangleMap] at hw
    obtain ⟨x, hx, rfl⟩ := hw
    rw [hM]
    exact ⟨hx, rfl⟩
  have hside : ∀ w ∈ convexHull ℝ ({p, q, r} : Set (V)),
      ((M w).1 = 0 ↔ w ∈ segment ℝ p r) ∧ ((M w).2 = 0 ↔ w ∈ segment ℝ p q) ∧
        ((M w).1 + (M w).2 = 1 ↔ w ∈ segment ℝ q r) := by
    intro w hw
    obtain ⟨hx, he⟩ := hback w hw
    refine ⟨?_, ?_, ?_⟩
    · rw [← triangleMap_mem_side_fst hinj hx, he]
    · rw [← triangleMap_mem_side_snd hinj hx, he]
    · rw [← triangleMap_mem_side_sum hinj hx, he]
  obtain ⟨s, hs, t, ht, he⟩ := exists_meet_corner (u := M ∘ u) (v := M ∘ v)
    (hMc.comp_continuousOn hu)
    (fun a ha b hb h => hui ha hb (by
      rw [← (hback _ (hum ha)).2, ← (hback _ (hum hb)).2]; exact congrArg _ h))
    (fun a ha => (hback _ (hum ha)).1) (fun a ha => by
      obtain ⟨h1, h2, h3⟩ := hside _ (hum (Ioo_subset_Icc_self ha))
      obtain ⟨o1, o2, o3⟩ := huo a ha
      exact ⟨h1.not.2 o3, h2.not.2 o1, h3.not.2 o2⟩)
    ht₀ ht₁ hlt (by rw [Function.comp_apply, hu₀, hM]) (by rw [Function.comp_apply, hu₁, hM])
    (hMc.comp_continuousOn hv) (fun a ha => (hback _ (hvm ha)).1)
    (by
      obtain ⟨h1, h2, h3⟩ := hside _ (hvm (right_mem_Icc.2 zero_le_one))
      rcases hv₁b with h | h | h
      exacts [Or.inr (Or.inl (h2.2 h)), Or.inr (Or.inr (h3.2 h)), Or.inl (h1.2 h)])
    (by
      obtain ⟨x, hx, hxe⟩ := hv₀
      rwa [Function.comp_apply, ← hxe, hM])
    (fun h => hv₁ ⟨_, h, (hback _ (hvm (right_mem_Icc.2 zero_le_one))).2⟩)
  exact ⟨s, hs, t, ht, by
    rw [← (hback _ (hum hs)).2, ← (hback _ (hvm ht)).2]; exact congrArg _ he⟩

/-- An interval of a line is a segment. -/
private lemma image_line_Icc (c d : V) {x y : ℝ} (h : x ≤ y) :
    (fun t : ℝ => c + t • d) '' Icc x y = segment ℝ (c + x • d) (c + y • d) := by
  rw [← segment_eq_Icc h]
  have := image_segment ℝ (AffineMap.lineMap c (c + d) : ℝ →ᵃ[ℝ] V) x y
  have hlm : ⇑(AffineMap.lineMap c (c + d) : ℝ →ᵃ[ℝ] V) =
      fun t : ℝ => c + t • d := funext fun t => by
    rw [AffineMap.lineMap_apply_module']
    module
  simpa only [hlm] using this

/-- The parameters on the first side. -/
private lemma cornerPath_first {t : ℝ} (ht : t ≤ 1) :
    triangleMap p q r (cornerPath t) = p + t • (q - p) := by
  simp [triangleMap, cornerPath, min_eq_left (show t ≤ 2 - t by linarith),
    max_eq_left (show t - 1 ≤ 0 by linarith)]

/-- The parameters on the second side. -/
private lemma cornerPath_second {t : ℝ} (ht : 1 ≤ t) :
    triangleMap p q r (cornerPath t) = q + (t - 1) • (r - q) := by
  simp only [triangleMap, cornerPath, min_eq_right (show 2 - t ≤ t by linarith),
    max_eq_right (show 0 ≤ t - 1 by linarith)]
  module

/-- **An arc from one side to the next separates the corner between them**: a path in the
triangle from the boundary between the ends at that corner to another boundary point meets it. -/
theorem exists_meet_of_separated [FiniteDimensional ℝ V] [DecidableEq V] (hpq : p ≠ q)
    (hpr : p ≠ r) (hqr : q ≠ r)
    (hind : AffineIndependent ℝ
      ((↑) : ({p, q, r} : Finset (V)) → V))
    {u v : ℝ → V} (hu : ContinuousOn u (Icc 0 1))
    (hui : InjOn u (Icc 0 1)) (hum : MapsTo u (Icc 0 1) (convexHull ℝ {p, q, r}))
    (huo : ∀ t ∈ Ioo (0 : ℝ) 1,
      u t ∉ segment ℝ p q ∧ u t ∉ segment ℝ q r ∧ u t ∉ segment ℝ p r)
    (hu₀ : u 0 ∈ segment ℝ p q) (hu₁ : u 1 ∈ segment ℝ q r)
    (hv : ContinuousOn v (Icc 0 1)) (hvm : MapsTo v (Icc 0 1) (convexHull ℝ {p, q, r}))
    (hv₁b : v 1 ∈ segment ℝ p q ∨ v 1 ∈ segment ℝ q r ∨ v 1 ∈ segment ℝ p r)
    (hv₀ : v 0 ∈ segment ℝ (u 0) q ∪ segment ℝ q (u 1))
    (hv₁ : v 1 ∉ segment ℝ (u 0) q ∪ segment ℝ q (u 1)) :
    ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, u s = v t := by
  rw [segment_eq_image'] at hu₀ hu₁
  obtain ⟨a, ha, ha' : p + a • (q - p) = u 0⟩ := hu₀
  obtain ⟨b, hb, hb' : q + b • (r - q) = u 1⟩ := hu₁
  have hlt : a < 1 + b := by
    refine lt_of_le_of_ne (by linarith [ha.2, hb.1]) fun e => ?_
    have h01 : u 0 = u 1 := by
      rw [← ha', ← hb', show a = 1 by linarith [ha.2, hb.1], show b = 0 by linarith [ha.2, hb.1]]
      module
    exact zero_ne_one (hui (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) h01)
  have hset : triangleMap p q r '' (cornerPath '' Icc a (1 + b)) =
      segment ℝ (u 0) q ∪ segment ℝ q (u 1) := by
    rw [image_image, ← Icc_union_Icc_eq_Icc ha.2 (show (1 : ℝ) ≤ 1 + b by linarith [hb.1]),
      image_union]
    congr 1
    · rw [image_congr fun t ht => cornerPath_first ht.2, image_line_Icc p (q - p) ha.2, ← ha',
        one_smul, add_sub_cancel]
    · rw [image_congr (g := fun t : ℝ => q - (r - q) + t • (r - q)) fun t ht =>
          (cornerPath_second ht.1).trans (by module), image_line_Icc _ _ (by linarith [hb.1]),
        ← hb']
      congr 1 <;> module
  exact exists_meet_of_path hpq hpr hqr hind hu hui hum huo ⟨ha.1, by linarith [ha.2]⟩
    ⟨by linarith [hb.1], by linarith [hb.2]⟩ hlt (by rw [cornerPath_first ha.2, ha'])
    (by rw [cornerPath_second (by linarith [hb.1]), add_sub_cancel_left, hb']) hv hvm hv₁b
    (hset ▸ hv₀) (hset ▸ hv₁)

end Canon
