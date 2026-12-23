/-
Removing a joint of a plane A2 web.
-/
import Canon.Lemmas.Jordan.StarHalfPlane
import Canon.Lemmas.Jordan.StraightCorner
import Canon.Lemmas.Skein.Spider.A2.StarWebCap
import Canon.Lemmas.Skein.Spider.A2.StarWebHair
import Canon.Lemmas.Skein.Spider.A2.StarWebJoint

/-!
# Removing a joint of a plane A2 web

A plane A2 web with a joint is drawn as a layered web when all webs with fewer joints are: a hair
from the joint to the real axis is shortened, and the joint becomes the top of a cap.

## Main results

* `Skein.A2.IsStarWeb.isDrawn_of_joint`
-/

open Set Metric Complex Jordan

namespace Skein.A2.IsStarWeb

open PlanarWebSignature

variable {Λ : Type*} {s s₁ s₂ : List ℤˣ} {a : Λ → Set ℂ} {c f : Λ → ℂ} {σ : Λ → ℤˣ}

/-- A web is drawn when its image is, with the vertices given as a family. -/
private theorem IsDrawn.of_image {X : Set ℂ} {H : ℂ ≃ₜ ℂ} (hH : ∀ z : ℂ, 0 ≤ z.im → H z = z)
    (h : IsDrawn (S := signature) s
      {z | ∃ i j, i ≠ j ∧ (H ∘ c) i = z ∧ (H ∘ c) j = z ∧ σ i = σ j} (H '' X)) :
    IsDrawn (S := signature) s {z | ∃ i j, i ≠ j ∧ c i = z ∧ c j = z ∧ σ i = σ j} X := by
  have e : {z : ℂ | ∃ i j, i ≠ j ∧ (H ∘ c) i = z ∧ (H ∘ c) j = z ∧ σ i = σ j} =
      H '' {z : ℂ | ∃ i j, i ≠ j ∧ c i = z ∧ c j = z ∧ σ i = σ j} := by
    ext z
    constructor
    · rintro ⟨i, j, hij, rfl, hj, hs⟩
      exact ⟨c i, ⟨i, j, hij, rfl, H.injective hj, hs⟩, rfl⟩
    · rintro ⟨_, ⟨i, j, hij, rfl, hj, hs⟩, rfl⟩
      have h1 : H (c j) = H (c i) := by rw [hj]
      exact ⟨i, j, hij, rfl, h1, hs⟩
  rw [e] at h
  exact h.of_image hH

/-- A joint with a straight hair. -/
theorem isDrawn_of_straight_hair [Finite Λ]
    (h : IsStarWeb {z | z.im < 0} (fun k => (k : ℂ)) (s₁ ++ s₂) a c f σ) {l : Λ} {y : ℂ}
    (hyre : y.re = s₁.length - 1 / 2) (hyim : y.im = -1) (hfl : f l = y)
    (hhair : ∀ n, ∀ z ∈ a n, z.re = y.re → -1 ≤ z.im → z = y) {η : ℝ} (hη : 0 < η)
    (hη1 : η ≤ 1 / 2) (hup : ∀ n, ∀ z ∈ a n, -η ≤ z.im → z.re = (f n).re ∧ (f n).im = 0)
    (ih : ∀ (s' : List ℤˣ) (a' : Λ → Set ℂ) (c' f' : Λ → ℂ),
      IsStarWeb {z | z.im < 0} (fun k => (k : ℂ)) s' a' c' f' σ →
      {n | (f' n).im < 0} ⊂ {n | (f n).im < 0} →
        IsDrawn (S := signature) s' {z | ∃ i j, i ≠ j ∧ c' i = z ∧ c' j = z ∧ σ i = σ j}
          (⋃ n, a' n)) :
    IsDrawn (S := signature) (s₁ ++ s₂) {z | ∃ i j, i ≠ j ∧ c i = z ∧ c j = z ∧ σ i = σ j}
      (⋃ n, a n) := by
  obtain ⟨m, hml, hfm, huniq⟩ : ∃ m, m ≠ l ∧ f m = y ∧ ∀ n, f n = y → n = l ∨ n = m := by
    rcases h.foot l with ⟨-, m, h1, h2, -, h3⟩ | ⟨k, h1, -⟩
    · exact ⟨m, h1, h2.trans hfl, fun n hn => h3 n (hn.trans hfl.symm)⟩
    · rw [← hfl, h1] at hyim
      norm_num at hyim
  have hcy : ∀ n, 0 < dist (c n) y := fun n => dist_pos.2 (hfl ▸ h.centre_ne n l)
  obtain ⟨r, hr, hr'⟩ := exists_between (lt_min (lt_min (hcy l) (hcy m)) one_half_pos)
  obtain ⟨hr', hr1⟩ := lt_min_iff.1 hr'
  obtain ⟨hrl, hrm⟩ := lt_min_iff.1 hr'
  set u : ℂ := y + r * I with hu
  have hud : dist u y = r := by
    rw [dist_eq_norm, hu, add_sub_cancel_left, norm_mul, norm_I, mul_one, norm_real,
      Real.norm_of_nonneg hr.le]
  have hseg : ∀ z, z ∈ segment ℝ y u ↔ z.re = y.re ∧ -1 ≤ z.im ∧ dist z y ≤ r := by
    intro z
    rw [segment_eq_image', hu, add_sub_cancel_left]
    constructor
    · rintro ⟨t, ⟨h0, h1⟩, rfl⟩
      refine ⟨by simp, by simpa [hyim] using mul_nonneg h0 hr.le, ?_⟩
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, norm_mul, norm_I, mul_one, norm_real,
        Real.norm_of_nonneg hr.le, Real.norm_of_nonneg h0]
      exact mul_le_of_le_one_left hr.le h1
    · rintro ⟨h1, h2, h3⟩
      have h4 : z - y = ((z.im + 1 : ℝ) : ℂ) * I := Complex.ext (by simp [h1]) (by simp [hyim])
      have h5 : 0 ≤ z.im + 1 := by linarith
      rw [dist_eq_norm, h4, norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg h5] at h3
      refine ⟨(z.im + 1) / r, ⟨div_nonneg h5 hr.le, (div_le_one hr).2 h3⟩, ?_⟩
      refine Complex.ext (by simp [h1]) ?_
      simp [hyim, div_mul_cancel₀ _ hr.ne']
  have hfin : ∀ z ∈ a l, z ∈ a m → dist z y ≤ r → z = y := fun z hz hz' hzr => by
    rcases h.inter l m hml.symm z hz hz' with h1 | h1
    · exact absurd hzr (h1.1 ▸ hrl.not_ge)
    · exact h1.1.trans hfl
  obtain ⟨H, hH, hHy, hHu, v, L, hv, hL⟩ := exists_homeomorph_corner (ι := Bool) hr
    (A := fun b => cond b (a l) (a m)) (x := fun b => cond b (c l) (c m)) (y := y) (u := u)
    (by
      rintro (- | -)
      exacts [hfm ▸ (h.isArc m).symm, hfl ▸ (h.isArc l).symm])
    (by
      rintro (- | -)
      exacts [hrm, hrl])
    (by
      rintro (- | -) (- | -) h1 z hz hz' hzr
      exacts [absurd rfl h1, hfin z hz' hz hzr, hfin z hz hz' hzr, absurd rfl h1]) hud
    (by
      rintro (- | -) z hz hz'
      exacts [hhair m z hz ((hseg z).1 hz').1 ((hseg z).1 hz').2.1,
        hhair l z hz ((hseg z).1 hz').1 ((hseg z).1 hz').2.1])
  have hball : ∀ z ∈ ball y r, z.im < -1 / 2 := fun z hz => by
    have h1 := (abs_im_le_norm (z - y)).trans_lt (mem_ball_iff_norm.1 hz)
    rw [sub_im, hyim] at h1
    linarith [(abs_lt.1 h1).2]
  have hH0 : ∀ z, 0 ≤ z.im → H z = z := fun z hz => hH z fun h1 => by linarith [hball z h1]
  have hHb : ∀ w, H w ∉ ball y r → H w = w := fun w hw => H.injective (hH _ hw)
  have h' := h.map hH0
  -- the hair is still off the web
  have hhair' : ∀ n, ∀ z ∈ H '' a n, z.re = y.re → -1 ≤ z.im → z = y := by
    rintro n _ ⟨w, hw, rfl⟩ h1 h2
    by_cases h3 : H w ∈ ball y r
    · have h4 : H w ∈ H '' segment ℝ y u :=
        hHu.symm.subset ((hseg _).2 ⟨h1, h2, (mem_ball.1 h3).le⟩)
      obtain ⟨w', hw', h5⟩ := h4
      rw [H.injective h5] at hw'
      rw [hhair n w hw ((hseg w).1 hw').1 ((hseg w).1 hw').2.1, hHy]
    · rw [hHb w h3] at h1 h2 ⊢
      exact hhair n w hw h1 h2
  have hLy : ∀ b, ∀ z ∈ L b, z.re = y.re → z.im < -1 := by
    intro b z hz h1
    by_contra! h2
    obtain ⟨-, -, -, h3, -, h4⟩ := hL b
    obtain ⟨n, hn⟩ : ∃ n, cond b (a l) (a m) = a n := by
      cases b
      exacts [⟨m, rfl⟩, ⟨l, rfl⟩]
    exact h4 (hhair' n z (hn ▸ h3.symm.subset (Or.inr hz)) h1 h2 ▸ hz)
  obtain ⟨hv₁, hu₁, hL₁, ha₁, hc₁, -⟩ := hL true
  obtain ⟨hv₂, hu₂, hL₂, ha₂, hc₂, -⟩ := hL false
  have hrI : ∀ v : ℂ, dist v y = r → v ≠ u → v - y ≠ ‖v - y‖ * I := fun v h1 h2 h3 => h2 (by
    rw [← dist_eq_norm, h1] at h3
    rw [hu, ← h3, add_sub_cancel])
  have hcH : ∀ n, r < dist (c n) y → H (c n) = c n := fun n hn =>
    hH _ fun h1 => hn.not_gt (mem_ball.1 h1)
  refine IsDrawn.of_image hH0 ?_
  rw [image_iUnion]
  refine h'.isDrawn_of_cap hml hyre hyim (by simp [hfl, hHy]) (by simp [hfm, hHy]) hη hη1 ?_
    (v := v true - y) (w := v false - y) (fun h1 => ?_) ?_ ?_ (hrI _ hv₁ hu₁) (hrI _ hv₂ hu₂) hL₁
    hL₂ ?_ ?_ ?_ ?_ (hLy true) (hLy false) (fun n hnl hnm z hz h1 => ?_) fun s' a' c' f' h1 h2 => ?_
  · rintro n _ ⟨w, hw, rfl⟩ h1
    have h2 : H w = w := hHb w fun h2 => by linarith [hball _ h2]
    rw [h2] at h1 ⊢
    obtain ⟨h3, h4⟩ := hup n w hw h1
    rw [Function.comp_apply, hH0 _ h4.ge]
    exact ⟨h3, h4⟩
  · exact Bool.noConfusion (hv (sub_left_injective h1))
  · rw [← dist_eq_norm, ← dist_eq_norm, hv₁, hv₂]
  · rwa [← dist_eq_norm, hv₁]
  · rw [add_sub_cancel]
    exact ha₁
  · rw [add_sub_cancel]
    exact ha₂
  · rw [Function.comp_apply, hcH l hrl]
    exact hc₁
  · rw [Function.comp_apply, hcH m hrm]
    exact hc₂
  · by_contra! h2
    rw [hhair' n z hz h1 h2] at hz
    obtain ⟨w, hw, hwy⟩ := hz
    rw [H.injective (hwy.trans hHy.symm)] at hw
    rcases h.inter l n hnl.symm y (hfl ▸ (h.isArc l).right_mem) hw with h3 | h3
    · exact h.centre_ne l l (h3.1.symm.trans hfl.symm)
    · exact (huniq n h3.2.symm).elim hnl hnm
  · refine ih s' a' c' f' h1 ⟨fun n hn => ?_, fun h3 => ?_⟩
    · exact (im_neg_iff_of_fix hH0).1 (h2 n hn).1
    · have h4 : (f' l).im < 0 := h3 (show (f l).im < 0 by rw [hfl, hyim]; norm_num)
      exact (h2 l h4).2 (by rw [Function.comp_apply, hfl, hHy])

/-- A joint with a hair. -/
theorem isDrawn_of_hair [Finite Λ]
    (h : IsStarWeb {z | z.im < 0} (fun k => (k : ℂ)) (s₁ ++ s₂) a c f σ) {l : Λ} {y x : ℂ}
    (hfl : f l = y) (hx : x = ⟨s₁.length - 1 / 2, 0⟩) {L : Set ℂ} (hL : IsArc L y x)
    (hL0 : ∀ z ∈ L, z ≠ x → z.im < 0) (hLa : ∀ n, ∀ z ∈ L, z ∈ a n → z = y)
    (ih : ∀ (s' : List ℤˣ) (a' : Λ → Set ℂ) (c' f' : Λ → ℂ),
      IsStarWeb {z | z.im < 0} (fun k => (k : ℂ)) s' a' c' f' σ →
      {n | (f' n).im < 0} ⊂ {n | (f n).im < 0} →
        IsDrawn (S := signature) s' {z | ∃ i j, i ≠ j ∧ c' i = z ∧ c' j = z ∧ σ i = σ j}
          (⋃ n, a' n)) :
    IsDrawn (S := signature) (s₁ ++ s₂) {z | ∃ i j, i ≠ j ∧ c i = z ∧ c j = z ∧ σ i = σ j}
      (⋃ n, a n) := by
  have hx0 : x.im = 0 := by rw [hx]
  set y' : ℂ := ⟨s₁.length - 1 / 2, -1⟩ with hy'
  have hyx : y' ≠ x := fun h1 => by
    have := congrArg im h1
    rw [hx0] at this
    norm_num [hy'] at this
  have hseg : ∀ z, z ∈ segment ℝ y' x ↔ z.re = y'.re ∧ -1 ≤ z.im ∧ z.im ≤ 0 := fun z => by
    have h1 := mem_segment_vertical (z := z) hx0 (y := -1) (by norm_num)
    rwa [segment_symm, show (⟨x.re, -1⟩ : ℂ) = y' by rw [hx], show x.re = y'.re by rw [hx]] at h1
  have hseg0 : ∀ z ∈ segment ℝ y' x, z ≠ x → z.im < 0 := fun z hz hzx =>
    lt_of_le_of_ne ((hseg z).1 hz).2.2 fun h1 => hzx (Complex.ext (((hseg z).1 hz).1.trans
      (by rw [hx])) (h1.trans hx0.symm))
  -- the hair becomes straight
  obtain ⟨H, hH, hHy, hHL⟩ := exists_homeomorph_star_halfPlane (ι := Unit) (q := fun _ => x)
    (a := fun _ => L) (a' := fun _ => segment ℝ y' x) (c := y) (c' := y') (fun _ => hx0)
    (Function.injective_of_subsingleton _) (hL0 y hL.left_mem hL.ne) (fun _ => hL)
    (fun _ => hL0) (fun i j hij => absurd (Subsingleton.elim i j) hij) (by norm_num [hy'])
    (fun _ => isArc_segment hyx) (fun _ => hseg0)
    (fun i j hij => absurd (Subsingleton.elim i j) hij)
  have hHa : ∀ n, ∀ z ∈ H '' a n, z ∈ segment ℝ y' x → z = y' := by
    rintro n _ ⟨w, hw, rfl⟩ hz
    obtain ⟨w', hw', h1⟩ := (hHL ()).symm.subset hz
    rw [H.injective h1] at hw'
    rw [hLa n w hw' hw, hHy]
  -- the ends become upright
  obtain ⟨φ, hφ, hφS, η, hη, hup⟩ := (h.map hH).exists_upright (B := segment ℝ y' x)
    (isArc_segment hyx).isClosed
  have hφy : φ y' = y' := hφS _ (left_mem_segment ℝ _ _)
  refine IsDrawn.of_image hH (IsDrawn.of_image hφ ?_)
  rw [image_iUnion, image_iUnion]
  refine ((h.map hH).map hφ).isDrawn_of_straight_hair (l := l) (y := y') rfl rfl
    (by simp [hfl, hHy, hφy]) ?_ (η := min η (1 / 2)) (lt_min hη one_half_pos) (min_le_right _ _)
    ?_ fun s' a' c' f' h1 h2 => ih s' a' c' f' h1 ?_
  · rintro n z hz h1 h2
    have h3 := (hseg z).2 ⟨h1, h2, ((h.map hH).map hφ).im_nonpos hz⟩
    obtain ⟨w, hw, rfl⟩ := hz
    have h4 := φ.injective (hφS _ h3)
    rw [h4] at h3 ⊢
    exact hHa n w hw h3
  · intro n z hz h1
    have hn : (H (f n)).im = 0 → H (f n) ∉ segment ℝ y' x := fun h2 h3 => by
      rw [hHa n _ (mem_image_of_mem H (h.isArc n).right_mem) h3] at h2
      norm_num [hy'] at h2
    obtain ⟨h2, h3⟩ := hup n hn z hz ((neg_le_neg (min_le_left _ _)).trans h1)
    rw [Function.comp_apply, hφ _ h3.ge]
    exact ⟨h2, h3⟩
  · simpa only [Function.comp_apply, im_neg_iff_of_fix hφ, im_neg_iff_of_fix hH] using h2

/-- **Removing a joint.** -/
theorem isDrawn_of_joint [Finite Λ] (h : IsStarWeb {z | z.im < 0} (fun k => (k : ℂ)) s a c f σ)
    {l₀ : Λ} (hl₀ : (f l₀).im < 0)
    (ih : ∀ (s' : List ℤˣ) (a' : Λ → Set ℂ) (c' f' : Λ → ℂ),
      IsStarWeb {z | z.im < 0} (fun k => (k : ℂ)) s' a' c' f' σ →
      {n | (f' n).im < 0} ⊂ {n | (f n).im < 0} →
        IsDrawn (S := signature) s' {z | ∃ i j, i ≠ j ∧ c' i = z ∧ c' j = z ∧ σ i = σ j}
          (⋃ n, a' n)) :
    IsDrawn (S := signature) s {z | ∃ i j, i ≠ j ∧ c i = z ∧ c j = z ∧ σ i = σ j}
      (⋃ n, a n) := by
  obtain ⟨φ, hφ, -, η, hη, hup⟩ := h.exists_upright (B := ∅) isClosed_empty
  have h' := h.map hφ
  obtain ⟨l, hl, y, hyl, hyc, p, hp, L, hL, hL0, hLa⟩ := h'.exists_hair hη (l₀ := l₀)
    (fun n z hz h1 => by
      obtain ⟨h2, h3⟩ := hup n (fun _ => notMem_empty _) z hz h1
      rw [Function.comp_apply, hφ _ h3.ge]
      exact ⟨h2, h3⟩) ((im_neg_iff_of_fix hφ).2 hl₀)
  obtain ⟨a', f', h'', hun, hfl, hf'⟩ := h'.exists_joint_at (fun k hk => by simp at hk) hl hyl hyc
  have hset : ∀ n, (f' n).im < 0 ↔ (f n).im < 0 := fun n => by
    refine Iff.trans ?_ (im_neg_iff_of_fix hφ)
    rcases hf' n with h1 | h1
    · rw [h1.2, Function.comp_apply]
    · exact iff_of_true (h1.2.1 ▸ hL0 y hL.left_mem hL.ne) h1.1
  refine IsDrawn.of_image hφ ?_
  rw [image_iUnion, ← hun, ← List.take_append_drop p s]
  rw [← List.take_append_drop p s] at h''
  have hlen : (s.take p).length = p := by simp [hp]
  refine h''.isDrawn_of_hair hfl rfl (by rwa [hlen]) (by rwa [hlen]) (fun n z hz hzn => ?_)
    fun s' a' c' f' h1 h2 => ih s' a' c' f' h1 (by simpa only [hset] using h2)
  obtain ⟨m, hm⟩ := mem_iUnion.1 (hun.subset (mem_iUnion.2 ⟨n, hzn⟩))
  exact hLa m z hz hm

end Skein.A2.IsStarWeb
