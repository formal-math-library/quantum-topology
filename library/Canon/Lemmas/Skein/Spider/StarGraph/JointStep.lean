/-
Removing a joint of a plane graph.
-/
import Canon.Lemmas.Jordan.StraightCorner
import Canon.Lemmas.Skein.Spider.StarGraph.Cap
import Canon.Lemmas.Skein.Spider.StarGraph.Hair
import Canon.Lemmas.Skein.Spider.StarGraph.Joint

/-!
# Removing a joint of a plane graph

A plane graph with a joint is drawn as a layered web when all graphs with fewer joints are: a hair
from the joint to the real axis is shortened, and the joint becomes the top of a cap.

## Main results

* `Skein.IsStarGraph.isDrawn_of_joint`
-/

open Set Metric Complex Jordan

namespace Skein.IsStarGraph

open PlanarWebSignature

variable {Λ : Type*} {s s₁ s₂ : List Unit} {V : Set ℂ} {a : Λ → Set ℂ} {c f : Λ → ℂ}

/-- A joint with a straight hair. -/
theorem isDrawn_of_straight_hair [Finite Λ]
    (h : IsStarGraph {z | z.im < 0} (fun k => (k : ℂ)) (s₁ ++ s₂).length V a c f) {l : Λ} {y : ℂ}
    (hyre : y.re = s₁.length - 1 / 2) (hyim : y.im = -1) (hfl : f l = y)
    (hhair : ∀ n, ∀ z ∈ a n, z.re = y.re → -1 ≤ z.im → z = y) {η : ℝ} (hη : 0 < η)
    (hη1 : η ≤ 1 / 2) (hup : ∀ n, ∀ z ∈ a n, -η ≤ z.im → z.re = (f n).re ∧ (f n).im = 0)
    (hVη : ∀ z ∈ V ∪ range c, z.im < -η) (hVy : ∀ z ∈ V, z.re = y.re → z.im < -1)
    (ih : ∀ (s' : List Unit) (V' : Set ℂ) (a' : Λ → Set ℂ) (c' f' : Λ → ℂ),
      IsStarGraph {z | z.im < 0} (fun k => (k : ℂ)) s'.length V' a' c' f' → V'.ncard = V.ncard →
      {n | (f' n).im < 0} ⊂ {n | (f n).im < 0} →
      IsDrawn (S := plainSignature) s' V' (V' ∪ ⋃ n, a' n)) :
    IsDrawn (S := plainSignature) (s₁ ++ s₂) V (V ∪ ⋃ n, a n) := by
  obtain ⟨m, hml, hfm, huniq⟩ : ∃ m, m ≠ l ∧ f m = y ∧ ∀ n, f n = y → n = l ∨ n = m := by
    rcases h.foot l with ⟨-, m, h1, h2, h3⟩ | ⟨k, -, h1, -⟩
    · exact ⟨m, h1, h2.trans hfl, fun n hn => h3 n (hn.trans hfl.symm)⟩
    · rw [← hfl, h1] at hyim
      norm_num at hyim
  have hyV : y ∈ (V ∪ range c)ᶜ := by
    rintro (h1 | ⟨n, h1⟩)
    · exact h.centre_ne l l (hfl ▸ (h.vertex l y (hfl ▸ (h.isArc l).right_mem) h1).symm)
    · exact h.centre_ne n l (h1.trans hfl.symm)
  obtain ⟨ρ, hρ, hρV⟩ := Metric.mem_nhds_iff.1
    ((h.finite.union (finite_range c)).isClosed.isOpen_compl.mem_nhds hyV)
  obtain ⟨r, hr, hr'⟩ := exists_between (lt_min hρ one_half_pos)
  obtain ⟨hr', hr1⟩ := lt_min_iff.1 hr'
  have hrV : ∀ z ∈ V ∪ range c, r < dist z y := fun z hz =>
    hr'.trans_le (not_lt.1 fun h1 => hρV (mem_ball.2 h1) hz)
  have hrl := hrV _ (Or.inr ⟨l, rfl⟩)
  have hrm := hrV _ (Or.inr ⟨m, rfl⟩)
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
  have hVH : ∀ z ∈ V ∪ range c, H z = z := fun z hz =>
    hH _ fun h1 => (hrV z hz).not_gt (mem_ball.1 h1)
  have hV : H '' V = V := (image_congr fun z hz => hVH z (Or.inl hz)).trans (image_id' _)
  refine IsDrawn.of_image hH0 ?_
  rw [image_union, image_iUnion]
  refine h'.isDrawn_of_cap hml hyre hyim (by simp [hfl, hHy]) (by simp [hfm, hHy]) hη hη1 ?_ ?_
    (v := v true - y) (w := v false - y) (fun h1 => ?_) ?_ ?_ (hrI _ hv₁ hu₁) (hrI _ hv₂ hu₂) hL₁
    hL₂ ?_ ?_ ?_ ?_ (hLy true) (hLy false) (hV.symm ▸ hVy) (fun n hnl hnm z hz h1 => ?_)
    fun s' V' a' c' f' h1 h0 h2 => ?_
  · rintro n _ ⟨w, hw, rfl⟩ h1
    have h2 : H w = w := hHb w fun h2 => by linarith [hball _ h2]
    rw [h2] at h1 ⊢
    obtain ⟨h3, h4⟩ := hup n w hw h1
    rw [Function.comp_apply, hH0 _ h4.ge]
    exact ⟨h3, h4⟩
  · rintro z (hz | ⟨n, rfl⟩)
    · exact hVη z (Or.inl (hV ▸ hz))
    · rw [Function.comp_apply, hVH _ (Or.inr ⟨n, rfl⟩)]
      exact hVη _ (Or.inr ⟨n, rfl⟩)
  · exact Bool.noConfusion (hv (sub_left_injective h1))
  · rw [← dist_eq_norm, ← dist_eq_norm, hv₁, hv₂]
  · rwa [← dist_eq_norm, hv₁]
  · rw [add_sub_cancel]
    exact ha₁
  · rw [add_sub_cancel]
    exact ha₂
  · rw [Function.comp_apply, hVH _ (Or.inr ⟨l, rfl⟩)]
    exact hc₁
  · rw [Function.comp_apply, hVH _ (Or.inr ⟨m, rfl⟩)]
    exact hc₂
  · by_contra! h2
    rw [hhair' n z hz h1 h2] at hz
    obtain ⟨w, hw, hwy⟩ := hz
    rw [H.injective (hwy.trans hHy.symm)] at hw
    rcases h.inter l n hnl.symm y (hfl ▸ (h.isArc l).right_mem) hw with h3 | h3
    · exact h.centre_ne l l (h3.1.symm.trans hfl.symm)
    · exact (huniq n h3.2.symm).elim hnl hnm
  · refine ih s' V' a' c' f' h1 (hV ▸ h0) ⟨fun n hn => ?_, fun h3 => ?_⟩
    · exact (im_neg_iff_of_fix hH0).1 (h2 n hn).1
    · have h4 : (f' l).im < 0 := h3 (show (f l).im < 0 by rw [hfl, hyim]; norm_num)
      exact (h2 l h4).2 (by rw [Function.comp_apply, hfl, hHy])

/-- A joint with a hair. -/
theorem isDrawn_of_hair [Finite Λ]
    (h : IsStarGraph {z | z.im < 0} (fun k => (k : ℂ)) (s₁ ++ s₂).length V a c f) {l : Λ} {y x : ℂ}
    (hfl : f l = y) (hx : x = ⟨s₁.length - 1 / 2, 0⟩) {L : Set ℂ} (hL : IsArc L y x)
    (hL0 : ∀ z ∈ L, z ≠ x → z.im < 0) (hLV : ∀ z ∈ L, z ∉ V)
    (hLa : ∀ n, ∀ z ∈ L, z ∈ a n → z = y)
    (ih : ∀ (s' : List Unit) (V' : Set ℂ) (a' : Λ → Set ℂ) (c' f' : Λ → ℂ),
      IsStarGraph {z | z.im < 0} (fun k => (k : ℂ)) s'.length V' a' c' f' → V'.ncard = V.ncard →
      {n | (f' n).im < 0} ⊂ {n | (f n).im < 0} →
      IsDrawn (S := plainSignature) s' V' (V' ∪ ⋃ n, a' n)) :
    IsDrawn (S := plainSignature) (s₁ ++ s₂) V (V ∪ ⋃ n, a n) := by
  subst hx
  obtain ⟨φ, hφ, hφy, hφL, η, hη, hVη, hup⟩ := h.exists_straight_hair rfl hL hL0 fun n hn hnL => by
    have := hL0 y hL.left_mem hL.ne
    rw [← hLa n _ hnL (h.isArc n).right_mem] at this
    exact this.ne hn
  have hseg : ∀ z ∈ V ∪ ⋃ n, a n, (φ z).re = s₁.length - 1 / 2 → -1 ≤ (φ z).im → z ∈ L :=
    fun z hz h1 h2 => by
      rw [← hφL, segment_symm, mem_segment_vertical rfl (by norm_num)]
      refine ⟨h1, h2, ?_⟩
      rcases hz with hz | hz
      · exact (im_neg_of_fix hφ (h.subset hz)).le
      · obtain ⟨n, hn⟩ := mem_iUnion.1 hz
        exact (h.map hφ).im_nonpos (mem_image_of_mem φ hn)
  have h1 : -η ≤ -min η (1 / 2) := neg_le_neg (min_le_left _ _)
  refine IsDrawn.of_image hφ ?_
  rw [image_union, image_iUnion]
  refine (h.map hφ).isDrawn_of_straight_hair (l := l) (y := ⟨s₁.length - 1 / 2, -1⟩) rfl rfl
    ((congrArg φ hfl).trans hφy) ?_ (η := min η (1 / 2)) (lt_min hη one_half_pos)
    (min_le_right _ _) ?_ ?_ ?_
    fun s' V' a' c' f' h1 h0 h2 => ih s' V' a' c' f' h1
      (h0.trans (ncard_image_of_injective _ φ.injective)) ?_
  · rintro n _ ⟨w, hw, rfl⟩ h1 h2
    rw [hLa n w (hseg w (Or.inr (mem_iUnion.2 ⟨n, hw⟩)) h1 h2) hw, hφy]
  · intro n z hz h2
    obtain ⟨h3, h4⟩ := hup n z hz (h1.trans h2)
    rw [Function.comp_apply, hφ _ h4.ge]
    exact ⟨h3, h4⟩
  · rintro z (⟨w, hw, rfl⟩ | ⟨n, rfl⟩)
    exacts [(hVη w (Or.inl hw)).trans_le h1, (hVη _ (Or.inr ⟨n, rfl⟩)).trans_le h1]
  · rintro _ ⟨w, hw, rfl⟩ h2
    by_contra! h3
    exact hLV w (hseg w (Or.inl hw) h2 h3) hw
  · simpa only [Function.comp_apply, im_neg_iff_of_fix hφ] using h2

/-- **Removing a joint.** -/
theorem isDrawn_of_joint [Finite Λ]
    (h : IsStarGraph {z | z.im < 0} (fun k => (k : ℂ)) s.length V a c f)
    {l₀ : Λ} (hl₀ : (f l₀).im < 0)
    (ih : ∀ (s' : List Unit) (V' : Set ℂ) (a' : Λ → Set ℂ) (c' f' : Λ → ℂ),
      IsStarGraph {z | z.im < 0} (fun k => (k : ℂ)) s'.length V' a' c' f' → V'.ncard = V.ncard →
      {n | (f' n).im < 0} ⊂ {n | (f n).im < 0} →
      IsDrawn (S := plainSignature) s' V' (V' ∪ ⋃ n, a' n)) :
    IsDrawn (S := plainSignature) s V (V ∪ ⋃ n, a n) := by
  obtain ⟨φ, hφ, -, η, hη, hVη, hup⟩ := h.exists_upright (B := ∅) isClosed_empty
  have h' := h.map hφ
  obtain ⟨l, hl, y, hyl, hyc, p, hp, L, hL, hL0, hLV, hLa⟩ := h'.exists_hair hη (l₀ := l₀)
    (by
      rintro z (⟨w, hw, rfl⟩ | ⟨n, rfl⟩)
      exacts [hVη w (Or.inl hw), hVη _ (Or.inr ⟨n, rfl⟩)])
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
  rw [image_union, image_iUnion, ← hun, ← List.take_append_drop p s]
  rw [← List.take_append_drop p s] at h''
  have hlen : (s.take p).length = p := by simp [hp]
  refine h''.isDrawn_of_hair hfl rfl (by rwa [hlen]) (by rwa [hlen]) hLV (fun n z hz hzn => ?_)
    fun s' V' a' c' f' h1 h0 h2 => ih s' V' a' c' f' h1
      (h0.trans (ncard_image_of_injective _ φ.injective)) (by simpa only [hset] using h2)
  obtain ⟨m, hm⟩ := mem_iUnion.1 (hun.subset (mem_iUnion.2 ⟨n, hzn⟩))
  exact hLa m z hz hm

end Skein.IsStarGraph
