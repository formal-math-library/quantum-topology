/-
Secant lifts when a simple loop of a curve of the upper half-plane is cut off.
-/
import Canon.Lemmas.Teichmuller.SecantSimple
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Cutting a loop off a curve

Let a continuous curve of the upper half-plane come back to one of its points after a simple loop
and cross itself there.  Without the loop it is again a continuous curve, with a corner at the
point.  The secants of a small step have opposite frame lifts along the two curves: along the
closed loop alone the lift is `-1`, and at the crossing the three corners are followed in one
convex set of pairs of points.

## Main definition

* `Teichmuller.IsCrossingSquare c s t r g`: the curve crosses itself at the times `s` and `t`.

## Main result

* `Teichmuller.IsCrossingSquare.isFrameLiftOn_neg`: the loop changes the sign of the lift.
-/

open UpperHalfPlane Set
open scoped MatrixGroups

noncomputable section

namespace Teichmuller

/-- The curve `c` crosses itself at the times `s` and `t`: the branches of half-length `r` at these
times are the two axes of the square embedded in the space by `g`. -/
structure IsCrossingSquare {X : Type*} [TopologicalSpace X] (c : ℝ → X) (s t r : ℝ)
    (g : ℝ × ℝ → X) : Prop where
  pos : 0 < r
  continuousOn : ContinuousOn g (Icc (-r) r ×ˢ Icc (-r) r)
  injOn : InjOn g (Icc (-r) r ×ˢ Icc (-r) r)
  fst_axis : ∀ x ∈ Icc (-r) r, g (x, 0) = c (s + x)
  snd_axis : ∀ x ∈ Icc (-r) r, g (0, x) = c (t + x)

/-- The square of a crossing can be made smaller. -/
theorem IsCrossingSquare.mono {X : Type*} [TopologicalSpace X] {c : ℝ → X} {s t r : ℝ}
    {g : ℝ × ℝ → X} (h : IsCrossingSquare c s t r g) {r' : ℝ} (h0 : 0 < r') (hr : r' ≤ r) :
    IsCrossingSquare c s t r' g := by
  have hI : Icc (-r') r' ⊆ Icc (-r) r := Icc_subset_Icc (neg_le_neg hr) hr
  exact ⟨h0, h.continuousOn.mono (prod_mono hI hI), h.injOn.mono (prod_mono hI hI),
    fun x hx => h.fst_axis x (hI hx), fun x hx => h.snd_axis x (hI hx)⟩

variable {c : ℝ → ℍ} {s t : ℝ} {g : ℝ × ℝ → ℍ}

/-- The secants of a simple loop that is closed up with a corner have the frame lift `-1`. -/
theorem isFrameLiftOn_loop_eq_neg_one (hc : ContinuousOn c (Icc s t)) (hst : s < t)
    (he : c s = c t) (hinj : InjOn c (Ico s t)) {δ : ℝ} (hδ : 0 < δ) (hδ' : 2 * δ ≤ t - s)
    {M M' : SL(2, ℝ)}
    (h : IsFrameLiftOn c (fun x => secantDir (c x) (c (x + δ))) s (t - δ) M)
    (h' : IsFrameLiftOn c (fun x => secantDir (c x) (c (x + δ - (t - s)))) (t - δ) t M') :
    M' * M = -1 := by
  set T := t - s with hT
  have hT0 : 0 < T := sub_pos.2 hst
  set d : ℝ → ℍ := (fun u => c (s + T * u)) ∘ Int.fract with hd
  have hmem : ∀ u ∈ Icc (0 : ℝ) 1, s + T * u ∈ Icc s t := fun u hu =>
    ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
  have h01 : c (s + T * 0) = c (s + T * 1) := by rw [mul_zero, add_zero, mul_one, he]; congr 1; ring
  have hdc : Continuous d := ContinuousOn.comp_fract''
    (f := fun u : ℝ => c (s + T * u)) (hc.comp (by fun_prop) hmem) h01
  have hdper : Function.Periodic d 1 := fun u => by simp [hd]
  have hdu : ∀ u ∈ Icc (0 : ℝ) 1, d u = c (s + T * u) := fun u hu => by
    rcases hu.2.lt_or_eq with h1 | rfl
    · simp only [hd, Function.comp_apply, Int.fract_eq_self.2 ⟨hu.1, h1⟩]
    · simp only [hd, Function.comp_apply, Int.fract_one, h01]
  have hdinj : InjOn d (Ico 0 1) := fun u hu v hv e => by
    rw [hdu u ⟨hu.1, hu.2.le⟩, hdu v ⟨hv.1, hv.2.le⟩] at e
    have := hinj ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
      ⟨by nlinarith [hv.1], by nlinarith [hv.2]⟩ e
    exact mul_left_cancel₀ hT0.ne' (add_left_cancel this)
  -- one field of directions
  let w : ℝ → ℂ := fun x => secantDir (c x) (c (if x ≤ t - δ then x + δ else x + δ - T))
  have h1 : IsFrameLiftOn c w s (t - δ) M := h.congr (fun _ _ => rfl) fun x hx =>
    ⟨1, one_pos, by simp [w, hx.2]⟩
  have h2 : IsFrameLiftOn c w (t - δ) t M' := h'.congr (fun _ _ => rfl) fun x hx =>
    ⟨1, one_pos, by
      rcases hx.1.eq_or_lt with rfl | h0
      · simp [w, hT, he]
      · simp [w, not_le.2 h0]⟩
  have h3 := h1.trans h2 (by linarith) (by linarith)
  have h4 : IsFrameLiftOn c w (s + T * 0) (s + T * 1) (M' * M) := by
    rwa [mul_zero, add_zero, mul_one, hT, add_sub_cancel]
  refine isFrameLiftOn_secantDir_eq_neg_one hdc hdper hdinj (ε := δ / T) (div_pos hδ hT0)
    ((div_le_iff₀ hT0).2 (by linarith)) ((h4.comp_affine hT0.le).congr hdu fun u hu =>
      ⟨1, one_pos, ?_⟩)
  rw [Complex.ofReal_one, one_mul, hdu u hu]
  have hk : T * (δ / T) = δ := mul_div_cancel₀ _ hT0.ne'
  simp only [w]
  congr 1
  split_ifs with hx
  · have hu1 : u + δ / T ≤ 1 := by
      refine le_of_mul_le_mul_left ?_ hT0
      rw [mul_add, hk, mul_one]
      linarith
    rw [hdu _ ⟨add_nonneg hu.1 (div_pos hδ hT0).le, hu1⟩, mul_add, hk, add_assoc]
  · have hu1 : 1 < u + δ / T := by
      refine lt_of_mul_lt_mul_left ?_ hT0.le
      rw [mul_add, hk, mul_one]
      linarith
    have hk' : δ / T ≤ 1 := (div_le_one hT0).2 (by linarith)
    rw [← hdper.sub_eq, hdu _ ⟨by linarith, by linarith [hu.2]⟩]
    congr 1
    rw [mul_sub, mul_add, hk]
    ring

/-- The frame lifts of the secants along the two branches of a crossing and around its two corners
come from four matrices. -/
theorem IsCrossingSquare.exists_corners {δ : ℝ} (h : IsCrossingSquare c s t δ g) :
    ∃ P₁ P₂ P₃ P₄ : SL(2, ℝ),
      IsFrameLiftOn c (fun x => secantDir (c x) (c (x + δ))) (s - δ) s (P₂ * P₁⁻¹) ∧
      IsFrameLiftOn c (fun x => secantDir (c x) (c (x + δ))) (t - δ) t (P₄ * P₃⁻¹) ∧
      IsFrameLiftOn c (fun x => secantDir (c x) (c (x + (t - s) + δ))) (s - δ) s (P₄ * P₁⁻¹) ∧
      IsFrameLiftOn c (fun x => secantDir (c x) (c (x + δ - (t - s)))) (t - δ) t (P₂ * P₃⁻¹) := by
  have hδ0 := h.pos
  have h0 : (0 : ℝ) ∈ Icc (-δ) δ := ⟨by linarith, hδ0.le⟩
  -- the pairs of points of the square with one displacement
  let B : Set (ℝ × ℝ) := Icc (-δ) δ ×ˢ Icc (-δ) δ
  let K : Set ((ℝ × ℝ) × ℝ × ℝ) := (B ×ˢ B) ∩ ({q | q.1.1 ≤ q.2.1} ∩
    ({q | q.1.2 ≤ q.2.2} ∩ {q | q.2.1 - q.1.1 + (q.2.2 - q.1.2) = δ}))
  have hBc : IsCompact B := isCompact_Icc.prod isCompact_Icc
  have hBv : Convex ℝ B := (convex_Icc _ _).prod (convex_Icc _ _)
  have hK : IsCompact K := (hBc.prod hBc).inter_right
    ((isClosed_le (by fun_prop) (by fun_prop)).inter
      ((isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_eq (by fun_prop) (by fun_prop))))
  have hKv : Convex ℝ K := (hBv.prod hBv).inter fun x hx y hy a b ha hb hab => by
    obtain ⟨x1, x2, x3⟩ := hx
    obtain ⟨y1, y2, y3⟩ := hy
    refine ⟨add_le_add (mul_le_mul_of_nonneg_left x1 ha) (mul_le_mul_of_nonneg_left y1 hb),
      add_le_add (mul_le_mul_of_nonneg_left x2 ha) (mul_le_mul_of_nonneg_left y2 hb), ?_⟩
    simp only [mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] at x3 y3 ⊢
    linear_combination a * x3 + b * y3 + δ * hab
  have hg1 : ContinuousOn (fun q : (ℝ × ℝ) × ℝ × ℝ => g q.1) K :=
    h.continuousOn.comp continuousOn_fst fun q hq => hq.1.1
  have hg2 : ContinuousOn (fun q : (ℝ × ℝ) × ℝ × ℝ => g q.2) K :=
    h.continuousOn.comp continuousOn_snd fun q hq => hq.1.2
  obtain ⟨G, hG, hGc⟩ := exists_continuousOn_carriesFrame hK hKv hg1
    (continuousOn_secantDir hg1 hg2) fun q hq => secantDir_ne_zero fun e => hδ0.ne' (by
      have := h.injOn hq.1.2 hq.1.1 e
      rw [← hq.2.2.2, this]
      ring)
  have key : ∀ {γ : ℝ → (ℝ × ℝ) × ℝ × ℝ} {a : ℝ} {u v : ℝ → ℍ}, Continuous γ →
      (∀ τ ∈ Icc (-δ) 0, γ τ ∈ K ∧ g (γ τ).1 = u (a + τ) ∧ g (γ τ).2 = v (a + τ)) →
      IsFrameLiftOn u (fun x => secantDir (u x) (v x)) (a - δ) a (G (γ 0) * (G (γ (-δ)))⁻¹) := by
    intro γ a u v hγ hm
    have hm' : ∀ x ∈ Icc (a - δ) a, x - a ∈ Icc (-δ) 0 := fun x hx =>
      ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have := isFrameLiftOn_of_continuousOn_carriesFrame hG hGc (γ := fun x => γ (x - a))
      (a := a - δ) (b := a) (by linarith) (hγ.comp (by fun_prop)).continuousOn
      fun x hx => (hm _ (hm' x hx)).1
    rw [sub_self, sub_sub_cancel_left] at this
    refine this.congr (fun x hx => ?_) fun x hx => ⟨1, one_pos, ?_⟩
    · rw [(hm _ (hm' x hx)).2.1, add_sub_cancel]
    · rw [(hm _ (hm' x hx)).2.1, (hm _ (hm' x hx)).2.2, add_sub_cancel, Complex.ofReal_one, one_mul]
  have hI : ∀ τ ∈ Icc (-δ) 0, τ ∈ Icc (-δ) δ ∧ τ + δ ∈ Icc (-δ) δ ∧ 0 ≤ τ + δ := fun τ hτ =>
    ⟨⟨hτ.1, by linarith [hτ.2]⟩, ⟨by linarith [hτ.1], by linarith [hτ.2]⟩, by linarith [hτ.1]⟩
  -- straight on along the two branches, and around the two corners
  have k₁ := key (γ := fun τ => ((τ, 0), (τ + δ, 0))) (a := s) (u := c) (v := fun x => c (x + δ))
    (by fun_prop) fun τ hτ => by
      obtain ⟨h1, h2, h3⟩ := hI τ hτ
      refine ⟨⟨⟨⟨h1, h0⟩, h2, h0⟩, ?_, ?_, ?_⟩, h.fst_axis _ h1, ?_⟩
      · simp [hδ0.le]
      · simp
      · simp
      · rw [h.fst_axis _ h2, add_assoc]
  have k₂ := key (γ := fun τ => ((0, τ), (0, τ + δ))) (a := t) (u := c) (v := fun x => c (x + δ))
    (by fun_prop) fun τ hτ => by
      obtain ⟨h1, h2, h3⟩ := hI τ hτ
      refine ⟨⟨⟨⟨h0, h1⟩, h0, h2⟩, ?_, ?_, ?_⟩, h.snd_axis _ h1, ?_⟩
      · simp
      · simp [hδ0.le]
      · simp
      · rw [h.snd_axis _ h2, add_assoc]
  have k₃ := key (γ := fun τ => ((τ, 0), (0, τ + δ))) (a := s) (u := c)
    (v := fun x => c (x + (t - s) + δ)) (by fun_prop) fun τ hτ => by
      obtain ⟨h1, h2, h3⟩ := hI τ hτ
      refine ⟨⟨⟨⟨h1, h0⟩, h0, h2⟩, hτ.2, h3, ?_⟩, h.fst_axis _ h1, ?_⟩
      · simp
      · rw [h.snd_axis _ h2]
        congr 1
        ring
  have k₄ := key (γ := fun τ => ((0, τ), (τ + δ, 0))) (a := t) (u := c)
    (v := fun x => c (x + δ - (t - s))) (by fun_prop) fun τ hτ => by
      obtain ⟨h1, h2, h3⟩ := hI τ hτ
      refine ⟨⟨⟨⟨h0, h1⟩, h2, h0⟩, h3, hτ.2, ?_⟩, h.snd_axis _ h1, ?_⟩
      · simp
      · rw [h.fst_axis _ h2]
        congr 1
        ring
  simp only [zero_add, neg_add_cancel] at k₁ k₂ k₃ k₄
  exact ⟨_, _, _, _, k₁, k₂, k₃, k₄⟩

/-- **A simple loop changes the sign.**  Let the curve `c` come back at the time `t` to its point at
the time `s` after a simple loop, and cross itself there.  Then the frame lifts of its secants and
of the secants of the curve without the loop are opposite. -/
theorem IsCrossingSquare.isFrameLiftOn_neg {δ : ℝ} (h : IsCrossingSquare c s t δ g)
    (hc : ContinuousOn c (Icc s t)) (hδ : 2 * δ ≤ t - s) (hinj : InjOn c (Ico s t))
    {M M' : SL(2, ℝ)}
    (hM : IsFrameLiftOn c (fun x => secantDir (c x) (c (x + δ))) (s - δ) t M)
    (hM' : IsFrameLiftOn c (fun x => secantDir (c x) (c (x + (t - s) + δ))) (s - δ) s M') :
    M = -M' := by
  have hδ0 := h.pos
  have hst : s < t := by linarith
  have h0 : (0 : ℝ) ∈ Icc (-δ) δ := ⟨by linarith, hδ0.le⟩
  have hs : g (0, 0) = c s := by simpa using h.fst_axis 0 h0
  have he : c s = c t := hs.symm.trans (by simpa using h.snd_axis 0 h0)
  obtain ⟨P₁, P₂, P₃, P₄, k₁, k₂, k₃, k₄⟩ := h.exists_corners
  have hcδ : ContinuousOn (fun x => c (x + δ)) (Icc s (t - δ)) :=
    hc.comp (by fun_prop) fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨L, hL⟩ := exists_isFrameLiftOn (c := c) (u := fun x => secantDir (c x) (c (x + δ)))
    (show s ≤ t - δ by linarith) (hc.mono (Icc_subset_Icc_right (by linarith)))
    (continuousOn_secantDir (hc.mono (Icc_subset_Icc_right (by linarith))) hcδ)
    fun x hx => secantDir_ne_zero fun e => by
      have hx' : x ∈ Ico s t := ⟨hx.1, by linarith [hx.2]⟩
      rcases hx.2.lt_or_eq with h1 | rfl
      · linarith [hinj ⟨by linarith [hx.1], by linarith⟩ hx' e]
      · rw [sub_add_cancel, ← he] at e
        linarith [hinj ⟨le_rfl, hst⟩ hx' e]
  have hloop := isFrameLiftOn_loop_eq_neg_one hc hst he hinj hδ0 hδ hL k₄
  have hne : c s ≠ c (s - δ) := fun e => hδ0.ne' (by
    have h1 := h.fst_axis (-δ) ⟨le_rfl, by linarith⟩
    rw [← sub_eq_add_neg, ← e, ← hs] at h1
    simpa using congrArg Prod.fst (h.injOn ⟨⟨le_rfl, by linarith⟩, h0⟩ ⟨h0, h0⟩ h1))
  have hL' : L = -(P₃ * P₂⁻¹) := by
    have := congrArg (P₃ * P₂⁻¹ * ·) hloop
    simpa [mul_assoc] using this
  have h₁ : s - δ ≤ s := by linarith
  have h₂ : s ≤ t - δ := by linarith
  have h₃ : t - δ ≤ t := by linarith
  have u₁ : secantDir (c (s - δ)) (c (s - δ + δ)) ≠ 0 :=
    secantDir_ne_zero (by rwa [sub_add_cancel])
  have u₂ : secantDir (c (s - δ)) (c (s - δ + (t - s) + δ)) ≠ 0 :=
    secantDir_ne_zero (by rwa [show s - δ + (t - s) + δ = t by ring, ← he])
  have e₁ : M = P₄ * P₃⁻¹ * L * (P₂ * P₁⁻¹) :=
    hM.unique (h₁.trans hst.le) u₁ (k₁.trans (hL.trans k₂ h₂ h₃) h₁ hst.le)
  rw [e₁, hM'.unique h₁ u₂ k₃, hL']
  simp [mul_assoc]

end Teichmuller
