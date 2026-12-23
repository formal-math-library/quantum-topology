/-
Chords of the closed unit disc, and straightening of disjoint crosscuts.
-/
import Canon.Lemmas.Jordan.ArcChain
import Canon.Lemmas.Jordan.ConvexCrosscut
import Canon.Lemmas.MarkedSurface.ArcCurve.TriangleDisc

/-!
# Chords of the disc

An affine function vanishing on the chord between two points of the unit circle tells the two
sides of the chord.  Finitely many crosscuts of the disc which meet one another only on the
circle, no two with the same pair of ends, are straightened to chords by one homeomorphism of
the plane which moves only points of the open disc.

## Main results

* `Surface.TriangleDisc.exists_sign_sideArc`: a chord separates an arc of a side from the rest of
  the circle.
* `Surface.TriangleDisc.exists_homeomorph_chords`: the straightening.
-/

open Set Metric Topology

namespace Surface.TriangleDisc

/-- The affine function of `z` which vanishes on the line through `p` and `q`. -/
def chordForm (p q z : ℂ) : ℝ :=
  (q - p).re * (z - p).im - (q - p).im * (z - p).re

/-- The function is affine. -/
theorem chordForm_combo (p q z w : ℂ) {a b : ℝ} (hab : a + b = 1) :
    chordForm p q (a • z + b • w) = a * chordForm p q z + b * chordForm p q w := by
  simp only [chordForm, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.real_smul, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  linear_combination ((q.re - p.re) * p.im - (q.im - p.im) * p.re) * hab

/-- The function is continuous. -/
theorem continuous_chordForm (p q : ℂ) : Continuous (chordForm p q) := by
  unfold chordForm
  fun_prop

/-- The function vanishes at the first end. -/
theorem chordForm_left (p q : ℂ) : chordForm p q p = 0 := by simp [chordForm]

/-- The function vanishes at the second end. -/
theorem chordForm_right (p q : ℂ) : chordForm p q q = 0 := by
  simp [chordForm]
  ring

/-- The function vanishes on the chord. -/
theorem chordForm_eq_zero_of_mem_segment {p q z : ℂ} (hz : z ∈ segment ℝ p q) :
    chordForm p q z = 0 := by
  obtain ⟨a, b, -, -, hab, rfl⟩ := hz
  rw [chordForm_combo p q p q hab, chordForm_left, chordForm_right, mul_zero, mul_zero, add_zero]

variable {p q : ℂ}

/-- The zeros of the function in the closed disc form the chord. -/
theorem mem_segment_of_chordForm_eq_zero (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hpq : p ≠ q) {z : ℂ}
    (hz : ‖z‖ ≤ 1) (h : chordForm p q z = 0) : z ∈ segment ℝ p q := by
  have hd : 0 < Complex.normSq (q - p) := Complex.normSq_pos.2 (sub_ne_zero.2 hpq.symm)
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t * Complex.normSq (q - p) =
      (q - p).re * (z - p).re + (q - p).im * (z - p).im :=
    ⟨_, div_mul_cancel₀ _ hd.ne'⟩
  have hz' : z = p + (t : ℂ) * (q - p) := by
    have h' := h
    simp only [chordForm] at h'
    simp only [Complex.normSq_apply] at ht hd
    apply Complex.ext
    · have : (z - p).re * ((q - p).re * (q - p).re + (q - p).im * (q - p).im) =
          t * (q - p).re * ((q - p).re * (q - p).re + (q - p).im * (q - p).im) := by
        linear_combination (-(q - p).re) * ht - (q - p).im * h'
      have := mul_right_cancel₀ hd.ne' this
      simp only [Complex.sub_re] at this
      simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.sub_re]
      linarith
    · have : (z - p).im * ((q - p).re * (q - p).re + (q - p).im * (q - p).im) =
          t * (q - p).im * ((q - p).re * (q - p).re + (q - p).im * (q - p).im) := by
        linear_combination (-(q - p).im) * ht + (q - p).re * h'
      have := mul_right_cancel₀ hd.ne' this
      simp only [Complex.sub_im] at this
      simp only [Complex.add_im, Complex.im_ofReal_mul, Complex.sub_im]
      linarith
  have hp2 : p.re * p.re + p.im * p.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hp, one_pow]
  have hq2 : q.re * q.re + q.im * q.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hq, one_pow]
  have hz2 : z.re * z.re + z.im * z.im ≤ 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
    exact pow_le_one₀ (norm_nonneg _) hz
  rw [hz'] at hz2
  simp only [Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
    Complex.sub_re, Complex.sub_im] at hz2
  rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at hd
  have htt : 0 ≤ t * (1 - t) := by
    by_contra hc
    have h3 : t * (1 - t) * ((q.re - p.re) * (q.re - p.re) + (q.im - p.im) * (q.im - p.im)) < 0 :=
      mul_neg_of_neg_of_pos (not_le.1 hc) hd
    have h4 : (1 - t) * (p.re * p.re + p.im * p.im) + t * (q.re * q.re + q.im * q.im) = 1 := by
      rw [hp2, hq2]
      ring
    linarith
  refine ⟨1 - t, t, by nlinarith, by nlinarith, by ring, ?_⟩
  rw [hz', Complex.real_smul, Complex.real_smul]
  push_cast
  ring

/-- On the circle the function vanishes only at the two ends. -/
theorem eq_or_eq_of_chordForm_eq_zero (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hpq : p ≠ q) {z : ℂ}
    (hz : ‖z‖ = 1) (h : chordForm p q z = 0) : z = p ∨ z = q := by
  by_contra hne
  push Not at hne
  obtain ⟨a, b, ha, hb, hab, hzab⟩ := mem_segment_of_chordForm_eq_zero hp hq hpq hz.le h
  have ha0 : 0 < a := lt_of_le_of_ne ha fun e => hne.2 (by
    rw [← hzab, ← e, show b = 1 by linarith]; simp)
  have hb0 : 0 < b := lt_of_le_of_ne hb fun e => hne.1 (by
    rw [← hzab, ← e, show a = 1 by linarith]; simp)
  have := norm_combo_lt_of_ne hp.le hq.le hpq ha0 hb0 hab
  rw [hzab, hz] at this
  exact lt_irrefl _ this

/-- The open chord lies in the open disc. -/
theorem norm_lt_one_of_mem_segment (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hpq : p ≠ q) {z : ℂ}
    (hz : z ∈ segment ℝ p q) (hzp : z ≠ p) (hzq : z ≠ q) : ‖z‖ < 1 := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
  refine norm_combo_lt_of_ne hp.le hq.le hpq (lt_of_le_of_ne ha fun e => hzq ?_)
    (lt_of_le_of_ne hb fun e => hzp ?_) hab
  · rw [← e, show b = 1 by linarith]; simp
  · rw [← e, show a = 1 by linarith]; simp

/-- The circle has points on both sides of a chord. -/
theorem exists_chordForm_pos_neg (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hpq : p ≠ q) :
    (∃ z, ‖z‖ = 1 ∧ 0 < chordForm p q z) ∧ ∃ z, ‖z‖ = 1 ∧ chordForm p q z < 0 := by
  have hp2 : p.re * p.re + p.im * p.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hp, one_pow]
  have hq2 : q.re * q.re + q.im * q.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hq, one_pow]
  obtain ⟨L, hL⟩ : ∃ L, L = ‖q - p‖ := ⟨_, rfl⟩
  have hL0 : 0 < L := hL ▸ norm_pos_iff.2 (sub_ne_zero.2 hpq.symm)
  have hL2 : (q - p).re * (q - p).re + (q - p).im * (q - p).im = L * L := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hL]
    ring
  obtain ⟨m, hm⟩ : ∃ m, m = ((L⁻¹ : ℝ) : ℂ) * (Complex.I * (q - p)) := ⟨_, rfl⟩
  have hmn : ‖m‖ = 1 := by
    rw [hm, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 hL0), ← hL, inv_mul_cancel₀ hL0.ne']
  obtain ⟨C, hC⟩ : ∃ C, C = (q - p).re * p.im - (q - p).im * p.re := ⟨_, rfl⟩
  have hval : chordForm p q m = L - C ∧ chordForm p q (-m) = -L - C := by
    rw [hC]
    simp only [chordForm, hm, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
      Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.I_mul_re, Complex.I_mul_im]
    simp only [Complex.sub_re, Complex.sub_im] at hL2
    have e : L⁻¹ * ((q.re - p.re) * (q.re - p.re) + (q.im - p.im) * (q.im - p.im)) = L := by
      rw [hL2]
      field_simp
    constructor
    · linear_combination e
    · linear_combination -e
  have hdot : (q - p).re * p.re + (q - p).im * p.im = -(L * L) / 2 := by
    simp only [Complex.sub_re, Complex.sub_im] at hL2 ⊢
    linear_combination (1 / 2 : ℝ) * hq2 - (1 / 2 : ℝ) * hp2 - (1 / 2 : ℝ) * hL2
  have hCL : C ^ 2 < L ^ 2 := by
    have : C ^ 2 + ((q - p).re * p.re + (q - p).im * p.im) ^ 2 = L ^ 2 := by
      rw [hC]
      linear_combination ((q - p).re ^ 2 + (q - p).im ^ 2) * hp2 + hL2
    rw [hdot] at this
    have h4 : 0 < (-(L * L) / 2) ^ 2 := sq_pos_of_neg (by linarith [mul_pos hL0 hL0])
    linarith
  obtain ⟨h1, h2⟩ := abs_lt.1 (abs_lt_of_sq_lt_sq hCL hL0.le)
  exact ⟨⟨m, hmn, by rw [hval.1]; linarith⟩, ⟨-m, by rw [norm_neg, hmn], by rw [hval.2]; linarith⟩⟩

/-- A continuous function without zeros on a preconnected set has one sign there. -/
theorem forall_pos_or_forall_neg {X : Type*} [TopologicalSpace X] {f : X → ℝ} (hf : Continuous f)
    {A : Set X} (hA : IsPreconnected A) (h0 : ∀ z ∈ A, f z ≠ 0) :
    (∀ z ∈ A, 0 < f z) ∨ ∀ z ∈ A, f z < 0 := by
  by_contra h
  push Not at h
  obtain ⟨⟨a, ha, hfa⟩, b, hb, hfb⟩ := h
  obtain ⟨c, hc, hfc⟩ := hA.intermediate_value₂ ha hb hf.continuousOn continuousOn_const
    (show f a ≤ (fun _ => (0 : ℝ)) a from hfa) (show (fun _ => (0 : ℝ)) b ≤ f b from hfb)
  exact h0 c hc hfc

/-- **A chord separates an arc of a side from the rest of the circle.**  For `0 ≤ a < b ≤ 1` there
is a sign `σ` such that `σ` times the function of the chord joining the points at `a` and `b` of
the side `k` is positive strictly between them and negative on the rest of the circle. -/
theorem exists_sign_sideArc (k : Fin 3) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ σ : ℝ, (∀ t ∈ Ioo a b, 0 < σ * chordForm (sideArc k a) (sideArc k b) (sideArc k t)) ∧
      ∀ z, ‖z‖ = 1 → z ∉ sideArc k '' Icc a b →
        σ * chordForm (sideArc k a) (sideArc k b) z < 0 := by
  set p := sideArc k a with hp'
  set q := sideArc k b with hq'
  have hsub : sideArc k '' Icc a b ⊆ sphere (0 : ℂ) 1 := by
    rintro _ ⟨t, ht, rfl⟩
    exact sideArc_mem_sphere k ⟨ha.trans ht.1, ht.2.trans hb⟩
  have harc : Jordan.IsArc (sideArc k '' Icc a b) p q :=
    Jordan.IsArc.of_Icc hab (continuous_sideArc k).continuousOn (sideArc_injective k).injOn
  obtain ⟨A', hA', hun, hint⟩ := (Jordan.isJordanCurve_sphere one_pos).exists_arc_compl harc hsub
  have hp : ‖p‖ = 1 := mem_sphere_zero_iff_norm.1 (hsub harc.left_mem)
  have hq : ‖q‖ = 1 := mem_sphere_zero_iff_norm.1 (hsub harc.right_mem)
  have hA'n : ∀ z ∈ A', ‖z‖ = 1 := fun z hz =>
    mem_sphere_zero_iff_norm.1 (hun ▸ Or.inr hz : z ∈ sphere (0 : ℂ) 1)
  have hin : ∀ t ∈ Ioo a b, sideArc k t ∈ sideArc k '' Icc a b \ {p, q} := fun t ht =>
    ⟨⟨t, Ioo_subset_Icc_self ht, rfl⟩, fun h => h.elim (fun e => ht.1.ne' (sideArc_injective k e))
      fun e => ht.2.ne (sideArc_injective k e)⟩
  have hnz : ∀ z, ‖z‖ = 1 → z ∉ ({p, q} : Set ℂ) → chordForm p q z ≠ 0 := fun z hz hzpq h0 =>
    hzpq (eq_or_eq_of_chordForm_eq_zero hp hq harc.ne hz h0)
  have hc := continuous_chordForm p q
  have hA := forall_pos_or_forall_neg hc harc.isPreconnected_diff fun z hz =>
    hnz z (mem_sphere_zero_iff_norm.1 (hsub hz.1)) hz.2
  have hB := forall_pos_or_forall_neg hc hA'.isPreconnected_diff fun z hz =>
    hnz z (hA'n z hz.1) hz.2
  have hout : ∀ z, ‖z‖ = 1 → z ∉ sideArc k '' Icc a b → z ∈ A' \ {p, q} := fun z hz hza =>
    ⟨(hun.symm ▸ mem_sphere_zero_iff_norm.2 hz : z ∈ sideArc k '' Icc a b ∪ A').resolve_left hza,
      fun h => hza (h.elim (fun e => e ▸ harc.left_mem) fun e => e ▸ harc.right_mem)⟩
  have hall : ∀ z, ‖z‖ = 1 → chordForm p q z ≠ 0 →
      z ∈ sideArc k '' Icc a b \ {p, q} ∨ z ∈ A' \ {p, q} := by
    intro z hz h0
    have hzpq : z ∉ ({p, q} : Set ℂ) := fun h => h0 (h.elim
      (fun e => e ▸ chordForm_left p q) fun e => e ▸ chordForm_right p q)
    rcases (hun.symm ▸ mem_sphere_zero_iff_norm.2 hz : z ∈ sideArc k '' Icc a b ∪ A') with h | h
    · exact Or.inl ⟨h, hzpq⟩
    · exact Or.inr ⟨h, hzpq⟩
  obtain ⟨⟨u, hu, hu0⟩, v, hv, hv0⟩ := exists_chordForm_pos_neg hp hq harc.ne
  rcases hA with hA | hA <;> rcases hB with hB | hB
  · rcases hall v hv hv0.ne with h | h
    · linarith [hA v h]
    · linarith [hB v h]
  · exact ⟨1, fun t ht => by rw [one_mul]; exact hA _ (hin t ht),
      fun z hz hza => by rw [one_mul]; exact hB _ (hout z hz hza)⟩
  · exact ⟨-1, fun t ht => by linarith [hA _ (hin t ht)],
      fun z hz hza => by linarith [hB _ (hout z hz hza)]⟩
  · rcases hall u hu hu0.ne' with h | h
    · linarith [hA u h]
    · linarith [hB u h]

/-- A point on the line of a chord is not inside either of its closed half planes. -/
theorem notMem_interior_of_chordForm_eq_zero (hpq : p ≠ q) {σ : ℝ} (hσ : σ ≠ 0) {z : ℂ}
    (h : chordForm p q z = 0) : z ∉ interior {w | 0 ≤ σ * chordForm p q w} := by
  intro hz
  have hd : 0 < Complex.normSq (q - p) := Complex.normSq_pos.2 (sub_ne_zero.2 hpq.symm)
  have hc : Continuous fun t : ℝ => z - (t : ℂ) * ((σ : ℂ) * (Complex.I * (q - p))) := by fun_prop
  have hev : ∀ᶠ t : ℝ in 𝓝 0,
      z - (t : ℂ) * ((σ : ℂ) * (Complex.I * (q - p))) ∈ {w | 0 ≤ σ * chordForm p q w} :=
    hc.continuousAt.preimage_mem_nhds (by simpa using mem_interior_iff_mem_nhds.1 hz)
  obtain ⟨t, ht, htpos⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  have e : σ * chordForm p q (z - (t : ℂ) * ((σ : ℂ) * (Complex.I * (q - p)))) =
      -(t * (σ * σ) * Complex.normSq (q - p)) := by
    simp only [chordForm, Complex.sub_re, Complex.sub_im, Complex.re_ofReal_mul,
      Complex.im_ofReal_mul, Complex.I_mul_re, Complex.I_mul_im, Complex.normSq_apply] at h ⊢
    linear_combination σ * h
  have h1 : (0 : ℝ) ≤ σ * chordForm p q (z - (t : ℂ) * ((σ : ℂ) * (Complex.I * (q - p)))) := ht
  rw [e] at h1
  have h2 : 0 < t * (σ * σ) * Complex.normSq (q - p) :=
    mul_pos (mul_pos htpos (mul_self_pos.2 hσ)) hd
  linarith

/-- **Straightening disjoint crosscuts.**  Finitely many crosscuts of the unit disc which meet
one another only on the circle, no two with the same pair of ends, are carried onto their chords
by one homeomorphism of the plane which moves only points of the open disc. -/
theorem exists_homeomorph_chords {ι : Type*} (s : Finset ι) (L : ι → Set ℂ) (p q : ι → ℂ)
    (hL : ∀ i ∈ s, Jordan.IsArc (L i) (p i) (q i))
    (hLb : ∀ i ∈ s, L i ⊆ ball (0 : ℂ) 1 ∪ {p i, q i})
    (hp : ∀ i ∈ s, ‖p i‖ = 1) (hq : ∀ i ∈ s, ‖q i‖ = 1)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → L i ∩ L j ⊆ sphere (0 : ℂ) 1)
    (hne : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ({p i, q i} : Set ℂ) ≠ {p j, q j}) :
    ∃ H : ℂ ≃ₜ ℂ, (∀ z, 1 ≤ ‖z‖ → H z = z) ∧ ∀ i ∈ s, H '' L i = segment ℝ (p i) (q i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨Homeomorph.refl ℂ, fun _ _ => rfl, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | @insert i₀ s hi₀ ih =>
    have hs : ∀ i ∈ s, i ∈ insert i₀ s := fun i => Finset.mem_insert_of_mem
    have h₀ : i₀ ∈ insert i₀ s := Finset.mem_insert_self i₀ s
    obtain ⟨H, hH, hHs⟩ := ih (fun i hi => hL i (hs i hi)) (fun i hi => hLb i (hs i hi))
      (fun i hi => hp i (hs i hi)) (fun i hi => hq i (hs i hi))
      (fun i hi j hj => hdisj i (hs i hi) j (hs j hj))
      (fun i hi j hj => hne i (hs i hi) j (hs j hj))
    have hHb : ∀ z, ‖z‖ < 1 → ‖H z‖ < 1 := fun z hz => not_le.1 fun h =>
      (not_le.2 hz) (by rwa [H.injective (hH _ h)] at h)
    have hHp : H (p i₀) = p i₀ := hH _ (hp i₀ h₀).ge
    have hHq : H (q i₀) = q i₀ := hH _ (hq i₀ h₀).ge
    -- the new crosscut, and the sides of the chords on which it runs
    set L' := H '' L i₀ with hL'
    have harc : Jordan.IsArc L' (p i₀) (q i₀) := by
      obtain ⟨γ, hγc, hγi, hγL, hγ0, hγ1⟩ := hL i₀ h₀
      exact ⟨H ∘ γ, H.continuous.comp_continuousOn hγc, H.injective.comp_injOn hγi,
        by rw [image_comp, hγL], by simp [hγ0, hHp], by simp [hγ1, hHq]⟩
    have hL'b : L' ⊆ ball (0 : ℂ) 1 ∪ {p i₀, q i₀} := by
      rintro _ ⟨z, hz, rfl⟩
      rcases hLb i₀ h₀ hz with h | rfl | rfl
      · exact Or.inl (mem_ball_zero_iff.2 (hHb z (mem_ball_zero_iff.1 h)))
      · exact Or.inr (Or.inl hHp)
      · exact Or.inr (Or.inr hHq)
    have hball : ∀ z ∈ L' \ {p i₀, q i₀}, ‖z‖ < 1 := fun z hz =>
      mem_ball_zero_iff.1 ((hL'b hz.1).resolve_right hz.2)
    have hnz : ∀ j ∈ s, ∀ z ∈ L' \ {p i₀, q i₀}, chordForm (p j) (q j) z ≠ 0 := by
      intro j hj z hz h0
      have hzseg := mem_segment_of_chordForm_eq_zero (hp j (hs j hj)) (hq j (hs j hj))
        (hL j (hs j hj)).ne (hball z hz).le h0
      rw [← hHs j hj] at hzseg
      obtain ⟨y, hy, rfl⟩ := hz.1
      obtain ⟨y', hy', hyy'⟩ := hzseg
      rw [H.injective hyy'] at hy'
      have h1 : ‖y‖ = 1 := mem_sphere_zero_iff_norm.1
        (hdisj i₀ h₀ j (hs j hj) (fun e => hi₀ (e ▸ hj)) ⟨hy, hy'⟩)
      have h2 := hball _ hz
      rw [hH y h1.ge, h1] at h2
      exact lt_irrefl _ h2
    have hsign : ∀ j : ι, ∃ σ : ℝ, σ ≠ 0 ∧
        (j ∈ s → ∀ z ∈ L' \ {p i₀, q i₀}, 0 < σ * chordForm (p j) (q j) z) := by
      intro j
      by_cases hj : j ∈ s
      · rcases forall_pos_or_forall_neg (continuous_chordForm (p j) (q j))
          harc.isPreconnected_diff (hnz j hj) with h | h
        · exact ⟨1, one_ne_zero, fun _ z hz => by rw [one_mul]; exact h z hz⟩
        · exact ⟨-1, by norm_num, fun _ z hz => by linarith [h z hz]⟩
      · exact ⟨1, one_ne_zero, fun h => absurd h hj⟩
    choose σ hσ hσpos using hsign
    set R : Set ℂ := {z | ‖z‖ ≤ 1 ∧ ∀ j ∈ s, 0 ≤ σ j * chordForm (p j) (q j) z} with hR
    have hRc : IsCompact R := by
      refine (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset ?_
        fun z hz => mem_closedBall_zero_iff.2 hz.1
      simp only [hR, ofPred_and, ofPred_forall]
      exact (isClosed_le continuous_norm continuous_const).inter (isClosed_biInter fun j _ =>
        isClosed_le continuous_const (continuous_const.mul (continuous_chordForm _ _)))
    have hRconv : Convex ℝ R := by
      rintro z ⟨hz, hzs⟩ w ⟨hw, hws⟩ a b ha hb hab
      refine ⟨mem_closedBall_zero_iff.1 (convex_closedBall (0 : ℂ) 1
        (mem_closedBall_zero_iff.2 hz) (mem_closedBall_zero_iff.2 hw) ha hb hab), fun j hj => ?_⟩
      rw [chordForm_combo _ _ _ _ hab, mul_add, mul_left_comm, mul_left_comm (σ j) b]
      exact add_nonneg (mul_nonneg ha (hzs j hj)) (mul_nonneg hb (hws j hj))
    set O : Set ℂ := {z | ‖z‖ < 1 ∧ ∀ j ∈ s, 0 < σ j * chordForm (p j) (q j) z} with hO
    have hOR : O ⊆ interior R := by
      refine interior_maximal (fun z hz => ⟨hz.1.le, fun j hj => (hz.2 j hj).le⟩) ?_
      simp only [hO, ofPred_and, ofPred_forall]
      exact (isOpen_lt continuous_norm continuous_const).inter (isOpen_biInter_finset fun j _ =>
        isOpen_lt continuous_const (continuous_const.mul (continuous_chordForm _ _)))
    have hL'O : L' ⊆ O ∪ {p i₀, q i₀} := fun z hz => by
      by_cases h : z ∈ ({p i₀, q i₀} : Set ℂ)
      · exact Or.inr h
      · exact Or.inl ⟨hball z ⟨hz, h⟩, fun j hj => hσpos j hj z ⟨hz, h⟩⟩
    have hL'R : L' ⊆ R := by
      have h1 : L' \ {p i₀, q i₀} ⊆ R := fun z hz =>
        ⟨(hball z hz).le, fun j hj => (hσpos j hj z hz).le⟩
      obtain ⟨γ, hγc, hγi, hγL, hγ0, hγ1⟩ := harc
      have h2 : γ '' Ioo 0 1 ⊆ R := by
        rintro _ ⟨t, ht, rfl⟩
        refine h1 ⟨hγL ▸ mem_image_of_mem γ (Ioo_subset_Icc_self ht), ?_⟩
        rintro (h | h)
        · exact ht.1.ne' (hγi (Ioo_subset_Icc_self ht) (left_mem_Icc.2 zero_le_one)
            (h.trans hγ0.symm))
        · exact ht.2.ne (hγi (Ioo_subset_Icc_self ht) (right_mem_Icc.2 zero_le_one)
            (h.trans hγ1.symm))
      calc L' = γ '' closure (Ioo 0 1) := by rw [closure_Ioo zero_ne_one, hγL]
        _ ⊆ closure (γ '' Ioo 0 1) :=
          ContinuousOn.image_closure (by rwa [closure_Ioo zero_ne_one])
        _ ⊆ R := hRc.isClosed.closure_subset_iff.2 h2
    have hfr : ∀ z ∈ R, ‖z‖ = 1 → z ∈ frontier R := fun z hz h1 =>
      ⟨subset_closure hz, fun h => by
        have h' := interior_mono (fun w (hw : w ∈ R) => mem_closedBall_zero_iff.2 hw.1) h
        rw [interior_closedBall _ one_ne_zero, mem_ball_zero_iff] at h'
        linarith⟩
    have hseg : segment ℝ (p i₀) (q i₀) ⊆ O ∪ {p i₀, q i₀} := by
      intro z hz
      by_cases h : z ∈ ({p i₀, q i₀} : Set ℂ)
      · exact Or.inr h
      · have hzp : z ≠ p i₀ := fun e => h (Or.inl e)
        have hzq : z ≠ q i₀ := fun e => h (Or.inr e)
        refine Or.inl ⟨norm_lt_one_of_mem_segment (hp i₀ h₀) (hq i₀ h₀) (hL i₀ h₀).ne hz hzp hzq,
          fun j hj => ?_⟩
        obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
        have ha0 : 0 < a := lt_of_le_of_ne ha fun e => hzq (by
          rw [← e, show b = 1 by linarith]; simp)
        have hb0 : 0 < b := lt_of_le_of_ne hb fun e => hzp (by
          rw [← e, show a = 1 by linarith]; simp)
        have h1 := (hL'R harc.left_mem).2 j hj
        have h2 := (hL'R harc.right_mem).2 j hj
        rw [chordForm_combo _ _ _ _ hab, mul_add, mul_left_comm, mul_left_comm (σ j) b]
        rcases lt_or_eq_of_le h1 with h1' | h1'
        · exact add_pos_of_pos_of_nonneg (mul_pos ha0 h1') (mul_nonneg hb h2)
        · rcases lt_or_eq_of_le h2 with h2' | h2'
          · exact add_pos_of_nonneg_of_pos (mul_nonneg ha h1) (mul_pos hb0 h2')
          · exfalso
            have hj' : j ≠ i₀ := fun e => hi₀ (e ▸ hj)
            have hz0 : ∀ w, ‖w‖ = 1 → σ j * chordForm (p j) (q j) w = 0 → w = p j ∨ w = q j :=
              fun w hw e => eq_or_eq_of_chordForm_eq_zero (hp j (hs j hj)) (hq j (hs j hj))
                (hL j (hs j hj)).ne hw ((mul_eq_zero.1 e).resolve_left (hσ j))
            refine hne j (hs j hj) i₀ h₀ hj' ?_
            rcases hz0 _ (hp i₀ h₀) h1'.symm with e | e <;>
              rcases hz0 _ (hq i₀ h₀) h2'.symm with e' | e'
            · exact absurd (e.trans e'.symm) (hL i₀ h₀).ne
            · rw [e, e']
            · rw [e, e', pair_comm]
            · exact absurd (e.trans e'.symm) (hL i₀ h₀).ne
    obtain ⟨Φ, hΦ, hΦL⟩ := Jordan.exists_homeomorph_crosscut_of_convex hRconv hRc harc
      (Jordan.isArc_segment (hL i₀ h₀).ne) (hfr _ (hL'R harc.left_mem) (hp i₀ h₀))
      (hfr _ (hL'R harc.right_mem) (hq i₀ h₀))
      (fun z hz => (hL'O hz).imp_left fun h => hOR h)
      (fun z hz => (hseg hz).imp_left fun h => hOR h)
    refine ⟨H.trans Φ, fun z hz => ?_, fun i hi => ?_⟩
    · show Φ (H z) = z
      rw [hH z hz]
      refine hΦ z fun h => ?_
      have h' := interior_mono (fun w (hw : w ∈ R) => mem_closedBall_zero_iff.2 hw.1) h
      rw [interior_closedBall _ one_ne_zero, mem_ball_zero_iff] at h'
      linarith
    · have himg : H.trans Φ '' L i = Φ '' (H '' L i) := (image_image Φ H (L i)).symm
      rw [himg]
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact hΦL
      · rw [hHs i hi]
        refine (image_congr fun z hz => hΦ z fun h => ?_).trans (image_id' _)
        exact notMem_interior_of_chordForm_eq_zero (hL i (hs i hi)).ne (hσ i)
          (chordForm_eq_zero_of_mem_segment hz)
          (interior_mono (fun w (hw : w ∈ R) => hw.2 i hi) h)

end Surface.TriangleDisc
