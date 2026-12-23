/-
The windings of a handle that belong to the closed way.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ClosedSlides
import Canon.Lemmas.SeibergWitten.HeegaardPlug.HandleWinding
import Canon.Lemmas.SeibergWitten.HeegaardPlug.WindingPath

/-!
# The windings of the closed way

The closed way slides the line of a still field to the other side of the axis of a handle, turns the
handle once, and slides the line to that of the next still field. Here are these three isotopies of
three-space. The heights near the plane are multiplied by functions, so that the moved fields have
length one along the moved lines, and the last one is a still field near the whole plane.

## Main definition

* `SeibergWitten.HeegaardPlug.Slide.IsWinding`: isotopies of a handle that belong to a slide.

## Main result

* `SeibergWitten.HeegaardPlug.Handle.exists_windings`: **the windings of the closed way**.
-/

open Complex Filter Manifold Set Topology
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {w d x : ℝ}

/-- The isotopy `Ψ` of a handle moves the lines of the neck as the slide `E` does. Near the plane
`p 2 = 0` it multiplies the heights by `k`. If they have been multiplied by `l` before, then the
moved still field for the point `x` has length one along the moved line. -/
structure Slide.IsWinding (E : Slide) (H : Handle w d) (x κ : ℝ) (l : ℝ × ℝ → ℝ)
    (k : ℝ → ℝ × ℝ → ℝ)
    (Ψ : ℝ → EuclideanSpace ℝ (Fin 3) ≃ₘ⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3)) : Prop where
  isIsotopy : IsCompactlySupportedIsotopy (𝓡 3) Ψ
  isWinding (s : ℝ) : HeegaardPlug.IsWinding (H.radius 1) (1 / 4) (Ψ s)
  apply_eq (s : ℝ) (p : EuclideanSpace ℝ (Fin 3))
    (hp : √(p 0 ^ 2 + p 1 ^ 2) ∉ Ioo (H.radius E.first) (H.radius E.last) ∨ 1 ≤ |p 2|) : Ψ s p = p
  contDiff (s : ℝ) : ContDiff ℝ ∞ (k s)
  mem_Icc (s : ℝ) (p : ℝ × ℝ) : k s p ∈ Icc (1 / 2) 2
  add_eq (s y t : ℝ) : k s (y + w, t) = k s (y, t)
  apply_neckPoint (s : ℝ) (z : ℂ) (t : ℝ) (ht : 0 ≤ t) (hz : |z.im| ≤ κ) :
    Ψ (Real.smoothTransition s) (neckPoint w H.radius (z, t)) = neckPoint w H.radius
      (⟨z.re + E.curve (s, t) - E.curve (0, t), k s (z.re, t) * z.im⟩, t)
  mul_density (s y t : ℝ) (h : |y - neckCurve d x t| < w / 6) :
    let c := neckCurve d x
    k s (y + E.curve (0, t) - c t, t) * l (y, t) * E.density s (y + E.curve (s, t) - c t) t *
      √(1 + deriv c t ^ 2) = 1

/-- Far from the axis, and far from the plane of a handle, are the points far from the origin. -/
private theorem Handle.le_or_le (H : Handle w d) {l : ℝ} (hl : 0 ≤ l)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : H.radius d + 4 * l ≤ ‖p‖) :
    H.radius d ≤ √(p 0 ^ 2 + p 1 ^ 2) ∨ 4 * l ≤ |p 2| := by
  by_contra! h
  have h1 : ‖p‖ ^ 2 = √(p 0 ^ 2 + p 1 ^ 2) ^ 2 + |p 2| ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Real.sq_sqrt (by positivity), sq_abs]
  nlinarith [norm_nonneg p, Real.sqrt_nonneg (p 0 ^ 2 + p 1 ^ 2), abs_nonneg (p 2)]

/-- A slide does not turn the inner part of the handle. -/
private theorem Slide.IsWinding.isWindingPath {E : Slide} (hE : E.IsFlat w d) {H : Handle w d}
    {κ : ℝ} {m : ℝ × ℝ → ℝ} {k : ℝ → ℝ × ℝ → ℝ}
    {Ψ : ℝ → EuclideanSpace ℝ (Fin 3) ≃ₘ⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3)}
    (h : E.IsWinding H x κ m k Ψ) {l : ℝ} (hl : 1 / 4 ≤ l) :
    IsWindingPath (H.radius 1) l (H.radius d + 4 * l) 0 Ψ where
  isIsotopy := h.isIsotopy
  isWinding s := (h.isWinding s).mono hl
  apply_eq s p hp _ := by
    rw [h.apply_eq s p (.inl fun h1 =>
      (hp.trans (H.strictMono_radius.monotone hE.one_le)).not_gt h1.1)]
    ext i
    fin_cases i <;> simp
  apply_of_le s p hp := by
    refine h.apply_eq s p ((H.le_or_le (by linarith) hp).imp (fun h1 h2 => h2.2.not_ge ?_) ?_)
    · exact (H.strictMono_radius.monotone (by linarith [hE.le_sub])).trans h1
    · exact le_trans (by linarith)

/-- Numbers that are nearly one. -/
private theorem sqrt_mem_Icc {a b : ℝ} (ha : |a| ≤ 1 / 8) (hb : |b - 1| ≤ 1 / 8) :
    √(a ^ 2 + b ^ 2) ∈ Icc (7 / 8) (8 / 7) := by
  have ha' := abs_le.1 ha
  have hb' := abs_le.1 hb
  exact ⟨Real.le_sqrt_of_sq_le (by nlinarith), (Real.sqrt_le_left (by norm_num)).2 (by nlinarith)⟩

/-- The inverse of the density of lines with the slope `m`. -/
private def Slide.size (E : Slide) (m y t : ℝ) : ℝ :=
  √((m + E.shear (y, t)) ^ 2 + E.width (y, t) ^ 2)

private theorem Slide.IsFlat.size_pos {E : Slide} (hE : E.IsFlat w d) (m y t : ℝ) :
    0 < E.size m y t := by
  have h1 : 0 < E.width (y, t) := by linarith [(abs_le.1 (hE.abs_width_sub_le y t)).1]
  exact Real.sqrt_pos.2 (by positivity)

private theorem Slide.IsFlat.contDiff_size {E : Slide} (hE : E.IsFlat w d) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => E.size p.1 p.2.1 p.2.2 :=
  (((contDiff_fst.add (hE.contDiff_shear.comp contDiff_snd)).pow 2).add
    ((hE.contDiff_width.comp contDiff_snd).pow 2)).sqrt fun p =>
      (Real.sqrt_pos.1 (hE.size_pos p.1 p.2.1 p.2.2)).ne'

private theorem Slide.IsFlat.size_add {E : Slide} (hE : E.IsFlat w d) (m y t : ℝ) :
    E.size m (y + w) t = E.size m y t := by
  simp only [size, hE.shear_add, hE.width_add]

/-- The slope of a line that slides to another one. -/
private theorem Slide.slope_eq {E : Slide} {C D : ℝ → ℝ} (hC : ContDiff ℝ ∞ C)
    (hD : ContDiff ℝ ∞ D) (h : ∀ s t, E.curve (s, t) = C t + Real.smoothTransition s * D t)
    (s t : ℝ) : E.slope s t = deriv C t + Real.smoothTransition s * deriv D t := by
  rw [slope, funext (h s)]
  exact ((hC.differentiable (by simp) t).hasDerivAt.add
    ((hD.differentiable (by simp) t).hasDerivAt.const_mul _)).deriv

/-- **Windings of a handle for a slide.** The heights are right for the moving line, and at the end
they are given by the function `r`. -/
private theorem Slide.IsFlat.exists_isWinding {E : Slide} (hE : E.IsFlat w d) (H : Handle w d)
    (hw : 0 < w) {C D : ℝ → ℝ} (hC : ContDiff ℝ ∞ C) (hD : ContDiff ℝ ∞ D)
    (hED : ∀ s t, E.curve (s, t) = C t + Real.smoothTransition s * D t) {r l : ℝ × ℝ → ℝ}
    (hr : ContDiff ℝ ∞ r) (hr0 : ∀ p, r p ∈ Icc ((7 / 8) ^ 3) ((8 / 7) ^ 2))
    (hrw : ∀ y t, r (y + w, t) = r (y, t))
    (hr1 : ∀ y t, t < E.first ∨ E.last < t → r (y, t) * E.size (deriv C t) y t = 1)
    (hrl : ∀ y t, |y - neckCurve d x t| < w / 6 →
      let a := E.size (deriv C t) (y + C t - neckCurve d x t) t
      r (y + C t - neckCurve d x t, t) * a = 1 ∧
        l (y, t) * √(1 + deriv (neckCurve d x) t ^ 2) = a) :
    ∃ κ > 0, ∃ k Ψ, (∀ κ' ≤ κ, E.IsWinding H x κ' l k Ψ) ∧ ∀ y t,
      k 1 (y, t) = E.size (deriv C t + deriv D t) (y + D t) t * r (y, t) := by
  let q := Real.smoothTransition
  have h0 : 0 < E.first := by linarith [hE.one_le]
  have hq (s : ℝ) : q s ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  have hdC : ContDiff ℝ ∞ (deriv C) := (contDiff_infty_iff_deriv.1 hC).2
  have hdD : ContDiff ℝ ∞ (deriv D) := (contDiff_infty_iff_deriv.1 hD).2
  have hslope := Slide.slope_eq hC hD hED
  -- nothing moves at the ends
  have hD0 (t : ℝ) (ht : t < E.first ∨ E.last < t) : D t = 0 := by
    have h1 := hE.curve_eq 1 t (fun h => ht.elim h.1.not_gt h.2.not_gt)
    rwa [hED, hED, Real.smoothTransition.one, Real.smoothTransition.zero, one_mul, zero_mul,
      add_right_inj] at h1
  have hends {f : ℝ → ℝ} (hf : Continuous f) (h : ∀ t, t < E.first ∨ E.last < t → f t = 0) (t : ℝ)
      (ht : t ≤ E.first ∨ E.last ≤ t) : f t = 0 := by
    have h1 : IsClosed {t | f t = 0} := isClosed_eq hf continuous_const
    obtain ht | ht := ht
    · exact (h1.closure_subset_iff.2 fun t ht => h t (.inl ht) : closure (Iio E.first) ⊆ _)
        (by rwa [closure_Iio])
    · exact (h1.closure_subset_iff.2 fun t ht => h t (.inr ht) : closure (Ioi E.last) ⊆ _)
        (by rwa [closure_Ioi])
  have hD1 := hends hD.continuous hD0
  have hD2 := hends hdD.continuous fun t ht => by
    have h1 : D =ᶠ[𝓝 t] fun _ => 0 := by
      obtain ht | ht := ht
      · exact (eventually_lt_nhds ht).mono fun t ht => hD0 t (.inl ht)
      · exact (eventually_gt_nhds ht).mono fun t ht => hD0 t (.inr ht)
    rw [h1.deriv_eq, deriv_const]
  -- the heights
  let a (p : ℝ × ℝ × ℝ) : ℝ :=
    E.size (deriv C p.2.2 + p.1 * deriv D p.2.2) (p.2.1 + p.1 * D p.2.2) p.2.2
  have ha0 := hE.size_pos
  have hsize := hE.contDiff_size
  have hsize1 {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (y t : ℝ) :
      E.size (deriv C t + s * deriv D t) y t ∈ Icc (7 / 8) (8 / 7) := by
    refine sqrt_mem_Icc ?_ (hE.abs_width_sub_le y t)
    have h1 := abs_le.1 (hE.abs_slope_add_le 0 y t)
    have h2 := abs_le.1 (hE.abs_slope_add_le 1 y t)
    simp only [hslope, Real.smoothTransition.zero, Real.smoothTransition.one] at h1 h2
    rw [abs_le]
    constructor <;> nlinarith [hs.1, hs.2]
  have hsecond : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.2 := contDiff_snd.comp contDiff_snd
  have hfirst : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.1 := contDiff_fst.comp contDiff_snd
  let k (p : ℝ × ℝ × ℝ) : ℝ := a p * ((1 - q p.1) * (E.size (deriv C p.2.2) p.2.1 p.2.2)⁻¹ +
    q p.1 * r p.2)
  have hr2 (p : ℝ × ℝ) : 0 < r p := by linarith [(hr0 p).1]
  have hk : ContDiff ℝ ∞ k := by
    refine (hsize.comp (((hdC.comp hsecond).add (contDiff_fst.mul (hdD.comp hsecond))).prodMk
      ((hfirst.add (contDiff_fst.mul (hD.comp hsecond))).prodMk hsecond))).mul
      (((contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst)).mul
        ((hsize.comp ((hdC.comp hsecond).prodMk contDiff_snd)).inv fun p => (ha0 _ _ _).ne')).add
          ((Real.smoothTransition.contDiff.comp contDiff_fst).mul (hr.comp contDiff_snd)))
  have hk0 (p) : 0 < k p := by
    refine mul_pos (ha0 _ _ _) ?_
    have h1 := inv_pos.2 (ha0 (deriv C p.2.2) p.2.1 p.2.2)
    obtain ⟨h2, h3⟩ := hq p.1
    obtain h4 | h4 := h2.eq_or_lt
    · rw [← h4]
      simpa using h1
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) h1.le) (mul_pos h4 (hr2 _))
  have hkw (s y t : ℝ) : k (s, y + w, t) = k (s, y, t) := by
    simp only [k, a, hrw, hE.size_add, add_right_comm y w]
  have hk1 (s y t : ℝ) (h : s = 0 ∨ t ≤ E.first ∨ E.last ≤ t) : k (s, y, t) = 1 := by
    have h1 := mul_inv_cancel₀ (ha0 (deriv C t) y t).ne'
    obtain rfl | h := h
    · simp [k, a, q, h1]
    · have h2 := hends (f := fun t => r (y, t) * E.size (deriv C t) y t - 1)
        (((hr.comp (contDiff_const.prodMk contDiff_id)).mul
          (hsize.comp (hdC.prodMk (contDiff_const.prodMk contDiff_id)))).sub
            contDiff_const).continuous (fun t ht => sub_eq_zero.2 (hr1 y t ht)) t h
      rw [sub_eq_zero] at h2
      simp only [k, a, hD1 t h, hD2 t h, mul_zero, add_zero]
      linear_combination (1 - q s) * h1 + q s * h2
  have hk2 (s) (hs : s ∈ Icc (0 : ℝ) 1) (p : ℝ × ℝ) : k (s, p) ∈ Icc (1 / 2) 2 := by
    have h1 := hsize1 hs (p.1 + s * D p.2) p.2
    have h2 := hsize1 (s := 0) (by simp) p.1 p.2
    rw [zero_mul, add_zero] at h2
    have h3 := ha0 (deriv C p.2) p.1 p.2
    have h4 : (E.size (deriv C p.2) p.1 p.2)⁻¹ ∈ Icc (7 / 8) (8 / 7) :=
      ⟨by rw [le_inv_comm₀ (by norm_num) h3]; linarith [h2.2],
        by rw [inv_le_comm₀ h3 (by norm_num)]; linarith [h2.1]⟩
    have h5 := hr0 p
    obtain ⟨h6, h7⟩ := hq s
    have h8 : (1 - q s) * (E.size (deriv C p.2) p.1 p.2)⁻¹ + q s * r p ∈
        Icc ((7 / 8) ^ 3) ((8 / 7) ^ 2) := by
      constructor <;> nlinarith [h4.1, h4.2, h5.1, h5.2]
    constructor
    · refine le_trans (by norm_num) (mul_le_mul h1.1 h8.1 (by norm_num) (by linarith [h1.1]))
    · refine (mul_le_mul h1.2 h8.2 ((by norm_num : (0 : ℝ) ≤ (7 / 8) ^ 3).trans h8.1)
        (by norm_num)).trans (by norm_num)
  obtain ⟨κ, hκ, Ψ, hΨ, hΨw, -, hΨa, hΨb, hΨn⟩ := exists_winding hw H.contDiff_radius
    H.deriv_radius_pos (H.radius_pos le_rfl) h0 hE.lt (l := 1 / 4) (by norm_num)
    (e := fun p => p.1 * D p.2) (contDiff_fst.mul (hD.comp contDiff_snd)) (α := fun _ => 0)
    (fun t => zero_mul _) (fun s t ht => by simp [hD1 t (.inl ht)])
    (fun s t ht => by simp [hD1 t (.inr ht)]) hk hk0 hkw hk1
  refine ⟨κ, hκ, fun s p => k (q s, p), Ψ, fun κ' hκ' => ⟨hΨ, fun s => ?_, fun s p hp => ?_,
    fun s => hk.comp (contDiff_const.prodMk contDiff_id), fun s p => hk2 _ (hq s) p,
    fun s y t => hkw _ y t, fun s z t ht hz => ?_, fun s y t h => ?_⟩, fun y t => ?_⟩
  · have h := hΨw s
    exact ⟨h.sq_add_sq, fun p hp => h.apply_two p (hp.imp_left fun hp =>
      hp.trans (H.strictMono_radius.monotone hE.one_le)), h.abs_apply_two_lt, h.apply_two_eq_zero⟩
  · by_cases h2 : √(p 0 ^ 2 + p 1 ^ 2) ≤ H.radius E.first
    · exact hΨa s rfl p h2
    · refine hΨb s p (hp.imp (fun h3 => ?_) fun h3 => by linarith)
      by_contra! h4
      exact h3 ⟨not_le.1 h2, h4⟩
  · refine (hΨn _ (hq s) z t ht (hz.trans hκ')).trans ?_
    have h2 : z.re + E.curve (s, t) - E.curve (0, t) = z.re + q s * D t := by
      rw [hED, hED, Real.smoothTransition.zero]
      ring
    rw [h2]
  · obtain ⟨h1, h2⟩ := hrl y t h
    have h3 : E.curve (0, t) = C t := by rw [hED, Real.smoothTransition.zero, zero_mul, add_zero]
    have h4 : y + E.curve (s, t) - neckCurve d x t = y + C t - neckCurve d x t + q s * D t := by
      rw [hED]
      ring
    have h5 := ha0 (deriv C t) (y + C t - neckCurve d x t) t
    have h6 := ha0 (deriv C t + q s * deriv D t) (y + C t - neckCurve d x t + q s * D t) t
    dsimp only
    rw [h3, h4, density, hslope]
    change a (q s, y + C t - neckCurve d x t, t) * _ * _ *
      (a (q s, y + C t - neckCurve d x t, t))⁻¹ * _ = 1
    rw [eq_inv_of_mul_eq_one_left h1, ← add_mul, sub_add_cancel, one_mul]
    have h7 : a (q s, y + C t - neckCurve d x t, t) ≠ 0 := h6.ne'
    field_simp
    linear_combination h2
  · simp only [k, a, q, Real.smoothTransition.one, sub_self, zero_mul, zero_add, one_mul]

/-- At the ends of a neck nothing is turned. -/
private theorem deriv_neckStep {t : ℝ} (ht : 5 * t / d < 2 ∨ 3 < 5 * t / d) :
    deriv (neckStep d) t = 0 := by
  have h1 : Continuous fun t => 5 * t / d := by fun_prop
  obtain ht | ht := ht
  · have h2 : neckStep d =ᶠ[𝓝 t] fun _ => 0 := (h1.continuousAt.eventually_lt_const ht).mono
      fun t ht => Real.smoothTransition.zero_of_nonpos (by linarith)
    rw [h2.deriv_eq, deriv_const]
  · have h2 : neckStep d =ᶠ[𝓝 t] fun _ => 1 := (h1.continuousAt.eventually_const_lt ht).mono
      fun t ht => Real.smoothTransition.one_of_one_le (by linarith)
    rw [h2.deriv_eq, deriv_const]

/-- At the ends of a neck the lines are constant. -/
private theorem eventually_eq_of_notMem (hd : 5 ≤ d) (w x : ℝ) {t : ℝ} (ht : t < 1 ∨ d - 1 < t) :
    ∃ r, neckCurve d x =ᶠ[𝓝 t] (fun _ => r) ∧ sideStep w d =ᶠ[𝓝 t] fun _ => 0 := by
  obtain ht | ht := ht
  · have h1 := eventually_lt_nhds ht
    refine ⟨0, h1.mono fun t ht => ?_, h1.mono fun t ht => ?_⟩
    · rw [neckCurve, Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), zero_mul]
    · rw [sideStep, Real.smoothTransition.zero_of_nonpos (x := 5 * t / d - 1), zero_mul, mul_zero]
      rw [sub_nonpos, div_le_one (by linarith)]
      linarith
  · have h1 := eventually_gt_nhds ht
    refine ⟨x, h1.mono fun t ht => ?_, h1.mono fun t ht => ?_⟩
    · rw [neckCurve, Real.smoothTransition.one_of_one_le, one_mul]
      rw [one_le_div (by linarith)]
      linarith
    · rw [sideStep, Real.smoothTransition.zero_of_nonpos (x := 4 - 5 * t / d), mul_zero, mul_zero]
      rw [sub_nonpos, le_div_iff₀ (by linarith)]
      linarith

/-- Near the line and on the other side of the axis the metric of the first slide is simple. -/
private theorem outSlide_eq (hw : 0 < w) {y t : ℝ} (h : |y - neckCurve d x t| < w / 6) :
    ((outSlide w d x).shear (y, t) = 0 ∧ (outSlide w d x).width (y, t) = 1) ∧
      (outSlide w d x).shear (y + sideStep w d t, t) = -(w * deriv (neckStep d) t) ∧
        (outSlide w d x).width (y + sideStep w d t, t) = 1 := by
  have h1 : 1 / 2 ≤ Real.cos (2 * π * (y - neckCurve d x t) / w) := by
    rw [← Real.cos_pi_div_three, ← Real.cos_abs (2 * π * _ / w)]
    refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) ?_
    rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * π), abs_of_pos hw, div_le_iff₀ hw]
    nlinarith [Real.pi_pos]
  have h2 : sideFactor w d x (y, t) = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  refine ⟨by simp [outSlide, h2], ?_⟩
  by_cases h3 : deriv (neckStep d) t = 0
  · simp [outSlide, h3]
  · have h4 : sideStep w d t = w / 2 := by
      have h4 : 2 ≤ 5 * t / d ∧ 5 * t / d ≤ 3 := by
        by_contra! h4
        exact h3 (deriv_neckStep (or_iff_not_imp_left.2 fun h => h4 (not_lt.1 h)))
      rw [sideStep, Real.smoothTransition.one_of_one_le (by linarith [h4.1]),
        Real.smoothTransition.one_of_one_le (by linarith [h4.2]), one_mul, mul_one]
    have h5 : sideFactor w d x (y + sideStep w d t, t) = 1 := by
      refine Real.smoothTransition.one_of_one_le ?_
      have h6 : 2 * π * (y + sideStep w d t - neckCurve d x t) / w =
          2 * π * (y - neckCurve d x t) / w + π := by
        rw [h4]
        field_simp
        ring
      rw [h6, Real.cos_add_pi]
      linarith
    simp [outSlide, h5]

/-- **The windings of the closed way.** The first one slides a line out, the second one turns the
handle, the third one slides the line back. Near the plane all three together carry the still field
of the point `x` to that of the point `x - w`. -/
theorem Handle.exists_windings (H : Handle w d) (hw : 0 < w) {x l : ℝ} (hl : 1 / 4 ≤ l)
    (hE : (outSlide w d x).IsFlat w d) (hE' : (backSlide w d x).IsFlat w d) :
    ∃ κ > 0, ∃ (k k' : ℝ → ℝ × ℝ → ℝ)
      (ψ : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 3) ≃ₘ⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3)),
      (outSlide w d x).IsWinding H x κ 1 k (ψ 0) ∧
      (backSlide w d x).IsWinding H x κ (k 1) k' (ψ 2) ∧
      (∀ i, IsWindingPath (H.radius 1) l (H.radius d + 4 * l) (![0, id, 0] i) (ψ i)) ∧
      (∀ s p, √(p 0 ^ 2 + p 1 ^ 2) ≤ H.radius (2 * d / 5) → |p 2| ≤ 2 * l → ψ 1 s p = !₂[
        Real.cos (2 * π * s) * p 0 - Real.sin (2 * π * s) * p 1,
        Real.sin (2 * π * s) * p 0 + Real.cos (2 * π * s) * p 1, p 2]) ∧
      (∀ s p, H.radius (3 * d / 5) ≤ √(p 0 ^ 2 + p 1 ^ 2) ∨ 4 * l ≤ |p 2| → ψ 1 s p = p) ∧
      ∀ (z : ℂ) (t : ℝ), 0 ≤ t → |z.im| ≤ κ → let n := neckPoint w H.radius
        (∀ s ∈ Icc (0 : ℝ) 1, ψ 1 s (n (z, t)) = n (z + (s * (w * (1 - neckStep d t)) : ℝ), t)) ∧
        ψ 1 1 (ψ 0 1 (n (z, t))) =
          n (⟨z.re + (backSlide w d x).curve (0, t) - neckCurve d x t, k 1 (z.re, t) * z.im⟩, t) ∧
        let c (t : ℝ) : ℝ := Real.smoothTransition ((t - 1) / (d - 2))
        let k (y : ℝ) : ℝ := √(1 + (y * deriv c t) ^ 2)
        ψ 2 1 (ψ 1 1 (ψ 0 1 (n (z, t)))) =
          n (⟨z.re + w * (1 - c t), k (x - w) / k x * z.im⟩, t) := by
  have hd : 5 ≤ d := by
    have h1 : 1 ≤ d / 5 := hE.one_le
    linarith
  have hc := contDiff_neckCurve d x
  have he := contDiff_sideStep w d
  have hc1 := contDiff_deriv_neckCurve d x
  have hχ := contDiff_neckStep d
  -- the first slide
  have hslope := Slide.slope_eq (E := outSlide w d x) hc he fun s t => rfl
  have hS (s y t : ℝ) : (outSlide w d x).size (deriv (neckCurve d x) t +
      Real.smoothTransition s * deriv (sideStep w d) t) y t ∈ Icc (7 / 8) (8 / 7) := by
    rw [← hslope]
    exact sqrt_mem_Icc (hE.abs_slope_add_le s y t) (hE.abs_width_sub_le y t)
  have hS0 (y t : ℝ) : ((outSlide w d x).size (deriv (neckCurve d x) t) y t)⁻¹ ∈
      Icc (7 / 8) (8 / 7) := by
    have h1 := hS 0 y t
    have h2 := hE.size_pos (deriv (neckCurve d x) t) y t
    rw [Real.smoothTransition.zero, zero_mul, add_zero] at h1
    exact ⟨by rw [le_inv_comm₀ (by norm_num) h2]; linarith [h1.2],
      by rw [inv_le_comm₀ h2 (by norm_num)]; linarith [h1.1]⟩
  have hnear {y t : ℝ} (h : |y - neckCurve d x t| < w / 6) :
      (outSlide w d x).size (deriv (neckCurve d x) t) y t =
        √(1 + deriv (neckCurve d x) t ^ 2) := by
    obtain ⟨⟨h1, h2⟩, -⟩ := outSlide_eq hw h
    rw [Slide.size, h1, h2, add_zero, one_pow, add_comm]
  obtain ⟨κ₁, hκ₁, k, Ψ, hΨ, hk⟩ := hE.exists_isWinding H hw hc he (fun s t => rfl)
    (r := fun p => ((outSlide w d x).size (deriv (neckCurve d x) p.2) p.1 p.2)⁻¹) (l := 1) (x := x)
    ((hE.contDiff_size.comp ((hc1.comp contDiff_snd).prodMk contDiff_id)).inv
      fun p => (hE.size_pos _ _ _).ne')
    (fun p => ⟨le_trans (by norm_num) (hS0 p.1 p.2).1, (hS0 p.1 p.2).2.trans (by norm_num)⟩)
    (fun y t => by simp only [hE.size_add]) (fun y t _ => inv_mul_cancel₀ (hE.size_pos _ _ _).ne')
    (fun y t h => ⟨inv_mul_cancel₀ (hE.size_pos _ _ _).ne', by
      rw [add_sub_cancel_right, hnear h, Pi.one_apply, one_mul]⟩)
  -- the second slide
  let C (t : ℝ) : ℝ := neckCurve d x t + sideStep w d t + w * (1 - neckStep d t)
  have hC : ContDiff ℝ ∞ C := (hc.add he).add (contDiff_const.mul (contDiff_const.sub hχ))
  have hC1 (t : ℝ) : deriv C t = deriv (neckCurve d x) t + deriv (sideStep w d) t +
      -(w * deriv (neckStep d) t) := by
    have h1 : HasDerivAt C _ t := ((hc.differentiable (by simp) t).hasDerivAt.add
      (he.differentiable (by simp) t).hasDerivAt).add
        (((hχ.differentiable (by simp) t).hasDerivAt.const_sub 1).const_mul w)
    rw [h1.deriv, mul_neg]
  have hk1 (p : ℝ × ℝ) : k 1 p ∈ Icc ((7 / 8) ^ 2) ((8 / 7) ^ 2) := by
    have h1 := hS 1 (p.1 + sideStep w d p.2) p.2
    rw [Real.smoothTransition.one, one_mul] at h1
    have h2 := hS0 p.1 p.2
    rw [hk p.1 p.2, sq, sq]
    exact ⟨mul_le_mul h1.1 h2.1 (by norm_num) (by linarith [h1.1]),
      mul_le_mul h1.2 h2.2 (by linarith [h2.1]) (by norm_num)⟩
  have hT (t : ℝ) : √(1 + deriv (neckCurve d x) t ^ 2) ∈ Icc 1 (8 / 7) := by
    refine ⟨Real.one_le_sqrt.2 (by nlinarith [sq_nonneg (deriv (neckCurve d x) t)]), ?_⟩
    rw [← hnear (y := neckCurve d x t) (by simpa using hw)]
    simpa using (hS 0 (neckCurve d x t) t).2
  have hkT (p : ℝ × ℝ) : k 1 p * √(1 + deriv (neckCurve d x) p.2 ^ 2) ∈
      Icc ((7 / 8) ^ 2) ((8 / 7) ^ 3) := by
    have h1 := hk1 p
    have h2 := hT p.2
    constructor
    · nlinarith [h1.1, h2.1]
    · exact (mul_le_mul h1.2 h2.2 (by linarith [h2.1]) (by norm_num)).trans (by norm_num)
  have hkT0 (p : ℝ × ℝ) : 0 < k 1 p * √(1 + deriv (neckCurve d x) p.2 ^ 2) :=
    lt_of_lt_of_le (by norm_num) (hkT p).1
  let r (p : ℝ × ℝ) : ℝ :=
    (k 1 (p.1 - (C p.2 - neckCurve d x p.2), p.2) * √(1 + deriv (neckCurve d x) p.2 ^ 2))⁻¹
  have hr : ContDiff ℝ ∞ r := by
    refine (((hΨ κ₁ le_rfl).contDiff 1).comp ((contDiff_fst.sub ((hC.sub hc).comp
      contDiff_snd)).prodMk contDiff_snd)).mul ((contDiff_const.add
        ((hc1.comp contDiff_snd).pow 2)).sqrt fun p => by positivity) |>.inv fun p => ?_
    exact (hkT0 _).ne'
  have hr0 (p : ℝ × ℝ) : r p ∈ Icc ((7 / 8) ^ 3) ((8 / 7) ^ 2) := by
    have h1 := hkT (p.1 - (C p.2 - neckCurve d x p.2), p.2)
    have h2 := hkT0 (p.1 - (C p.2 - neckCurve d x p.2), p.2)
    constructor
    · rw [le_inv_comm₀ (by norm_num) h2]
      exact h1.2.trans (by norm_num)
    · rw [inv_le_comm₀ h2 (by norm_num)]
      exact le_trans (by norm_num) h1.1
  have hsize (m y t : ℝ) : (backSlide w d x).size m y t = √(m ^ 2 + 1) := by
    simp [Slide.size, backSlide]
  have hr1 (y t : ℝ) (ht : t < 1 ∨ d - 1 < t) :
      r (y, t) * (backSlide w d x).size (deriv C t) y t = 1 := by
    obtain ⟨a, h1, h2⟩ := eventually_eq_of_notMem hd w x ht
    have h3 : deriv (neckStep d) t = 0 := deriv_neckStep (ht.imp (fun ht => by
      rw [div_lt_iff₀ (by linarith)]
      linarith) fun ht => by
        rw [lt_div_iff₀ (by linarith)]
        linarith)
    have h4 : deriv (neckCurve d x) t = 0 := h1.deriv_eq.trans (deriv_const _ _)
    have h5 : deriv (sideStep w d) t = 0 := h2.deriv_eq.trans (deriv_const _ _)
    simp [r, hk, hsize, hC1, h2.eq_of_nhds, h3, h4, h5, (hE.size_pos _ _ _).ne']
  have hline {y t : ℝ} (h : |y - neckCurve d x t| < w / 6) (y' : ℝ) :
      k 1 (y, t) * √(1 + deriv (neckCurve d x) t ^ 2) =
        (backSlide w d x).size (deriv C t) y' t := by
    obtain ⟨-, h1, h2⟩ := outSlide_eq hw h
    rw [hk, ← hnear h, inv_mul_cancel_right₀ (hE.size_pos _ _ _).ne', hsize, hC1, Slide.size, h1,
      h2, one_pow]
  obtain ⟨κ₂, hκ₂, k', Ψ', hΨ', hk'⟩ := hE'.exists_isWinding H hw hC
    (((contDiff_neckCurve d (x - w)).add contDiff_const).sub hC) (fun s t => rfl) hr hr0
    (fun y t => by
      simp only [r, add_sub_right_comm y w, (hΨ κ₁ le_rfl).add_eq])
    (l := k 1) (x := x) hr1 (fun y t h => ⟨by
      rw [← hline h]
      have h1 : y + C t - neckCurve d x t - (C t - neckCurve d x t) = y := by ring
      simp only [r, h1]
      exact inv_mul_cancel₀ (hkT0 (y, t)).ne', hline h _⟩)
  -- the turn
  obtain ⟨κ₃, hκ₃, Φ, hΦ, hΦw, hΦr, -, hΦ0, hΦn⟩ := exists_winding hw H.contDiff_radius
    H.deriv_radius_pos (H.radius_pos le_rfl) (a := 2 * d / 5) (b := 3 * d / 5) (by linarith)
    (by linarith) (l := l) (by linarith) (e := fun p => p.1 * (w * (1 - neckStep d p.2)))
    (contDiff_fst.mul (contDiff_const.mul (contDiff_const.sub (hχ.comp contDiff_snd)))) (α := id)
    (fun t => zero_mul _) (fun s t ht => by
      rw [neckStep, Real.smoothTransition.zero_of_nonpos, sub_zero, mul_one, mul_comm, id]
      rw [sub_nonpos, div_le_iff₀ (by linarith)]
      linarith) (fun s t ht => by
      rw [neckStep, Real.smoothTransition.one_of_one_le, sub_self, mul_zero, mul_zero]
      rw [le_sub_iff_add_le, le_div_iff₀ (by linarith)]
      linarith) (k := fun _ => 1) contDiff_const (fun _ => one_pos) (fun _ _ _ => rfl)
      fun _ _ _ _ => rfl
  let κ : ℝ := min κ₁ (min κ₂ κ₃) / 4
  have hκ : 0 < κ := div_pos (lt_min hκ₁ (lt_min hκ₂ hκ₃)) four_pos
  have hκ1 : 4 * κ ≤ κ₁ := (mul_div_cancel₀ _ four_ne_zero).trans_le (min_le_left _ _)
  have hκ2 : 4 * κ ≤ κ₂ := (mul_div_cancel₀ _ four_ne_zero).trans_le
    ((min_le_right _ _).trans (min_le_left _ _))
  have hκ3 : 4 * κ ≤ κ₃ := (mul_div_cancel₀ _ four_ne_zero).trans_le
    ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨κ, hκ, k, k', ![Ψ, Φ, Ψ'], hΨ κ (by linarith), hΨ' κ (by linarith), fun i => ?_, hΦr, hΦ0,
    fun z t ht hz => ?_⟩
  · have h1 := H.strictMono_radius.monotone (show 1 ≤ 2 * d / 5 by linarith)
    fin_cases i
    · exact (hΨ κ (by linarith)).isWindingPath hE hl
    · refine ⟨hΦ, fun s => ?_, fun s p hp => hΦr s p (hp.trans h1), fun s p hp => hΦ0 s p ?_⟩
      · have h := hΦw s
        exact ⟨h.sq_add_sq, fun p hp => h.apply_two p (hp.imp_left fun hp => hp.trans h1),
          h.abs_apply_two_lt, h.apply_two_eq_zero⟩
      · exact (H.le_or_le (by linarith) hp).imp_left
          (H.strictMono_radius.monotone (by linarith)).trans
    · exact (hΨ' κ (by linarith)).isWindingPath hE' hl
  intro n
  have hz2 : |k 1 (z.re, t) * z.im| ≤ 2 * κ := by
    have h1 := ((hΨ κ₁ le_rfl).mem_Icc 1 (z.re, t))
    rw [abs_mul, abs_of_nonneg (by linarith [h1.1])]
    exact mul_le_mul h1.2 hz (abs_nonneg _) zero_le_two
  have hn (a b : ℝ) {a' b' : ℝ} (ha : a = a') (hb : b = b') : n (⟨a, b⟩, t) = n (⟨a', b'⟩, t) := by
    rw [ha, hb]
  have h0 : (backSlide w d x).curve (0, t) = C t := by
    change C t + Real.smoothTransition 0 * _ = C t
    rw [Real.smoothTransition.zero, zero_mul, add_zero]
  have h1 : (backSlide w d x).curve (1, t) = neckCurve d (x - w) t + w := by
    change C t + Real.smoothTransition 1 * (_ - C t) = _
    rw [Real.smoothTransition.one, one_mul, add_sub_cancel]
  have h2 : Φ 1 (Ψ 1 (n (z, t))) =
      n (⟨z.re + (backSlide w d x).curve (0, t) - neckCurve d x t, k 1 (z.re, t) * z.im⟩, t) := by
    have h2 := (hΨ κ₁ le_rfl).apply_neckPoint 1 z t ht (by linarith)
    rw [Real.smoothTransition.one] at h2
    rw [h2]
    refine (hΦn 1 (by simp) _ t ht (by linarith)).trans (hn _ _ ?_ (one_mul _))
    rw [h0]
    simp only [outSlide, C, Real.smoothTransition.zero, Real.smoothTransition.one]
    ring
  refine ⟨fun s hs => (hΦn s hs z t ht (by linarith)).trans ?_, h2, ?_⟩
  · congr 2
    exact Complex.ext (by simp) (by simp)
  · intro c a
    have h3 := (hΨ' κ₂ le_rfl).apply_neckPoint 1
      ⟨z.re + (backSlide w d x).curve (0, t) - neckCurve d x t, k 1 (z.re, t) * z.im⟩ t ht
      (by linarith)
    rw [Real.smoothTransition.one] at h3
    change Ψ' 1 (Φ 1 (Ψ 1 (n (z, t)))) = _
    rw [h2]
    refine h3.trans (hn _ _ ?_ ?_)
    · rw [h1]
      simp only [neckCurve, c]
      ring
    · have ha (y : ℝ) : a y = √(1 + deriv (neckCurve d y) t ^ 2) := by
        have h4 : deriv (neckCurve d y) t = deriv c t * y := deriv_mul_const_field y
        rw [h4, mul_comm]
      have h4 := (((contDiff_neckCurve d (x - w)).differentiable (by simp) t).hasDerivAt.add_const
        w).sub (hC.differentiable (by simp) t).hasDerivAt
      have h5 : z.re + C t - neckCurve d x t - (C t - neckCurve d x t) = z.re := by ring
      have h6 : k 1 (z.re, t) ≠ 0 := by linarith [(hk1 (z.re, t)).1]
      have h7 : HasDerivAt (fun t => neckCurve d (x - w) t + w - C t) _ t := h4
      have h8 := (lt_of_lt_of_le one_pos (hT t).1).ne'
      rw [h0, hk', ha, ha, h7.deriv, hsize, add_sub_cancel]
      simp only [r, h5]
      rw [add_comm (_ ^ 2)]
      field_simp

end SeibergWitten.HeegaardPlug
