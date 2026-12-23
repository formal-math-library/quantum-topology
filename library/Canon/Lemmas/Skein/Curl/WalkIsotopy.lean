import Canon.Lemmas.Skein.Curl.Walks
import Canon.Lemmas.Skein.Curl.Slide
import Canon.Lemmas.Skein.TwistSurgery

/-!
# The crossing of the curl, and the three walks straightened

The strips along the three walks of `Canon.Lemmas.Skein.Curl.Walks` are joined to straight strips
by the lift-and-slide lemma of `Canon.Lemmas.Skein.Curl.Slide`, and the two passages of the curl
through the grid point `(-1, 0)` are the two bands of the standard crossing.

## Main statements

* `Skein.Curl.IsCurlWalk.stripIsotopic_strip`: the strip along a walk through the nine squares,
  lifted by a height function which separates the passages of its core through the same point of
  the plane, all in the same sense, is joined to a straight strip twisted by the full turns of the
  walk.
* `Skein.Curl.stripIsotopic_curl`: the curl is joined to the twisted strip.
* `Skein.Curl.stripIsotopic_bump`, `Skein.Curl.stripIsotopic_detour`: the bump and the detour
  are joined to the flat strip.
* `Skein.Curl.curl_over`, `Skein.Curl.curl_under`: the two bands of the standard crossing, in the
  coordinates `Skein.Curl.crossChart`, are pieces of the curl run through lengthwise.
-/

open scoped ContDiff Topology
open Set Filter

noncomputable section

namespace Skein.Curl

open StripSurgery

/-! ### Strips along walks are joined to straight strips -/

section General

variable {c : ℤ → Cell} {m r : ℤ} {H : ℝ → ℝ}

/-- Rounding to the nearest integer is monotone. -/
theorem round_mono {x y : ℝ} (h : x ≤ y) : round x ≤ round y := by
  rw [round_eq, round_eq]
  exact Int.floor_mono (by linarith)

/-- **Straightening the strip along a walk.**  Let the height function `H` be smooth, bounded by
`1` and zero on the way in and on the way out, and suppose that whenever the core of the band
along the walk passes twice through the same point of the plane, the height of the second passage
differs from the height of the first by a quantity of the sign of `e = ±1`.  Then the strip along
the walk is joined to the straight strip twisted by any smooth angle `θ` which is `0` on the way
in and `e` times the `r` full turns of the walk on the way out. -/
theorem IsCurlWalk.stripIsotopic_strip (hc : IsCurlWalk c m r) (hH : ContDiff ℝ ∞ H)
    (hH0 : ∀ Λ, Λ ≤ 1 / 2 → H Λ = 0) (hH1 : ∀ Λ, 2 * (m : ℝ) + 7 / 2 ≤ Λ → H Λ = 0)
    (hHb : ∀ Λ, |H Λ| ≤ 1) {e : ℝ} (he : e = 1 ∨ e = -1) {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ)
    (hθ0 : ∀ t, t ≤ -2 → θ t = 0) (hθ1 : ∀ t, 2 ≤ t → θ t = e * (2 * Real.pi * r))
    (hcross : ∀ Λ Λ' : ℝ, round Λ < round Λ' → (c (round Λ)).gx = (c (round Λ')).gx →
      (c (round Λ)).gy = (c (round Λ')).gy → chain c (Λ, 0) = chain c (Λ', 0) →
      0 < e * (H Λ' - H Λ))
    (ℓ : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) :
    StripIsotopic (strip c m H) ℓ
      (fun q => !₂[q.1, q.2 / 4 * Real.cos (θ q.1), q.2 / 4 * Real.sin (θ q.1)]) ℓ := by
  refine StripSlide.stripIsotopic_slide (ψ := fun t => heading c (param m t)) ℓ
    (hc.contDiff_strip hH) ((contDiff_heading hc.walk).comp (contDiff_param m)) hθ he
    (fun t s ht => hc.strip_flat hH0 hH1 t s ht) (fun t ht => ?_) (fun t => hc.strip_vel H t)
    (fun t => hc.strip_field hH t) (fun t ht => hc.strip_mem hHb ht (by simp))
    (fun t₁ _ t₂ _ hlt h0 h1 => ?_)
  · rcases le_abs'.1 ht with h | h
    · rw [hθ0 t h, hc.heading_left (hc.param_le (by linarith)), mul_zero]
    · rw [hθ1 t h, hc.heading_right (hc.le_param (by linarith))]
  · have hpar : param m t₁ < param m t₂ := strictMono_param hc.nonneg hlt
    rcases hc.strip_inj H (by simp) (by simp) h0 h1 with ⟨h, -⟩ | ⟨hne, hgx, hgy⟩
    · exact absurd h hlt.ne
    · have hch : chain c (param m t₁, 0) = chain c (param m t₂, 0) := by
        rw [strip_apply_zero, strip_apply_zero] at h0
        rw [strip_apply_one, strip_apply_one] at h1
        simp only [clamp_of_abs_le (show |(0 : ℝ)| ≤ 3 / 2 by norm_num), sub_self, zero_div,
          add_zero, mul_zero] at h1
        exact Prod.ext (by linarith) (by linarith)
      have := hcross _ _ (lt_of_le_of_ne (round_mono hpar.le) hne) hgx hgy hch
      rw [strip_apply_two, strip_apply_two]
      have h32 : e * (H (param m t₂) / 32 - H (param m t₁) / 32) =
          e * (H (param m t₂) - H (param m t₁)) / 32 := by ring
      rw [h32]
      positivity

end General

/-! ### The three walks straightened -/

/-- The curl is joined to the twisted strip by a family of germs of bands. -/
theorem stripIsotopic_curl (ℓ : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) :
    StripSurgery.StripIsotopic curl ℓ twistedStrip ℓ := by
  refine isCurlWalk_cellK.stripIsotopic_strip contDiff_curlHeight
    (fun Λ h => curlHeight_of_le h) (fun Λ h => curlHeight_of_ge (by push_cast at h; linarith))
    abs_curlHeight_le (e := -1) (Or.inr rfl) contDiff_twistAngle (fun t ht => ?_)
    (fun t ht => ?_) (fun Λ Λ' hlt hx hy hch => ?_) ℓ
  · unfold twistAngle
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]
  · unfold twistAngle
    rw [Real.smoothTransition.one_of_one_le (by linarith)]
    push_cast
    ring
  · obtain ⟨h1, h5⟩ : round Λ = 1 ∧ round Λ' = 5 := by
      rcases cellK_vertex hx hy with h | h | h <;> omega
    rw [chain_cellK_one h1 (by simp), chain_cellK_five h5 (by simp)] at hch
    have e1 := (Prod.ext_iff.1 hch).1
    have e2 := (Prod.ext_iff.1 hch).2
    simp only at e1 e2
    have hΛ : Λ = 1 := by linarith
    have hΛ' : Λ' = 5 := by linarith
    rw [hΛ, hΛ', curlHeight_near_one (Λ := 1) (by norm_num),
      curlHeight_near_five (Λ := 5) (by norm_num)]
    norm_num [hill_zero]

/-- The bump is joined to the flat strip by a family of germs of bands. -/
theorem stripIsotopic_bump (ℓ : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) :
    StripSurgery.StripIsotopic bump ℓ
      (fun q : ℝ × ℝ => (!₂[q.1, q.2 / 4, 0] : EuclideanSpace ℝ (Fin 3))) ℓ := by
  have h := isCurlWalk_cellZ.stripIsotopic_strip (H := fun _ => 0) contDiff_const
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => by simp) (e := 1) (Or.inl rfl)
    (θ := fun _ => 0) contDiff_const (fun _ _ => rfl) (fun _ _ => by simp)
    (fun Λ Λ' hlt hx hy _ => absurd (cellZ_vertex hx hy) hlt.ne) ℓ
  simpa [bump] using h

/-- The detour is joined to the flat strip by a family of germs of bands. -/
theorem stripIsotopic_detour (ℓ : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) :
    StripSurgery.StripIsotopic detour ℓ
      (fun q : ℝ × ℝ => (!₂[q.1, q.2 / 4, 0] : EuclideanSpace ℝ (Fin 3))) ℓ := by
  have h := isCurlWalk_cellD.stripIsotopic_strip (H := fun _ => 0) contDiff_const
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => by simp) (e := 1) (Or.inl rfl)
    (θ := fun _ => 0) contDiff_const (fun _ _ => rfl) (fun _ _ => by simp)
    (fun Λ Λ' hlt hx hy hch => ?_) ℓ
  · simpa [detour] using h
  · obtain ⟨h1, h5⟩ : round Λ = 1 ∧ round Λ' = 5 := by
      rcases cellD_vertex hx hy with h | h | h <;> omega
    exact absurd hch (chain_cellD_ne (by simp) (by simp) h1 h5)

/-! ### The crossing of the curl -/

/-- The upper band of the standard crossing, in the coordinates of the small cube, is a piece of
the curl run through lengthwise. -/
theorem curl_over : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
    -(4 / 5) + 1 / 80 * t ∈ Icc (-3 : ℝ) 3 ∧
      curl (-(4 / 5) + 1 / 80 * t, 1 * s) = crossChart (overStrip (t, s)) := by
  intro t ht s hs
  refine ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
  have hpar : param 3 (-(4 / 5) + 1 / 80 * t) = 1 + t / 16 := by
    rw [param_mid 3 (by linarith [ht.1]) (by linarith [ht.2])]
    push_cast
    ring
  have hr : round (1 + t / 16) = 1 :=
    round_eq_iff.2 ⟨by push_cast; linarith [ht.1], by push_cast; linarith [ht.2]⟩
  have hch : chain cellK (1 + t / 16, s) = (-1 + t / 16, s / 64) := by
    rw [chain_cellK_one hr (abs_le.2 hs)]
    exact Prod.ext (by ring) rfl
  have hH : curlHeight (1 + t / 16) = hill t := by
    rw [curlHeight_near_one (by rw [abs_le]; constructor <;> linarith [ht.1, ht.2])]
    congr 1
    ring
  unfold curl
  rw [one_mul, strip_mid cellK 3 curlHeight (by rw [abs_le]; constructor <;> linarith [ht.1, ht.2])
    (by rw [abs_le]; constructor <;> linarith [hs.1, hs.2]), hpar, hch, hH]
  ext i
  fin_cases i <;> simp [crossChart, overStrip] <;> ring

/-- The lower band of the standard crossing, in the coordinates of the small cube, is a piece of
the curl run through lengthwise, with its cross-sections reversed. -/
theorem curl_under : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
    0 + 1 / 80 * t ∈ Icc (-3 : ℝ) 3 ∧
      curl (0 + 1 / 80 * t, -1 * s) = crossChart (underStrip (t, s)) := by
  intro t ht s hs
  refine ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
  have hpar : param 3 (0 + 1 / 80 * t) = 5 + t / 16 := by
    rw [param_mid 3 (by linarith [ht.1]) (by linarith [ht.2])]
    push_cast
    ring
  have hr : round (5 + t / 16) = 5 :=
    round_eq_iff.2 ⟨by push_cast; linarith [ht.1], by push_cast; linarith [ht.2]⟩
  have hch : chain cellK (5 + t / 16, -1 * s) = (-1 + s / 64, t / 16) := by
    rw [chain_cellK_five hr (by rw [abs_le]; constructor <;> linarith [hs.1, hs.2])]
    exact Prod.ext (by ring) (by ring)
  have hH : curlHeight (5 + t / 16) = -hill t := by
    rw [curlHeight_near_five (by rw [abs_le]; constructor <;> linarith [ht.1, ht.2])]
    congr 2
    ring
  unfold curl
  rw [strip_mid cellK 3 curlHeight (by rw [abs_le]; constructor <;> linarith [ht.1, ht.2])
    (by rw [abs_le]; constructor <;> linarith [hs.1, hs.2]), hpar, hch, hH]
  ext i
  fin_cases i <;> simp [crossChart, underStrip] <;> ring

end Skein.Curl
