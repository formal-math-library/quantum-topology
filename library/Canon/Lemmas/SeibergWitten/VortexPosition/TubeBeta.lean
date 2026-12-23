/-
The second part of the spinor is exponentially small in flat tubes.
-/
import Canon.Lemmas.SeibergWitten.LargeField.InteriorMaximum
import Canon.Lemmas.SeibergWitten.LargeField.SlabDerivative
import Canon.Lemmas.SeibergWitten.LargeField.TimeShift
import Canon.Lemmas.SeibergWitten.VortexLine.TubeFields
import Canon.Lemmas.SeibergWitten.VortexPosition.ThickBounds
import Canon.Lemmas.SeibergWitten.VortexPosition.TubeLaplacian

/-!
# Solutions in flat tubes: the second part

In a flat tube the part `β` of the spinor of a solution satisfies `Δ β = r (|φ|² + 1) β / 2`. Hence
`β` and its derivative are exponentially small.

## Main results

* `SeibergWitten.VortexPosition.exists_betaPath_le`: the bound for solutions that are bounded in the
  tube.
* `SeibergWitten.VortexPosition.exists_tube_betaPath_le`: the bound for solutions on a closed
  manifold.
-/

open Manifold Set SeibergWitten.LargeField SeibergWitten.VortexLine
open FurtherProofs.MonopoleKnot hiding isSmoothFunctionFamily_const
open scoped ContDiff Manifold Matrix Topology

noncomputable section

namespace SeibergWitten.VortexPosition

/-- The inequality behind the bound of the Laplacian of `|∇ β|²` in a tube: `N`, `G` are the lengths
of the spinor and of its derivative, `s`, `B`, `D` those of `β` and of its derivatives, `S` is the
scalar product of `∇ β` and `∇ Δ β` and `x` the Laplacian. -/
theorem le_of_bochner_tube {K₁ K₂ L r N G s B D S x : ℝ} (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hL : 0 ≤ L)
    (hr : 1 ≤ r) (hN : 0 ≤ N) (hG : 0 ≤ G) (hs : 0 ≤ s) (hB : 0 ≤ B) (hN2 : N ^ 2 ≤ 2)
    (hGL : G ^ 2 ≤ L * r)
    (hx : 2 * D ^ 2 + 2 * S - K₁ * B * (s + B + D + (K₂ * r * (1 + N ^ 2) + L * r) * B +
      K₂ * (r * (1 + N ^ 2 + N * G) + L * r) * s) ≤ x)
    (hS : 4 * -(B * (r / 2 * (2 * (N * G) * s + (N ^ 2 + 1) * B))) ≤ S) :
    -((20 + 8 * L + 2 * K₁ + K₁ ^ 2 + K₁ * (3 * K₂ + L) + K₁ * K₂ * (4 + 2 * L)) *
      (r * B ^ 2 + r ^ 2 * s ^ 2)) ≤ x := by
  have hr0 : 0 < r := by linarith
  have hN1 : N ≤ 3 / 2 := by nlinarith
  set E := r * B ^ 2 + r ^ 2 * s ^ 2
  have hrs : r * s ^ 2 ≤ r ^ 2 * s ^ 2 := by
    have h := mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ r * s ^ 2)
    linarith
  have hE : 0 ≤ E := by positivity
  have e1 : r * B ^ 2 ≤ E := le_add_of_nonneg_right (by positivity)
  have e2 : r * (B * s) ≤ E := by
    have h := mul_nonneg hr0.le (sq_nonneg (B - s))
    have h' : 0 ≤ r * B ^ 2 := by positivity
    have h'' : 0 ≤ r ^ 2 * s ^ 2 := by positivity
    simp only [E]
    linarith
  have e3 : B * s ≤ E := (le_mul_of_one_le_left (by positivity) hr).trans e2
  have e4 : B ^ 2 ≤ E := (le_mul_of_one_le_left (by positivity) hr).trans e1
  have e5 : r * (G * (B * s)) ≤ (1 + L) / 2 * E := by
    have h := mul_nonneg hr0.le (sq_nonneg (B - G * s))
    have h1 : r * (G ^ 2 * s ^ 2) ≤ L * (r ^ 2 * s ^ 2) := by
      have h2 := mul_le_mul_of_nonneg_left hGL (by positivity : 0 ≤ r * s ^ 2)
      linarith
    have h3 : 0 ≤ L * (r * B ^ 2) := by positivity
    have h4 : 0 ≤ r ^ 2 * s ^ 2 := by positivity
    simp only [E]
    linarith
  have e6 : r * (N * (G * (B * s))) ≤ (1 + L) * E := by
    have h := mul_le_mul_of_nonneg_right hN1 (by positivity : 0 ≤ r * (G * (B * s)))
    have h1 : 0 ≤ (1 + L) * E := by positivity
    linarith
  have f1 : r * ((N ^ 2 + 1) * B ^ 2) ≤ 3 * E := by
    have h1 : (N ^ 2 + 1) * B ^ 2 ≤ 3 * B ^ 2 := by gcongr; linarith
    linarith [mul_le_mul_of_nonneg_left h1 hr0.le]
  have f2 := mul_le_mul_of_nonneg_left e3 hK₁
  have f3 := mul_le_mul_of_nonneg_left e4 hK₁
  have f4 : K₁ * (B * D) ≤ 2 * D ^ 2 + K₁ ^ 2 * E := by
    have h1 : K₁ ^ 2 * B ^ 2 ≤ K₁ ^ 2 * E := by gcongr
    have h2 : 0 ≤ K₁ ^ 2 * B ^ 2 := by positivity
    linarith [sq_nonneg (D - K₁ * B / 4), sq_nonneg D]
  have f5 : K₁ * ((K₂ * (1 + N ^ 2) + L) * (r * B ^ 2)) ≤ K₁ * ((3 * K₂ + L) * E) := by
    have h1 : K₂ * (1 + N ^ 2) + L ≤ 3 * K₂ + L := by linarith [mul_le_mul_of_nonneg_left hN2 hK₂]
    exact mul_le_mul_of_nonneg_left (mul_le_mul h1 e1 (by positivity) (by positivity)) hK₁
  have f6 : K₁ * (K₂ * ((1 + N ^ 2 + L) * (r * (B * s)))) ≤ K₁ * (K₂ * ((3 + L) * E)) := by
    have h1 : 1 + N ^ 2 + L ≤ 3 + L := by linarith
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul h1 e2 (by positivity) (by positivity)) hK₂) hK₁
  have f7 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e6 hK₂) hK₁
  linarith

section

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {v b : Y → Fin 3 → ℝ}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
  (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b) {T : LinearTube e} (hT : T.IsAdapted he u v b) {ν : ℝ}
  (hν : ∀ t, T.rotation t = ν ∧ T.shear t = 0)

include hdir hn hv hv1 hT hν in
/-- **The Laplacian of `β` in a flat tube.** -/
theorem covariantLaplacian_betaPath_eq {r t : ℝ} {z : ℝ → MonopoleFloer.Field Y}
    {p : ℝ × ℂ} (hp : ‖p.2‖ < T.radius) (hz : IsPathAt he u v b r z t (T p)) :
    covariantLaplacian he u (fun t => (z t).1) (betaPath he u v z) t (T p) =
      (r / 2) • ((‖(z t).2 (T p)‖ ^ 2 + 1) • betaPath he u v z t (T p)) := by
  have h : betaPath he u v z = fun t y => (1 / 2 : ℝ) • (z t).2 y +
      (1 / 2 : ℝ) • (imQ (v y) * (z t).2 y * imQ (direction he u y)) := by
    funext t y
    rw [betaPath, betaPart, smul_add]
  rw [h, covariantLaplacian_part_eq hdir hn hv hv1 (one_pow 2) hz,
    partRemainder_tube hν hp hT hv, add_zero, smul_smul]

variable [CompactSpace Y] [T2Space Y]

include hdir hn hv hv1 hb hT hν in
/-- **The Laplacian of the derivative of `β` in a flat tube.** -/
theorem exists_le_pathLaplacian_tube {L : ℝ} (hL : 0 ≤ L) : ∃ C, 0 ≤ C ∧ ∀ r, 1 ≤ r → ∀ z t
    (p : ℝ × ℂ), IsPathAt he u v b r z t (T p) → ‖p.2‖ < T.radius → ‖(z t).2 (T p)‖ ^ 2 ≤ 2 →
    (∀ k, |MonopoleFloer.starCurvature he u (z t).1 (T p) k| ≤ L * r) →
    gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) t (T p) ^ 2 ≤ L * r →
    -(C * (r * gradientNorm he u (fun t => (z t).1) (betaPath he u v z) t (T p) ^ 2 +
      r ^ 2 * ‖betaPath he u v z t (T p)‖ ^ 2)) ≤ pathLaplacian e
        (fun t y => gradientNorm he u (fun t => (z t).1) (betaPath he u v z) t y ^ 2) t (T p) := by
  have hvW : IsSmoothFunctionFamily fun _ : ℝ => v :=
    isSmoothFunctionFamily_const hv
  have hbW : IsSmoothFunctionFamily fun _ : ℝ => b :=
    isSmoothFunctionFamily_const hb
  obtain ⟨K₁, hK₁, h₁⟩ := exists_le_pathLaplacian_gradientNorm_sq (W := ℝ) (M := {0})
    (he := fun _ => he) (u := fun _ => u) (isFrameFamily_const he) (fun _ => hdir) (fun _ => hn)
    isCompact_singleton
  obtain ⟨K₂, hK₂, h₂⟩ := exists_curvature_bounds (W := ℝ) (M := {0}) (he := fun _ => he)
    (u := fun _ => u) (isFrameFamily_const he) (fun _ => hdir) (fun _ => hn) isCompact_singleton
    hvW hbW
  refine ⟨20 + 8 * L + 2 * K₁ + K₁ ^ 2 + K₁ * (3 * K₂ + L) + K₁ * K₂ * (4 + 2 * L), by positivity,
    fun r hr z t p hz hp hN hF hG2 => ?_⟩
  have ha : IsSmoothFunctionFamily fun t => (z t).1 := hz.smooth.1
  have hφ : IsSmoothFunctionFamily fun t => (z t).2 := hz.smooth.2
  have hβ := isSmoothFunctionFamily_betaPath (he := he) (u := u) hdir hv hz.smooth
  have hφ2 := isSmoothFunctionFamily_norm_sq hφ
  obtain ⟨h5, h6⟩ := h₂ 0 rfl r hr z t (T p) hz (L * r) hF
  have h7 := h₁ 0 rfl _ _ ha hβ t (T p) _ _ h5 h6
  have hN0 := norm_nonneg ((z t).2 (T p))
  have hs0 := norm_nonneg (betaPath he u v z t (T p))
  have hG := gradientNorm_nonneg (he := he) (u := u) (a := fun t => (z t).1)
    (f := fun t => (z t).2) t (T p)
  have hB := gradientNorm_nonneg (he := he) (u := u) (a := fun t => (z t).1)
    (f := betaPath he u v z) t (T p)
  have h8 (j : Option (Fin 3)) : ‖covariantPath he u (fun t => (z t).1) j
      (covariantLaplacian he u (fun t => (z t).1) (betaPath he u v z)) t (T p)‖ ≤
        r / 2 * (2 * (‖(z t).2 (T p)‖ *
            gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) t (T p)) *
          ‖betaPath he u v z t (T p)‖ + (‖(z t).2 (T p)‖ ^ 2 + 1) *
            gradientNorm he u (fun t => (z t).1) (betaPath he u v z) t (T p)) := by
    have hq : IsSmoothFunctionFamily fun t y => ‖(z t).2 y‖ ^ 2 + 1 := hφ2.add contMDiff_const
    have h9 : ∀ᶠ q in 𝓝 (t, T p), covariantLaplacian he u (fun t => (z t).1)
        (betaPath he u v z) q.1 q.2 =
          (r / 2) • ((‖(z q.1).2 q.2‖ ^ 2 + 1) • betaPath he u v z q.1 q.2) := by
      have h10 := (continuous_snd.tendsto (t, T p)).eventually
        ((T.isOpen_image he le_rfl).mem_nhds ⟨p, hp, rfl⟩)
      refine (h10.and hz.eventually).mono ?_
      rintro ⟨s, _⟩ ⟨⟨p', hp', rfl⟩, h11⟩
      exact covariantLaplacian_betaPath_eq hdir hn hv hv1 hT hν hp' h11
    have h11 : pathDeriv e j (fun t y => ‖(z t).2 y‖ ^ 2 + 1) t (T p) =
        pathDeriv e j (fun t y => ‖(z t).2 y‖ ^ 2) t (T p) := by
      rw [pathDeriv_add hφ2 (isSmoothFunctionFamily_const contMDiff_const),
        pathDeriv_const]
      simp
    rw [covariantPath_congr (g := fun t y =>
        (r / 2) • ((‖(z t).2 y‖ ^ 2 + 1) • betaPath he u v z t y)) h9,
      covariantPath_const_smul _ j (hq.smul hβ), covariantPath_smul j hq hβ, norm_smul,
      Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ?_ ?_)) (by positivity)
    · rw [norm_smul, h11]
      exact mul_le_mul_of_nonneg_right (abs_pathDeriv_norm_sq_le hdir hn hφ j t (T p)) hs0
    · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (norm_covariantPath_le j t (T p)) (by positivity)
  have h9 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => (abs_le.1 ((abs_real_inner_le_norm
    (covariantPath he u (fun t => (z t).1) j (betaPath he u v z) t (T p)) _).trans
      (mul_le_mul (norm_covariantPath_le j t (T p)) (h8 j) (norm_nonneg _) hB))).1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_option, Fintype.card_fin,
    nsmul_eq_mul] at h9
  push_cast at h9
  exact le_of_bochner_tube hK₁ hK₂ hL hr hN0 hG hs0 hB hN hG2 h7 h9

include hdir hn hv hv1 hb hT hν in
/-- The bound for solutions whose curvature is bounded in the tube, at the time zero. -/
private theorem exists_gradientNorm_betaPath_sq_add_le {L : ℝ} (hL : 0 ≤ L) {d : ℝ}
    (hd : d < T.radius) : ∃ c K, 0 < c ∧ 0 < K ∧ ∀ r, 1 ≤ r → ∀ z,
      (∀ t (p : ℝ × ℂ), ‖p.2‖ < T.radius →
        IsPathAt he u v b r z t (T p) ∧ ‖(z t).2 (T p)‖ ^ 2 ≤ 2 ∧
        (∀ k, |MonopoleFloer.starCurvature he u (z t).1 (T p) k| ≤ L * r) ∧
        gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) t (T p) ^ 2 ≤ L * r) →
      ∀ p : ℝ × ℂ, ‖p.2‖ ≤ d →
        gradientNorm he u (fun t => (z t).1) (betaPath he u v z) 0 (T p) ^ 2 +
          r * ‖betaPath he u v z 0 (T p)‖ ^ 2 ≤ K * r * Real.exp (-(√r * c / 5)) := by
  obtain ⟨C, hC, h₁⟩ := exists_le_pathLaplacian_tube hdir hn hv hv1 hb hT hν hL
  obtain ⟨K, hK, h₂⟩ := exists_gradientNorm_parts_le (W := ℝ) (M := {0}) (he := fun _ => he)
    (u := fun _ => u) (isFrameFamily_const he) (fun _ => hdir) (fun _ => hn) isCompact_singleton
    (isSmoothFunctionFamily_const hv) (fun _ => hv1)
  obtain ⟨A, hA, hAT, hAd⟩ := T.exists_isCompact hd
  obtain ⟨c, hc, h₃⟩ := exists_le_exp_of_le_pathLaplacian (W := ℝ) (M := {0}) (he := fun _ => he)
    (O := Ioo (-1 : ℝ) 1 ×ˢ T.image T.radius) (A := {0} ×ˢ A) (isFrameFamily_const he)
    isCompact_singleton (isOpen_Ioo.prod (T.isOpen_image he le_rfl))
    (isCompact_singleton.prod hA) (prod_mono (by simp) hAT)
  refine ⟨c, 2 * L + 4 * K ^ 2 + 2 * (2 * C + 1), hc, by positivity, fun r hr z h p hp => ?_⟩
  have hr0 : 0 < r := by linarith
  have hz : MonopoleFloer.IsSmoothFamily z := (h 0 0 (by simpa using T.radius_pos)).1.smooth
  have ha : IsSmoothFunctionFamily fun t => (z t).1 := hz.1
  have hβ := isSmoothFunctionFamily_betaPath (he := he) (u := u) hdir hv hz
  have hs := isSmoothFunctionFamily_norm_sq hβ
  have hB : IsSmoothFunctionFamily fun t y =>
      gradientNorm he u (fun t => (z t).1) (betaPath he u v z) t y ^ 2 := by
    simp only [gradientNorm_sq]
    exact IsSmoothFunctionFamily.sum fun j =>
      isSmoothFunctionFamily_norm_sq (isSmoothFunctionFamily_covariantPath hdir ha j hβ)
  have hs' : IsSmoothFunctionFamily fun t y =>
    (2 * C + 1) * r * ‖betaPath he u v z t y‖ ^ 2 := hs.const_smul _
  have key := h₃ 0 rfl r hr _ (hB.add hs') ((2 * L + 4 * K ^ 2 + 2 * (2 * C + 1)) * r) 0
    (by positivity) le_rfl ?_ ?_ (0, T p) ⟨rfl, hAd p hp⟩
  · rw [mul_zero, zero_div, add_zero] at key
    refine le_trans (add_le_add le_rfl ?_) key
    have h1 : 0 ≤ C * (r * ‖betaPath he u v z 0 (T p)‖ ^ 2) := by positivity
    linarith
  · rintro ⟨t, _⟩ ⟨-, p', hp', rfl⟩
    obtain ⟨-, h4, -, h6⟩ := h t p' hp'
    have h7 := pow_le_pow_left₀ (gradientNorm_nonneg _ _) (h₂ 0 rfl z hz t (T p')).2 2
    have h8 := norm_sq_spinor_eq (z := z) hn hv1 t (T p')
    set N := ‖(z t).2 (T p')‖
    set G := gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) t (T p')
    have h9 : K ^ 2 * N ^ 2 ≤ K ^ 2 * (2 * r) := by gcongr; linarith
    have h10 : (2 * C + 1) * r * ‖betaPath he u v z t (T p')‖ ^ 2 ≤ (2 * C + 1) * r * 2 := by
      gcongr
      linarith [sq_nonneg ‖alphaPath he u v z t (T p')‖]
    show _ + _ ≤ _
    linarith [sq_nonneg (G - K * N)]
  · rintro ⟨t, _⟩ ⟨-, p', hp', rfl⟩ -
    obtain ⟨h3, h4, h5, h6⟩ := h t p' hp'
    have h7 := h₁ r hr z t p' h3 hp' h4 h5 h6
    show r / 3 * (_ + _) - 0 ≤ pathLaplacian e (fun t y => _ + _) _ _
    rw [pathLaplacian_add he hB hs', pathLaplacian_const_mul he hs,
      pathLaplacian_norm_sq hdir hn ha hβ, ← gradientNorm_sq,
      covariantLaplacian_betaPath_eq hdir hn hv hv1 hT hν hp' h3, inner_smul_right,
      inner_smul_right, real_inner_self_eq_norm_sq]
    set G := gradientNorm he u (fun t => (z t).1) (betaPath he u v z) t (T p')
    set s := ‖betaPath he u v z t (T p')‖
    set N := ‖(z t).2 (T p')‖
    have e1 : 0 ≤ r * G ^ 2 := by positivity
    have e2 : 0 ≤ r ^ 2 * s ^ 2 := by positivity
    have e3 := mul_nonneg hC e1
    have e4 := mul_nonneg hC e2
    have e5 : 0 ≤ (2 * C + 1) * (r ^ 2 * (N ^ 2 * s ^ 2)) := by positivity
    linarith

include hdir hn hv hv1 hb hT hν in
/-- **The part `β` in flat tubes** and its derivative are exponentially small, if the solution and
its curvature are bounded there. -/
theorem exists_betaPath_le {L : ℝ} (hL : 0 ≤ L) {d : ℝ} (hd : d < T.radius) :
    ∃ K, 0 < K ∧ ∀ r, K ≤ r → ∀ z,
      (∀ t (p : ℝ × ℂ), ‖p.2‖ < T.radius →
        IsPathAt he u v b r z t (T p) ∧ ‖(z t).2 (T p)‖ ^ 2 ≤ 2 ∧
        (∀ k, |MonopoleFloer.starCurvature he u (z t).1 (T p) k| ≤ L * r) ∧
        gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) t (T p) ^ 2 ≤ L * r) →
      ∀ s (p : ℝ × ℂ), ‖p.2‖ ≤ d → ‖betaPath he u v z s (T p)‖ +
        gradientNorm he u (fun t => (z t).1) (betaPath he u v z) s (T p) ≤
          K * Real.exp (-(√r / K)) := by
  obtain ⟨c, K, hc, hK, h₂⟩ :=
    exists_gradientNorm_betaPath_sq_add_le hdir hn hv hv1 hb hT hν hL hd
  refine ⟨1 + 20 / c + 40 * √K / c, by positivity, fun r hr z hz s p hp => ?_⟩
  have h3 : 0 ≤ 20 / c := by positivity
  have h4 : 0 ≤ 40 * √K / c := by positivity
  have hr1 : 1 ≤ r := by linarith
  have hr0 : 0 < r := by linarith
  have h5 := h₂ r hr1 (fun t => z (t + s)) (fun t q hq => ?_) p hp
  · have h6 := gradientNorm_comp_add_const (he := he) (u := u) (fun t => (z t).1)
      (betaPath he u v z) s 0 (T p)
    rw [zero_add] at h6
    have h7 : betaPath he u v (fun t => z (t + s)) 0 (T p) = betaPath he u v z s (T p) := by
      simp only [betaPath, zero_add]
    rw [h7] at h5
    replace h5 := (add_le_add_left (congrArg (· ^ 2) h6).ge _).trans h5
    set G := gradientNorm he u (fun t => (z t).1) (betaPath he u v z) s (T p)
    set B := ‖betaPath he u v z s (T p)‖
    set M := √K * (√r * Real.exp (-(√r * c / 10)))
    have h8 : M ^ 2 = K * r * Real.exp (-(√r * c / 5)) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hK.le, Real.sq_sqrt hr0.le, ← Real.exp_nat_mul, mul_assoc]
      ring_nf
    have h9 : G ≤ M := le_of_abs_le (abs_le_of_sq_le_sq (by
      have h := mul_nonneg hr0.le (sq_nonneg B)
      linarith) (by positivity))
    have h10 : B ≤ M := le_of_abs_le (abs_le_of_sq_le_sq (by
      have h := le_mul_of_one_le_left (sq_nonneg B) hr1
      linarith [sq_nonneg G]) (by positivity))
    have h11 : √r ≤ 20 / c * Real.exp (√r * c / 20) := by
      have h := Real.add_one_le_exp (√r * c / 20)
      have h' := mul_le_mul_of_nonneg_left ((lt_add_one _).le.trans h) h3
      refine le_of_eq_of_le ?_ h'
      field_simp
    have h12 : M ≤ 20 * √K / c * Real.exp (-(√r * c / 20)) := by
      have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h11
        (Real.exp_pos (-(√r * c / 10))).le) (Real.sqrt_nonneg K)
      refine h.trans_eq ?_
      rw [mul_assoc, ← Real.exp_add]
      ring_nf
    have h13 : Real.exp (-(√r * c / 20)) ≤ Real.exp (-(√r / (1 + 20 / c + 40 * √K / c))) := by
      refine Real.exp_le_exp.2 (neg_le_neg ?_)
      rw [div_le_iff₀ (by positivity)]
      have h := mul_le_mul_of_nonneg_left (show 20 / c ≤ 1 + 20 / c + 40 * √K / c by linarith)
        (by positivity : 0 ≤ √r * c / 20)
      refine le_of_eq_of_le ?_ h
      field_simp
    have h14 := mul_le_mul (show 40 * √K / c ≤ 1 + 20 / c + 40 * √K / c by linarith) h13
      (Real.exp_pos _).le (by positivity)
    refine (add_le_add h10 h9).trans (le_trans ?_ h14)
    refine (add_le_add h12 h12).trans_eq ?_
    ring
  · obtain ⟨h5, h6, h7, h8⟩ := hz (t + s) q hq
    refine ⟨h5.comp_add_const, h6, h7, ?_⟩
    rwa [gradientNorm_comp_add_const (he := he) (u := u) (fun t => (z t).1) (fun t => (z t).2)]

end

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {v b : Y → Fin 3 → ℝ}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
  (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b) {T : LinearTube e} (hT : T.IsAdapted he u v b) {ν : ℝ}
  (hν : ∀ t, T.rotation t = ν ∧ T.shear t = 0)
  [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y] (E : ℝ)

include hdir hn hv hv1 hb hT hν in
/-- **In flat tubes** the part `β` of a solution and its derivative are exponentially small. -/
theorem exists_tube_betaPath_le {d : ℝ} (hd : d < T.radius) : ∃ K, 0 < K ∧ ∀ r, K ≤ r → ∀ z,
    IsThickPath he u v b E r z → ∀ s (p : ℝ × ℂ), ‖p.2‖ ≤ d → ‖betaPath he u v z s (T p)‖ +
      gradientNorm he u (fun t => (z t).1) (betaPath he u v z) s (T p) ≤
        K * Real.exp (-(√r / K)) := by
  obtain ⟨κ, hκ, h₁⟩ := exists_isThickPath_bounds (he := he) hdir hn hv hv1 hb E
  obtain ⟨K, hK, h₂⟩ := exists_betaPath_le hdir hn hv hv1 hb hT hν (by positivity : 0 ≤ 2 * κ) hd
  refine ⟨K + κ, by positivity, fun r hr z hz s p hp => ?_⟩
  have hr0 : 0 < r := by linarith
  refine (h₂ r (by linarith) z (fun t q _ => ?_) s p hp).trans ?_
  · obtain ⟨h6, h7, h8⟩ := h₁ r (by linarith) z hz t (T q)
    have h9 : κ / r ≤ 1 := (div_le_one hr0).2 (by linarith)
    refine ⟨hz.isPathAt t _, by linarith, fun k => (h7 k).trans (by gcongr; linarith), ?_⟩
    refine ((div_le_iff₀ hr0).1 h8).trans (mul_le_mul_of_nonneg_right ?_ hr0.le)
    have h10 : 1 - ‖alphaPath he u v z t (T q)‖ ^ 2 + κ / r ≤ 2 := by
      linarith [sq_nonneg ‖alphaPath he u v z t (T q)‖]
    linarith [mul_le_mul_of_nonneg_left h10 hκ.le]
  · gcongr <;> linarith

end SeibergWitten.VortexPosition
