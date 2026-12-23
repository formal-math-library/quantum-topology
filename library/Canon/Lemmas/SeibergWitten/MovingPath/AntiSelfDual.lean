/-
The anti-self-dual curvature of a solution for a field that changes in time.
-/
import Canon.Lemmas.SeibergWitten.LargeField.ConnectionDeriv
import Canon.Lemmas.SeibergWitten.MovingPath.Laplacian
import Canon.Lemmas.SeibergWitten.MovingPath.PathCurl

/-!
# The anti-self-dual curvature for a moving field

Let `(a, φ)` be a solution with the perturbation `r l v`, where the unit field `v` and the length
`l` change in time, and `X` the anti-self-dual part of the curvature of the path `a`. Up to terms of
lower order the Laplacian of `|X|` is at least `r |φ|² |X| - 2 r |∇ φ|²`.

## Main results

* `SeibergWitten.MovingPath.antiSelfDual_system`: the equations of first order.
* `SeibergWitten.MovingPath.exists_le_metricLaplacian_antiSelfDual`: the inequality.
-/

open Filter Manifold Quaternion FurtherProofs.MonopoleKnot Set Topology SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix RealInnerProductSpace

noncomputable section

namespace SeibergWitten.MovingPath

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {l : ℝ → Y → ℝ} {v : ℝ → Y → Fin 3 → ℝ} {r : ℝ}
  {z : ℝ → MonopoleFloer.Field Y} {t : ℝ} {y : Y}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)

include hdir hn in
/-- **The equations of first order for the vector of the spinor** of a solution. -/
theorem spinorVector_system (hz : IsPathAt he u l v r z t y) :
    FrameHodge.codifferential he (fun i y => spinorVector (direction he u y) ((z t).2 y) i) y =
        2 * phaseDeriv he u (fun t => (z t).1) (fun t => (z t).2) none t y ∧
      ∀ k, pathCurl he (fun t y => spinorVector (direction he u y) ((z t).2 y)) t y k =
        2 * phaseDeriv he u (fun t => (z t).1) (fun t => (z t).2) (some k) t y := by
  have hφ : IsSmoothFunctionFamily fun t => (z t).2 := hz.smooth.2
  have hφN : IsSmoothFunctionFamily fun t y => (z t).2 y * imQ (direction he u y) :=
    isSmoothFunctionFamily_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hφ
      (LargeField.isSmoothFunctionFamily_const (imQCLM.contMDiff.comp hdir))
  set P : Option (Fin 3) → ℍ[ℝ] := fun i =>
    covariantPath he u (fun t => (z t).1) i (fun t => (z t).2) t y * imQ (direction he u y) *
      star ((z t).2 y)
  have hP (i : Option (Fin 3)) : (P i).re =
      phaseDeriv he u (fun t => (z t).1) (fun t => (z t).2) i t y :=
    (Quaternion.inner_def _ _).symm
  have h0 (i : Option (Fin 3)) : (z t).2 y * imQ (direction he u y) *
      star (covariantPath he u (fun t => (z t).1) i (fun t => (z t).2) t y) = -star (P i) := by
    simp only [P, star_mul, star_star, star_imQ]
    noncomm_ring
  have h1 (k : Fin 3) : unitDeriv he (some k)
      (fun y => imQ (spinorVector (direction he u y) ((z t).2 y))) y =
        P (some k) - star (P (some k)) := by
    simp only [imQ_spinorVector]
    rw [unitDeriv_mul_star (a := fun t => (z t).1) hφN hφ hdir hn,
      covariantPath_mul_direction hdir hn _ hφ, h0, sub_eq_add_neg]
  have h2 : P none = ∑ k : Fin 3, imQ (Pi.single k 1) * P (some k) := by
    simp only [P, hz.covariantPath_none, Finset.sum_mul, mul_assoc]
  have hst (q : ℍ[ℝ]) : star q = ((2 * q.re : ℝ) : ℍ[ℝ]) - q := by
    ext <;> simp
    ring
  have hs : IsSmoothFunctionFamily fun t y => spinorVector (direction he u y) ((z t).2 y) :=
    contMDiff_pi_space.2 fun k => isSmoothFunctionFamily_spinorVector hdir hφ k
  have h3 := sum_units_mul_unitDeriv_imQ (he := he) (hs.contMDiff t) y
  have h4 : imQ (fun k => deriv (fun s => spinorVector (direction he u y) ((z s).2 y) k) t) =
      P none - star (P none) := by
    have h7 := (hφ.differentiableAt y t).hasDerivAt
    have h8 := ((h7.mul_const (imQ (direction he u y))).mul
      (starQuaternionCLM.hasFDerivAt.comp_hasDerivAt t h7)).deriv
    rw [← pathDeriv_none_imQ e hs]
    simp only [imQ_spinorVector]
    refine h8.trans ?_
    rw [sub_eq_add_neg, ← h0]
    simp only [P, LargeField.covariantPath_none]
    rfl
  have h5 := coe_add_imQ_inj (c := FrameHodge.codifferential he
    (fun i y => spinorVector (direction he u y) ((z t).2 y) i) y) (d := 2 * (P none).re)
    (w := fun k => frameCurl he (fun i y => spinorVector (direction he u y) ((z t).2 y) i) k y)
    (x := fun k => deriv (fun s => spinorVector (direction he u y) ((z s).2 y) k) t -
      2 * (P (some k)).re) (h3.symm.trans ?_)
  · refine ⟨by rw [h5.1, hP], fun k => ?_⟩
    rw [pathCurl, congrFun h5.2 k, hP]
    ring
  · have h6 := sum_smul_units fun k => (P (some k)).re
    have h7 : imQ (fun k => deriv (fun s => spinorVector (direction he u y) ((z s).2 y) k) t -
        2 * (P (some k)).re) = P none - star (P none) - (2 : ℝ) • imQ fun k => (P (some k)).re := by
      rw [← h4]
      ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    rw [h7]
    simp only [h1, hst, mul_sub, Finset.sum_sub_distrib, ← h2, Quaternion.mul_coe_eq_smul, mul_smul,
      ← Finset.smul_sum, h6]
    module

variable [CompactSpace Y] [T2Space Y]

include hdir hn in
/-- **The identity of Bianchi** for the anti-self-dual part of the curvature: its derivatives are
those of the self-dual part. -/
theorem antiSelfDual_bianchi {a : ℝ → Y → Fin 3 → ℝ} (ha : IsSmoothFunctionFamily a) (t : ℝ)
    (y : Y) :
    FrameHodge.codifferential he (fun i y => antiSelfDual he u a t y i) y =
        FrameHodge.codifferential he (fun i y => deriv (fun s => a s y i) t +
          MonopoleFloer.starCurvature he u (a t) y i) y ∧
      ∀ k, deriv (fun s => antiSelfDual he u a s y k) t +
          frameCurl he (fun i y => antiSelfDual he u a t y i) k y =
        pathCurl he (fun t y i => deriv (fun s => a s y i) t +
          MonopoleFloer.starCurvature he u (a t) y i) t y k := by
  have hF : IsSmoothFunctionFamily fun t y k => MonopoleFloer.starCurvature he u (a t) y k :=
    contMDiff_pi_space.2 fun k => isSmoothFunctionFamily_starCurvature hdir ha k
  have hA : IsSmoothFunctionFamily fun t y k => deriv (fun s => a s y k) t :=
    contMDiff_pi_space.2 fun k => (isSmoothFunctionFamily_apply ha k).deriv
  have h1 (s : ℝ) : (fun i y => antiSelfDual he u a s y i) = fun i y =>
      deriv (fun s => a s y i) s + -1 * MonopoleFloer.starCurvature he u (a s) y i := by
    funext i y
    rw [antiSelfDual]
    ring
  have h2 (s : ℝ) : (fun i y => deriv (fun s => a s y i) s +
      MonopoleFloer.starCurvature he u (a s) y i) = fun i y =>
      deriv (fun s => a s y i) s + 1 * MonopoleFloer.starCurvature he u (a s) y i := by
    simp only [one_mul]
  constructor
  · have h3 : FrameHodge.codifferential he
        (fun i y => MonopoleFloer.starCurvature he u (a t) y i) y = 0 :=
      neg_eq_zero.2 (sum_frameDeriv_starCurvature hdir hn (ha.contMDiff t) y)
    rw [h1, h2, codifferential_add_mul (hA.contMDiff t) (hF.contMDiff t),
      codifferential_add_mul (hA.contMDiff t) (hF.contMDiff t), h3]
    ring
  · intro k
    have h3 := deriv_starCurvature (he := he) (u := u) ha k t y
    have h4 := ((isSmoothFunctionFamily_apply hA k).differentiableAt y t).hasDerivAt
    have h5 := ((isSmoothFunctionFamily_starCurvature (he := he) hdir ha k).differentiableAt
      y t).hasDerivAt
    have h6 : deriv (fun s => antiSelfDual he u a s y k) t = _ := (h4.sub h5).deriv
    have h7 : deriv (fun s => deriv (fun s => a s y k) s +
      MonopoleFloer.starCurvature he u (a s) y k) t = _ := (h4.add h5).deriv
    rw [pathCurl, h6, h7, h1, h2, frameCurl_add_mul (hA.contMDiff t) (hF.contMDiff t),
      frameCurl_add_mul (hA.contMDiff t) (hF.contMDiff t), h3]
    ring

include hdir hn in
/-- **The equations of first order for the anti-self-dual part** of the curvature of a solution. -/
theorem antiSelfDual_system (hl : IsSmoothFunctionFamily l) (hv : IsSmoothFunctionFamily v)
    (hz : IsPathAt he u l v r z t y) :
    FrameHodge.codifferential he (fun i y => antiSelfDual he u (fun t => (z t).1) t y i) y =
        r * (2 * phaseDeriv he u (fun t => (z t).1) (fun t => (z t).2) none t y -
          FrameHodge.codifferential he (fun i y => l t y * v t y i) y) ∧
      ∀ k, deriv (fun s => antiSelfDual he u (fun t => (z t).1) s y k) t +
          frameCurl he (fun i y => antiSelfDual he u (fun t => (z t).1) t y i) k y =
        r * (2 * phaseDeriv he u (fun t => (z t).1) (fun t => (z t).2) (some k) t y -
          pathCurl he (fun t y i => l t y * v t y i) t y k) := by
  have ha : IsSmoothFunctionFamily fun t => (z t).1 := hz.smooth.1
  have hφ : IsSmoothFunctionFamily fun t => (z t).2 := hz.smooth.2
  have hs : IsSmoothFunctionFamily fun t y => spinorVector (direction he u y) ((z t).2 y) :=
    contMDiff_pi_space.2 fun k => isSmoothFunctionFamily_spinorVector hdir hφ k
  have hw : IsSmoothFunctionFamily fun t y i => l t y * v t y i :=
    contMDiff_pi_space.2 fun k => hl.smul (isSmoothFunctionFamily_apply hv k)
  have hsw : IsSmoothFunctionFamily fun t y i =>
      spinorVector (direction he u y) ((z t).2 y) i + -1 * (l t y * v t y i) :=
    contMDiff_pi_space.2 fun k => (isSmoothFunctionFamily_apply hs k).add
      ((isSmoothFunctionFamily_apply hw k).const_smul (-1))
  have h0 : IsSmoothFunctionFamily fun (_ : ℝ) (_ : Y) (_ : Fin 3) => (0 : ℝ) := contMDiff_const
  obtain ⟨h1, h2⟩ := antiSelfDual_bianchi (he := he) (u := u) hdir hn ha t y
  obtain ⟨h3, h4⟩ := spinorVector_system hdir hn hz
  have h5 (i : Fin 3) : ∀ᶠ p in 𝓝 (t, y), deriv (fun s => (z s).1 p.2 i) p.1 +
      MonopoleFloer.starCurvature he u (z p.1).1 p.2 i = 0 + r *
        (spinorVector (direction he u p.2) ((z p.1).2 p.2) i + -1 * (l p.1 p.2 * v p.1 p.2 i)) :=
    hz.deriv_form.mono fun p hp => by
      rw [hp i]
      ring
  constructor
  · have h6 : FrameHodge.codifferential he (fun (_ : Fin 3) (_ : Y) => (0 : ℝ)) y = 0 := by
      simp [FrameHodge.codifferential, frameDeriv_fun_const]
    rw [h1, codifferential_path_congr (w := fun t y i => deriv (fun s => (z s).1 y i) t +
      MonopoleFloer.starCurvature he u (z t).1 y i) (x := fun t y i => 0 + r *
        (spinorVector (direction he u y) ((z t).2 y) i + -1 * (l t y * v t y i))) h5,
      codifferential_add_mul (h0.contMDiff t) (hsw.contMDiff t),
      codifferential_add_mul (hs.contMDiff t) (hw.contMDiff t), h3, h6]
    ring
  · intro k
    rw [h2, pathCurl_congr (x := fun t y i => 0 + r * (spinorVector (direction he u y)
      ((z t).2 y) i + -1 * (l t y * v t y i))) h5, pathCurl_add_mul h0 hsw, pathCurl_add_mul hs hw,
      h4, show pathCurl he (fun _ _ _ => 0) t y k = 0 by simp [pathCurl_eq, pathDeriv_const]]
    ring

include hdir hn in
/-- **The Laplacian of the anti-self-dual part** of the curvature of a solution. -/
theorem exists_le_metricLaplacian_antiSelfDual : ∃ K, 0 ≤ K ∧ ∀ l v r z t y, 0 ≤ r →
    IsSmoothFunctionFamily l → IsSmoothFunctionFamily v → IsPathAt he u l v r z t y →
    r * ‖(z t).2 y‖ ^ 2 * ‖imQ (antiSelfDual he u (fun t => (z t).1) t y)‖ ^ 2 -
      2 * r * ‖imQ (antiSelfDual he u (fun t => (z t).1) t y)‖ *
        gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) t y ^ 2 -
      K * (r * ‖imQ (antiSelfDual he u (fun t => (z t).1) t y)‖ *
        (‖(z t).2 y‖ ^ 2 + derivSize e 2 (fun t y i => l t y * v t y i) t y) +
          ‖imQ (antiSelfDual he u (fun t => (z t).1) t y)‖ ^ 2) ≤
      smoothNorm (fun t y => imQ (antiSelfDual he u (fun t => (z t).1) t y)) t y *
        metricLaplacian he
          (smoothNorm fun t y => imQ (antiSelfDual he u (fun t => (z t).1) t y)) t y := by
  obtain ⟨K, hK, hL⟩ := exists_norm_le_of_continuous
    fun k => (contMDiff_leftCurvature (he := he) k).continuous
  obtain ⟨C, hC, hM⟩ := exists_abs_pathCurl_pathCurl_sub_le he
  refine ⟨6 * K + 3 * C, by positivity, fun l v r z t y hr hl hv hz => ?_⟩
  have ha : IsSmoothFunctionFamily fun t => (z t).1 := hz.smooth.1
  have hφ : IsSmoothFunctionFamily fun t => (z t).2 := hz.smooth.2
  have hX := isSmoothFunctionFamily_antiSelfDual (he := he) hdir ha
  set X := antiSelfDual he u fun t => (z t).1
  have hw : IsSmoothFunctionFamily fun t y i => l t y * v t y i :=
    contMDiff_pi_space.2 fun k => hl.smul (isSmoothFunctionFamily_apply hv k)
  set w : ℝ → Y → Fin 3 → ℝ := fun t y i => l t y * v t y i
  set p := phaseDeriv he u (fun t => (z t).1) fun t => (z t).2
  have hp (i : Option (Fin 3)) : IsSmoothFunctionFamily (p i) :=
    isSmoothFunctionFamily_phaseDeriv hdir ha hφ i
  have hp' : IsSmoothFunctionFamily fun t y k => p (some k) t y :=
    contMDiff_pi_space.2 fun k => hp (some k)
  set U : ℝ → Y → Fin 3 → ℝ := fun t y k =>
    deriv (fun s => X s y k) t + frameCurl he (fun i y => X t y i) k y
  have hU : IsSmoothFunctionFamily U := IsSmoothFunctionFamily.add (contMDiff_pi_space.2 fun k =>
    (isSmoothFunctionFamily_apply hX k).deriv) (isSmoothFunctionFamily_frameCurl hX)
  have h6 := sum_mul_le_smoothNorm_mul (fun k y => hL k y) hX hU
    (fun t y k => (add_sub_cancel_right _ _).symm) t y
  have hδ : IsSmoothFunctionFamily fun t => FrameHodge.codifferential he fun i y => w t y i :=
    isSmoothFunctionFamily_codifferential hw
  have h7 (k : Fin 3) : pathCurl he U t y k = r * (2 * pathCurl he (fun t y k => p (some k) t y) t
      y k - pathCurl he (pathCurl he w) t y k) := by
    have f0 : IsSmoothFunctionFamily fun (_ : ℝ) (_ : Y) (_ : Fin 3) => (0 : ℝ) := contMDiff_const
    have f1 : IsSmoothFunctionFamily fun t y i => 0 + 2 * p (some i) t y :=
      contMDiff_pi_space.2 fun i => contMDiff_const.add ((hp (some i)).const_smul 2)
    have f3 := isSmoothFunctionFamily_pathCurl (he := he) hw
    have f2 : IsSmoothFunctionFamily fun t y i =>
        0 + 2 * p (some i) t y + -1 * pathCurl he w t y i := contMDiff_pi_space.2 fun i =>
      (isSmoothFunctionFamily_apply f1 i).add ((isSmoothFunctionFamily_apply f3 i).const_smul (-1))
    rw [pathCurl_congr (x := fun t y i =>
        0 + r * (0 + 2 * p (some i) t y + -1 * pathCurl he w t y i))
      (fun i => hz.eventually.mono fun q hq => ?_), pathCurl_add_mul f0 f2, pathCurl_add_mul f1 f3,
      pathCurl_add_mul f0 hp', show pathCurl he (fun _ _ _ => 0) t y k = 0 by
        simp [pathCurl_eq, pathDeriv_const]]
    · ring
    · simp only [U, X, p, w, (antiSelfDual_system hdir hn hl hv hq).2 i]
      ring
  have h8 (k : Fin 3) : frameDeriv e k (FrameHodge.codifferential he fun i y => X t y i) y =
      r * (2 * frameDeriv e k (p none t) y -
        frameDeriv e k (FrameHodge.codifferential he fun i y => w t y i) y) := by
    have f1 : IsSmoothFunctionFamily fun t y => 2 * p none t y := (hp none).const_smul 2
    have h9 := congrFun (congrFun (pathDeriv_const_mul (e := e) r (f1.sub hδ) (some k)) t) y
    have h10 := congrFun (congrFun (pathDeriv_sub (e := e) f1 hδ (some k)) t) y
    have h11 := congrFun (congrFun (pathDeriv_const_mul (e := e) 2 (hp none) (some k)) t) y
    refine (pathDeriv_congr (f := fun t => FrameHodge.codifferential he fun i y => X t y i)
      (g := fun t y => r * (2 * p none t y - FrameHodge.codifferential he (fun i y => w t y i) y))
      (hz.eventually.mono fun q hq => (antiSelfDual_system hdir hn hl hv hq).1) (some k)).trans ?_
    rw [h9, h10, h11]
    rfl
  have h10 (k : Fin 3) := phaseDeriv_system (he := he) hdir hn ha hφ k t y
  set N := imQ (direction he u y)
  set φ := (z t).2 y
  set D := fun i => covariantPath he u (fun t => (z t).1) i (fun t => (z t).2) t y
  set L := fun k => leftCurvature (fun i j m => structureFunction he i j m y)
    (fun i => spinCoeff he i y) (fun i j => frameDeriv e i (spinCoeff he j) y) k
  set Q := fun k : Fin 3 => ⟪D (some k) * N, D none⟫ - ⟪D (some (k + 2)) * N, D (some (k + 1))⟫
  set M := fun k : Fin 3 => pathCurl he (pathCurl he w) t y k -
    frameDeriv e k (FrameHodge.codifferential he fun i y => w t y i) y
  have h11 (k : Fin 3) : deriv (fun s => U s y k) t - frameCurl he (fun i y => U t y i) k y -
      frameDeriv e k (FrameHodge.codifferential he fun i y => X t y i) y =
      r * (X t y k * ‖φ‖ ^ 2) + 4 * r * Q k - r * (2 * ⟪L k * φ * N, φ⟫ + M k) := by
    have h12 : X t y k = deriv (fun s => (z s).1 y k) t -
      MonopoleFloer.starCurvature he u (z t).1 y k := rfl
    have h13 : deriv (fun s => U s y k) t - frameCurl he (fun i y => U t y i) k y = _ := h7 k
    have h14 : pathCurl he (fun t y k => p (some k) t y) t y k =
      deriv (fun s => p (some k) s y) t - frameCurl he (fun i y => p (some i) t y) k y := rfl
    rw [h13, h8, h12, h14]
    linear_combination 2 * r * h10 k
  have h12 : ∑ k, X t y k * (r * (X t y k * ‖φ‖ ^ 2)) = r * ‖φ‖ ^ 2 * ‖imQ (X t y)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq (imQ (X t y)), inner_imQ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have h13 := (abs_le.1 (abs_sum_mul_inner_sub_le (hn y) (X t y) (D none) fun k => D (some k))).1
  have h14 : gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) t y ^ 2 =
      ‖D none‖ ^ 2 + ∑ k, ‖D (some k)‖ ^ 2 := by
    rw [gradientNorm_sq, Fintype.sum_option]
  have hx := abs_apply_le_norm_imQ (X t y)
  have hx0 := norm_nonneg (imQ (X t y))
  have hw0 := derivSize_nonneg (e := e) 2 w t y
  set x := ‖imQ (X t y)‖
  set W := derivSize e 2 w t y
  have h15 (k : Fin 3) : X t y k * (r * (X t y k * ‖φ‖ ^ 2)) + 4 * r * (X t y k * Q k) -
      x * (r * (2 * (K * ‖φ‖ ^ 2) + C * W)) ≤
      X t y k * (deriv (fun s => U s y k) t - frameCurl he (fun i y => U t y i) k y -
        frameDeriv e k (FrameHodge.codifferential he fun i y => X t y i) y) := by
    have h16 : |⟪L k * φ * N, φ⟫| ≤ K * ‖φ‖ ^ 2 := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [norm_mul, norm_mul, norm_imQ (hn y), mul_one, mul_assoc, ← sq]
      exact mul_le_mul_of_nonneg_right (hL k y) (sq_nonneg _)
    have h17 : |X t y k * (r * (2 * ⟪L k * φ * N, φ⟫ + M k))| ≤
        x * (r * (2 * (K * ‖φ‖ ^ 2) + C * W)) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hr]
      refine mul_le_mul (hx k) (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_
        (hM w hw t y k))) hr) (by positivity) hx0
      rw [abs_mul, abs_two]
      linarith
    rw [h11]
    linarith [(abs_le.1 h17).2]
  have h16 := (Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => h15 k).trans h6
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, h12,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h16
  have h17 := mul_le_mul_of_nonneg_left h13 (by positivity : 0 ≤ 4 * r)
  push_cast at h16
  rw [h14]
  simp only [Q, D] at h16 h17 ⊢
  have h18 : 0 ≤ 3 * C * (r * x * ‖φ‖ ^ 2) + 6 * K * (r * x * W) + 3 * C * x ^ 2 := by positivity
  linarith

end SeibergWitten.MovingPath
