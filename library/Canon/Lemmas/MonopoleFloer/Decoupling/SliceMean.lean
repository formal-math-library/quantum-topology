/-
An energy estimate for a function on a cylinder and a function of the time.
-/
import Canon.Lemmas.Manifold.SmoothFamilyIntegral
import Canon.Lemmas.MonopoleFloer.Signs.GaugeBound

/-!
# An energy estimate on a cylinder

Let `F` be a function with compact support on a cylinder and let `s` be a function of the time. We
consider the terms `ΔF - (1 - z) p ∫ p F + s' - z (F' + s)` and `s - z ε ∫ p F`, with a density `p`
of total mass one on each slice. For small `ε` they bound `F` and `s` in square mean, for all `z` in
`[0, 1]`.

## Main definition

* `MonopoleFloer.sliceMean`: the means `∫ p F` over the slices.

## Main result

* `MonopoleFloer.exists_integral_sq_le_decoupled`
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)
open FurtherProofs.PropertyP (frameDeriv_cylinderFrame_succ frameDeriv_cylinderFrame_zero)

noncomputable section

namespace MonopoleFloer

/-- The lower bound on a slice. -/
private theorem le_slice_terms {B v ε a z D V α G G' V' : ℝ} (hB : 0 < B) (hv : 0 < v) (hε : 0 < ε)
    (ha : a = ε * v / 2) (ha1 : a ≤ 1 / 2) (hε1 : ε * B ≤ 1 / 8) (hε2 : ε * B ≤ v / 4)
    (hz : z ∈ Icc (0 : ℝ) 1) (hD : 0 ≤ D) (h1 : |V' * (G - v * V)| ≤ B * D)
    (h2 : (G - v * V) ^ 2 ≤ B * D) (h3 : G ^ 2 ≤ B * (D + V ^ 2)) (h4 : G' ^ 2 ≤ B * (D + V ^ 2)) :
    3 / 4 * a * (D + V ^ 2) - 4 * B / a * α ^ 2 ≤ D + (1 - z) * V ^ 2 + α * (G' + z * G) -
      z * ε * (V' * (G - v * V)) + z ^ 2 * ε * (V * G) := by
  obtain ⟨hz0, hz1⟩ := hz
  have ha0 : 0 < a := ha ▸ by positivity
  have e1 : z * ε * (V' * (G - v * V)) ≤ D / 8 := by
    have h5 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans h1) (by positivity : 0 ≤ z * ε)
    have h6 := mul_le_mul_of_nonneg_right hε1 hD
    have h7 := mul_le_mul_of_nonneg_right hz1 (by positivity : 0 ≤ ε * B * D)
    linarith
  have e2 : z ^ 2 * a * V ^ 2 - D / 8 ≤ z ^ 2 * ε * (V * G) := by
    have h5 : v * V ^ 2 / 2 - B * D / (2 * v) ≤ V * G := by
      rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
      linarith [sq_nonneg G]
    have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ z ^ 2 * ε)
    have h7 : ε * (B * D / (2 * v)) ≤ D / 8 := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      linarith [mul_le_mul_of_nonneg_right hε2 hD]
    have h8 := mul_le_mul_of_nonneg_right (pow_le_one₀ hz0 hz1 : z ^ 2 ≤ 1)
      (by positivity : 0 ≤ ε * (B * D / (2 * v)))
    rw [ha]
    linarith
  have e3 : a ≤ 1 - z + z ^ 2 * a := by
    have h5 := mul_le_mul ha1 (add_le_add_right hz1 1) (by positivity) (by norm_num)
    linarith [mul_nonneg (sub_nonneg.2 hz1) (by linarith : 0 ≤ 1 - a * (1 + z))]
  have e4 : -(4 * B / a * α ^ 2) - a / 4 * (D + V ^ 2) ≤ α * (G' + z * G) := by
    have h5 : (G' + z * G) ^ 2 ≤ 4 * (B * (D + V ^ 2)) := by
      have h6 := mul_le_mul_of_nonneg_right (pow_le_one₀ hz0 hz1 : z ^ 2 ≤ 1) (sq_nonneg G)
      linarith [sq_nonneg (G' - z * G)]
    have h6 : 4 * B / a * α ^ 2 + α * (G' + z * G) + a / (16 * B) * (G' + z * G) ^ 2 =
        4 * B / a * (α + a / (8 * B) * (G' + z * G)) ^ 2 := by
      field_simp
      ring
    have h7 : a / (16 * B) * (G' + z * G) ^ 2 ≤ a / 4 * (D + V ^ 2) := by
      refine (mul_le_mul_of_nonneg_left h5 (by positivity)).trans_eq ?_
      field_simp
      ring
    have h8 : 0 ≤ 4 * B / a * (α + a / (8 * B) * (G' + z * G)) ^ 2 := by positivity
    linarith
  have e5 := mul_le_mul_of_nonneg_right e3 (sq_nonneg V)
  have e6 := mul_le_mul_of_nonneg_right ha1 hD
  linarith

/-- The constants. -/
private theorem slice_numbers {v P k A E U N V W X₁ X₂ G G' : ℝ} (hv : 0 ≤ v) (hP : 0 ≤ P)
    (hk : 0 ≤ k) (hA : 0 ≤ A) (hE : 0 ≤ E) (hU : U ≤ P * A) (h1 : X₁ ^ 2 ≤ v * (k * U))
    (h2 : X₂ ^ 2 ≤ v * (k * E)) (h3 : W ^ 2 ≤ v * U) (h4 : N ≤ P * (A + V ^ 2))
    (h5 : G ^ 2 ≤ v * N) (h6 : G' ^ 2 ≤ v * E) :
    let B := 1 + P + v * (1 + P) * (1 + 2 * k)
    N ≤ B * (E + A + V ^ 2) ∧ |(X₁ + X₂) * W| ≤ B * (E + A) ∧ W ^ 2 ≤ B * (E + A) ∧
      G ^ 2 ≤ B * (E + A + V ^ 2) ∧ G' ^ 2 ≤ B * (E + A + V ^ 2) := by
  intro B
  have e1 := h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hU hk) hv)
  have e3 := h3.trans (mul_le_mul_of_nonneg_left hU hv)
  have e4 := h5.trans (mul_le_mul_of_nonneg_left h4 hv)
  have h7 : |(X₁ + X₂) * W| ≤ X₁ ^ 2 + X₂ ^ 2 + W ^ 2 / 2 :=
    abs_le.2 ⟨by linarith [sq_nonneg (X₁ + X₂ + W), sq_nonneg (X₁ - X₂)],
      by linarith [sq_nonneg (X₁ + X₂ - W), sq_nonneg (X₁ - X₂)]⟩
  have h8 {x : ℝ} (hx : 0 ≤ x) : 0 ≤ P * x ∧ 0 ≤ v * x ∧ 0 ≤ v * P * x ∧ 0 ≤ v * k * x ∧
      0 ≤ v * k * P * x := ⟨by positivity, by positivity, by positivity, by positivity,
    by positivity⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith [h8 hA, h8 hE, h8 (sq_nonneg V), sq_nonneg V]

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)

/-- The integral of the function `F` on a slice, for the density `p`. -/
def sliceMean (e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x) (p F : ℝ × Y → ℝ) (t : ℝ) : ℝ :=
  ∫ y, p (t, y) * F (t, y) ∂frameVolume e

include he

/-- The derivative of the integrals over the slices. -/
private theorem hasDerivAt_integral_slice {F : ℝ × Y → ℝ}
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ F) (t : ℝ) :
    HasDerivAt (fun t => ∫ y, F (t, y) ∂frameVolume e)
      (∫ y, frameDeriv (cylinderFrame e) 0 F (t, y) ∂frameVolume e) t := by
  have := isLocallyFiniteMeasure_frameVolume he
  have : IsFiniteMeasure (frameVolume e) := CompactSpace.isFiniteMeasure
  refine (hasDerivAt_integral_of_contMDiff (g := fun t y => F (t, y)) hF t).congr_deriv
    (integral_congr_ae (ae_of_all _ fun y => ?_))
  exact (frameDeriv_cylinderFrame_zero (hF.mdifferentiable (by simp) (t, y))).symm

/-- The derivative of the means. -/
private theorem hasDerivAt_sliceMean {p F : ℝ × Y → ℝ}
    (hp : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ p) (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ F)
    (t : ℝ) : HasDerivAt (sliceMean e p F) (sliceMean e (frameDeriv (cylinderFrame e) 0 p) F t +
      sliceMean e p (frameDeriv (cylinderFrame e) 0 F) t) t := by
  have h1 := hasDerivAt_integral_slice he (F := fun x => p x * F x) (hp.mul hF) t
  have h2 (y : Y) : frameDeriv (cylinderFrame e) 0 (fun x => p x * F x) (t, y) =
      p (t, y) * frameDeriv (cylinderFrame e) 0 F (t, y) +
        frameDeriv (cylinderFrame e) 0 p (t, y) * F (t, y) :=
    frameDeriv_fun_mul _ 0 (hp.mdifferentiable (by simp) _) (hF.mdifferentiable (by simp) _)
  have hc {u : ℝ × Y → ℝ} (hu : Continuous u) : Integrable (fun y => u (t, y)) (frameVolume e) :=
    integrable_frameVolume he (hu.comp (Continuous.prodMk_right t))
  have i1 := hc (u := fun x => p x * frameDeriv (cylinderFrame e) 0 F x)
    (hp.continuous.mul (contMDiff_frameDeriv_cylinderFrame he hF 0).continuous)
  have i2 := hc (u := fun x => frameDeriv (cylinderFrame e) 0 p x * F x)
    ((contMDiff_frameDeriv_cylinderFrame he hp 0).continuous.mul hF.continuous)
  simp only [h2] at h1
  rw [integral_add i1 i2, add_comm] at h1
  exact h1

variable [T2Space Y] [ConnectedSpace Y]

/-- The bounds on a slice. -/
private theorem exists_slice_le (C : ℝ) : ∃ B : ℝ, 0 < B ∧ ∀ p : ℝ × Y → ℝ,
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ p →
    (∀ x, 0 ≤ p x ∧ p x ≤ C ∧ |frameDeriv (cylinderFrame e) 0 p x| ≤ C) →
    (∀ t, ∫ y, p (t, y) ∂frameVolume e = 1) → ∀ F : ℝ × Y → ℝ,
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ F → ∀ t,
    let D := ∫ y, ∑ i, frameDeriv (cylinderFrame e) i F (t, y) ^ 2 ∂frameVolume e
    let V := sliceMean e p F t
    let G := ∫ y, F (t, y) ∂frameVolume e
    let G' := ∫ y, frameDeriv (cylinderFrame e) 0 F (t, y) ∂frameVolume e
    let V' := sliceMean e (frameDeriv (cylinderFrame e) 0 p) F t +
      sliceMean e p (frameDeriv (cylinderFrame e) 0 F) t
    let v := (frameVolume e).real univ
    ∫ y, F (t, y) ^ 2 ∂frameVolume e ≤ B * (D + V ^ 2) ∧ |V' * (G - v * V)| ≤ B * D ∧
      (G - v * V) ^ 2 ≤ B * D ∧ G ^ 2 ≤ B * (D + V ^ 2) ∧ G' ^ 2 ≤ B * (D + V ^ 2) := by
  have := isLocallyFiniteMeasure_frameVolume he
  have : IsFiniteMeasure (frameVolume e) := CompactSpace.isFiniteMeasure
  obtain ⟨P, hP, hle⟩ := exists_integral_sq_le_energy_add_sq he C
  have hv : 0 ≤ (frameVolume e).real univ := measureReal_nonneg
  refine ⟨1 + P + (frameVolume e).real univ * (1 + P) * (1 + 2 * C ^ 2), by positivity,
    fun p hp hpC hp1 F hF t => ?_⟩
  intro D V G G' V' v
  have hc {u : ℝ × Y → ℝ} (hu : Continuous u) : Continuous fun y => u (t, y) :=
    hu.comp (Continuous.prodMk_right t)
  have hj {u : Y → ℝ} (hu : Continuous u) :
      (∫ y, u y ∂frameVolume e) ^ 2 ≤ v * ∫ y, u y ^ 2 ∂frameVolume e := by
    simpa using DiracSystem.sq_integral_mul_le (ν := frameVolume e) (h := fun _ => 1) (f := u)
      (fun _ => zero_le_one) (integrable_const 1) (by simpa using integrable_frameVolume he hu)
        (by simpa using (integrable_frameVolume he (hu.pow 2) : Integrable (fun y => u y ^ 2) _))
  have hj' {g u : Y → ℝ} (hg : Continuous g) (hgC : ∀ y, |g y| ≤ C) (hu : Continuous u) :
      (∫ y, g y * u y ∂frameVolume e) ^ 2 ≤ v * (C ^ 2 * ∫ y, u y ^ 2 ∂frameVolume e) := by
    refine (hj (hg.mul hu)).trans (mul_le_mul_of_nonneg_left ?_ hv)
    rw [← integral_const_mul]
    refine integral_mono (integrable_frameVolume he ((hg.mul hu).pow 2))
      ((integrable_frameVolume he (hu.pow 2)).const_mul _) fun y => ?_
    change (g y * u y) ^ 2 ≤ C ^ 2 * u y ^ 2
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (sq_le_sq' (neg_le_of_abs_le (hgC y)) (le_of_abs_le (hgC y)))
      (sq_nonneg _)
  have hd := fun i => (contMDiff_frameDeriv_cylinderFrame he hF i).continuous
  have hf : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y => F (t, y) :=
    hF.comp (contMDiff_const.prodMk contMDiff_id)
  set A := ∫ y, ∑ i, frameDeriv e i (fun y => F (t, y)) y ^ 2 ∂frameVolume e
  set E := ∫ y, frameDeriv (cylinderFrame e) 0 F (t, y) ^ 2 ∂frameVolume e
  have hA : 0 ≤ A := integral_nonneg fun y => Finset.sum_nonneg fun i _ => sq_nonneg _
  have hE : 0 ≤ E := integral_nonneg fun y => sq_nonneg _
  have hAE : D = E + A := by
    have i1 : Integrable (fun y => frameDeriv (cylinderFrame e) 0 F (t, y) ^ 2) (frameVolume e) :=
      integrable_frameVolume he ((hc (hd 0)).pow 2)
    have i2 : Integrable (fun y => ∑ i : Fin 3, frameDeriv (cylinderFrame e) i.succ F (t, y) ^ 2)
        (frameVolume e) :=
      integrable_frameVolume he (continuous_finsetSum _ fun i _ => (hc (hd i.succ)).pow 2)
    have h1 (i : Fin 3) (y : Y) : frameDeriv (cylinderFrame e) i.succ F (t, y) =
        frameDeriv e i (fun y => F (t, y)) y :=
      frameDeriv_cylinderFrame_succ (hF.mdifferentiable (by simp) _) i
    simp only [D, Fin.sum_univ_succ (n := 3)]
    rw [integral_add i1 i2]
    simp only [h1]
    rfl
  -- the deviation from the mean
  set u := fun y => F (t, y) - V
  have hu : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ u := hf.sub contMDiff_const
  have hpu {g : Y → ℝ} (hg : Continuous g) : ∫ y, g y * u y ∂frameVolume e =
      ∫ y, g y * F (t, y) ∂frameVolume e - (∫ y, g y ∂frameVolume e) * V := by
    have i1 : Integrable (fun y => g y * F (t, y)) (frameVolume e) :=
      integrable_frameVolume he (hg.mul hf.continuous)
    rw [← integral_mul_const, ← integral_sub i1 ((integrable_frameVolume he hg).mul_const V)]
    simp only [u, mul_sub]
  have hU : ∫ y, u y ^ 2 ∂frameVolume e ≤ P * A := by
    have h1 := hle _ (hc hp.continuous) (fun y => ⟨(hpC _).1, (hpC _).2.1⟩) (hp1 t) u hu
    have h2 (i : Fin 3) : frameDeriv e i u = frameDeriv e i fun y => F (t, y) := funext fun y => by
      simp only [u, sub_eq_add_neg]
      rw [frameDeriv_fun_add e i (hf.mdifferentiable (by simp) y) mdifferentiableAt_const,
        frameDeriv_fun_const, add_zero]
    rw [hpu (hc hp.continuous), hp1 t, one_mul] at h1
    change _ ≤ P * (_ + (V - V) ^ 2) at h1
    simpa [h2] using h1
  have hG : G - v * V = ∫ y, u y ∂frameVolume e := by
    simpa using (hpu (g := fun _ => 1) continuous_const).symm
  have hp' : ∫ y, frameDeriv (cylinderFrame e) 0 p (t, y) ∂frameVolume e = 0 :=
    (hasDerivAt_integral_slice he hp t).unique
      ((hasDerivAt_const t 1).congr_of_eventuallyEq (.of_forall hp1))
  have hpc := hc (contMDiff_frameDeriv_cylinderFrame he hp 0).continuous
  have hV' : V' = ∫ y, frameDeriv (cylinderFrame e) 0 p (t, y) * u y ∂frameVolume e +
      ∫ y, p (t, y) * frameDeriv (cylinderFrame e) 0 F (t, y) ∂frameVolume e := by
    rw [hpu hpc, hp', zero_mul, sub_zero]
    rfl
  have h1 := hj' hpc (fun y => (hpC _).2.2) hu.continuous
  have h2 := hj' (hc hp.continuous) (fun y => abs_le.2 ⟨by linarith [hpC (t, y)], (hpC _).2.1⟩)
    (hc (hd 0))
  have h3 := hj hu.continuous
  have h4 := hle _ (hc hp.continuous) (fun y => ⟨(hpC _).1, (hpC _).2.1⟩) (hp1 t) _ hf
  have h5 := hj hf.continuous
  have h6 := hj (hc (hd 0))
  rw [← hG] at h3
  rw [hAE, hV']
  exact slice_numbers hv hP.le (sq_nonneg C) hA hE hU h1 h2 h3 h4 h5 h6

omit [ConnectedSpace Y] in
/-- Integration by parts. -/
private theorem integral_slice_terms {p F : ℝ × Y → ℝ} {s : ℝ → ℝ}
    (hp : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ p) (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ F)
    (hFc : HasCompactSupport F) (hs : ContDiff ℝ ∞ s) (z ε v : ℝ) :
    let D t := ∫ y, ∑ i, frameDeriv (cylinderFrame e) i F (t, y) ^ 2 ∂frameVolume e
    let V := sliceMean e p F
    let G t := ∫ y, F (t, y) ∂frameVolume e
    let G' t := ∫ y, frameDeriv (cylinderFrame e) 0 F (t, y) ∂frameVolume e
    let V' t := sliceMean e (frameDeriv (cylinderFrame e) 0 p) F t +
      sliceMean e p (frameDeriv (cylinderFrame e) 0 F) t
    let M t := D t + (1 - z) * V t ^ 2 + (s t - z * ε * V t) * (G' t + z * G t) -
      z * ε * (V' t * (G t - v * V t)) + z ^ 2 * ε * (V t * G t)
    Integrable M ∧ ∫ t, M t = ∫ x, -(F x * (cylinderLaplacian he F x - (1 - z) * p x * V x.1 +
      deriv s x.1 - z * (frameDeriv (cylinderFrame e) 0 F x + s x.1)))
        ∂frameVolume (cylinderFrame e) := by
  intro D V G G' V' M
  have := isLocallyFiniteMeasure_frameVolume (isLocalFrameOn_cylinderFrame he)
  set Q := sliceMean e F (frameDeriv (cylinderFrame e) 0 F)
  have hd := fun i => (contMDiff_frameDeriv_cylinderFrame he hF i).continuous
  have hs' := hs.continuous_deriv (by simp)
  have hsc := hs.continuous
  have hFc' := hF.continuous
  have hpc := hp.continuous
  have cV : Continuous V := continuous_integral_frameVolume he (hpc.mul hFc')
  have cG : Continuous G := continuous_integral_frameVolume he hFc'
  have cG' : Continuous G' := continuous_integral_frameVolume he (hd 0)
  have cV' : Continuous V' := (continuous_integral_frameVolume he
    ((contMDiff_frameDeriv_cylinderFrame he hp 0).continuous.mul hFc')).add
      (continuous_integral_frameVolume he (hpc.mul (hd 0)))
  have cQ : Continuous Q := continuous_integral_frameVolume he (hFc'.mul (hd 0))
  have h0 {t : ℝ} (ht : t ∉ Prod.fst '' tsupport F) (y : Y) : F (t, y) = 0 ∧
      ∀ i, frameDeriv (cylinderFrame e) i F (t, y) = 0 := by
    have h1 : (t, y) ∉ tsupport F := fun h => ht ⟨_, h, rfl⟩
    exact ⟨image_eq_zero_of_notMem_tsupport h1,
      fun i => frameDeriv_eq_zero_of_notMem_tsupport _ _ h1⟩
  -- a function with compact support
  have h1 (t : ℝ) : HasDerivAt (fun t => s t * G t - z * ε * (V t * G t) + z * ε * v * V t ^ 2 / 2 -
      z * sliceMean e F F t / 2) (deriv s t * G t + s t * G' t - z * ε * (V' t * G t + V t * G' t) +
        z * ε * v * (V t * V' t) - z * Q t) t := by
    have h2 : sliceMean e (frameDeriv (cylinderFrame e) 0 F) F t = Q t :=
      integral_congr_ae (ae_of_all _ fun y => mul_comm _ _)
    have dV : HasDerivAt V (V' t) t := hasDerivAt_sliceMean he hp hF t
    have dG : HasDerivAt G (G' t) t := hasDerivAt_integral_slice he hF t
    have dN := hasDerivAt_sliceMean he hF hF t
    have ds := (hs.differentiable (by simp) t).hasDerivAt
    rw [h2] at dN
    refine ((((ds.mul dG).sub ((dV.mul dG).const_mul (z * ε))).add
      (((dV.pow 2).const_mul (z * ε * v)).div_const 2)).sub
        ((dN.const_mul z).div_const 2)).congr_deriv ?_
    ring
  have hT := hFc.isCompact.image continuous_fst
  have i1 : Integrable fun t => deriv s t * G t + s t * G' t - z * ε * (V' t * G t + V t * G' t) +
      z * ε * v * (V t * V' t) - z * Q t :=
    (by fun_prop : Continuous _).integrable_of_hasCompactSupport
      (.intro hT fun t ht => by simp [V, G, G', V', Q, sliceMean, h0 ht])
  have h2 := integral_eq_zero_of_hasDerivAt_of_integrable h1 i1
    ((continuous_iff_continuousAt.2 fun t => (h1 t).continuousAt).integrable_of_hasCompactSupport
      (.intro hT fun t ht => by simp [V, G, sliceMean, h0 ht]))
  -- the other terms
  have cL := (contMDiff_cylinderLaplacian he hF).continuous
  have cD : Continuous fun x => ∑ i, frameDeriv (cylinderFrame e) i F x ^ 2 :=
    continuous_finsetSum _ fun i _ => (hd i).pow 2
  have hK {u : ℝ × Y → ℝ} (hu : Continuous u)
      (h : ∀ t ∉ Prod.fst '' tsupport F, ∀ y, u (t, y) = 0) :
      Integrable u (frameVolume (cylinderFrame e)) :=
    hu.integrable_of_hasCompactSupport (.intro (hT.prod isCompact_univ)
      fun x hx => h x.1 (fun h => hx ⟨h, mem_univ _⟩) x.2)
  set η : ℝ × Y → ℝ := fun x => cylinderLaplacian he F x - (1 - z) * p x * V x.1 + deriv s x.1 -
      z * (frameDeriv (cylinderFrame e) 0 F x + s x.1)
  have cη : Continuous η := by
    have := hd 0
    fun_prop
  have j1 := hK (u := fun x => -(F x * η x)) (hFc'.mul cη).neg fun t ht y => by simp [h0 ht]
  have j2 := hK (u := fun x => F x * cylinderLaplacian he F x) (hFc'.mul cL)
    fun t ht y => by simp [h0 ht]
  have j3 := hK cD fun t ht y => by simp [h0 ht]
  have h3 := integral_cylinderFrame he ((j2.fun_add j3).fun_add j1)
  have h4 (t : ℝ) : ∫ y, F (t, y) * cylinderLaplacian he F (t, y) +
      ∑ i, frameDeriv (cylinderFrame e) i F (t, y) ^ 2 + -(F (t, y) * η (t, y)) ∂frameVolume e =
        D t + (1 - z) * V t ^ 2 - deriv s t * G t + z * Q t + z * s t * G t := by
    have hi {u : ℝ × Y → ℝ} (hu : Continuous u) : Integrable (fun y => u (t, y)) (frameVolume e) :=
      integrable_frameVolume he (hu.comp (Continuous.prodMk_right t))
    have k1 := hi cD
    have k2 := (hi (u := fun x => p x * F x) (hpc.mul hFc')).const_mul ((1 - z) * V t)
    have k3 := (hi hFc').const_mul (z * s t - deriv s t)
    have k4 := (hi (u := fun x => F x * frameDeriv (cylinderFrame e) 0 F x)
      (hFc'.mul (hd 0))).const_mul z
    have h5 (y : Y) : F (t, y) * cylinderLaplacian he F (t, y) +
        ∑ i, frameDeriv (cylinderFrame e) i F (t, y) ^ 2 + -(F (t, y) * η (t, y)) =
          ∑ i, frameDeriv (cylinderFrame e) i F (t, y) ^ 2 + (1 - z) * V t * (p (t, y) * F (t, y)) +
            (z * s t - deriv s t) * F (t, y) +
              z * (F (t, y) * frameDeriv (cylinderFrame e) 0 F (t, y)) := by
      simp only [η]
      ring
    simp only [h5]
    rw [integral_add ((k1.fun_add k2).fun_add k3) k4, integral_add (k1.fun_add k2) k3,
      integral_add k1 k2, integral_const_mul, integral_const_mul, integral_const_mul]
    change D t + (1 - z) * V t * V t + (z * s t - deriv s t) * G t + z * Q t = _
    ring
  rw [integral_add (j2.fun_add j3) j1, integral_add j2 j3, integral_mul_cylinderLaplacian he hF hFc,
    neg_add_cancel, zero_add] at h3
  simp only [h4] at h3
  have h5 : M = fun t => D t + (1 - z) * V t ^ 2 - deriv s t * G t + z * Q t + z * s t * G t +
      (deriv s t * G t + s t * G' t - z * ε * (V' t * G t + V t * G' t) +
        z * ε * v * (V t * V' t) - z * Q t) := funext fun t => by
    simp only [M]
    ring
  rw [h5]
  exact ⟨h3.1.fun_add i1, (integral_add h3.1 i1).trans (by rw [h2, add_zero, h3.2])⟩

/-- **An energy estimate** for a function on the cylinder and a function of the time. -/
theorem exists_integral_sq_le_decoupled (C : ℝ) : ∃ ε₀ > 0, ∀ ε ∈ Ioc (0 : ℝ) ε₀, ∃ K : ℝ,
    ∀ p : ℝ × Y → ℝ, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ p →
    (∀ x, 0 ≤ p x ∧ p x ≤ C ∧ |frameDeriv (cylinderFrame e) 0 p x| ≤ C) →
    (∀ t, ∫ y, p (t, y) ∂frameVolume e = 1) → ∀ z ∈ Icc (0 : ℝ) 1, ∀ F ∈ testFunctions Y,
    ∀ s : ℝ → ℝ, ContDiff ℝ ∞ s → HasCompactSupport s →
    ∫ x, F x ^ 2 + frameDeriv (cylinderFrame e) 0 F x ^ 2 ∂frameVolume (cylinderFrame e) +
        ∫ t, s t ^ 2 ≤
      K * (∫ x, (cylinderLaplacian he F x - (1 - z) * p x * sliceMean e p F x.1 + deriv s x.1 -
        z * (frameDeriv (cylinderFrame e) 0 F x + s x.1)) ^ 2 ∂frameVolume (cylinderFrame e) +
        ∫ t, (s t - z * ε * sliceMean e p F t) ^ 2) := by
  have := isLocallyFiniteMeasure_frameVolume he
  have := isLocallyFiniteMeasure_frameVolume (isLocalFrameOn_cylinderFrame he)
  have := isOpenPosMeasure_frameVolume he
  have : IsFiniteMeasure (frameVolume e) := CompactSpace.isFiniteMeasure
  obtain ⟨B, hB, hle⟩ := exists_slice_le he C
  set v := (frameVolume e).real univ
  have hv : 0 < v :=
    ENNReal.toReal_pos (isOpen_univ.measure_pos _ univ_nonempty).ne' (measure_ne_top _ _)
  refine ⟨min (min 1 (1 / v)) (min (1 / (8 * B)) (v / (4 * B))), by positivity,
    fun ε ⟨hε, hε'⟩ => ?_⟩
  simp only [le_min_iff] at hε'
  obtain ⟨⟨e1, e2⟩, e3, e4⟩ := hε'
  rw [le_div_iff₀ (by positivity)] at e2 e3 e4
  obtain ⟨a, ha⟩ : ∃ a, a = ε * v / 2 := ⟨_, rfl⟩
  have ha0 : 0 < a := ha ▸ by positivity
  refine ⟨8 * B * (B + 3) / a ^ 2 + 2, fun p hp hpC hp1 z hz F ⟨hF, hFc⟩ s hs hsc => ?_⟩
  obtain ⟨i1, h1⟩ := integral_slice_terms he hp hF hFc hs z ε v
  have hd := fun i => (contMDiff_frameDeriv_cylinderFrame he hF i).continuous
  have hFc' := hF.continuous
  have hpc := hp.continuous
  have hsc' := hs.continuous
  have hs' := hs.continuous_deriv (by simp)
  set V := sliceMean e p F
  have cV : Continuous V := continuous_integral_frameVolume he (hpc.mul hFc')
  have cD : Continuous fun x => ∑ i, frameDeriv (cylinderFrame e) i F x ^ 2 :=
    continuous_finsetSum _ fun i _ => (hd i).pow 2
  set W : ℝ → ℝ := fun t =>
    ∫ y, ∑ i, frameDeriv (cylinderFrame e) i F (t, y) ^ 2 ∂frameVolume e + V t ^ 2
  have cW : Continuous W := (continuous_integral_frameVolume he cD).add (cV.pow 2)
  set η : ℝ × Y → ℝ := fun x => cylinderLaplacian he F x - (1 - z) * p x * V x.1 + deriv s x.1 -
      z * (frameDeriv (cylinderFrame e) 0 F x + s x.1)
  have cη : Continuous η := by
    have h2 := hd 0
    have h3 := (contMDiff_cylinderLaplacian he hF).continuous
    fun_prop
  -- the supports
  have hT : IsCompact (Prod.fst '' tsupport F ∪ tsupport s) :=
    (hFc.isCompact.image continuous_fst).union hsc
  have h0 {t : ℝ} (ht : t ∉ Prod.fst '' tsupport F ∪ tsupport s) : s t = 0 ∧ deriv s t = 0 ∧
      ∀ y, F (t, y) = 0 ∧ cylinderLaplacian he F (t, y) = 0 ∧
        ∀ i, frameDeriv (cylinderFrame e) i F (t, y) = 0 := by
    have h2 (y : Y) : (t, y) ∉ tsupport F := fun h => ht (.inl ⟨_, h, rfl⟩)
    have h3 : t ∉ tsupport s := fun h => ht (.inr h)
    exact ⟨image_eq_zero_of_notMem_tsupport h3,
      image_eq_zero_of_notMem_tsupport fun h => h3 (tsupport_deriv_subset h), fun y =>
        ⟨image_eq_zero_of_notMem_tsupport (h2 y), cylinderLaplacian_eq_zero he (h2 y), fun i =>
          frameDeriv_eq_zero_of_notMem_tsupport _ _ (h2 y)⟩⟩
  have hV {t : ℝ} (ht : t ∉ Prod.fst '' tsupport F ∪ tsupport s) : V t = 0 := by
    simp [V, sliceMean, h0 ht]
  have i2 : Integrable W := cW.integrable_of_hasCompactSupport
    (.intro hT fun t ht => by simp [W, h0 ht, hV ht])
  have i3 : Integrable fun t => (s t - z * ε * V t) ^ 2 :=
    (by fun_prop : Continuous _).integrable_of_hasCompactSupport
      (.intro hT fun t ht => by simp [h0 ht, hV ht])
  have hK {u : ℝ × Y → ℝ} (hu : Continuous u)
      (h : ∀ t ∉ Prod.fst '' tsupport F ∪ tsupport s, ∀ y, u (t, y) = 0) :
      Integrable u (frameVolume (cylinderFrame e)) :=
    hu.integrable_of_hasCompactSupport (.intro (hT.prod isCompact_univ)
      fun x hx => h x.1 (fun h => hx ⟨h, mem_univ _⟩) x.2)
  have j1 := hK (u := fun x => F x ^ 2) (hFc'.pow 2) fun t ht y => by simp [h0 ht]
  have j2 := hK (u := fun x => η x ^ 2) (cη.pow 2) fun t ht y => by simp [η, h0 ht, hV ht]
  have j3 := hK (u := fun x => -(F x * η x)) (hFc'.mul cη).neg fun t ht y => by simp [h0 ht]
  have hD (t : ℝ) :
      0 ≤ ∫ y, ∑ i, frameDeriv (cylinderFrame e) i F (t, y) ^ 2 ∂frameVolume e :=
    integral_nonneg fun y => Finset.sum_nonneg fun i _ => sq_nonneg _
  have h2 : 3 / 4 * a * (∫ t, W t) - 4 * B / a * ∫ t, (s t - z * ε * V t) ^ 2 ≤
      ∫ x, -(F x * η x) ∂frameVolume (cylinderFrame e) := by
    rw [← h1, ← integral_const_mul, ← integral_const_mul,
      ← integral_sub (i2.const_mul _) (i3.const_mul _)]
    refine integral_mono ((i2.const_mul _).sub (i3.const_mul _)) i1 fun t => ?_
    obtain ⟨-, k1, k2, k3, k4⟩ := hle p hp hpC hp1 F hF t
    exact le_slice_terms hB hv hε ha (by linarith) (by linarith) (by linarith) hz (hD t) k1 k2 k3 k4
  have h3 : ∫ x, -(F x * η x) ∂frameVolume (cylinderFrame e) ≤
      a / (4 * B) * ∫ x, F x ^ 2 ∂frameVolume (cylinderFrame e) +
        B / a * ∫ x, η x ^ 2 ∂frameVolume (cylinderFrame e) := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (j1.const_mul _) (j2.const_mul _)]
    refine integral_mono j3 ((j1.const_mul _).add (j2.const_mul _)) fun x => ?_
    have h4 : a / (4 * B) * F x ^ 2 + B / a * η x ^ 2 - -(F x * η x) =
        a / (4 * B) * (F x + 2 * B / a * η x) ^ 2 := by
      field_simp
      ring
    exact sub_nonneg.1 (h4 ▸ by positivity)
  have h4 {u : ℝ × Y → ℝ} (hu : Integrable u (frameVolume (cylinderFrame e))) {c : ℝ}
      (h : ∀ t, ∫ y, u (t, y) ∂frameVolume e ≤ c * W t) :
      ∫ x, u x ∂frameVolume (cylinderFrame e) ≤ c * ∫ t, W t := by
    obtain ⟨i4, h5⟩ := integral_cylinderFrame he hu
    rw [← h5, ← integral_const_mul]
    exact integral_mono i4 (i2.const_mul c) h
  have h5 := h4 j1 fun t => (hle p hp hpC hp1 F hF t).1
  have j4 := hK cD fun t ht y => by simp [h0 ht]
  have j5 := hK (u := fun x => frameDeriv (cylinderFrame e) 0 F x ^ 2) ((hd 0).pow 2)
    fun t ht y => by simp [h0 ht]
  have h6 := (integral_mono j5 j4 fun x => Finset.single_le_sum
    (f := fun i => frameDeriv (cylinderFrame e) i F x ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ 0)).trans (h4 (c := 1) j4 fun t => by linarith [sq_nonneg (V t)])
  have h7 : ∫ t, s t ^ 2 ≤ 2 * (∫ t, (s t - z * ε * V t) ^ 2) + 2 * ∫ t, W t := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (i3.const_mul _) (i2.const_mul _)]
    refine integral_mono ((hsc'.pow 2).integrable_of_hasCompactSupport
      (.intro hT fun t ht => by simp [h0 ht])) ((i3.const_mul _).add (i2.const_mul _)) fun t => ?_
    have h8 : (z * ε) ^ 2 * V t ^ 2 ≤ V t ^ 2 := mul_le_of_le_one_left (sq_nonneg _)
      (pow_le_one₀ (mul_nonneg hz.1 hε.le) (mul_le_one₀ hz.2 hε.le e1))
    change s t ^ 2 ≤ 2 * (s t - z * ε * V t) ^ 2 + 2 * (_ + V t ^ 2)
    linarith [hD t, sq_nonneg (s t - 2 * (z * ε * V t))]
  rw [integral_add j1 j5]
  set X := ∫ t, W t
  set S := ∫ t, (s t - z * ε * V t) ^ 2
  set E := ∫ x, η x ^ 2 ∂frameVolume (cylinderFrame e)
  have hE : 0 ≤ E := integral_nonneg fun x => sq_nonneg _
  have h8 : a / 2 * X ≤ 4 * B / a * (E + S) := by
    have h9 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ a / (4 * B))
    have h10 : a / (4 * B) * (B * X) = a / 4 * X := by field_simp
    have h11 : 0 ≤ B / a * E := by positivity
    have h12 : 4 * B / a * E = 4 * (B / a * E) := by ring
    linarith
  have h9 := mul_le_mul_of_nonneg_left h8 (by positivity : 0 ≤ (B + 3) * (2 / a))
  have h10 : (B + 3) * (2 / a) * (a / 2 * X) = (B + 3) * X := by field_simp
  have h11 : (B + 3) * (2 / a) * (4 * B / a * (E + S)) = 8 * B * (B + 3) / a ^ 2 * (E + S) := by
    field_simp
    ring
  linarith

end MonopoleFloer
