/-
Tubes about the closed orbits of an ellipsoid.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ToricFrame
import Canon.Lemmas.SeibergWitten.VortexLine.Tube
import Canon.Lemmas.Analysis.NormedShortcuts
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The closed orbits of an ellipsoid

Near the two closed orbits of an ellipsoid its frame is linear.

## Main results

* `SeibergWitten.HeegaardPlug.exists_longTube`: the tube about the orbit of length `T`.
* `SeibergWitten.HeegaardPlug.exists_shortTube`: the tube about the orbit of length one.
-/

open Complex Manifold Metric Set Topology SeibergWitten.VortexLine
open scoped ComplexConjugate ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The space `ℝ⁴`. -/
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

variable {T P ν c : ℝ} {z : ℂ}

private theorem discPair_eq_iff (hP : 0 < P) (hc : c ≠ 0) {p p' : ℂ × ℝ}
    (hp : c ^ 2 * ‖p.1‖ ^ 2 < 1) :
    discPair c (-(2 * π / P)) (2 * π / P) p = discPair c (-(2 * π / P)) (2 * π / P) p' ↔
      p.1 = p'.1 ∧ ∃ k : ℤ, p'.2 = p.2 + k * P := by
  have hP' : (P : ℂ) ≠ 0 := ofReal_ne_zero.2 hP.ne'
  have hc' : (c : ℂ) ≠ 0 := ofReal_ne_zero.2 hc
  have h1 (t t' : ℝ) : exp ((2 * π / P : ℝ) * t * I) = exp ((2 * π / P : ℝ) * t' * I) ↔
      ∃ k : ℤ, t' = t + k * P := by
    rw [eq_comm, exp_eq_exp_iff_exists_int]
    refine exists_congr fun k => ?_
    rw [← ofReal_inj (z := t'), ← mul_right_inj' (b := (t' : ℂ)) (div_ne_zero two_pi_I_ne_zero hP')]
    push_cast
    exact Eq.congr (by ring) (by field_simp)
  have h2 (t : ℝ) : exp ((-(2 * π / P) : ℝ) * t * I) = (exp ((2 * π / P : ℝ) * t * I))⁻¹ := by
    rw [← Complex.exp_neg]
    push_cast
    ring_nf
  rw [← h1, discPair, discPair, Prod.mk.injEq, h2, h2]
  constructor
  · rintro ⟨h3, h4⟩
    have h5 (t : ℝ) : ‖exp ((2 * π / P : ℝ) * t * I)‖ = 1 := by
      have h := norm_exp_ofReal_mul_I (2 * π / P * t)
      rwa [ofReal_mul] at h
    have h6 := congrArg norm h3
    simp only [norm_mul, norm_inv, h5, inv_one, one_mul] at h6
    rw [mul_right_inj' (norm_ne_zero_iff.2 hc')] at h6
    have h7 : (√(1 - c ^ 2 * ‖p.1‖ ^ 2) : ℂ) ≠ 0 :=
      ofReal_ne_zero.2 (Real.sqrt_pos.2 (sub_pos.2 hp)).ne'
    rw [← h6] at h4
    have h8 := mul_right_cancel₀ h7 h4
    rw [h8] at h3
    exact ⟨mul_left_cancel₀ hc' (mul_left_cancel₀ (inv_ne_zero (exp_ne_zero _)) h3), h8⟩
  · rintro ⟨h3, h4⟩
    rw [h3, h4]
    exact ⟨rfl, rfl⟩

private theorem framePair_turn {σ : (ℂ × ℂ) ≃L[ℝ] ℂ × ℂ}
    (hσ : σ = .refl ℝ (ℂ × ℂ) ∨ σ = .prodComm ℝ ℂ ℂ) {t : ℝ} {p q : ℂ × ℂ} {τ : ℝ} {v : ℂ}
    (h : framePair T (σ p) τ v = σ q) :
    framePair T (σ (exp ((-t : ℝ) * I) * p.1, exp (t * I) * p.2)) τ v =
      σ (exp ((-t : ℝ) * I) * q.1, exp (t * I) * q.2) := by
  have h1 := norm_exp_ofReal_mul_I (-t)
  have h2 := norm_exp_ofReal_mul_I t
  have h3 : exp ((-t : ℝ) * I) * exp (t * I) = 1 := by
    rw [← Complex.exp_add, ← Complex.exp_zero]
    congr 1
    push_cast
    ring
  rcases hσ with rfl | rfl
  · have h4 := framePair_mul T h1 h2 p.1 p.2 τ v
    rw [h3, one_mul] at h4
    exact h4.trans (Prod.ext (congrArg (_ * ·.1) h) (congrArg (_ * ·.2) h))
  · have h4 := framePair_mul T h2 h1 p.2 p.1 τ v
    rw [mul_comm (exp (t * I)) (exp ((-t : ℝ) * I)), h3, one_mul] at h4
    exact h4.trans (Prod.ext (congrArg (_ * ·.1) h) (congrArg (_ * ·.2) h))

private theorem exists_linearTube {σ : (ℂ × ℂ) ≃L[ℝ] ℂ × ℂ}
    (hσ : σ = .refl ℝ (ℂ × ℂ) ∨ σ = .prodComm ℝ ℂ ℂ) (hP : 0 < P) (hc : c ≠ 0) (hc' : c ^ 2 < 16)
    (h : ∀ (ζ : ℂ) (s : ℝ), ‖ζ‖ < 1 / 4 → 0 < s → s ^ 2 = 1 - c ^ 2 * ‖ζ‖ ^ 2 → ∀ (τ : ℝ) (v : ℂ),
      framePair T (σ (c * ζ, s)) τ v = σ (c * (v + I * (ν - 2 * π / P) * τ * ζ),
        2 * π / P * τ * I * s - (c ^ 2 * (conj ζ * v).re / s : ℝ))) :
    ∃ R : LinearTube (toricFrame T), R.period = P ∧ (∀ t, R.shear t = 0 ∧ R.rotation t = ν) ∧
      ∀ t : ℝ, (R (t, 0)).1 = pairPoint (σ (0, exp (2 * π * (t / P : ℝ) * I))) := by
  have h0 (p : ℂ × ℂ) : ‖(σ p).1‖ ^ 2 + ‖(σ p).2‖ ^ 2 = ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := by
    rcases hσ with rfl | rfl
    exacts [rfl, add_comm _ _]
  let q (p : ℝ × ℂ) : ℂ × ℂ := σ (discPair c (-(2 * π / P)) (2 * π / P) (p.2, p.1))
  let f (p : ℝ × ℂ) : sphere (0 : E4) 1 := Schoenflies.sphereRetraction 3 (pairPoint (q p))
  have h1 {p : ℝ × ℂ} (hp : ‖p.2‖ < 1 / 4) : c ^ 2 * ‖p.2‖ ^ 2 < 1 := by
    nlinarith [norm_nonneg p.2, sq_nonneg c]
  have h2 {p : ℝ × ℂ} (hp : ‖p.2‖ < 1 / 4) : (f p).1 = pairPoint (q p) := by
    have h3 : ‖pairPoint (q p)‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, ← Prod.mk.eta (p := q p), inner_pairPoint, conj_mul',
        conj_mul', ← norm_sq_discPair (p := (p.2, p.1)) _ _ (h1 hp).le, ← h0]
      norm_cast
    have h4 : pairPoint (q p) ∈ sphere (0 : E4) 1 := by
      rw [mem_sphere_zero_iff_norm]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h3
    exact congrArg Subtype.val (Schoenflies.sphereRetraction_coe (⟨_, h4⟩ : sphere (0 : E4) 1))
  have ho : IsOpen {p : ℝ × ℂ | ‖p.2‖ < 1 / 4} := isOpen_lt continuous_snd.norm continuous_const
  have h3 {p : ℝ × ℂ} (hp : ‖p.2‖ < 1 / 4) :
      ContDiffAt ℝ ∞ (discPair c (-(2 * π / P)) (2 * π / P)) (p.2, p.1) :=
    contDiffAt_discPair _ _ (h1 hp)
  have h4 {p : ℝ × ℂ} (hp : ‖p.2‖ < 1 / 4) : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ f p :=
    (Manifold.contMDiffAt_sphereRetraction (h2 hp ▸ ne_zero_of_mem_unit_sphere _)).comp p
      (pairPoint.contDiff.contDiffAt.comp p (σ.contDiff.contDiffAt.comp p
        ((h3 hp).comp p (contDiff_snd.prodMk contDiff_fst).contDiffAt))).contMDiffAt
  have h5 {p : ℝ × ℂ} (hp : ‖p.2‖ < 1 / 4) (τ : ℝ) (v : ℂ) :
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) f p (τ, v + I * ν * τ * p.2) =
        sphereVector (framePair T (pairCoord (f p).1) τ v) (f p) := by
    obtain ⟨L, hL, hL'⟩ := exists_hasFDerivAt_discPair (p := (p.2, p.1)) (-(2 * π / P)) (2 * π / P)
      (h1 hp)
    have h6 := hL.comp p ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).prodMk hasFDerivAt_fst)
    have h7 : HasFDerivAt q _ p := (σ : ℂ × ℂ →L[ℝ] ℂ × ℂ).hasFDerivAt.comp p h6
    have h8 := framePair_turn hσ (t := 2 * π / P * p.1)
      (h p.2 √(1 - c ^ 2 * ‖p.2‖ ^ 2) hp (Real.sqrt_pos.2 (sub_pos.2 (h1 hp)))
        (Real.sq_sqrt (sub_pos.2 (h1 hp)).le) τ v)
    rw [← neg_mul, ofReal_mul, ofReal_mul] at h8
    rw [mfderiv_eq_sphereVector ((h4 hp).mdifferentiableAt (by simp))
      (Filter.eventually_of_mem (ho.mem_nhds hp) fun _ => h2) h7 (τ, v + I * ν * τ * p.2), h2 hp,
      pairCoord_pairPoint]
    refine congrArg (sphereVector · (f p)) (Eq.trans ?_ h8.symm)
    refine congrArg σ ((hL' _).trans
      (Prod.ext (congrArg (HMul.hMul _) ?_) (congrArg (HMul.hMul _) ?_)))
    · change c * (v + I * ν * τ * p.2 + (-(2 * π / P) : ℝ) * τ * I * p.2) = c * (v + _)
      push_cast
      ring
    · have h9 : (conj p.2 * (v + I * ν * τ * p.2)).re = (conj p.2 * v).re := by
        simp
        ring
      change (2 * π / P : ℝ) * τ * I * √(1 - c ^ 2 * ‖p.2‖ ^ 2) - (c ^ 2 *
        (conj p.2 * (v + I * ν * τ * p.2)).re / √(1 - c ^ 2 * ‖p.2‖ ^ 2) : ℝ) = _
      rw [h9]
      push_cast
      ring
  refine ⟨{ period := P
            radius := 1 / 4
            rotation := fun _ => ν
            shear := fun _ => 0
            toFun := f
            period_pos := hP
            radius_pos := by norm_num
            contDiff_rotation := contDiff_const
            contDiff_shear := contDiff_const
            rotation_add := fun _ => rfl
            shear_add := fun _ => rfl
            contMDiffOn := fun p hp => (h4 hp).contMDiffWithinAt
            eq_iff := fun p p' hp hp' => ?_
            mfderiv_line := fun p hp => ?_
            mfderiv_one := fun p hp => ?_
            mfderiv_I := fun p hp => ?_ }, rfl, fun _ => ⟨rfl, rfl⟩, fun t => ?_⟩
  · rw [← Subtype.coe_inj, h2 hp, h2 hp', pairPoint_injective.eq_iff, σ.injective.eq_iff,
      discPair_eq_iff hP hc (h1 hp)]
  · simpa [flow, toricFrame] using h5 hp 1 0
  · simpa [toricFrame] using h5 hp 0 1
  · simpa [toricFrame] using h5 hp 0 I
  · refine (h2 (p := (t, 0)) (by simp)).trans (congrArg (fun q => pairPoint (σ q)) ?_)
    simp [discPair]
    ring_nf

/-- The frame near both closed orbits. -/
private theorem framePair_orbit (hT : 0 < T) {s : ℝ} (hs0 : 0 < s) (hz : ‖z‖ ^ 2 < 3 / 8)
    (hs : s ^ 2 = 1 - ‖z‖ ^ 2) (τ : ℝ) (v : ℂ) :
    framePair T (z, s) τ v = (2 * π * τ * I * z + √π * v,
      2 * π * τ / T * I * s - (√π * (conj z * v).re / s : ℝ)) ∧
    framePair T (s, z) τ v = (2 * π * τ * I * s + (√(π / T) * (conj z * v).re / s : ℝ),
      2 * π * τ / T * I * z - √(π / T) * v) := by
  have h1 : ‖(s : ℂ)‖ ^ 2 = s ^ 2 := by rw [norm_real, Real.norm_eq_abs, sq_abs]
  have h2 : (s : ℂ) ≠ 0 := ofReal_ne_zero.2 hs0.ne'
  have h3 : cutInv (‖z‖ ^ 2) = 0 := cutInv_of_le hz.le
  have h4 : cutInv (s ^ 2) = (s ^ 2)⁻¹ := cutInv_of_ge (by linarith)
  have h5 : turn z s v = 2 * s * v := by
    rw [turn, h1, h3, h4, conj_ofReal]
    push_cast
    field_simp
    ring
  have h6 : turn s z v = 2 * (conj z * v).re := by
    rw [turn, h1, h3, h4, re_eq_add_conj, map_mul, conj_conj]
    push_cast
    field_simp
    ring
  have h7 : √(π / frameArea T (‖z‖ ^ 2) (s ^ 2)) = √π / s := by
    have h : π / frameArea T (‖z‖ ^ 2) (s ^ 2) = π / s ^ 2 := by
      rw [frameArea, h3, h4]
      field_simp
      ring
    rw [h, Real.sqrt_div Real.pi_pos.le, Real.sqrt_sq hs0.le]
  have h8 : √(π / frameArea T (s ^ 2) (‖z‖ ^ 2)) = √(π / T) / s := by
    have h : π / frameArea T (s ^ 2) (‖z‖ ^ 2) = π / T / s ^ 2 := by
      rw [frameArea, h3, h4]
      field_simp
      ring
    rw [h, Real.sqrt_div (by positivity), Real.sqrt_sq hs0.le]
  simp only [framePair, h1, h5, h6, h7, h8]
  push_cast
  constructor <;>
  · refine Prod.ext ?_ ?_ <;>
    · field_simp

theorem exists_longTube (hT : 0 < T) : ∃ R : LinearTube (toricFrame T),
    R.period = T ∧ (∀ t, R.shear t = 0 ∧ R.rotation t = 2 * π * (1 + 1 / T)) ∧
      ∀ t : ℝ, (R (t, 0)).1 = pairPoint (0, exp (2 * π * (t / T : ℝ) * I)) := by
  refine exists_linearTube (c := √π) (.inl rfl) hT (Real.sqrt_pos.2 Real.pi_pos).ne' ?_
    fun ζ s hζ hs0 hs τ v => ?_
  · rw [Real.sq_sqrt Real.pi_pos.le]
    linarith [Real.pi_lt_d2]
  · have h1 : ‖(√π * ζ : ℂ)‖ ^ 2 = √π ^ 2 * ‖ζ‖ ^ 2 := by
      rw [norm_mul, norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
    have h2 : ‖(√π * ζ : ℂ)‖ ^ 2 < 3 / 8 := by
      rw [h1, Real.sq_sqrt Real.pi_pos.le]
      nlinarith [Real.pi_lt_d2, Real.pi_pos, norm_nonneg ζ]
    refine (framePair_orbit hT hs0 h2 (h1 ▸ hs) τ v).1.trans (Prod.ext ?_ ?_)
    · change _ = √π * (v + I * ((2 * π * (1 + 1 / T) : ℝ) - 2 * π / T) * τ * ζ)
      push_cast
      ring
    · have h3 : (conj (√π * ζ) * v).re = √π * (conj ζ * v).re := by
        rw [map_mul, conj_ofReal, mul_assoc, re_ofReal_mul]
      change _ = 2 * π / T * τ * I * s - (√π ^ 2 * (conj ζ * v).re / s : ℝ)
      rw [h3]
      push_cast
      ring

theorem exists_shortTube (hT : 6 < T) : ∃ R : LinearTube (toricFrame T),
    R.period = 1 ∧ (∀ t, R.shear t = 0 ∧ R.rotation t = 2 * π * (1 + 1 / T)) ∧
      ∀ t : ℝ, (R (t, 0)).1 = pairPoint (exp (2 * π * t * I), 0) := by
  have h0 : (-√(π / T)) ^ 2 < 1 := by
    rw [neg_sq, Real.sq_sqrt (by positivity), div_lt_one (by linarith)]
    linarith [Real.pi_lt_d2]
  refine (exists_linearTube (c := -√(π / T)) (.inr rfl) one_pos
    (neg_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne') (by linarith)
      fun ζ s hζ hs0 hs τ v => ?_).imp fun R h => ⟨h.1, h.2.1, fun t => by rw [h.2.2, div_one]; rfl⟩
  have h1 : ‖((-√(π / T) : ℝ) * ζ : ℂ)‖ ^ 2 = (-√(π / T)) ^ 2 * ‖ζ‖ ^ 2 := by
    rw [norm_mul, norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
  have h2 : ‖((-√(π / T) : ℝ) * ζ : ℂ)‖ ^ 2 < 3 / 8 := by
    rw [h1]
    nlinarith [norm_nonneg ζ]
  refine (framePair_orbit (by linarith) hs0 h2 (h1 ▸ hs) τ v).2.trans (Prod.ext ?_ ?_)
  · have h3 : (conj ((-√(π / T) : ℝ) * ζ) * v).re = -√(π / T) * (conj ζ * v).re := by
      rw [map_mul, conj_ofReal, mul_assoc, re_ofReal_mul]
    change _ = 2 * π / (1 : ℝ) * τ * I * s - ((-√(π / T)) ^ 2 * (conj ζ * v).re / s : ℝ)
    rw [h3]
    push_cast
    ring
  · change _ = (-√(π / T) : ℝ) * (v + I * ((2 * π * (1 + 1 / T) : ℝ) - 2 * π / (1 : ℝ)) * τ * ζ)
    push_cast
    ring

end SeibergWitten.HeegaardPlug
