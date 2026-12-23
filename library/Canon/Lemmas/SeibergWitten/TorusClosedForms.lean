/-
Closed two-forms of the flat three-torus in Fourier coefficients.
-/
import Canon.SeibergWitten.Count
import Canon.Lemmas.SeibergWitten.FrameForm
import Canon.Lemmas.Manifold.TorusSobolevFourier

/-!
# Closed two-forms of the flat three-torus in Fourier coefficients

On the flat three-torus with its coordinate frame, the space
`SeibergWitten.closedTwoForms he k` of closed two-forms of Sobolev class `L²_k` is described by
Fourier series: the components of the form are of the class `L²_k` of Fourier analysis, and the
form is closed exactly when the Fourier coefficients `ĉ n` of its components satisfy
`∑ i, n i * ĉ i n = 0`.

## Main results

* `Manifold.FlatTorus.integral_sum_frameDeriv_mul_eq_zero_iff`: a square integrable vector field
  on the flat torus is weakly divergence free exactly when `∑ i, n i * ĉ i n = 0` for all `n`.
* `SeibergWitten.frameTwoForm_mem_closedTwoForms_torusFrame_iff`: the closed two-forms of class
  `L²_k` in Fourier coefficients.
* `SeibergWitten.exists_frameTwoForm_mem_closedTwoForms_torusFrame_iff_le`: for every `k` a form
  which is a closed two-form of class `L²_m` exactly for `m ≤ k`.
-/

open scoped Manifold ContDiff Real
open Set Manifold MeasureTheory Manifold.FlatTorus

noncomputable section

namespace Manifold

namespace FlatTorus

variable {d : ℕ}

/-- A real function on the flat torus is of class `L²_k` exactly when it is so as a complex
function. -/
theorem memFrameL2Sobolev_ofReal_torusFrame_iff (k : ℕ) {f : FlatTorus d → ℝ} :
    MemFrameL2Sobolev (isLocalFrameOn_torusFrame (d := d)) k (fun q => (f q : ℂ)) ↔
      MemFrameL2Sobolev (isLocalFrameOn_torusFrame (d := d)) k f :=
  ⟨fun h => h.clm_comp Complex.reCLM, fun h => h.clm_comp Complex.ofRealCLM⟩

/-- **Divergence free fields on the flat torus in Fourier coefficients.**  Let `c` be a family
of `d` real square integrable functions on the flat torus.  The integral of
`∑ i, (e i w) * c i` vanishes for every smooth function `w`, that is, the divergence of `c`
vanishes weakly, if and only if `∑ i, n i * ĉ i n = 0` for every frequency `n`. -/
theorem integral_sum_frameDeriv_mul_eq_zero_iff {c : FlatTorus d → Fin d → ℝ}
    (hc : ∀ i, MemLp (fun q => c q i) 2 (haar d)) :
    (∀ w : FlatTorus d → ℝ, ContMDiff (𝓡 d) 𝓘(ℝ) ∞ w →
        ∫ q, ∑ i, frameDeriv torusFrame i w q * c q i ∂haar d = 0) ↔
      ∀ n : Fin d → ℤ, ∑ i, (n i : ℂ) *
        UnitAddTorus.mFourierCoeff (fun q : FlatTorus d => (c q i : ℂ)) n = 0 := by
  constructor
  · intro h n
    have hre := h _ (contMDiff_re_torusPhase n)
    have him := h _ (contMDiff_im_torusPhase n)
    simp only [frameDeriv_re_torusPhase, frameDeriv_im_torusPhase] at hre him
    have hpi : (2 * π : ℝ) ≠ 0 := by positivity
    have hs : ∑ i, (n i : ℝ) * sinCoeff n (fun q => c q i) = 0 := by
      have h1 : ∀ i, (fun q => -(2 * π * n i) * (torusPhase n q).im * c q i) =
          fun q => (-(2 * π) * (n i : ℝ)) * ((torusPhase n q).im • c q i) := by
        intro i
        funext q
        simp only [smul_eq_mul]
        ring
      have h2 : ∀ i, Integrable (fun q => -(2 * π * n i) * (torusPhase n q).im * c q i)
          (haar d) := by
        intro i
        rw [h1 i]
        exact (integrable_im_torusPhase_smul (hc i) n).const_mul _
      rw [integral_finsetSum _ fun i _ => h2 i] at hre
      have h3 : ∀ i, ∫ q, -(2 * π * n i) * (torusPhase n q).im * c q i ∂haar d =
          -(2 * π) * ((n i : ℝ) * sinCoeff n (fun q => c q i)) := by
        intro i
        rw [h1 i, integral_const_mul, mul_assoc]
        rfl
      simp only [h3, ← Finset.mul_sum] at hre
      exact (mul_eq_zero.mp hre).resolve_left (neg_ne_zero.mpr hpi)
    have hcos : ∑ i, (n i : ℝ) * cosCoeff n (fun q => c q i) = 0 := by
      have h1 : ∀ i, (fun q => 2 * π * n i * (torusPhase n q).re * c q i) =
          fun q => (2 * π * (n i : ℝ)) * ((torusPhase n q).re • c q i) := by
        intro i
        funext q
        simp only [smul_eq_mul]
        ring
      have h2 : ∀ i, Integrable (fun q => 2 * π * n i * (torusPhase n q).re * c q i)
          (haar d) := by
        intro i
        rw [h1 i]
        exact (integrable_re_torusPhase_smul (hc i) n).const_mul _
      rw [integral_finsetSum _ fun i _ => h2 i] at him
      have h3 : ∀ i, ∫ q, 2 * π * n i * (torusPhase n q).re * c q i ∂haar d =
          2 * π * ((n i : ℝ) * cosCoeff n (fun q => c q i)) := by
        intro i
        rw [h1 i, integral_const_mul, mul_assoc]
        rfl
      simp only [h3, ← Finset.mul_sum] at him
      exact (mul_eq_zero.mp him).resolve_left hpi
    have hgoal : ∑ i, (n i : ℂ) *
        UnitAddTorus.mFourierCoeff (fun q : FlatTorus d => (c q i : ℂ)) n =
        ((∑ i, (n i : ℝ) * cosCoeff n (fun q => c q i) : ℝ) : ℂ) -
          Complex.I * ((∑ i, (n i : ℝ) * sinCoeff n (fun q => c q i) : ℝ) : ℂ) := by
      push_cast
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mFourierCoeff_ofReal_eq_cosCoeff_sub (hc i) n]
      ring
    rw [hgoal, hcos, hs]
    simp
  · intro h w hw
    have hw1 : ContDiff ℝ 1 (w ∘ proj) :=
      ((contMDiff_iff_contDiff_comp_proj w).1 hw).of_le (by simp)
    have hWd : ∀ i, IsWeakFrameDeriv (isLocalFrameOn_torusFrame (d := d)) i
        (fun q => (w q : ℂ)) (fun q => ((frameDeriv torusFrame i w q : ℝ) : ℂ)) := fun i =>
      (isWeakFrameDeriv_torusFrame hw1 i).clm_comp Complex.ofRealCLM
    have hu : ∀ i, MemLp (fun q => ((frameDeriv torusFrame i w q : ℝ) : ℂ)) 2 (haar d) := fun i =>
      (memLp_haar_of_continuous (continuous_frameDeriv_torusFrame hw1 i) 2).ofReal
    have hv : ∀ i, MemLp (fun q => (c q i : ℂ)) 2 (haar d) := fun i => (hc i).ofReal
    have hsum := hasSum_sum fun i (_ : i ∈ Finset.univ) =>
      hasSum_conj_mFourierCoeff_mul (hu i) (hv i)
    have hzero : (fun n : Fin d → ℤ => ∑ i, (starRingEnd ℂ) (UnitAddTorus.mFourierCoeff
        (fun q : FlatTorus d => ((frameDeriv torusFrame i w q : ℝ) : ℂ)) n) *
        UnitAddTorus.mFourierCoeff (fun q : FlatTorus d => (c q i : ℂ)) n) = fun _ => 0 := by
      funext n
      have h1 : ∀ i, (starRingEnd ℂ) (UnitAddTorus.mFourierCoeff
          (fun q : FlatTorus d => ((frameDeriv torusFrame i w q : ℝ) : ℂ)) n) *
          UnitAddTorus.mFourierCoeff (fun q : FlatTorus d => (c q i : ℂ)) n =
          (starRingEnd ℂ) (2 * π * Complex.I *
            UnitAddTorus.mFourierCoeff (fun q : FlatTorus d => (w q : ℂ)) n) *
          ((n i : ℂ) * UnitAddTorus.mFourierCoeff (fun q : FlatTorus d => (c q i : ℂ)) n) := by
        intro i
        rw [mFourierCoeff_of_isWeakFrameDeriv (hWd i) n]
        simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat, map_intCast]
        ring
      simp only [h1, ← Finset.mul_sum, h n, mul_zero]
    rw [hzero] at hsum
    have hint := hsum.unique hasSum_zero
    have hi : ∀ i, Integrable (fun q => frameDeriv torusFrame i w q * c q i) (haar d) :=
      fun i => (memLp_haar_of_continuous (continuous_frameDeriv_torusFrame hw1 i) 2).integrable_mul
        (hc i)
    have hreal : ((∫ q, ∑ i, frameDeriv torusFrame i w q * c q i ∂haar d : ℝ) : ℂ) =
        ∑ i, ∫ q, (starRingEnd ℂ) ((frameDeriv torusFrame i w q : ℝ) : ℂ) * (c q i : ℂ)
          ∂haar d := by
      rw [integral_finsetSum _ fun i _ => hi i]
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← integral_complex_ofReal]
      refine integral_congr_ae (ae_of_all _ fun q => ?_)
      simp
    rw [hint] at hreal
    exact_mod_cast hreal

end FlatTorus

end Manifold

namespace SeibergWitten

/-- **Closed two-forms of the flat three-torus in Fourier coefficients.**  The two-form with
components `c` in the coordinate frame is a closed two-form of class `L²_k` if and only if every
component `c i` is square integrable with `|n|^(2k) |ĉ i n|²` summable over `n ∈ ℤ³`, and
`∑ i, n i * ĉ i n = 0` for every frequency `n`: the components are of the class `L²_k` of
Fourier analysis, and the form is closed on Fourier coefficients. -/
theorem frameTwoForm_mem_closedTwoForms_torusFrame_iff
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ) (k : ℕ)
    (c : FlatTorus 3 → Fin 3 → ℝ) :
    frameTwoForm he c ∈ closedTwoForms he k ↔
      (∀ i, MemLp (fun q => c q i) 2 (haar 3) ∧ Summable fun n : Fin 3 → ℤ =>
        (∑ j, (n j : ℝ) ^ 2) ^ k *
          ‖UnitAddTorus.mFourierCoeff (fun q : FlatTorus 3 => (c q i : ℂ)) n‖ ^ 2) ∧
      ∀ n : Fin 3 → ℤ, ∑ i, (n i : ℂ) *
        UnitAddTorus.mFourierCoeff (fun q : FlatTorus 3 => (c q i : ℂ)) n = 0 := by
  have hS : ∀ i, MemFrameL2Sobolev he k (fun q => c q i) ↔
      (MemLp (fun q => c q i) 2 (haar 3) ∧ Summable fun n : Fin 3 → ℤ =>
        (∑ j, (n j : ℝ) ^ 2) ^ k *
          ‖UnitAddTorus.mFourierCoeff (fun q : FlatTorus 3 => (c q i : ℂ)) n‖ ^ 2) := by
    intro i
    rw [← memFrameL2Sobolev_ofReal_torusFrame_iff k, memFrameL2Sobolev_torusFrame_iff_summable k]
    refine and_congr_left fun _ => ⟨fun h => ?_, fun h => h.ofReal⟩
    have h' : MemLp (fun q => Complex.reCLM (c q i : ℂ)) 2 (haar 3) :=
      Complex.reCLM.comp_memLp' h
    simpa only [Complex.reCLM_apply, Complex.ofReal_re] using h'
  have hcomp : (∀ i j, MemFrameL2Sobolev he k fun x =>
      frameTwoForm he c x ![torusFrame i x, torusFrame j x]) ↔
      ∀ i, MemFrameL2Sobolev he k (fun q => c q i) := by
    refine ⟨fun h i => ?_, fun h i j => memFrameL2Sobolev_frameTwoForm he h i j⟩
    have h' := h (i + 1) (i + 2)
    simpa only [frameTwoForm_apply_succ] using h'
  change ((∀ i j, MemFrameL2Sobolev he k fun x =>
      frameTwoForm he c x ![torusFrame i x, torusFrame j x]) ∧
    ∀ w : FlatTorus 3 → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ w → HasCompactSupport w →
      Integrable (fun x => ∑ i : Fin 3, frameDeriv torusFrame i w x *
          frameTwoForm he c x ![torusFrame (i + 1) x, torusFrame (i + 2) x])
          (frameVolume torusFrame) ∧
        ∫ x, ∑ i : Fin 3, frameDeriv torusFrame i w x *
          frameTwoForm he c x ![torusFrame (i + 1) x, torusFrame (i + 2) x]
          ∂frameVolume torusFrame = 0) ↔ _
  simp only [frameTwoForm_apply_succ, frameVolume_torusFrame_eq_haar, hcomp, hS]
  refine and_congr_right fun hc => ?_
  have hL : ∀ i, MemLp (fun q => c q i) 2 (haar 3) := fun i => (hc i).1
  rw [← integral_sum_frameDeriv_mul_eq_zero_iff hL]
  constructor
  · intro h w hw
    exact (h w hw (HasCompactSupport.of_compactSpace _)).2
  · intro h w hw _
    have hw1 : ContDiff ℝ 1 (w ∘ proj) :=
      ((contMDiff_iff_contDiff_comp_proj w).1 hw).of_le (by simp)
    refine ⟨integrable_finsetSum _ fun i _ => ?_, h w hw⟩
    exact (memLp_haar_of_continuous (continuous_frameDeriv_torusFrame hw1 i) 2).integrable_mul
      (hL i)

/-- **The classes of closed two-forms of the flat three-torus are all different.**  For every
`k` there is a two-form on the flat three-torus which is a closed two-form of class `L²_m`
exactly for `m ≤ k`: the form `f • θ¹ ∧ θ²` whose coefficient `f` is the real function of the
second coordinate with the Fourier coefficients `1 / |z| ^ (k + 1)`, `z ≠ 0`. -/
theorem exists_frameTwoForm_mem_closedTwoForms_torusFrame_iff_le
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ) (k : ℕ) :
    ∃ c : FlatTorus 3 → Fin 3 → ℝ, ∀ m : ℕ,
      frameTwoForm he c ∈ closedTwoForms he m ↔ m ≤ k := by
  classical
  set a : (Fin 3 → ℤ) → ℂ := fun n =>
    if n 0 = 0 ∧ n 2 = 0 then (((|n 1| : ℤ) : ℂ) ^ (k + 1))⁻¹ else 0 with ha
  set ι : ℤ → Fin 3 → ℤ := fun z => Pi.single 1 z with hι
  have hιinj : Function.Injective ι := Pi.single_injective (M := fun _ : Fin 3 => ℤ) 1
  have hrange : ∀ n : Fin 3 → ℤ, n ∉ Set.range ι → a n = 0 := by
    intro n hn
    rw [ha]
    simp only
    rw [if_neg]
    rintro ⟨h0, h2⟩
    refine hn ⟨n 1, funext fun i => ?_⟩
    fin_cases i
    · simp [hι, h0]
    · simp [hι]
    · simp [hι, h2]
  have hnorm : ∀ z : ℤ, ‖a (ι z)‖ ^ 2 = (((z : ℝ)) ^ (k + 1))⁻¹ ^ 2 := by
    intro z
    have h1 : a (ι z) = (((|z| : ℤ) : ℂ) ^ (k + 1))⁻¹ := by
      rw [ha]
      simp [hι]
    rw [h1, norm_inv, norm_pow, Complex.norm_intCast, inv_pow, inv_pow, ← pow_mul, ← pow_mul,
      Int.cast_abs, abs_abs, mul_comm (k + 1) 2, pow_mul |(z : ℝ)|, sq_abs, ← pow_mul]
  have hre : ∀ m : ℕ, (Summable fun n : Fin 3 → ℤ =>
      (∑ j, (n j : ℝ) ^ 2) ^ m * ‖a n‖ ^ 2) ↔ m ≤ k := by
    intro m
    rw [← summable_int_sq_pow_mul_inv_iff k m, ← hιinj.summable_iff (fun n hn => by
      rw [hrange n hn]
      simp)]
    refine summable_congr fun z => ?_
    have hs : ∑ j, ((ι z) j : ℝ) ^ 2 = (z : ℝ) ^ 2 := by
      rw [Fin.sum_univ_three]
      simp [hι]
    simp only [Function.comp_apply, hs, hnorm]
  have hasum : Summable fun n : Fin 3 → ℤ => ‖a n‖ ^ 2 := by
    have h0 := (hre 0).2 (Nat.zero_le k)
    simpa using h0
  have hsym : ∀ n, a (-n) = (starRingEnd ℂ) (a n) := by
    intro n
    rw [ha]
    simp only [Pi.neg_apply, neg_eq_zero, abs_neg]
    split_ifs
    · rw [map_inv₀, map_pow, map_intCast]
    · simp
  obtain ⟨f, hf, hfa⟩ := exists_memLp_real_mFourierCoeff_eq hasum hsym
  have hz : ∀ n : Fin 3 → ℤ,
      UnitAddTorus.mFourierCoeff (fun _ : FlatTorus 3 => (0 : ℂ)) n = 0 := by
    intro n
    rw [mFourierCoeff_eq_integral_haar]
    simp
  refine ⟨fun q => Pi.single 0 (f q), fun m => ?_⟩
  rw [frameTwoForm_mem_closedTwoForms_torusFrame_iff, ← hre m]
  have hc0 : (fun q : FlatTorus 3 => ((Pi.single 0 (f q) : Fin 3 → ℝ) 0 : ℂ)) =
      fun q : FlatTorus 3 => (f q : ℂ) := by
    funext q
    simp
  have hc1 : ∀ i : Fin 3, i ≠ 0 →
      (fun q : FlatTorus 3 => ((Pi.single 0 (f q) : Fin 3 → ℝ) i : ℂ)) =
        fun _ : FlatTorus 3 => (0 : ℂ) := by
    intro i hi
    funext q
    simp [hi]
  have hr0 : (fun q : FlatTorus 3 => (Pi.single 0 (f q) : Fin 3 → ℝ) 0) = f := by
    funext q
    simp
  have hr1 : ∀ i : Fin 3, i ≠ 0 →
      (fun q : FlatTorus 3 => (Pi.single 0 (f q) : Fin 3 → ℝ) i) = fun _ => (0 : ℝ) := by
    intro i hi
    funext q
    simp [hi]
  constructor
  · rintro ⟨h, -⟩
    have h0 := (h 0).2
    simpa only [hc0, hfa] using h0
  · intro hs
    refine ⟨fun i => ?_, fun n => ?_⟩
    · rcases eq_or_ne i 0 with rfl | hi
      · rw [hr0, hc0]
        exact ⟨hf, by simpa only [hfa] using hs⟩
      · rw [hr1 i hi, hc1 i hi]
        refine ⟨MemLp.zero', ?_⟩
        simp only [hz, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          mul_zero]
        exact summable_zero
    · rw [Fin.sum_univ_three, hc0, hc1 1 (by decide), hc1 2 (by decide), hz, hfa, mul_zero,
        mul_zero, add_zero, add_zero]
      by_cases h0 : n 0 = 0
      · rw [h0, Int.cast_zero, zero_mul]
      · rw [ha]
        simp [h0]

end SeibergWitten
