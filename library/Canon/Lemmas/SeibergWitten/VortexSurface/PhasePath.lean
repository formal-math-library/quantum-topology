/-
Pairs on a three-manifold between two pairs near an approximate solution.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.GluedConfiguration.SliceFixing.Minimiser
import Canon.Lemmas.SeibergWitten.VortexSurface.ConstantPath
import Canon.Lemmas.SeibergWitten.VortexSurface.NearbyOver
import Canon.Lemmas.SeibergWitten.VortexSurface.PartGauge
import Canon.Lemmas.SeibergWitten.VortexSurface.PathDeriv
import Canon.Lemmas.SeibergWitten.VortexSurface.SlowSum

/-!
# Fractions of a phase

Let a small phase carry a static pair near an approximate solution with thin vortices to another
one. Then the fractions of the phase carry it to pairs near the approximate solution. For these
pairs are near the segment between both pairs.

## Main result

* `SeibergWitten.VortexSurface.exists_isNearbyOver_of_phase`
-/

open Complex Filter Manifold MeasureTheory Set MonopoleFloer
open FurtherProofs.MonopoleKnot (SpinorPair)
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.VortexSurface

/-- The path of phases from `1` to a phase near it is nearly a segment. -/
private theorem norm_exp_sub_le {t x : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hx : |x| ≤ 1 / 2) :
    ‖exp (t * x * I) - 1 - t * (exp (x * I) - 1)‖ ≤ 4 * |x| * ‖exp (x * I) - 1‖ := by
  have h0 (s : ℝ) (hs : |s| ≤ 1) : ‖exp (s * I) - 1 - s * I‖ ≤ s ^ 2 := by
    have h := Complex.norm_exp_sub_one_sub_id_le (x := s * I) (by simpa using hs)
    simpa using h
  have h1 := h0 x (hx.trans (by norm_num))
  have h2 := h0 (t * x) (by
    rw [abs_mul, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans (hx.trans (by norm_num)))
  push_cast at h2
  have h3 : |x| - x ^ 2 ≤ ‖exp (x * I) - 1‖ := by
    have h4 := norm_sub_norm_le (x * I) (exp (x * I) - 1)
    have h5 : ‖(x : ℂ) * I‖ = |x| := by simp
    rw [h5, norm_sub_rev (x * I : ℂ)] at h4
    linarith
  have h4 : exp (t * x * I) - 1 - t * (exp (x * I) - 1) =
      (exp (t * x * I) - 1 - t * x * I) - t * (exp (x * I) - 1 - x * I) := by ring
  have h5 : ‖(t : ℂ) * (exp (x * I) - 1 - x * I)‖ ≤ x ^ 2 := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans h1
  rw [h4]
  refine (norm_sub_le _ _).trans ?_
  have h6 : (t * x) ^ 2 ≤ x ^ 2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ ht.1 ht.2)
  have h7 : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
  nlinarith [abs_nonneg x, norm_nonneg (exp (x * I) - 1)]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

/-- Fast parts are at most twice as large as the whole. -/
theorem norm_fastVariation_le {v m : ℝ → Y → Fin 3 → ℝ} {V : ℝ → Y → SpinorPair} {t : ℝ} {y : Y}
    (hn : direction he u y ⬝ᵥ direction he u y = 1) (hv : v t y ⬝ᵥ v t y = 1)
    (hm : m t y ⬝ᵥ m t y ≤ 1) : ‖fastVariation he u v m (fun _ _ => 1) V t y‖ ≤ 2 * ‖V t y‖ := by
  have h := norm_slowHalf_le hv.le hm hn.le 1 (V t y)
  rw [slowHalf, if_pos one_pos] at h
  rw [fastVariation, one_smul, two_mul]
  exact (norm_sub_le _ _).trans (by gcongr)

variable [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- **Between two phases.** If a small phase carries a pair near a start to another one, then its
fractions carry it to pairs near the start. -/
theorem exists_isNearbyOver_of_phase (hu : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hu1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) {B O : Set Y} (hB : IsClosed B)
    (hO : IsOpen O) (hBO : B ⊆ O) (C : ℝ) {τ τ' : ℝ} (hτ : 0 < τ) (hτ' : 2 * τ < τ')
    (hτ1 : τ' ≤ 1 / 4) : ∃ ρ₀ : ℝ, ∀ {ρ : ℝ} {v m : Y → Fin 3 → ℝ} {A φ : Y → ℍ[ℝ]}
      {V₀ V₁ : Y → SpinorPair} {z₀ z₁ : MonopoleFloer.Field Y} {f : Y → ℝ}, ρ₀ ≤ ρ →
      Continuous v → (∀ y, v y ⬝ᵥ v y = 1) → Continuous m → (∀ y, m y ⬝ᵥ m y ≤ 1) →
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ → IsNearbyOver he u v m τ ρ A φ O V₀ z₀ →
      IsNearbyOver he u v m τ ρ A φ O V₁ z₁ → ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f →
      (∀ y, |f y| ≤ C * ρ ^ (τ - 1 / 2)) →
      (∀ y ∈ O, (gaugeField he u (fun y => exp (f y * I)) z₀).1 y = z₁.1 y ∧
        (gaugeField he u (fun y => exp (f y * I)) z₀).2 y = z₁.2 y) →
      ∃ V : ℝ → Y → SpinorPair,
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ (fun p : ℝ × Y => V p.1 p.2) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, IsNearbyOver he u v m τ' ρ A φ B (V t)
          (gaugeField he u (fun y => exp (t * f y * I)) z₀) := by
  obtain ⟨ψ, -, hψ, hψ1, hψO, hψI, -⟩ := exists_cutoff he hB hO hBO
  obtain ⟨ρ₁, H⟩ := eventually_atTop.1 ((tendsto_rpow_atTop
    (sub_pos.2 hτ')).eventually_ge_atTop (4 + 16 * |C|))
  refine ⟨max 1 ρ₁, fun {ρ v m A φ V₀ V₁ z₀ z₁ f} hρ hv hv1 hm hm1 hφ h₀ h₁ hf hfC hg => ?_⟩
  obtain ⟨hρ1, hρ₁⟩ := max_le_iff.1 hρ
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  have hL := H ρ hρ₁
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = |C| * ρ ^ (τ - 1 / 2) := ⟨_, rfl⟩
  have hκ0 : 0 ≤ κ := by rw [hκ]; positivity
  have hκ1 : κ ≤ 1 / 4 := by
    have h1 : ρ ^ (τ' - 2 * τ) * ρ ^ (τ - 1 / 2) ≤ 1 := by
      rw [← Real.rpow_add hρ0]
      exact Real.rpow_le_one_of_one_le_of_nonpos hρ1 (by linarith)
    have h2 := mul_le_mul_of_nonneg_right hL (by positivity : 0 ≤ ρ ^ (τ - 1 / 2))
    have h3 : 0 ≤ ρ ^ (τ - 1 / 2) := by positivity
    nlinarith
  have hfκ (y : Y) : |f y| ≤ κ := (hfC y).trans (hκ ▸ mul_le_mul_of_nonneg_right (le_abs_self C)
    (by positivity))
  obtain ⟨V, hV⟩ : ∃ V : ℝ → Y → SpinorPair, V = fun (t : ℝ) (y : Y) => ψ y • WithLp.toLp 2
    ((V₀ y).fst + t • ((V₁ y).fst - (V₀ y).fst), spinorSMul (direction he u y) (exp (t * f y * I))
      (φ y + (V₀ y).snd) - φ y) := ⟨_, rfl⟩
  -- the difference to a segment
  obtain ⟨q, hq⟩ : ∃ q : ℝ → Y → SpinorPair, q = fun t y => V t y -
    ψ y • ((1 - t) • V₀ y + t • V₁ y) := ⟨_, rfl⟩
  have hf1 (y : Y) : |f y| ≤ 1 / 2 := (hfκ y).trans (hκ1.trans (by norm_num))
  have hn (y : Y) : direction he u y 0 ^ 2 + direction he u y 1 ^ 2 +
      direction he u y 2 ^ 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three, sq] using hu1 y
  have hqn (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (y : Y) :
      ‖q t y‖ ≤ 4 * |f y| * (‖V₀ y‖ + ‖V₁ y‖) := by
    by_cases hy : y ∈ tsupport ψ
    · have h1 := (hg y (hψO hy)).2
      have h2 := h₀.spinor_eq y (hψO hy)
      have h3 := h₁.spinor_eq y (hψO hy)
      set p := φ y + (V₀ y).snd
      have h4 : (V₁ y).snd - (V₀ y).snd = spinorSMul (direction he u y) (exp (f y * I) - 1) p := by
        have h5 : spinorSMul (direction he u y) (exp (f y * I)) p = φ y + (V₁ y).snd := by
          rw [h3, ← h1]
          exact congrArg (spinorSMul _ _) h2
        rw [Cylinder.spinorSMul_sub_left, h5]
        simp [p, spinorSMul]
      have h5 : q t y = ψ y • WithLp.toLp 2 ((0 : ℍ[ℝ]), spinorSMul (direction he u y)
          (exp (t * f y * I) - 1 - t * (exp (f y * I) - 1)) p) := by
        rw [hq, hV]
        dsimp only
        rw [← smul_sub]
        refine congrArg (ψ y • ·) ((WithLp.ofLp_injective 2) (Prod.ext ?_ ?_))
        · change (V₀ y).fst + t • ((V₁ y).fst - (V₀ y).fst) -
            ((1 - t) • (V₀ y).fst + t • (V₁ y).fst) = 0
          module
        · change spinorSMul (direction he u y) (exp (t * f y * I)) p - φ y -
            ((1 - t) • (V₀ y).snd + t • (V₁ y).snd) = _
          have h6 : spinorSMul (direction he u y) (t * (exp (f y * I) - 1)) p =
              t • ((V₁ y).snd - (V₀ y).snd) := by
            rw [h4, spinorSMul, spinorSMul, ← mul_smul_comm]
            congr 1
            rw [re_ofReal_mul, im_ofReal_mul, smul_sub, smul_smul]
            congr 1
            exact (Quaternion.coe_mul _ _).trans (Quaternion.coe_mul_eq_smul _ _)
          rw [Cylinder.spinorSMul_sub_left, Cylinder.spinorSMul_sub_left, h6]
          have h7 : spinorSMul (direction he u y) 1 p = p := by simp [spinorSMul]
          rw [h7]
          module
      have h6 : ‖exp (f y * I) - 1‖ * ‖p‖ ≤ ‖V₀ y‖ + ‖V₁ y‖ := by
        rw [← Cylinder.norm_spinorSMul_eq (hn y), ← h4, add_comm]
        exact (norm_sub_le _ _).trans (add_le_add (WithLp.norm_snd_le _ _) (WithLp.norm_snd_le _ _))
      rw [h5, norm_smul, Real.norm_of_nonneg (hψI y).1, WithLp.norm_toLp_snd,
        Cylinder.norm_spinorSMul_eq (hn y)]
      refine (mul_le_of_le_one_left (by positivity) (hψI y).2).trans ?_
      have h7 := mul_le_mul_of_nonneg_right (norm_exp_sub_le ht (hf1 y)) (norm_nonneg p)
      refine h7.trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h6 (by positivity)
    · rw [hq, hV]
      simp only [image_eq_zero_of_notMem_tsupport hy, zero_smul, sub_self, norm_zero]
      positivity
  have hqκ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (y : Y) : ‖q t y‖ ≤ 4 * κ * (‖V₀ y‖ + ‖V₁ y‖) :=
    (hqn t ht y).trans (by gcongr; exact hfκ y)
  have hVs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ fun p : ℝ × Y => V p.1 p.2 := by
    have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞
        fun p : ℝ × Y => exp (p.1 * f p.2 * I) := by
      simp only [← ofReal_mul]
      exact (ofRealCLM.contDiff.mul contDiff_const).cexp.contMDiff.comp
        (contMDiff_fst.mul (hf.comp contMDiff_snd))
    have h2 {V : Y → SpinorPair} (hV : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ V) :
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => (V p.2).fst :=
      ((WithLp.fstL 2 ℝ ℍ[ℝ] ℍ[ℝ]).contMDiff.comp hV).comp contMDiff_snd
    have h3 := ((WithLp.sndL 2 ℝ ℍ[ℝ] ℍ[ℝ]).contMDiff.comp h₀.contMDiff).comp
      (contMDiff_snd (I := 𝓘(ℝ, ℝ)) (M := ℝ))
    have h4 := hφ.comp (contMDiff_snd (I := 𝓘(ℝ, ℝ)) (M := ℝ))
    rw [hV]
    exact (hψ.comp contMDiff_snd).smul ((WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ]
      ℍ[ℝ]).symm.contDiff.contMDiff.comp (((h2 h₀.contMDiff).add (contMDiff_fst.smul
        ((h2 h₁.contMDiff).sub (h2 h₀.contMDiff)))).prodMk_space
          ((contDiff_spinorSMul.contMDiff.comp ((hu.comp contMDiff_snd).prodMk_space
            (h1.prodMk_space (h4.add h3)))).sub h4)))
  have hV₀ : Continuous fun p : ℝ × Y => V₀ p.2 := h₀.contMDiff.continuous.comp continuous_snd
  have hV₁ : Continuous fun p : ℝ × Y => V₁ p.2 := h₁.contMDiff.continuous.comp continuous_snd
  have hVt {t : ℝ} : Continuous fun p : ℝ × Y => V t p.2 :=
    hVs.continuous.comp (continuous_const.prodMk continuous_snd)
  have hVq (t : ℝ) (y : Y) : V t y = ψ y • ((1 - t) • V₀ y + t • V₁ y) + q t y := by
    rw [hq]
    exact (add_sub_cancel _ _).symm
  have hcut {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (y : Y) (a b : SpinorPair) :
      ‖ψ y • ((1 - t) • a + t • b)‖ ≤ ‖a‖ + ‖b‖ := by
    rw [norm_smul, Real.norm_of_nonneg (hψI y).1]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hψI y).2).trans ((norm_add_le _ _).trans ?_)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ht.1, Real.norm_of_nonneg (sub_nonneg.2 ht.2)]
    exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (by linarith [ht.1]))
      (mul_le_of_le_one_left (norm_nonneg _) ht.2)
  have hVn (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (y : Y) : ‖V t y‖ ≤ 2 * ‖V₀ y‖ + 2 * ‖V₁ y‖ := by
    rw [hVq]
    refine (norm_add_le _ _).trans ((add_le_add (hcut ht y _ _) (hqκ t ht y)).trans ?_)
    have h1 : 0 ≤ ‖V₀ y‖ + ‖V₁ y‖ := by positivity
    nlinarith
  have hpow (a : ℝ) : (4 + 16 * |C|) * ρ ^ (2 * τ - a) ≤ ρ ^ (τ' - a) := by
    have h1 := mul_le_mul_of_nonneg_right hL (by positivity : 0 ≤ ρ ^ (2 * τ - a))
    rwa [← Real.rpow_add hρ0, sub_add_sub_cancel] at h1
  have hmono (a : ℝ) : ρ ^ (τ - a) ≤ ρ ^ (2 * τ - a) :=
    Real.rpow_le_rpow_of_exponent_le hρ1 (by linarith)
  refine ⟨V, hVs, fun t ht => ⟨?_, fun s => ⟨?_, ?_⟩, fun y hy => ?_, fun y hy => ?_⟩⟩
  · exact hVs.comp (contMDiff_const.prodMk contMDiff_id)
  · have h1 := windowFour_le_add he (f := fun _ => V₀) (g := fun _ => V₁) (h := fun _ => V t)
      hV₀ hV₁ hVt zero_le_two zero_le_two (fun _ y => hVn t ht y) s
    have h2 := (h₀.isSlowlySmall s).1
    have h3 := (h₁.isSlowlySmall s).1
    have h4 := hpow (1 / 2)
    have h5 : 0 ≤ |C| * ρ ^ (2 * τ - 1 / 2) := by positivity
    linarith [hmono (1 / 2)]
  · obtain ⟨F, hF⟩ : ∃ F : (ℝ → Y → SpinorPair) → ℝ → Y → SpinorPair, F =
      fastVariation he u (fun _ => v) (fun _ => m) fun _ _ => 1 := ⟨_, rfl⟩
    have hFc {W : Y → SpinorPair} (hW : Continuous fun p : ℝ × Y => W p.2) :
        Continuous fun p : ℝ × Y => F (fun _ => W) p.1 p.2 :=
      hF ▸ continuous_fastVariation hu.continuous (hv.comp continuous_snd) (hm.comp continuous_snd)
        continuous_const hW
    have h1 := windowFour_le_add he (h := fun r y => ‖F (fun _ => V₀) r y‖ + ‖F (fun _ => V₁) r y‖)
      (hFc hV₀) (hFc hV₁) ((hFc hV₀).norm.add (hFc hV₁).norm) zero_le_one zero_le_one
        (fun r y => by
          rw [one_mul, one_mul, Real.norm_of_nonneg (by positivity)]) s
    have h2 := windowFour_le_add he (f := fun _ => V₀) (g := fun _ => V₁)
      (h := fun _ y => ‖V₀ y‖ + ‖V₁ y‖) hV₀ hV₁ (hV₀.norm.add hV₁.norm) zero_le_one zero_le_one
        (fun r y => by
          rw [one_mul, one_mul, Real.norm_of_nonneg (by positivity)]) s
    have h3 := windowFour_le_add he (h := F fun _ => V t)
      (f := fun r y => ‖F (fun _ => V₀) r y‖ + ‖F (fun _ => V₁) r y‖)
      (g := fun _ y => ‖V₀ y‖ + ‖V₁ y‖) ((hFc hV₀).norm.add (hFc hV₁).norm) (hV₀.norm.add hV₁.norm)
        (hFc hVt) zero_le_one (c := 8 * κ) (by positivity) (fun r y => by
          have hl := isLinearMap_slowPart (v y) (m y) (direction he u y)
          have h4 : F (fun _ => V t) r y = ψ y • ((1 - t) • F (fun _ => V₀) r y +
              t • F (fun _ => V₁) r y) + F (fun _ => q t) r y := by
            rw [hF]
            simp only [fastVariation, one_smul, hVq t y, hl.map_add, hl.map_smul]
            module
          have h5 : ‖F (fun _ => q t) r y‖ ≤ 2 * ‖q t y‖ :=
            hF ▸ norm_fastVariation_le (hu1 y) (hv1 y) (hm1 y)
          rw [h4, one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
          exact (norm_add_le _ _).trans (add_le_add (hcut ht y _ _)
            (by linarith [hqκ t ht y]))) s
    rw [one_mul, one_mul] at h1 h2
    rw [one_mul] at h3
    have h4 : windowFour e (F fun _ => V₀) s ≤ ρ ^ (τ - 1) := hF ▸ (h₀.isSlowlySmall s).2
    have h5 : windowFour e (F fun _ => V₁) s ≤ ρ ^ (τ - 1) := hF ▸ (h₁.isSlowlySmall s).2
    have h6 := mul_le_mul_of_nonneg_left (h2.trans (add_le_add (h₀.isSlowlySmall s).1
      (h₁.isSlowlySmall s).1)) (by positivity : 0 ≤ 8 * κ)
    have h7 : κ * ρ ^ (τ - 1 / 2) = |C| * ρ ^ (2 * τ - 1) := by
      rw [hκ, mul_assoc, ← Real.rpow_add hρ0]
      ring_nf
    have h8 := hpow 1
    have h9 : 0 ≤ ρ ^ (2 * τ - 1) := by positivity
    rw [← hF]
    linarith [hmono 1]
  · have hyψ : ψ y = 1 := (eventually_nhdsSet_iff_forall.1 hψ1 y hy).self_of_nhds
    have hyO := hBO hy
    have h1 : (gaugeField he u (fun y => exp (t * f y * I)) z₀).1 y =
        (1 - t) • z₀.1 y + t • z₁.1 y := by
      rw [← (hg y hyO).1]
      simp only [← ofReal_mul]
      have h2 (g : Y → ℝ) (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) :=
        congrFun (gaugeField_exp_fst (he := he) (u := u) hg z₀) y
      rw [h2 (fun y => t * f y) (contMDiff_const.mul hf), h2 f hf]
      funext k
      have h3 : frameDeriv e k (fun y => t * f y) y = t * frameDeriv e k f y := by
        rw [frameDeriv_fun_mul e k mdifferentiableAt_const (hf.mdifferentiableAt (by simp)),
          frameDeriv_fun_const, zero_mul, add_zero]
      simp only [h3, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have h2 := h₀.form_eq y hyO
    have h3 := h₁.form_eq y hyO
    rw [h1]
    refine Eq.trans ?_ (((imQCLM.map_add ((1 - t) • z₀.1 y) (t • z₁.1 y)).trans
      (congrArg₂ (· + ·) (imQCLM.map_smul (1 - t) (z₀.1 y)) (imQCLM.map_smul t (z₁.1 y)))).symm)
    change A y - 2 * star (V t y).fst = (1 - t) • imQ (z₀.1 y) + t • imQ (z₁.1 y)
    rw [← h2, ← h3, hV]
    simp only [hyψ, one_smul]
    change A y - 2 * star ((V₀ y).fst + t • ((V₁ y).fst - (V₀ y).fst)) = _
    rw [star_add, Quaternion.star_smul, star_sub, mul_add, mul_smul_comm, mul_sub]
    module
  · have hyψ : ψ y = 1 := (eventually_nhdsSet_iff_forall.1 hψ1 y hy).self_of_nhds
    rw [hV]
    simp only [hyψ, one_smul, gaugeField, h₀.spinor_eq y (hBO hy)]
    exact add_sub_cancel _ _

end SeibergWitten.VortexSurface
