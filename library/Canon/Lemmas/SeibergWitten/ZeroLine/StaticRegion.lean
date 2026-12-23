/-
Exact static solutions near a zero of the perturbation on a three-manifold.
-/
import Canon.Lemmas.SeibergWitten.ZeroLine.Multiplier
import Canon.Lemmas.SeibergWitten.ZeroLine.Region
import Canon.Lemmas.SeibergWitten.ZeroLine.SectionBounds
import Canon.Lemmas.SeibergWitten.ZeroLine.StaticEquations
import Canon.Lemmas.SeibergWitten.ZeroLine.StaticStart

/-!
# Exact static solutions near a zero

On a flat region of a three-manifold let the perturbation have a line on which its component across
the line is zero. Near the solutions on the planes across the line there is a solution of the
Seiberg-Witten equations that does not change in time. It is near any approximate solution that is
given on a part of the region.

## Main result

* `SeibergWitten.ZeroLine.exists_static_solution`
-/

open Complex Filter Function Manifold MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.PlaneVortex SeibergWitten.VortexLine SeibergWitten.VortexSurface
open StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff Manifold Matrix Quaternion Topology

noncomputable section

namespace SeibergWitten.ZeroLine

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]

/-- **The exact static solution near a zero** of the perturbation, near an approximate solution that
is given on the open set `S`. -/
theorem exists_static_solution : ∃ ε₀ C₀ : ℝ, 0 < ε₀ ∧ 0 < C₀ ∧
    ∀ {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
      {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
      {u : (y : Y) → TangentSpace (𝓡 3) y},
      ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
        (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)) → (∀ x, u x ≠ 0) →
      ∀ {v m n : Fin 3 → ℝ} {w : ℍ[ℝ]} {D : Set (ℝ × ℂ)} {f : ℝ × ℂ → Y} {μ : ℂ} {c : ℝ → ℝ}
        {F : Y → Fin 3 → ℝ} {ε : ℝ},
      IsFlatLine he u v m n w D f μ c F → 0 < ε → ε ≤ ε₀ → (∀ t, |deriv c t| ≤ ε * ‖μ‖) →
      ∀ {S L : Set (ℝ × ℂ)}, IsOpen S → S ⊆ D → (∀ t z, (t, z) ∈ S → (t, -z) ∈ S) → IsCompact L →
      L ⊆ S → (∀ p ∈ S, p.2 = 0 → c p.1 ≠ 0) → ∀ C₁ : ℝ, ∃ C₂ ρ₀ : ℝ, ∀ ρ, ρ₀ ≤ ρ →
      ∀ {g : ℝ → ℂ → ℝ} {A φ : Y → ℍ[ℝ]},
        (∀ p ∈ S, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ A (f p) ∧ ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ (f p)) →
        IsNearSlices he u v m n w S f (1 / 2) ε (ρ ^ 2 * μ) (fun t => ρ ^ 2 * c t) g
          (fun _ => A) (fun _ => φ) →
        (∀ t z, (t, z) ∈ S → A (f (t, -z)) = -(imQ v * A (f (t, z)) * imQ v) ∧
          φ (f (t, -z)) = imQ v * φ (f (t, z)) * imQ n) →
        (∀ p ∈ S, ‖pathError he u (fun _ y => ρ ^ 2 • F y) (fun _ => A) (fun _ => φ) 0 (f p)‖ ≤
          C₁ * (((1 + ρ * ‖p.2‖) ^ 3)⁻¹ + ρ⁻¹)) →
        ∃ A' φ' : Y → ℍ[ℝ], (∀ p ∈ D, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ A' (f p) ∧
            ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ' (f p) ∧ (A' (f p)).re = 0 ∧
            pathError he u (fun _ y => ρ ^ 2 • F y) (fun _ => A') (fun _ => φ') 0 (f p) = 0) ∧
          IsNearSlices he u v m n w D f (1 / 2) (C₀ * ε) (ρ ^ 2 * μ) (fun t => ρ ^ 2 * c t) g
            (fun _ => A') (fun _ => φ') ∧
          ∀ p ∈ L, ‖A' (f p) - A (f p)‖ + ‖φ' (f p) - φ (f p)‖ ≤
            C₂ * ρ⁻¹ * (((1 + ρ * ‖p.2‖) ^ 3)⁻¹ + ρ⁻¹) := by
  obtain ⟨ε₁, C₀, hε₁, hC₀, h9⟩ := exists_static_near_start (κ := 1 / 2) (by norm_num)
  obtain ⟨ε₂, hε₂, h6⟩ := exists_re_eq_zero (κ := 1 / 2) (by norm_num)
  obtain ⟨C₃, hC₃, h3⟩ := exists_norm_sections_sq_le (κ := 1 / 2) (by norm_num)
  have hC : 1 ≤ 1 + 2 * C₀ * √C₃ := le_add_of_nonneg_right (by positivity)
  refine ⟨min (ε₁ / 2) (ε₂ / (1 + 2 * C₀ * √C₃)), 1 + 2 * C₀, by positivity, by positivity,
    fun {e he u} hu hu0 {v m n w D f μ c F ε} hF hε hε0 hcμ {S L} hS hSD hSt hL hLS hS0 C₁ => ?_⟩
  have hf := hF.isFlatRegion
  have hw := hF.isFlatFrame
  have hεε : ε ≤ 2 * ε := by linarith
  have hε1 : 2 * ε ≤ ε₁ := by linarith [hε0.trans (min_le_left _ _)]
  have hε2 : ε * (1 + 2 * C₀ * √C₃) ≤ ε₂ := (le_div_iff₀ (by positivity)).1
    (hε0.trans (min_le_right _ _))
  have hε3 : ε ≤ ε₂ := (le_mul_of_one_le_right hε.le hC).trans hε2
  obtain ⟨C₂, ρ₀, h⟩ := h9 hF.rate_ne_zero hF.contDiff (by positivity) hε1
    (fun t => (hcμ t).trans (mul_le_mul_of_nonneg_right hεε (norm_nonneg _))) hS hSt hL hLS hS0 C₁
  refine ⟨3 * C₂, max ρ₀ 1, fun ρ hρ {g A φ} hA hN ht hE => ?_⟩
  have hρ1 : 0 < ρ := by linarith [(le_max_right _ _).trans hρ]
  have hFρ := hF.smul (s := ρ ^ 2) (by positivity)
  rw [ofReal_pow] at hFρ
  -- the start as a pair
  let U (q : ℝ × ℂ) := hw.pairIsometry.symm
    (WithLp.toLp 2 (-(1 / 2 : ℝ) • star (A (f q)), φ (f q)))
  have hU (q : ℝ × ℂ) : WithLp.toLp 2 (-(1 / 2 : ℝ) • star (A (f q)), φ (f q)) =
      flatPair v n 1 (imQ m) w (U q).fst (U q).snd := (hw.pairIsometry.apply_symm_apply _).symm
  have hU1 : ContDiffOn ℝ ∞ U S := fun q hq =>
    (contDiffAt_pairIsometry_symm hf hw (hSD hq) (hA q hq).1 (hA q hq).2).contDiffWithinAt
  have hU2 (t : ℝ) (z : ℂ) (hz : (t, z) ∈ S) : U (t, -z) = halfTurn (U (t, z)) := by
    refine hw.pairIsometry.symm_apply_eq.2 ?_
    rw [(ht t z hz).1, (ht t z hz).2]
    exact flatPair_neg_left hw (hU (t, z))
  clear_value U
  have hdist {X : WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2))}
      (p : ℝ × ℂ) : X - planePair (1 / 2) (ρ ^ 2 * μ) g p =
        WithLp.toLp 2 (X.fst - !₂[realConnection (g p.1) p.2,
          √(2 * (1 / 2)) * profileSection (g p.1) p.2],
          X.snd - !₂[0, √(2 * (1 / 2)) * betaSection (ρ ^ 2 * μ) (g p.1) p.2]) := by
    refine ext_parts (fun j => ?_) (fun j => ?_) <;> fin_cases j <;> simp [planePair]
  have hU3 (p : ℝ × ℂ) (hp : p ∈ S) : ‖U p - planePair (1 / 2) (ρ ^ 2 * μ) g p‖ ≤
      2 * ε * ‖betaSection (ρ ^ 2 * μ) (g p.1) p.2‖ := by
    obtain ⟨x, y, h10, h11, h12⟩ := hN.exists_pair 0 p hp
    have h13 : U p = WithLp.toLp 2 (x, y) := hw.pairIsometry.injective ((hU p).symm.trans h10)
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
    rw [hdist, h13, WithLp.prod_norm_sq_eq_of_L2]
    refine (add_le_add (pow_le_pow_left₀ (norm_nonneg _) h11 2)
      (pow_le_pow_left₀ (norm_nonneg _) h12 2)).trans ?_
    rw [mul_assoc 2, mul_pow 2]
    linarith [sq_nonneg (ε * ‖betaSection (ρ ^ 2 * μ) (g p.1) p.2‖)]
  have hU4 (p : ℝ × ℂ) (hp : p ∈ S) : ‖staticValue (1 / 2) (fun t => ρ ^ 2 * c t)
      (acrossField (fun t => ρ ^ 2 * c t) (ρ ^ 2 * μ)) U p‖ ≤
        C₁ * (((1 + ρ * ‖p.2‖) ^ 3)⁻¹ + ρ⁻¹) := by
    refine le_of_eq_of_le ?_ (hE p hp)
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [hFρ.pathError_eq hu hu0 hS hSD hA (fun q _ => hU q) hp, hw.norm_flatCopair_sq, add_comm,
      WithLp.prod_norm_sq_eq_of_L2]
  obtain ⟨V, hV, hV0, hVg, hVL⟩ := h ρ ((le_max_left _ _).trans hρ) hN.isPotential hU1 hU2 hU3 hU4
  have hre (p : ℝ × ℂ) : ((V p).snd 0).re = 0 := by
    refine h6 hFρ.rate_ne_zero hFρ.contDiff hN.isPotential (fun t => (hN.abs_deriv_le t).trans
      (mul_le_mul_of_nonneg_right hε3 (norm_nonneg _))) hV hV0 (fun p => (hVg p).trans ?_) p
    have h10 := Real.le_sqrt_of_sq_le (h3 hFρ.rate_ne_zero (hN.isPotential p.1) p.2).2.1
    rw [Real.sqrt_mul hC₃.le] at h10
    refine (mul_le_mul_of_nonneg_left h10 (by positivity)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
  -- the solution on the manifold
  let W (q : ℝ × ℂ) : SpinorPair := hw.pairIsometry (V q)
  have hW : ContDiff ℝ ∞ W := hw.pairIsometry.toContinuousLinearEquiv.contDiff.comp hV
  let A' (y : Y) : ℍ[ℝ] := -(2 : ℝ) • star (W (invFunOn f D y)).fst
  let φ' (y : Y) : ℍ[ℝ] := (W (invFunOn f D y)).snd
  have hfW (p : ℝ × ℂ) (hp : p ∈ D) : A' (f p) = -(2 : ℝ) • star (W p).fst ∧
      φ' (f p) = (W p).snd := by
    simp only [A', φ', hF.injOn.leftInvOn_invFunOn hp, and_self]
  have hV1 (p : ℝ × ℂ) (hp : p ∈ D) : WithLp.toLp 2 (-(1 / 2 : ℝ) • star (A' (f p)), φ' (f p)) =
      flatPair v n 1 (imQ m) w (V p).fst (V p).snd := by
    refine Eq.trans (b := W p) ?_ rfl
    rw [(hfW p hp).1, (hfW p hp).2]
    refine pair_ext ?_ rfl
    simp [smul_smul]
  have hA' (p : ℝ × ℂ) (hp : p ∈ D) : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ A' (f p) ∧
      ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ' (f p) := by
    have h10 : ContMDiffAt (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ (fun y => W (invFunOn f D y)) (f p) :=
      hW.contMDiff.contMDiffAt.comp (f p) (hf.contMDiffAt_invFunOn he hF.injOn hp)
    have h11 : ContDiff ℝ ∞ fun P : SpinorPair => -(2 : ℝ) • star P.fst :=
      (contMDiff_star_quaternion
        (WithLp.fstL 2 ℝ ℍ[ℝ] ℍ[ℝ]).contDiff.contMDiff).contDiff.const_smul _
    exact ⟨h11.contMDiff.contMDiffAt.comp (f p) h10,
      (WithLp.sndL 2 ℝ ℍ[ℝ] ℍ[ℝ]).contDiff.contMDiff.contMDiffAt.comp (f p) h10⟩
  refine ⟨A', φ', fun p hp => ⟨(hA' p hp).1, (hA' p hp).2, ?_, ?_⟩, ?_, fun p hp => ?_⟩
  · have h10 : (imQ m * lineValue v ((V p).fst 0)).re = 0 := by
      have h11 : (imQ m * imQ v).re = 0 := by
        rw [imQ_mul_imQ_eq, dotProduct_comm, hf.dotProduct_eq_zero]
        simp [imQ_re]
      rw [lineValue_eq, mul_sub, mul_smul_comm, mul_smul_comm, mul_one, Quaternion.re_sub,
        Quaternion.re_smul, Quaternion.re_smul, h11, imQ_re, smul_zero, smul_zero, sub_zero]
    have h12 : (lineValue v ((V p).snd 0)).re = 0 := by simp [lineValue_eq, imQ_re, hre]
    rw [(hfW p hp).1]
    change (-(2 : ℝ) • star (star 1 * (lineValue v ((V p).snd 0) -
      imQ m * star 1 * lineValue v ((V p).fst 0)))).re = 0
    rw [star_one, one_mul, mul_one, Quaternion.re_smul, Quaternion.re_star, Quaternion.re_sub, h10,
      h12, sub_zero, smul_zero]
  · rw [hFρ.pathError_eq hu hu0 hf.isOpen subset_rfl hA' hV1 hp, hV0]
    exact map_zero hw.copairIsometry
  · have h10 (p : ℝ × ℂ) : ‖V p - planePair (1 / 2) (ρ ^ 2 * μ) g p‖ ≤
        (1 + 2 * C₀) * ε * ‖betaSection (ρ ^ 2 * μ) (g p.1) p.2‖ :=
      (hVg p).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
    refine ⟨hf, hF.injOn, hw, hF.direction_eq, hFρ.rate_ne_zero, hFρ.contDiff,
      fun t => (hN.abs_deriv_le t).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)),
      hN.isPotential, fun t p hp => ⟨(V p).fst, (V p).snd, hV1 p hp, ?_, ?_⟩⟩
    · exact le_mul_of_one_le_left hε.le (by linarith)
    · exact (WithLp.norm_fst_le _ (WithLp.toLp 2 (_, _))).trans ((hdist p).symm ▸ h10 p)
    · exact (WithLp.norm_snd_le _ (WithLp.toLp 2 (_, _))).trans ((hdist p).symm ▸ h10 p)
  · have hpD := hSD (hLS hp)
    have h10 : W p - hw.pairIsometry (U p) = hw.pairIsometry (V p - U p) := (map_sub _ _ _).symm
    have h11 : A' (f p) - A (f p) = -(2 : ℝ) • star (W p - hw.pairIsometry (U p)).fst := by
      have h12 : -(1 / 2 : ℝ) • star (A (f p)) = (hw.pairIsometry (U p)).fst :=
        congrArg (fun P : SpinorPair => P.fst) (hU p)
      rw [(hfW p hpD).1, WithLp.sub_fst, ← h12, star_sub, smul_sub]
      simp [smul_smul]
    have h12 : φ' (f p) - φ (f p) = (W p - hw.pairIsometry (U p)).snd := by
      rw [(hfW p hpD).2, WithLp.sub_snd]
      exact congrArg (fun P : SpinorPair => (W p).snd - P.snd) (hU p)
    rw [h11, h12, h10, norm_smul, norm_star]
    have h13 := WithLp.norm_fst_le _ (hw.pairIsometry (V p - U p))
    have h14 := WithLp.norm_snd_le _ (hw.pairIsometry (V p - U p))
    rw [LinearIsometryEquiv.norm_map] at h13 h14
    have h15 : ‖-(2 : ℝ)‖ = 2 := by norm_num
    rw [h15]
    linarith [hVL p hp]

end SeibergWitten.ZeroLine
