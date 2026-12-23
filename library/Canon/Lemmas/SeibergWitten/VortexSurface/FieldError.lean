/-
The error of the explicit field along a holomorphic curve in the Seiberg-Witten equations.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.Estimates
import Canon.Lemmas.SeibergWitten.VortexSurface.VortexError

/-!
# The error of the explicit field

The explicit field along a holomorphic curve is the vortex along the zeros of a normal section, with
a correction for the curvature far from the curve. Its error in the Seiberg-Witten equations is
bounded near the curve and small elsewhere.

## Main result

* `SeibergWitten.VortexSurface.IsNormalSection.exists_norm_pathError_le`
-/

open Manifold FurtherProofs.MonopoleKnot SeibergWitten.LargeField SeibergWitten.VortexLine
open scoped ContDiff Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

/-- The effect of the correction on the vector of a spinor. -/
theorem mul_imQ_mul_star_sub {v : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) (n d : Fin 3 → ℝ) (φ : ℍ[ℝ])
    {ε r : ℝ} (hr : 2 * ε * r = 1) :
    (φ - ε • (imQ d * imQ v * φ)) * imQ n * star (φ - ε • (imQ d * imQ v * φ)) =
      φ * imQ n * star φ + imQ d - ε • (imQ d * imQ v * (φ * imQ n * star φ - r • imQ v) +
        (φ * imQ n * star φ - r • imQ v) * imQ v * imQ d) +
          ε ^ 2 • (imQ d * imQ v * (φ * imQ n * star φ) * imQ v * imQ d) := by
  have h1 := imQ_mul_self_of_dotProduct_self hv
  have h2 : imQ d * imQ v * imQ v = -imQ d := by rw [mul_assoc, h1, mul_neg_one]
  have h3 : imQ v * imQ v * imQ d = -imQ d := by rw [h1, neg_one_mul]
  have h4 : ε * r = 1 / 2 := by linarith
  simp only [star_sub, star_mul, Quaternion.star_smul, star_imQ, mul_sub, sub_mul, smul_mul_assoc,
    mul_smul_comm, neg_mul, mul_neg, neg_neg, h2, h3, smul_sub, smul_add, smul_neg, smul_smul, h4]
  simp only [mul_assoc]
  module

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {σ P B : ℝ → Y → ℍ[ℝ]}
  [IsManifold (𝓡 3) ∞ Y] {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {κ : ℝ} {g : ℂ → ℝ}

/-- The Dirac operator on a corrected spinor. -/
theorem pathDirac_sub_smul {A φ q : ℝ → Y → ℍ[ℝ]} {t : ℝ} {y : Y}
    (hq : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) (fun p : ℝ × Y => q p.1 p.2) (t, y))
    (hφ : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) (fun p : ℝ × Y => φ p.1 p.2) (t, y))
    (ε : ℝ) : pathDirac he u A (fun s z => φ s z - ε • q s z) t y =
      pathDirac he u A φ t y - ε • pathDirac he u A q t y := by
  have h1 : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) (fun _ : ℝ × Y => -ε) (t, y) :=
    mdifferentiableAt_const
  have h2 := pathDirac_smul (e := e) (he := he) (u := u) (P := A) (c := fun _ _ => -ε) h1 hq
  have h3 := pathDirac_add (he := he) (u := u) (P := A) (χ := fun s z => -ε • q s z) hφ (h1.smul hq)
  have h4 : pathGradient e (fun (_ : ℝ) (_ : Y) => -ε) t y = 0 := by
    simp [pathGradient, pathDeriv_const]
  rw [h2, h4, star_zero, zero_mul, zero_add] at h3
  simpa only [neg_smul, ← sub_eq_add_neg] using h3

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The derivative of a difference. -/
theorem pathDeriv_sub {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {f h : ℝ → Y → W} {t : ℝ}
    {y : Y}
    (hf : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) (fun p : ℝ × Y => f p.1 p.2) (t, y))
    (hh : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) (fun p : ℝ × Y => h p.1 p.2) (t, y))
    (w : ℍ[ℝ]) : pathDeriv e (fun s z => f s z - h s z) t y w =
      pathDeriv e f t y w - pathDeriv e h t y w := by
  have h1 := pathDeriv_add (e := e) (f := fun s z => f s z - h s z) (hf.sub hh) hh w
  simp only [sub_add_cancel] at h1
  exact eq_sub_of_add_eq h1.symm

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The products of two bounded vector fields with bounded derivatives. -/
theorem exists_norm_imQ_mul_le
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
    (hvl : ∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e v l t y‖ ≤ C)
    (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) {b c : ℝ → Y → Fin 3 → ℝ}
    (hb : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => b p.1 p.2)
    (hbl : ∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e b l t y‖ ≤ C)
    (hc : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => c p.1 p.2)
    (hcl : ∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e c l t y‖ ≤ C) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∀ t y, ‖imQ (c t y - b t y)‖ ≤ Q ∧ ∀ k,
      ‖pathDeriv e (fun s z => imQ (c s z - b s z) * imQ (v s z)) t y (unit k)‖ ≤ Q := by
  have hQ (w : Fin 3 → ℝ) : ‖imQ w‖ ≤ ‖imQCLM‖ * ‖w‖ := imQCLM.le_opNorm w
  obtain ⟨Cb, hCb⟩ := hbl []
  obtain ⟨Cc, hCc⟩ := hcl []
  obtain ⟨Db, hDb0, hDb⟩ := exists_norm_pathDeriv_le_of_forall hbl
  obtain ⟨Dc, hDc0, hDc⟩ := exists_norm_pathDeriv_le_of_forall hcl
  obtain ⟨Dv, hDv0, hDv⟩ := exists_norm_pathDeriv_le_of_forall hvl
  have h1 (t : ℝ) (y : Y) : ‖imQ (c t y - b t y)‖ ≤ ‖imQCLM‖ * (|Cc| + |Cb|) :=
    (hQ _).trans (mul_le_mul_of_nonneg_left (norm_sub_le_of_le ((hCc t y).trans (le_abs_self _))
      ((hCb t y).trans (le_abs_self _))) (ContinuousLinearMap.opNorm_nonneg _))
  refine ⟨‖imQCLM‖ * (|Cc| + |Cb|) + (‖imQCLM‖ * (Dc + Db) +
    ‖imQCLM‖ * (|Cc| + |Cb|) * (‖imQCLM‖ * Dv)), by positivity, fun t y =>
      ⟨(h1 t y).trans (le_add_of_nonneg_right (by positivity)), fun k => ?_⟩⟩
  have hc1 := hc.mdifferentiableAt (x := (t, y)) (by simp)
  have hb1 := hb.mdifferentiableAt (x := (t, y)) (by simp)
  have h2 : pathDeriv e (fun s z => imQ (c s z - b s z) * imQ (v s z)) t y (unit k) =
      imQ (pathDeriv e c t y (unit k) - pathDeriv e b t y (unit k)) * imQ (v t y) +
        imQ (c t y - b t y) * imQ (pathDeriv e v t y (unit k)) := by
    rw [← pathDeriv_sub hc1 hb1]
    exact pathDeriv_bilin ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).bilinearComp imQCLM imQCLM)
      (f := fun s z => c s z - b s z) (hc1.sub hb1) (hv.mdifferentiableAt (by simp)) (unit k)
  have h3 (w : Fin 3 → ℝ) {D : ℝ} (h : ‖w‖ ≤ D * ‖unit k‖) : ‖w‖ ≤ D := by
    rwa [norm_unit, mul_one] at h
  rw [h2]
  refine (norm_add_le_of_le ?_ ?_).trans (le_add_of_nonneg_left (by positivity))
  · rw [norm_mul, norm_imQ (hv1 t y), mul_one]
    exact (hQ _).trans (mul_le_mul_of_nonneg_left (norm_sub_le_of_le (h3 _ (hDc t y _))
      (h3 _ (hDb t y _))) (ContinuousLinearMap.opNorm_nonneg _))
  · rw [norm_mul]
    exact mul_le_mul (h1 t y) ((hQ _).trans (mul_le_mul_of_nonneg_left (h3 _ (hDv t y _))
      (ContinuousLinearMap.opNorm_nonneg _))) (norm_nonneg _) (by positivity)

variable [CompactSpace Y] {Ω : Set (ℝ × Y)}

/-- **The error of the explicit field** in the Seiberg-Witten equations is bounded near the curve,
and small elsewhere. -/
theorem IsNormalSection.exists_norm_pathError_le (hg : IsProfile κ g) (hκ : 0 < κ)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
    (hvl : ∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e v l t y‖ ≤ C)
    (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hσ : IsNormalSection he u v Ω σ P B)
    {b c : ℝ → Y → Fin 3 → ℝ}
    (hb : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => b p.1 p.2)
    (hbl : ∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e b l t y‖ ≤ C)
    (hc : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => c p.1 p.2)
    (hcl : ∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e c l t y‖ ≤ C)
    (hcσ : ∀ t y, σ t y ≠ 0 → pathCurvature he u (vacuumForm he u v σ) t y = imQ (c t y)) :
    ∃ C δ ρ₀ : ℝ, 0 < δ ∧ ∀ ρ, ρ₀ ≤ ρ → ∀ t y, (t, y) ∈ Ω →
      ‖pathError he u (fun t y => (2 * κ * ρ ^ 2) • v t y - b t y) (vortexForm he u v g ρ P σ)
        (correctedSpinor κ ρ v (fun t y => c t y - b t y) (vortexSpinor κ g ρ σ B)) t y‖ ≤
      C * (Real.exp (-(δ * ρ * ‖σ t y‖)) + ρ⁻¹) := by
  obtain ⟨C, δ, hC⟩ := hg.exists_radialBounds hκ
  obtain ⟨K, hK⟩ := hσ.exists_fieldBounds hn hn1 hv hvl
  have hQ (w : Fin 3 → ℝ) : ‖imQ w‖ ≤ ‖imQCLM‖ * ‖w‖ := imQCLM.le_opNorm w
  obtain ⟨M, hM⟩ := hcl []
  obtain ⟨D₁, h1⟩ := hσ.exists_norm_pathCurvature_vortex_le hn hn1 hv hv1 hg hκ hC hK hc.continuous
    (fun t y => (hQ _).trans (mul_le_mul_of_nonneg_left (hM t y)
      (ContinuousLinearMap.opNorm_nonneg _))) hcσ
  obtain ⟨D₂, h2⟩ := hσ.exists_norm_pathDirac_vortex_le hn hn1 hv hv1 hg hκ hC hK
  -- the correction
  obtain ⟨Q, hQ0, h3⟩ := exists_norm_imQ_mul_le hv hvl hv1 hb hbl hc hcl
  have hC0 := hC.nonneg
  have hK0 : 0 ≤ K := zero_le_one.trans hK.one_le
  obtain ⟨S, hS⟩ : ∃ S, S = (√(2 * κ) + √(κ / 2)) * (C ^ 2 * K) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = (√(2 * κ) + √(κ / 2)) * (20 * C ^ 3 * K ^ 2) := ⟨_, rfl⟩
  obtain ⟨ι, hι⟩ : ∃ ι, ι = (4 * κ)⁻¹ := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by rw [hS]; positivity
  have hT0 : 0 ≤ T := by rw [hT]; positivity
  have hι0 : 0 ≤ ι := by rw [hι]; positivity
  refine ⟨|D₁| + |D₂| + ι * (10 * Q * κ * C ^ 4 * K ^ 2) + ι ^ 2 * (Q ^ 2 * S ^ 2) +
    ι * (8 * (Q * T) + 4 * (Q * S) + K * (Q * S)), δ, 1, hC.pos, fun ρ hρ t y hp => ?_⟩
  have hρ0 : 0 < ρ := zero_lt_one.trans_le hρ
  have h4 := h1 ρ hρ0 t y hp
  have h5 := h2 ρ hρ0 t y hp
  obtain ⟨hq, hq'⟩ := h3 t y
  have h6 : ‖vortexSpinor κ g ρ σ B t y‖ ≤ S * ρ := by
    rw [hS]
    exact norm_vortexSpinor_le hC hK hρ t y
  have h7 := norm_vortexSpinor_mul_sub_le hκ hC hK hρ hn1 hv1 hσ.imQ_mul hσ.imQ_mul_spinor t y
  have h8 (k : Fin 4) := norm_spinorDeriv_vortexSpinor_le hg hρ0 hn hn1 hv hv1 hσ.contMDiff
    hσ.imQ_mul hσ.contMDiff_spinor hC hK hρ t y (unit k)
  rw [show δ * ρ * ‖σ t y‖ = δ * (ρ * ‖σ t y‖) by ring]
  have hE := Real.exp_pos (-(δ * (ρ * ‖σ t y‖)))
  generalize Real.exp (-(δ * (ρ * ‖σ t y‖))) = E at h4 h5 h7 h8 hE ⊢
  obtain ⟨-, hφ⟩ := contMDiff_vortexForm_vortexSpinor (κ := κ) hg hρ0 hn hn1 hv hv1 hσ.contMDiff
    hσ.contMDiff_form hσ.contMDiff_spinor hσ.imQ_mul
  generalize vortexForm he u v g ρ P σ = A at h4 h5 h8 ⊢
  generalize vortexSpinor κ g ρ σ B = φ at h4 h5 h6 h7 h8 hφ ⊢
  obtain ⟨ε, hε⟩ : ∃ ε, ε = (4 * κ * ρ ^ 2)⁻¹ := ⟨_, rfl⟩
  have hε0 : 0 ≤ ε := by rw [hε]; positivity
  have hε1 : ε * ρ ^ 2 = ι := by rw [hε, hι]; field_simp
  have hε2 : ε * ρ = ι * ρ⁻¹ := by rw [hε, hι]; field_simp
  have hε3 : 2 * ε * (2 * κ * ρ ^ 2) = 1 := by rw [hε]; field_simp; norm_num
  -- the curvature
  have h9 : ‖pathCurvature he u A t y - correctedSpinor κ ρ v (fun t y => c t y - b t y) φ t y *
      imQ (direction he u y) * star (correctedSpinor κ ρ v (fun t y => c t y - b t y) φ t y) +
        imQ ((2 * κ * ρ ^ 2) • v t y - b t y)‖ ≤
      D₁ * E + ε * (2 * (Q * (5 * κ * C ^ 4 * K ^ 2 * ρ ^ 2 * E))) +
        ε ^ 2 * (Q ^ 2 * (S * ρ) ^ 2) := by
    have h10 : imQ ((2 * κ * ρ ^ 2) • v t y - b t y) = (2 * κ * ρ ^ 2) • imQ (v t y) - imQ (c t y) +
        imQ (c t y - b t y) := by
      have h11 : (2 * κ * ρ ^ 2) • v t y - b t y =
        (2 * κ * ρ ^ 2) • v t y - c t y + (c t y - b t y) := by abel
      rw [h11]
      exact (map_add imQCLM _ _).trans (congrArg (· + _) ((map_sub imQCLM _ _).trans
        (congrArg (· - _) (map_smul imQCLM _ _))))
    rw [correctedSpinor, ← hε,
      mul_imQ_mul_star_sub (hv1 t y) (direction he u y) (c t y - b t y) (φ t y) hε3, h10]
    generalize imQ (c t y - b t y) = d at hq
    have hv2 := norm_imQ (hv1 t y)
    have hφ2 : ‖φ t y * imQ (direction he u y) * star (φ t y)‖ ≤ (S * ρ) ^ 2 := by
      rw [norm_mul, norm_mul, norm_star, norm_imQ (hn1 y), mul_one, ← sq]
      exact pow_le_pow_left₀ (norm_nonneg _) h6 2
    generalize φ t y * imQ (direction he u y) * star (φ t y) = W at h4 h7 hφ2 ⊢
    have h11 : ‖d * imQ (v t y) * (W - (2 * κ * ρ ^ 2) • imQ (v t y)) +
        (W - (2 * κ * ρ ^ 2) • imQ (v t y)) * imQ (v t y) * d‖ ≤
          2 * (Q * (5 * κ * C ^ 4 * K ^ 2 * ρ ^ 2 * E)) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_mul, norm_mul, hv2, mul_one, mul_one, mul_comm _ ‖d‖, ← two_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul hq h7 (norm_nonneg _) hQ0) zero_le_two
    have h12 : ‖d * imQ (v t y) * W * imQ (v t y) * d‖ ≤ Q ^ 2 * (S * ρ) ^ 2 := by
      rw [norm_mul, norm_mul, norm_mul, norm_mul, hv2, mul_one, mul_one, mul_right_comm, ← sq]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hq 2) hφ2 (norm_nonneg _) (sq_nonneg Q)
    have h13 := norm_sub_le_of_le (norm_add_le_of_le h4 ((norm_smul_le ε _).trans
      (mul_le_mul_of_nonneg_left h11 (norm_nonneg _)))) ((norm_smul_le (ε ^ 2) _).trans
        (mul_le_mul_of_nonneg_left h12 (norm_nonneg _)))
    refine (h13.trans' (le_of_eq (congrArg _ ?_))).trans_eq ?_
    · abel
    · rw [Real.norm_of_nonneg hε0, Real.norm_of_nonneg (sq_nonneg ε)]
  -- the Dirac operator
  have h10 : ‖pathDirac he u A (correctedSpinor κ ρ v (fun t y => c t y - b t y) φ) t y‖ ≤
      D₂ * E + ε * (4 * (Q * (S * ρ) + Q * (T * (ρ ^ 2 * E + ρ))) + K * (Q * (S * ρ))) := by
    have hφ1 := hφ.mdifferentiableAt (x := (t, y)) (by simp)
    have hq0 : IsSmoothFunctionFamily fun t y => imQ (c t y - b t y) * imQ (v t y) :=
      isSmoothFunctionFamily_bilin (.mul ℝ ℍ[ℝ]) (IsSmoothFunctionFamily.clm_comp
        (u := fun t y => c t y - b t y) (hc.sub hb) imQCLM)
        (IsSmoothFunctionFamily.clm_comp (u := v) hv imQCLM)
    have hq1 : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ])
        (fun p : ℝ × Y => imQ (c p.1 p.2 - b p.1 p.2) * imQ (v p.1 p.2)) (t, y) :=
      hq0.mdifferentiableAt (by simp)
    have h11 : correctedSpinor κ ρ v (fun t y => c t y - b t y) φ = fun s z =>
        φ s z - ε • (imQ (c s z - b s z) * imQ (v s z) * φ s z) := by
      rw [hε]
      rfl
    have h12 : ‖imQ (c t y - b t y) * imQ (v t y)‖ ≤ Q := by
      rwa [norm_mul, norm_imQ (hv1 t y), mul_one]
    rw [h11, pathDirac_sub_smul (he := he) (u := u) (A := A)
      (q := fun s z => imQ (c s z - b s z) * imQ (v s z) * φ s z) (hq1.mul hφ1) hφ1 ε]
    refine norm_sub_le_of_le h5 ((norm_smul_le ε _).trans ?_)
    rw [Real.norm_of_nonneg hε0]
    refine mul_le_mul_of_nonneg_left ((hK.norm_pathDirac_le
      (M := Q * (S * ρ) + Q * (T * (ρ ^ 2 * E + ρ))) fun k => ?_).trans (add_le_add_right
        (mul_le_mul_of_nonneg_left ?_ hK0) _)) hε0
    · rw [spinorDeriv_mul (q := fun s z => imQ (c s z - b s z) * imQ (v s z)) hq1 hφ1]
      refine norm_add_le_of_le ?_ ?_
      · rw [norm_mul]
        exact mul_le_mul (hq' k) h6 (norm_nonneg _) hQ0
      · rw [norm_mul]
        refine mul_le_mul h12 ((h8 k).trans_eq ?_) (norm_nonneg _) hQ0
        rw [norm_unit, mul_one, hT]
    · rw [norm_mul]
      exact mul_le_mul h12 h6 (norm_nonneg _) hQ0
  -- the sum
  have h11 : ‖pathError he u (fun t y => (2 * κ * ρ ^ 2) • v t y - b t y) A
      (correctedSpinor κ ρ v (fun t y => c t y - b t y) φ) t y‖ ≤
        1 / 2 * (D₁ * E + ε * (2 * (Q * (5 * κ * C ^ 4 * K ^ 2 * ρ ^ 2 * E))) +
          ε ^ 2 * (Q ^ 2 * (S * ρ) ^ 2)) +
        (D₂ * E + ε * (4 * (Q * (S * ρ) + Q * (T * (ρ ^ 2 * E + ρ))) + K * (Q * (S * ρ)))) := by
    have h12 (a b : ℍ[ℝ]) : (WithLp.toLp 2 (a, b) : SpinorPair) =
        WithLp.toLp 2 (a, 0) + WithLp.toLp 2 (0, b) := by
      rw [← WithLp.toLp_add, Prod.mk_add_mk, add_zero, zero_add]
    rw [pathError, h12]
    refine norm_add_le_of_le ((WithLp.norm_toLp_fst 2 _ _ _).trans_le ?_)
      ((WithLp.norm_toLp_snd 2 _ _ _).trans_le h10)
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    exact mul_le_mul_of_nonneg_left h9 (by norm_num)
  refine h11.trans ?_
  have h12 : ε * (2 * (Q * (5 * κ * C ^ 4 * K ^ 2 * ρ ^ 2 * E))) =
      ι * (10 * Q * κ * C ^ 4 * K ^ 2) * E := by
    rw [← hε1]
    ring
  have h13 : ε ^ 2 * (Q ^ 2 * (S * ρ) ^ 2) = ι ^ 2 * (Q ^ 2 * S ^ 2) * ρ⁻¹ ^ 2 := by
    linear_combination (Q ^ 2 * S ^ 2) * (ε * ρ + ι * ρ⁻¹) * hε2
  have h14 : ε * (4 * (Q * (S * ρ) + Q * (T * (ρ ^ 2 * E + ρ))) + K * (Q * (S * ρ))) =
      ι * (4 * (Q * T)) * E + ι * (4 * (Q * S) + 4 * (Q * T) + K * (Q * S)) * ρ⁻¹ := by
    linear_combination (4 * Q * T * E) * hε1 + (4 * Q * S + 4 * Q * T + K * Q * S) * hε2
  have hr0 : 0 ≤ ρ⁻¹ := by positivity
  have hr1 : ρ⁻¹ ^ 2 ≤ ρ⁻¹ := pow_le_of_le_one hr0 (inv_le_one_of_one_le₀ hρ) two_ne_zero
  rw [h12, h13, h14]
  have e1 : 0 ≤ ι * (10 * Q * κ * C ^ 4 * K ^ 2) := by positivity
  have e2 : 0 ≤ ι ^ 2 * (Q ^ 2 * S ^ 2) := by positivity
  have e3 : 0 ≤ ι * (4 * (Q * T)) := by positivity
  have e4 : 0 ≤ ι * (4 * (Q * S) + 4 * (Q * T) + K * (Q * S)) := by positivity
  have e5 : ι * (8 * (Q * T) + 4 * (Q * S) + K * (Q * S)) =
      ι * (4 * (Q * T)) + ι * (4 * (Q * S) + 4 * (Q * T) + K * (Q * S)) := by ring
  rw [e5]
  generalize ι * (10 * Q * κ * C ^ 4 * K ^ 2) = a₁ at e1 ⊢
  generalize ι ^ 2 * (Q ^ 2 * S ^ 2) = a₂ at e2 ⊢
  generalize ι * (4 * (Q * T)) = a₃ at e3 ⊢
  generalize ι * (4 * (Q * S) + 4 * (Q * T) + K * (Q * S)) = a₄ at e4 ⊢
  have e6 := mul_le_mul_of_nonneg_left hr1 e2
  have e7 := mul_le_mul_of_nonneg_right (le_abs_self D₁) hE.le
  have e8 := mul_le_mul_of_nonneg_right (le_abs_self D₂) hE.le
  have e9 := mul_nonneg (abs_nonneg D₁) hE.le
  have e10 := mul_nonneg (abs_nonneg D₁) hr0
  have e11 := mul_nonneg (abs_nonneg D₂) hr0
  have e12 := mul_nonneg e1 hE.le
  have e13 := mul_nonneg e1 hr0
  have e14 := mul_nonneg e2 hE.le
  have e15 := mul_nonneg e2 hr0
  have e16 := mul_nonneg e3 hr0
  have e17 := mul_nonneg e4 hE.le
  linarith

end SeibergWitten.VortexSurface
