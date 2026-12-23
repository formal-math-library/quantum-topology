/-
Multiples of fields that change slowly along planes.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.FieldStrength
import Canon.Lemmas.SeibergWitten.VortexSurface.SlowMono

/-!
# Multiples of slow fields

Let a field change slowly along planes. If its spinor is multiplied by a function and a one-form is
added to its connection, both with bounded derivatives, the field changes slowly along the same
planes.

## Main results

* `SeibergWitten.VortexSurface.IsSlowAlong.exists_add_smul`: the field changes slowly.
* `SeibergWitten.VortexSurface.exists_norm_spinorDeriv_add_smul_le`: its derivatives.
* `SeibergWitten.VortexSurface.HasMass.smul`: its mass.
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {Q : ℝ → Y → ℍ[ℝ]} {c : ℝ → Y → ℝ}

/-- **Multiples of a slow field** change slowly along the same planes. -/
theorem IsSlowAlong.exists_add_smul [CompactSpace Y]
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
    (hQ : HasBoundedDerivs e Q) (hc : HasBoundedDerivs e c) (K : ℝ) : ∃ C : ℝ,
    ∀ {m : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)} {ρ : ℝ} {A φ : ℝ → Y → ℍ[ℝ]}, 1 ≤ ρ →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2) →
      IsSlowAlong he u v m Ω K ρ A φ →
        IsSlowAlong he u v m Ω C ρ (fun t y => A t y + Q t y) (fun t y => c t y • φ t y) := by
  obtain ⟨L₁, hL₁⟩ := hQ.exists_norm_le []
  obtain ⟨L₂, -, hL₂⟩ := exists_norm_pathDeriv_le_of_forall hQ.exists_norm_le
  obtain ⟨L₃, hL₃⟩ := hc.exists_norm_le []
  obtain ⟨L₄, -, hL₄⟩ := exists_norm_pathDeriv_le_of_forall hc.exists_norm_le
  obtain ⟨L₅, hL₅⟩ := (hasBoundedDerivs_pathCurvature (he := he) hn hQ).exists_norm_le []
  obtain ⟨L₆, hL₆⟩ := (hasBoundedDerivs_pathCurvature (he := he) (P := 0) hn
    (hasBoundedDerivs_const he contMDiff_const)).exists_norm_le []
  simp only [pathDerivs] at hL₁ hL₃ hL₅ hL₆
  obtain ⟨L, hL⟩ := Finset.exists_le ({1, L₁, L₂, L₃, 4 * L₄, L₅ + L₆} : Finset ℝ)
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at hL
  obtain ⟨a0, a1, a2, a3, a4, a5⟩ := hL
  have hL0 : 0 < L := zero_lt_one.trans_le a0
  obtain ⟨M, hKM, hM⟩ : ∃ M, K ≤ M ∧ 0 ≤ M := ⟨max K 0, le_max_left _ _, le_max_right _ _⟩
  have b1 : M + L ≤ 3 * L ^ 2 * M + L := by nlinarith [one_le_pow₀ a0 (n := 2)]
  have b2 : 2 * L * M ≤ 3 * L ^ 2 * M + L := by nlinarith [mul_le_mul_of_nonneg_right a0 hL0.le]
  refine ⟨3 * L ^ 2 * M + L, fun {m Ω ρ A φ} hρ hA hφ h => ?_⟩
  have hρ0 : 0 < ρ := zero_lt_one.trans_le hρ
  replace h := h.mono subset_rfl hKM hρ0.le
  obtain ⟨C, hC⟩ : ∃ C, C = 3 * L ^ 2 * M + L := ⟨_, rfl⟩
  rw [← hC] at b1 b2 ⊢
  have b3 : M ≤ C := by linarith
  have b4 : L * M ≤ C := by nlinarith
  have hn2 (y : Y) := norm_imQ (hn1 y)
  -- derivatives
  have dA (t : ℝ) (y : Y) := hA.mdifferentiableAt (x := (t, y)) (by simp)
  have dφ (t : ℝ) (y : Y) := hφ.mdifferentiableAt (x := (t, y)) (by simp)
  have dQ (t : ℝ) (y : Y) := hQ.contMDiff.mdifferentiableAt (x := (t, y)) (by simp)
  have dc (t : ℝ) (y : Y) := hc.contMDiff.mdifferentiableAt (x := (t, y)) (by simp)
  have c1 (t : ℝ) (y : Y) : |c t y| ≤ L := (hL₃ t y).trans a3
  have c2 (t : ℝ) (y : Y) : ‖Q t y‖ ≤ L := (hL₁ t y).trans a1
  have c3 (t : ℝ) (y : Y) (h : ℍ[ℝ]) : ‖pathDeriv e Q t y h‖ ≤ L * ‖h‖ :=
    (hL₂ t y h).trans (mul_le_mul_of_nonneg_right a2 (norm_nonneg h))
  have c4 (t : ℝ) (y : Y) (h : ℍ[ℝ]) : |pathDeriv e c t y h| ≤ L * ‖h‖ := (hL₄ t y h).trans
    (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg h))
  have c5 (t : ℝ) (y : Y) : ‖pathGradient e c t y‖ ≤ L := by
    refine (norm_sum_le_of_le _ (n := fun _ => L₄) fun k _ => ?_).trans (by simpa using a4)
    simpa [norm_smul, norm_unit] using hL₄ t y (unit k)
  have b5 : M * ρ + L ≤ C * ρ := by nlinarith
  have b6 : L * (M * ρ) ≤ C * ρ := by nlinarith
  have b7 : L * (M * ρ) + L * (M * ρ) ≤ C * ρ := by nlinarith
  refine ⟨h.dotProduct_plane, fun t y i j hp => ?_, fun t y hp => ?_, fun t y q hp hq => ?_,
    fun t y i hp => ?_, fun t y hp => ?_, fun t y hp => ?_⟩
  · exact (h.norm_plane_le t y i j hp).imp b3.trans' (mul_le_mul_of_nonneg_right b3 hρ0.le).trans'
  · obtain ⟨h1, h2⟩ := h.norm_le t y hp
    refine ⟨(norm_add_le_of_le h1 (c2 t y)).trans b5, ?_⟩
    rw [norm_smul]
    exact (mul_le_mul (c1 t y) h2 (norm_nonneg _) hL0.le).trans b6
  · obtain ⟨h1, h2, h3, h4⟩ := h.along_le t y q hp hq
    have h5 := (h.norm_le t y hp).2
    have h0 := norm_nonneg q
    refine ⟨?_, ?_, ?_, fun i => ?_⟩
    · rw [inner_add_left]
      have h6 := (abs_real_inner_le_norm (Q t y) q).trans (mul_le_mul_of_nonneg_right (c2 t y) h0)
      refine (abs_add_le _ _).trans ((add_le_add h1 h6).trans ?_)
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right b1 h0
    · rw [pathDeriv_add (dA t y) (dQ t y)]
      refine (norm_add_le_of_le h2 (c3 t y q)).trans ?_
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right b5 h0
    · rw [pathDeriv_smul (dc t y) (dφ t y)]
      have h6 := mul_le_mul (c4 t y q) h5 (norm_nonneg _) (by positivity)
      have h7 := mul_le_mul (c1 t y) h3 (norm_nonneg _) hL0.le
      refine (norm_add_le_of_le ((norm_smul_le _ _).trans h6)
        ((norm_smul_le _ _).trans h7)).trans ?_
      refine (mul_le_mul_of_nonneg_right b7 h0).trans_eq' (by ring)
    · rw [pathDeriv_add (dA t y) (dQ t y), inner_add_left]
      have h6 := (abs_real_inner_le_norm (pathDeriv e Q t y (unit i)) q).trans
        (mul_le_mul_of_nonneg_right ((c3 t y (unit i)).trans_eq (by rw [norm_unit, mul_one])) h0)
      refine (abs_add_le _ _).trans ((add_le_add (h4 i) h6).trans ?_)
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right b5 h0
  · obtain ⟨h1, h2⟩ := h.norm_betaPart_le t y i hp
    have h3 (s : ℝ) (z : Y) : betaPart (v s z) (direction he u z) (c s z • φ s z) =
        c s z • betaPart (v s z) (direction he u z) (φ s z) := by
      simp only [betaPart, mul_smul_comm, smul_mul_assoc]
      module
    have h4 : IsSmoothFunctionFamily fun s z => betaPart (v s z) (direction he u z) (φ s z) := by
      have h5 : IsSmoothFunctionFamily fun s z => imQ (v s z) * φ s z * imQ (direction he u z) :=
        isSmoothFunctionFamily_bilin (.mul ℝ ℍ[ℝ]) (isSmoothFunctionFamily_bilin (.mul ℝ ℍ[ℝ])
          (IsSmoothFunctionFamily.clm_comp (u := v) hv imQCLM) hφ)
            (IsSmoothFunctionFamily.clm_comp (u := fun _ => direction he u)
              (hn.comp contMDiff_snd) imQCLM)
      exact (IsSmoothFunctionFamily.add hφ h5).const_smul (1 / 2)
    simp only [h3]
    refine ⟨?_, ?_⟩
    · rw [norm_smul]
      exact (mul_le_mul (c1 t y) h1 (norm_nonneg _) hL0.le).trans b4
    · rw [pathDeriv_smul (dc t y) (h4.mdifferentiableAt (by simp))]
      have h6 := mul_le_mul ((c4 t y (unit i)).trans_eq (by rw [norm_unit, mul_one])) h1
        (norm_nonneg _) hL0.le
      have h7 := mul_le_mul (c1 t y) h2 (norm_nonneg _) hL0.le
      refine (norm_add_le_of_le ((norm_smul_le _ _).trans h6)
        ((norm_smul_le _ _).trans h7)).trans ?_
      nlinarith
  · have h1 := (h.norm_le t y hp).2
    have h2 := h.norm_pathDirac_le t y hp
    rw [pathDirac_eq_sub A, add_sub_cancel_left, pathDirac_smul (dc t y) (dφ t y)]
    have h3 : ‖star (pathGradient e c t y) * φ t y‖ ≤ L * (M * ρ) := by
      rw [norm_mul, norm_star]
      exact mul_le_mul (c5 t y) h1 (norm_nonneg _) hL0.le
    have h4 : ‖c t y • pathDirac he u A φ t y‖ ≤ L * (M * ρ) := by
      rw [norm_smul]
      exact mul_le_mul (c1 t y) h2 (norm_nonneg _) hL0.le
    have h5 : ‖(1 / 2 : ℝ) • (star (Q t y) * (c t y • φ t y) * imQ (direction he u y))‖ ≤
        1 / 2 * (L * (L * (M * ρ))) := by
      rw [norm_smul, norm_mul, norm_mul, norm_star, norm_smul, hn2, mul_one,
        Real.norm_of_nonneg one_half_pos.le]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (c2 t y) (mul_le_mul (c1 t y) h1 (norm_nonneg _)
        hL0.le) (by positivity) hL0.le) one_half_pos.le
    refine (norm_sub_le_of_le (norm_add_le_of_le h3 h4) h5).trans ?_
    rw [hC]
    have h6 : L * (M * ρ) ≤ L * (L * (M * ρ)) := le_mul_of_one_le_left (by positivity) a0
    nlinarith
  · obtain ⟨q, hq, h1⟩ := h.exists_pathCurvature_le t y hp
    refine ⟨q, hq, ?_⟩
    rw [pathCurvature_add (dA t y) (dQ t y)]
    have h2 := norm_add_le_of_le h1 (norm_sub_le_of_le (hL₅ t y) (hL₆ t y))
    refine le_trans (le_of_eq (congrArg _ ?_)) (h2.trans ?_)
    · abel
    · linarith

/-- The covariant derivatives of a multiple. -/
theorem exists_norm_spinorDeriv_add_smul_le
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hQ : HasBoundedDerivs e Q) (hc : HasBoundedDerivs e c) : ∃ C : ℝ,
    ∀ {A φ : ℝ → Y → ℍ[ℝ]} {t : ℝ} {y : Y}, MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ])
        (fun p : ℝ × Y => φ p.1 p.2) (t, y) → ∀ h : ℍ[ℝ],
      ‖spinorDeriv he u (fun t y => A t y + Q t y) (fun t y => c t y • φ t y) t y h‖ ≤
        |c t y| * ‖spinorDeriv he u A φ t y h‖ + C * ‖h‖ * ‖φ t y‖ := by
  obtain ⟨L₁, hL₁⟩ := hQ.exists_norm_le []
  obtain ⟨L₃, hL₃⟩ := hc.exists_norm_le []
  obtain ⟨L₄, -, hL₄⟩ := exists_norm_pathDeriv_le_of_forall hc.exists_norm_le
  refine ⟨L₄ + |L₁| * |L₃|, fun {A φ t y} hφ h => ?_⟩
  have h1 : spinorDeriv he u (fun t y => A t y + Q t y) (fun t y => c t y • φ t y) t y h =
      c t y • spinorDeriv he u A φ t y h + (pathDeriv e c t y h • φ t y -
        (1 / 2 * ⟪Q t y, h⟫ * c t y) • (φ t y * imQ (direction he u y))) := by
    rw [spinorDeriv, pathDeriv_smul (hc.contMDiff.mdifferentiableAt (by simp)) hφ, inner_add_left,
      smul_mul_assoc, spinorDeriv]
    module
  have h2 : |1 / 2 * ⟪Q t y, h⟫ * c t y| ≤ |L₁| * ‖h‖ * |L₃| := by
    have h3 := (abs_real_inner_le_norm (Q t y) h).trans (mul_le_mul_of_nonneg_right
      ((hL₁ t y).trans (le_abs_self L₁)) (norm_nonneg h))
    rw [abs_mul, abs_mul, abs_of_pos one_half_pos]
    exact mul_le_mul (by linarith [abs_nonneg ⟪Q t y, h⟫]) ((hL₃ t y).trans (le_abs_self L₃))
      (abs_nonneg _) (by positivity)
  rw [h1]
  refine norm_add_le_of_le (norm_smul_le _ _) ((norm_sub_le_of_le (norm_smul_le _ _)
    (norm_smul_le _ _)).trans ?_)
  rw [norm_mul (φ t y), norm_imQ (hn1 y), mul_one, ← add_mul]
  exact mul_le_mul_of_nonneg_right ((add_le_add (hL₄ t y h) h2).trans_eq (by ring)) (norm_nonneg _)

variable [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]

/-- The mass of a multiple. -/
theorem HasMass.smul {Ω : Set (ℝ × Y)} {K ρ c₀ : ℝ} {φ : ℝ → Y → ℍ[ℝ]} (h : HasMass Ω K ρ φ e)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)
    (hφ : Continuous fun p : ℝ × Y => φ p.1 p.2)
    (hc : Continuous fun p : ℝ × Y => c p.1 p.2) (hc₀ : 0 < c₀) (hcc : ∀ t y, c₀ ≤ |c t y|) :
    HasMass Ω (|K| * (1 + (c₀ ^ 2)⁻¹)) ρ (fun t y => c t y • φ t y) e := by
  intro f hf
  have h1 := (h f hf).trans (mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity))
  have h2 : IsCompactPath fun t y => ‖c t y • φ t y‖ * f t y :=
    hf.isCompactPath.of_eq_zero ((hc.smul hφ).norm.mul hf.1.continuous) fun t y h => by
      rw [h, mul_zero]
  have h3 : pathMean e (fun t y => ‖φ t y‖ * f t y) ≤
      c₀⁻¹ * pathMean e (fun t y => ‖c t y • φ t y‖ * f t y) := by
    refine IsCompactPath.pathMean_le_mul he h2 (by positivity) fun t y => ?_
    rw [norm_mul, norm_mul, norm_norm, norm_norm, norm_smul, ← mul_assoc, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (norm_nonneg _) ?_) (norm_nonneg _)
    rw [inv_mul_eq_div, one_le_div hc₀]
    exact hcc t y
  have h4 := pow_le_pow_left₀ (pathMean_nonneg _) h3 2
  rw [mul_pow, inv_pow] at h4
  have h5 : 0 ≤ (c₀ ^ 2)⁻¹ := by positivity
  have h6 : 0 ≤ ∑ i, pathMean e (fun t y => pathDeriv e f t y (unit i)) ^ 2 := by positivity
  refine h1.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg K)
  nlinarith [sq_nonneg (pathMean e fun t y => ‖c t y • φ t y‖ * f t y)]

end SeibergWitten.VortexSurface
