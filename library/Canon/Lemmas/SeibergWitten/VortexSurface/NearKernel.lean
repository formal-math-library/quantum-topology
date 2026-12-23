/-
Fields that nearly satisfy the linearised Seiberg-Witten equations on the product.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.ErrorSum
import Canon.Lemmas.SeibergWitten.VortexSurface.PathProducts
import Canon.Lemmas.SeibergWitten.VortexSurface.SlowStability
import Canon.Lemmas.SeibergWitten.VortexSurface.UniformlyOnto
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The kernel of the linearised equations at nearby fields

Near vortices along a surface the linearised Seiberg-Witten equations are onto, with uniform
estimates that persist under small variations. So a field that is nearly orthogonal to the values of
the formal adjoint is near the kernel of the equations at every nearby connection and spinor.

## Main result

* `SeibergWitten.VortexSurface.exists_isTestField_near`: fields near the kernel.
-/

open Manifold MeasureTheory FurtherProofs.MonopoleKnot
open scoped ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {A φ : ℝ → Y → ℍ[ℝ]}

/-- The linearised equations of a difference. -/
private theorem pathMean_pathHessian_sub {V W : ℝ → Y → SpinorPair} (hV : IsTestField Set.univ V)
    (hW : IsTestField Set.univ W) :
    pathMean e (pathHessian he u 1 A φ fun t y => V t y - W t y) =
      pathMean e fun t y => pathHessian he u 1 A φ W t y - pathHessian he u 1 A φ V t y := by
  refine congrArg Real.sqrt (integral_congr_ae (.of_forall fun p => ?_))
  exact congrArg (‖·‖ ^ 2) (pathHessian_sub (hV.1.mdifferentiableAt (by simp))
    (hW.1.mdifferentiableAt (by simp))) |>.trans (congrArg (· ^ 2) (norm_sub_rev _ _))

/-- Fields after a bounded variation are bounded. -/
theorem norm_sub_two_mul_star_fst_le {a b : ℍ[ℝ]} {V : SpinorPair} {K : ℝ}
    (h : ‖a‖ ≤ K ∧ ‖b‖ ≤ K ∧ ‖V‖ ≤ K) :
    ‖a - 2 * star V.fst‖ ≤ 3 * K ∧ ‖b + V.snd‖ ≤ 3 * K := by
  obtain ⟨h1, h2, h3⟩ := h
  have h4 := norm_nonneg a
  constructor
  · have h5 := norm_add_le (star V.fst) (star V.fst)
    rw [← two_mul, norm_star] at h5
    linarith [norm_sub_le a (2 * star V.fst), WithLp.norm_fst_le _ V]
  · linarith [norm_add_le b V.snd, WithLp.norm_snd_le _ V]

variable [CompactSpace Y]
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)

include hu hu0

variable {τ ρ : ℝ} {v m : ℝ → Y → Fin 3 → ℝ} {χ : ℝ → Y → ℝ} {V : ℝ → Y → SpinorPair}
  (hv : Continuous fun p : ℝ × Y => v p.1 p.2) (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1)
  (hV : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ fun p : ℝ × Y => V p.1 p.2)
  (h : IsUniformlyOnto he u v m τ ρ χ A φ) (hVs : IsSlowlySmall he u v m τ ρ χ V)

include hv hv1 hV h hVs

/-- The change of the linearised equations under a slowly small variation. -/
private theorem pathMean_shiftTerm_le {k : ℝ → Y → SpinorPair} (hk : IsTestField Set.univ k) :
    pathMean e (fun t y => shiftTerm (direction he u y) (V t y) (k t y)) ≤
      4 * ρ ^ (τ - 1 / 2) * pathFour e k ∧
    pathMean e (fun t y => χ t y • slowValue (v t y) (m t y) (direction he u y)
      (shiftTerm (direction he u y) (V t y) (k t y))) ≤
        4 * (ρ ^ (τ - 1 / 2) * pathFour e (fastVariation he u v m χ k) +
          ρ ^ (τ - 1) * pathFour e k) := by
  have hn := (contMDiff_direction he u hu hu0).continuous
  have hn1 (y : Y) := dotProduct_direction_self he u (hu0 y)
  have hf {W : ℝ → Y → SpinorPair} (hW : Continuous fun p : ℝ × Y => W p.1 p.2) :
      Continuous fun p : ℝ × Y => fastVariation he u v m χ W p.1 p.2 :=
    continuous_fastMap hv h.continuous_plane h.continuous_cutoff hn hW
  refine ⟨hk.isCompactPath.pathMean_le_of_windowFour_le he hV.continuous (by norm_num)
    (fun s => (hVs s).1) fun t y => norm_shiftTerm_le (hn1 y) _ _, ?_⟩
  refine pathMean_slowValue_le_mul (he := he) hV.continuous (hf hV.continuous) hk.isCompactPath
    (hk.isCompactPath.of_eq_zero (hf hk.1.continuous) fun t y h0 =>
      (congrArg (fastMap he u v m χ t y) h0).trans (map_zero _)) (by norm_num : (0 : ℝ) ≤ 4)
    (fun s => (hVs s).1) (fun s => (hVs s).2) fun t y => ?_
  have h1 := norm_smul_slowValue_pathQuadratic_le (hv1 t y) (h.dotProduct_plane_le t y) (hn1 y)
    (V t y) (k t y) (h.cutoff_mem t y)
  rw [slowValue_shiftTerm (hv1 t y), smul_comm, norm_smul, Real.norm_of_nonneg zero_le_two]
  exact (mul_le_mul_of_nonneg_left h1 zero_le_two).trans_eq (by rw [← mul_assoc]; norm_num; rfl)

/-- **Fields near the kernel**: a field that is nearly orthogonal to the values of the adjoint
equations is near a solution of the linearised equations at a nearby field, up to small errors. -/
theorem exists_isTestField_near [T2Space Y] {τ' B ε K : ℝ} {A' φ' : ℝ → Y → ℍ[ℝ]}
    {F : ℝ → Y → SpinorPair} (hρ : 1 ≤ ρ) (hτ : 0 ≤ τ)
    (hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A p.1 p.2)
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ p.1 p.2)
    (hK : ∀ t y, ‖A t y‖ ≤ K ∧ ‖φ t y‖ ≤ K ∧ ‖V t y‖ ≤ K)
    (hA' : A' = fun t y => A t y - 2 * star (V t y).fst) (hφ' : φ' = fun t y => φ t y + (V t y).snd)
    (h' : IsUniformlyOnto he u v m τ' ρ χ A' φ') (hF : IsTestField Set.univ F) (hB : 0 ≤ B)
    (hFB : ∀ U : ℝ → Y → SpinorPair, IsTestField Set.univ U →
      |∫ p : ℝ × Y, ⟪F p.1 p.2, pathHessian he u (-1) A φ U p.1 p.2⟫
        ∂(volume.prod (frameVolume e))| ≤ B * pathMean e (pathHessian he u (-1) A φ U))
    (hε : 0 < ε) : ∃ k, IsTestField Set.univ k ∧ pathMean e (fun t y => F t y - k t y) ≤
      B + 12 * ρ ^ (τ' + 2 * τ - 1 / 4) * (pathMean e F + B) + ε ∧
        pathMean e (pathHessian he u 1 A' φ' k) ≤ ε := by
  have hA1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A' p.1 p.2 :=
    hA' ▸ contMDiff_sub_two_mul_star_fst hA hV
  have hφ1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ' p.1 p.2 :=
    hφ' ▸ contMDiff_add_snd hφ hV
  have hn := (contMDiff_direction he u hu hu0).continuous
  have hn1 (y : Y) := dotProduct_direction_self he u (hu0 y)
  have hρ0 : 0 < ρ := zero_lt_one.trans_le hρ
  set η := 12 * ρ ^ (τ' + 2 * τ - 1 / 4) with hη
  have hη0 : 0 ≤ η := by positivity
  set z := ρ ^ τ' with hz
  have hz0 : 0 < z := by positivity
  set δ := ε / (2 + 2 * z + 2 * η) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ * (2 + 2 * z + 2 * η) = ε := div_mul_cancel₀ _ (by positivity)
  -- a solution at the first field
  obtain ⟨w, hw, hw1, hw2⟩ := exists_isTestField_of_forall_le (he := he) hu hu0 hA hφ
    (fun t y => ⟨(hK t y).1, (hK t y).2.1⟩) (hF.pathHessian (he := he) hu hu0 hA hφ 1) hB
    (fun U hU => by
      rw [integral_inner_pathHessian hu hu0 hA hφ hF hU]
      exact hFB U hU) hδ0
  obtain ⟨k, hk⟩ : ∃ k : ℝ → Y → SpinorPair, k = fun t y => F t y - w t y := ⟨_, rfl⟩
  have hk1 : IsTestField Set.univ k := hk ▸ hF.sub hw
  have hk2 : pathMean e (pathHessian he u 1 A φ k) ≤ δ :=
    hk ▸ (pathMean_pathHessian_sub hF hw).trans_le hw2
  have hk3 : pathMean e k ≤ pathMean e F + B + δ := by
    have h1 := hF.isCompactPath.norm_le_add he hw.isCompactPath zero_le_one zero_le_one (h := k)
      fun t y => by simpa [hk] using norm_sub_le (F t y) (w t y)
    linarith [h1.1]
  have hk4 := hk1.isCompactPath
  -- its values at the second field
  obtain ⟨X, hX⟩ : ∃ X, X = pathMean e k + δ := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := hX ▸ add_nonneg (pathMean_nonneg _) hδ0.le
  have h1 : pathFour e k ≤ ρ ^ ((1 + τ) / 2) * X := by
    refine (abs_le_of_sq_le_sq' ((h.pathFour_sq_le k hk1).trans ?_) (by positivity)).2
    have h2 : (ρ ^ ((1 + τ) / 2) * X) ^ 2 = ρ ^ τ * (ρ * X ^ 2) := by
      rw [mul_pow, ← Real.rpow_mul_natCast hρ0.le, ← mul_assoc]
      nth_rw 3 [← Real.rpow_one ρ]
      rw [← Real.rpow_add hρ0]
      congr 2
      push_cast
      ring
    rw [h2]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h3 := pathMean_nonneg (e := e) k
    have h4 := pathMean_nonneg (e := e) (pathHessian he u 1 A φ k)
    calc ρ * pathMean e k * (pathMean e k + pathMean e (pathHessian he u 1 A φ k)) +
          pathMean e (pathHessian he u 1 A φ k) ^ 2
        ≤ ρ * pathMean e k * (pathMean e k + δ) + ρ * δ ^ 2 := by
          refine add_le_add (by gcongr) ?_
          exact (pow_le_pow_left₀ h4 hk2 2).trans (le_mul_of_one_le_left (sq_nonneg δ) hρ)
      _ ≤ ρ * X ^ 2 := by
          rw [hX]
          nlinarith [mul_nonneg (mul_nonneg hρ0.le h3) hδ0.le]
  have h2 : pathFour e (fastVariation he u v m χ k) ≤ ρ ^ τ * X :=
    (h.pathFour_fastVariation_le k hk1).trans (by rw [hX]; gcongr)
  obtain ⟨P, hP⟩ : ∃ P : ℝ → Y → SpinorPair, P = fun t y =>
    shiftTerm (direction he u y) (V t y) (k t y) := ⟨_, rfl⟩
  have h3 (t : ℝ) (y : Y) : pathHessian he u 1 A' φ' k t y =
      pathHessian he u 1 A φ k t y + P t y := by
    rw [pathHessian_eq_add A φ A' φ', hA', hφ', hP, sub_sub_cancel_left, add_sub_cancel_left,
      fieldTerm_eq_shiftTerm]
  obtain ⟨h4, h5⟩ := pathMean_shiftTerm_le (he := he) hu hu0 hv hv1 hV h hVs hk1
  rw [← hP] at h4
  have h6 : ρ ^ (-1 / 4 : ℝ) * pathMean e P ≤ 4 * (ρ ^ (2 * τ - 1 / 4) * X) := by
    calc ρ ^ (-1 / 4 : ℝ) * pathMean e P
        ≤ ρ ^ (-1 / 4 : ℝ) * (4 * ρ ^ (τ - 1 / 2) * (ρ ^ ((1 + τ) / 2) * X)) := by
          refine mul_le_mul_of_nonneg_left (h4.trans ?_) (by positivity)
          gcongr
      _ = 4 * (ρ ^ (3 / 2 * τ - 1 / 4) * X) := by
          rw [show 3 / 2 * τ - 1 / 4 = -1 / 4 + (τ - 1 / 2) + (1 + τ) / 2 by ring,
            Real.rpow_add hρ0, Real.rpow_add hρ0]
          ring
      _ ≤ 4 * (ρ ^ (2 * τ - 1 / 4) * X) := by
          gcongr
          norm_num
  have h7 : (pathMean e fun t y => χ t y • slowValue (v t y) (m t y) (direction he u y) (P t y)) ≤
      8 * (ρ ^ (2 * τ - 1 / 4) * X) := by
    calc _ ≤ 4 * (ρ ^ (τ - 1 / 2) * pathFour e (fastVariation he u v m χ k) +
            ρ ^ (τ - 1) * pathFour e k) := by simpa only [hP] using h5
      _ ≤ 4 * (ρ ^ (τ - 1 / 2) * (ρ ^ τ * X) + ρ ^ (τ - 1) * (ρ ^ ((1 + τ) / 2) * X)) := by
          gcongr
      _ = 4 * ((ρ ^ (2 * τ - 1 / 2) + ρ ^ (3 / 2 * τ - 1 / 2)) * X) := by
          rw [show 3 / 2 * τ - 1 / 2 = (τ - 1) + (1 + τ) / 2 by ring,
            show 2 * τ - 1 / 2 = (τ - 1 / 2) + τ by ring, Real.rpow_add hρ0 (τ - 1),
            Real.rpow_add hρ0 (τ - 1 / 2)]
          ring
      _ ≤ 4 * ((ρ ^ (2 * τ - 1 / 4) + ρ ^ (2 * τ - 1 / 4)) * X) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (add_le_add ?_ ?_) hX0)
            zero_le_four <;> exact Real.rpow_le_rpow_of_exponent_le hρ (by linarith)
      _ = _ := by ring
  -- the equations at the second field
  have hL := hk1.pathHessian (he := he) hu hu0 hA hφ 1
  have hL1 := hk1.pathHessian (he := he) hu hu0 hA1 hφ1 1
  have hPc : IsCompactPath P := by
    rw [show P = fun t y => pathHessian he u 1 A' φ' k t y - pathHessian he u 1 A φ k t y from
      funext₂ fun t y => by rw [h3, add_sub_cancel_left]]
    exact hL1.isCompactPath.sub hL.isCompactPath
  have h8 : (pathMean e fun t y => χ t y • slowValue (v t y) (m t y) (direction he u y)
      (pathHessian he u 1 A' φ' k t y)) +
        ρ ^ (-1 / 4 : ℝ) * pathMean e (pathHessian he u 1 A' φ' k) ≤
      2 * δ + 12 * (ρ ^ (2 * τ - 1 / 4) * X) := by
    have hS : IsCompactPath fun t y =>
        χ t y • slowValue (v t y) (m t y) (direction he u y) (P t y) := by
      have h9 := (hPc.slowPart hv h.continuous_plane hn).2
      exact h9.of_eq_zero (h.continuous_cutoff.smul h9.1) fun t y h0 => by rw [h0, smul_zero]
    have h9 := (hL.isCompactPath.norm_le_add he hS zero_le_one zero_le_one (h := fun t y =>
      χ t y • slowValue (v t y) (m t y) (direction he u y) (pathHessian he u 1 A' φ' k t y))
      fun t y => by
        rw [h3, (isLinearMap_slowValue _ _ _).map_add, smul_add, one_mul, one_mul]
        refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
        have h10 := norm_slowHalf_le (hv1 t y).le (h.dotProduct_plane_le t y) (hn1 y).le (-1)
          (pathHessian he u 1 A φ k t y)
        rw [slowHalf, if_neg (by norm_num)] at h10
        rw [norm_smul, Real.norm_of_nonneg (h.cutoff_mem t y).1]
        exact (mul_le_of_le_one_left (norm_nonneg _) (h.cutoff_mem t y).2).trans h10).1
    have h10 := (hL.isCompactPath.norm_le_add he hPc zero_le_one zero_le_one
      (h := pathHessian he u 1 A' φ' k) fun t y => by
        rw [h3, one_mul, one_mul]
        exact norm_add_le _ _).1
    have h11 : ρ ^ (-1 / 4 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hρ (by norm_num)
    have h12 := mul_le_mul_of_nonneg_left h10 (Real.rpow_nonneg hρ0.le (-1 / 4))
    have h13 := mul_le_mul h11 hk2 (pathMean_nonneg _) zero_le_one
    linarith
  have hK0 (t : ℝ) (y : Y) : ‖A' t y‖ ≤ 3 * K ∧ ‖φ' t y‖ ≤ 3 * K := by
    rw [hA', hφ']
    exact norm_sub_two_mul_star_fst_le (hK t y)
  obtain ⟨w', hw', hw3, hw4⟩ := exists_isTestField_of_forall_le (he := he) hu hu0 hA1 hφ1
    hK0 hL1 (K := z * (2 * δ + 12 * (ρ ^ (2 * τ - 1 / 4) * X))) (by positivity)
    (fun U hU => (h'.abs_inner_le _ U hL1 hU).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h8 hz0.le) (pathMean_nonneg _))) hδ0
  refine ⟨fun t y => k t y - w' t y, hk1.sub hw', ?_, ?_⟩
  · have h9 := hw.isCompactPath.norm_le_add he hw'.isCompactPath zero_le_one zero_le_one
      (h := fun t y => F t y - (k t y - w' t y)) fun t y => by
        rw [show F t y - (k t y - w' t y) = w t y + w' t y by simp only [hk]; abel, one_mul,
          one_mul]
        exact norm_add_le _ _
    have h10 : z * (12 * (ρ ^ (2 * τ - 1 / 4) * X)) = η * X := by
      rw [hη, show τ' + 2 * τ - 1 / 4 = τ' + (2 * τ - 1 / 4) from add_sub_assoc _ _ _, Real.rpow_add
          hρ0]
      ring
    have h11 : η * X ≤ η * (pathMean e F + B + 2 * δ) := by
      gcongr
      linarith
    linarith [h9.1]
  · have h9 : pathMean e (pathHessian he u 1 A' φ' fun t y => k t y - w' t y) ≤ δ :=
      (pathMean_pathHessian_sub hk1 hw').trans_le hw4
    have h10 : 0 ≤ δ * (1 + 2 * z + 2 * η) := by positivity
    linarith

end SeibergWitten.VortexSurface
