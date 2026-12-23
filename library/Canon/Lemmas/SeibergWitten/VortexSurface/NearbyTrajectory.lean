/-
Trajectories near approximate trajectories.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.EndMonopole
import Canon.Lemmas.SeibergWitten.VortexSurface.EndRules
import Canon.Lemmas.SeibergWitten.VortexSurface.NearbySolution

/-!
# Trajectories near approximate trajectories

An approximate solution of the Seiberg-Witten equations on the product of the line with a
three-manifold that is constant for large times is close to a solution, if it satisfies uniform
estimates. First it is corrected at both ends, where it becomes a monopole, and then in between. The
perturbation may change in between, too.

## Main result

* `SeibergWitten.VortexSurface.exists_solution_of_eq_const`: the trajectory.
-/

open Manifold MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open scoped ContDiff Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)

include hu hu0

/-- **Trajectories near approximate trajectories.** The approximate solution is constant for large
times, but need not be a solution there. -/
theorem exists_solution_of_eq_const : ∃ N : ℝ, 1 ≤ N ∧ ∀ τ, 0 < τ → N * τ ≤ 1 → ∃ ρ₀ : ℝ,
    ∀ (ρ : ℝ) (v m w : ℝ → Y → Fin 3 → ℝ) (χ : ℝ → Y → ℝ) (A φ : ℝ → Y → ℍ[ℝ]), ρ₀ ≤ ρ →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ (fun p : ℝ × Y => v p.1 p.2) →
      (∀ t y, v t y ⬝ᵥ v t y = 1) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ (fun p : ℝ × Y => w p.1 p.2) →
      (∀ s ∈ ({-1, 1} : Set ℝ), IsTame he u fun _ => (w (s * ρ ^ τ), 0)) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2) →
      (∀ s ∈ ({-1, 1} : Set ℝ), ∀ t, ρ ^ τ ≤ t → w (s * t) = w (s * ρ ^ τ) ∧
        v (s * t) = v (s * ρ ^ τ) ∧ m (s * t) = m (s * ρ ^ τ) ∧ χ (s * t) = χ (s * ρ ^ τ) ∧
        A (s * t) = A (s * ρ ^ τ) ∧ φ (s * t) = φ (s * ρ ^ τ)) →
      IsUniformlyOnto he u v m τ ρ χ A φ →
      (∀ t y, ‖A t y‖ ≤ ρ ^ (1 + τ) ∧ ‖φ t y‖ ≤ ρ ^ (1 + τ) ∧
        ‖pathError he u w A φ t y‖ ≤ ρ ^ (1 + τ)) →
      (∀ s, windowMean e (pathError he u w A φ) s ≤ ρ ^ (τ - 1)) →
      ∃ (V : ℝ → Y → SpinorPair) (x : ℝ → MonopoleFloer.Field Y),
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ (fun p : ℝ × Y => V p.1 p.2) ∧
        (∀ l, ∃ B, ∀ t p, ‖pathDerivs e V l t p‖ ≤ B) ∧
        (∀ t p, pathError he u w (fun t p => A t p - 2 * star (V t p).fst)
          (fun t p => φ t p + (V t p).snd) t p = 0) ∧
        (∀ s, windowMean e V s ≤ ρ ^ (N * τ - 1)) ∧ (∀ t p, ‖V t p‖ ≤ ρ ^ (1 / 2 + N * τ)) ∧
        IsSlowlySmall he u v m (N * τ) ρ χ V ∧ ∀ s ∈ ({-1, 1} : Set ℝ),
          FurtherProofs.MonopoleKnot.IsMonopole he u (fun _ => (w (s * ρ ^ τ), 0)) (x s) ∧
          MonopoleFloer.IsNondegenerate he u (fun _ => (w (s * ρ ^ τ), 0)) (blowUp e (x s)) ∧
          HasEnd e (fun p => imQ ((x s).1 p))
            (fun t p => A (s * t) p - 2 * star (V (s * t) p).fst) ∧
          HasEnd e (x s).2 fun t p => φ (s * t) p + (V (s * t) p).snd := by
  have hn := contMDiff_direction he u hu hu0
  have hn1 (y : Y) := dotProduct_direction_self he u (hu0 y)
  obtain ⟨N, hN, H⟩ := exists_endVariation (he := he) hu hu0
  obtain ⟨M, hM, K⟩ := exists_solution_of_isUniformlyOnto (he := he) hu hu0
  refine ⟨4 * (M * N), by nlinarith, fun τ hτ hNτ => ?_⟩
  have hMN : N * τ ≤ M * (N * τ) := le_mul_of_one_le_left (by positivity) hM
  have hNτ' : τ ≤ N * τ := le_mul_of_one_le_left hτ.le hN
  obtain ⟨ρ₁, H⟩ := H τ hτ (by linarith)
  obtain ⟨ρ₂, K⟩ := K (N * τ) (by positivity) (by linarith)
  obtain ⟨ρ₃, L⟩ := exists_norm_le_of_windowFour_le he hn hn1 (τ := M * (N * τ)) (by positivity)
    (by linarith)
  refine ⟨max (max ρ₁ ρ₂) (max ρ₃ (2 ^ (1 / τ))), ?_⟩
  intro ρ v m w χ A φ hρ hv hv1 hw ht hA hφ hend h hAφ hE
  obtain ⟨W, x, A', φ', hW, hA', hφ', hx, hK, hEm, hA'φ', hWm, hWn, hWs⟩ :=
    H ρ v m w χ A φ (((le_max_left _ _).trans (le_max_left _ _)).trans hρ) hv hv1 hw ht hA hφ hend h
      hAφ hE
  have hρ2 : 2 ^ (1 / τ) ≤ ρ := ((le_max_right _ _).trans (le_max_right _ _)).trans hρ
  have hρ1 : 1 ≤ ρ := (Real.one_le_rpow one_le_two (by positivity)).trans hρ2
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  have hρτ : 2 ≤ ρ ^ τ := by
    have h1 := Real.rpow_le_rpow (by positivity) hρ2 hτ.le
    rwa [← Real.rpow_mul (by norm_num), one_div_mul_cancel hτ.ne', Real.rpow_one] at h1
  have key {a c d : ℝ} (hac : a ≤ c) (hd : c + τ ≤ d) : ρ ^ a + ρ ^ c ≤ ρ ^ d := by
    have h1 := mul_le_mul_of_nonneg_right hρτ (Real.rpow_nonneg hρ0.le c)
    rw [← Real.rpow_add hρ0] at h1
    linarith [Real.rpow_le_rpow_of_exponent_le hρ1 hac,
      Real.rpow_le_rpow_of_exponent_le hρ1 (show τ + c ≤ d by linarith)]
  have hA1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A' p.1 p.2 := by
    rw [hA']
    exact contMDiff_sub_two_mul_star_fst hA hW
  have hφ1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ' p.1 p.2 := by
    rw [hφ']
    exact contMDiff_add_snd hφ hW
  have h1s : (1 : ℝ) ∈ ({-1, 1} : Set ℝ) := by simp
  have h2s : (-1 : ℝ) ∈ ({-1, 1} : Set ℝ) := by simp
  have h0 : ∃ δ > 0, ∀ l, ∃ B : ℝ, ∀ t y, ‖pathDerivs e (fun _ _ => (0 : ℝ)) l t y‖ ≤
      B * Real.exp (-(δ * |t|)) := ⟨1, one_pos, fun l => ⟨0, fun t y => by simp [pathDerivs_zero]⟩⟩
  have hA2 := fun s hs t ht => ((hx s hs).2.2 t ht).2.1
  have hφ2 := fun s hs t ht => ((hx s hs).2.2 t ht).2.2
  have hA3 := hasEnd_add_of_eq (z := fun s y => imQ ((x s).1 y)) he hA1 contMDiff_const hA2 h0 0
  have hφ3 := hasEnd_add_of_eq (z := fun s => (x s).2) he hφ1 contMDiff_const hφ2 h0 0
  simp only [zero_apply, add_zero] at hA3 hφ3
  have hp (b : Y → Fin 3 → ℝ) : perturbation b 0 1 = fun _ => (b, 0) := by
    funext z
    simp [perturbation]
  obtain ⟨V, hV, hVd, hVe, hVm, hVs⟩ := K ρ 1 1 (ρ ^ τ) (w (-1 * ρ ^ τ)) (w (1 * ρ ^ τ)) 0 0 v m w χ
    A' φ' (x (-1)) (x 1) (((le_max_right _ _).trans (le_max_left _ _)).trans hρ) hv hv1 hw
    (fun t p ht => by
      have h1 := (hend _ h2s (-t) (by linarith)).1
      rw [neg_one_mul, neg_neg] at h1
      simp [h1])
    (fun t p ht => by
      have h1 := (hend _ h1s t ht).1
      rw [one_mul] at h1
      simp [h1])
    (by rw [hp]; exact ht _ h2s) (by rw [hp]; exact ht _ h1s) (by rw [hp]; exact (hx _ h2s).1)
    (by rw [hp]; exact (hx _ h1s).1) (by rw [hp]; exact (hx _ h2s).2.1)
    (by rw [hp]; exact (hx _ h1s).2.1) hA1 hφ1 hA3.2 hφ3.2 hA3.1 hφ3.1 hK hEm
  have hVb (l : List (Fin 4)) : ∃ B, ∀ t p, ‖pathDerivs e V l t p‖ ≤ B :=
    exists_norm_le_of_decay hVd
  have hmono : ρ ^ (1 + N * τ) ≤ ρ ^ (1 + M * (N * τ)) :=
    Real.rpow_le_rpow_of_exponent_le hρ1 (by linarith)
  have hVn := L ρ w A' φ' V (((le_max_left _ _).trans (le_max_right _ _)).trans hρ) hV (hVb [])
    (fun t y => ⟨(hA'φ' t y).1.trans hmono, (hA'φ' t y).2.1.trans hmono,
      (hA'φ' t y).2.2.trans hmono⟩) hVe fun s => (hVs s).1
  have hA4 (t : ℝ) (y : Y) :
      A t y - 2 * star (W t y + V t y).fst = A' t y - 2 * star (V t y).fst := by
    rw [hA', WithLp.add_fst, star_add, mul_add, sub_add_eq_sub_sub]
  have hφ4 (t : ℝ) (y : Y) : φ t y + (W t y + V t y).snd = φ' t y + (V t y).snd := by
    rw [hφ', WithLp.add_snd, add_assoc]
  let L' : SpinorPair →L[ℝ] ℍ[ℝ] := (-2 : ℝ) • starQuaternionCLM ∘L WithLp.fstL 2 ℝ ℍ[ℝ] ℍ[ℝ]
  have hL' (X : SpinorPair) : L' X = -(2 * star X.fst) := by
    change (-2 : ℝ) • star X.fst = _
    rw [neg_smul, two_smul, two_mul]
  have hA5 := hasEnd_add_of_eq (z := fun s y => imQ ((x s).1 y)) he hA1 hV hA2 hVd L'
  have hφ5 := hasEnd_add_of_eq (z := fun s => (x s).2) he hφ1 hV hφ2 hVd
    (WithLp.sndL 2 ℝ ℍ[ℝ] ℍ[ℝ])
  simp only [hL', ← sub_eq_add_neg] at hA5
  refine ⟨fun t y => W t y + V t y, x, hW.add hV, fun l => ?_, fun t p => ?_, fun s => ?_,
    fun t p => ?_, ?_, fun s hs => ⟨(hx s hs).1, (hx s hs).2.1, ?_⟩⟩
  · obtain ⟨B₁, h₁⟩ := exists_norm_pathDerivs_le he hW (R := ρ ^ τ + 1) (fun s hs t ht y => by
      rw [((hx s hs).2.2 t ht).1]) l
    obtain ⟨B₂, h₂⟩ := hVb l
    refine ⟨B₁ + B₂, fun t p => ?_⟩
    rw [pathDerivs_add he hW hV]
    exact (norm_add_le _ _).trans (add_le_add (h₁ t p) (h₂ t p))
  · simp only [hA4, hφ4]
    refine (pathError_add hu hu0 hA1 hφ1 hV w t p (hVe t p).symm).trans ?_
    simp [Prod.mk_zero_zero]
  · obtain ⟨δ, hδ, h⟩ := hVd
    obtain ⟨B, hB⟩ := h []
    have h1 := windowMean_le_add he (h := fun t y => W t y + V t y) hW.continuous hV.continuous
      (hW.add hV).continuous zero_le_one zero_le_one
      (fun t y => by rw [one_mul, one_mul]; exact norm_add_le _ _) s
    have h2 := key (show N * τ - 1 ≤ M * (N * τ) - 1 by linarith)
      (show M * (N * τ) - 1 + τ ≤ 4 * (M * N) * τ - 1 by linarith)
    linarith [hWm s, windowMean_le_pathMean (integrable_norm_sq_of_decay he hV.continuous hδ hB) s]
  · have h2 := key (show 1 / 2 + N * τ ≤ 1 / 2 + 3 * (M * (N * τ)) by linarith)
      (show 1 / 2 + 3 * (M * (N * τ)) + τ ≤ 1 / 2 + 4 * (M * N) * τ by linarith)
    linarith [norm_add_le (W t p) (V t p), hWn t p, hVn t p]
  · refine IsSlowlySmall.add hn.continuous hv.continuous hK.continuous_plane hK.continuous_cutoff
      hρ0 (hρτ.trans (Real.rpow_le_rpow_of_exponent_le hρ1 ?_)) hW.continuous hV.continuous
      (hWs.mono hMN hρ1) hVs
    linarith
  · simp only [hA4, hφ4]
    rcases hs with rfl | rfl
    · simp only [neg_one_mul]
      exact ⟨hA5.2, hφ5.2⟩
    · simp only [one_mul]
      exact ⟨hA5.1, hφ5.1⟩

end SeibergWitten.VortexSurface
