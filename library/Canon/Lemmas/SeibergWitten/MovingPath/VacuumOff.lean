/-
Exact lines that are nearly as long as the vacuum off a surface are as long as the vacuum there.
-/
import Canon.Lemmas.SeibergWitten.MovingPath.LimitLine
import Canon.Lemmas.SeibergWitten.MovingPath.LineVacuum

/-!
# The vacuum off a surface

A solution of the Seiberg-Witten equations on the product with a line, for a large moving
perturbation, is as long as the vacuum off the zeros of a section with bounded derivatives, if it is
nearly as long there. Where the perturbation is small nothing is claimed.

## Main result

* `SeibergWitten.MovingPath.exists_isVacuumOff`
-/

open Manifold MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField
open SeibergWitten.VortexSurface (HasBoundedDerivs IsVacuumOff)
open scoped ContDiff Quaternion

noncomputable section

namespace SeibergWitten.MovingPath

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

/-- **Exact lines are near the vacuum** where the section `s` is not small, if they are nearly as
long as the vacuum there. -/
theorem exists_isVacuumOff (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) {s : ℝ → Y → ℍ[ℝ]}
    (hs : HasBoundedDerivs e s) (D E : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∃ c r₀ : ℝ, 0 < c ∧
      ∀ (F : ℝ → Y → Fin 3 → ℝ) (r : ℝ) (z : ℝ → MonopoleFloer.Field Y), r₀ ≤ r →
        IsSmoothFunctionFamily F → (∀ t y, derivSize e 3 F t y ≤ D) →
        IsSmoothFamily z →
        (∀ t, timeDeriv 1 z t = -gradient he u (fun _ => (r • F t, 0)) (z t)) →
        (∀ S, ∫ t in (-S)..S,
          ∫ y, ‖extendedSection ((0, timeDeriv 1 z t) : Extended Y) y‖ ^ 2 ∂frameVolume e ≤ E * r) →
        (∀ t y, c ≤ ‖s t y‖ → c ≤ √(F t y ⬝ᵥ F t y) →
          3 / 4 * (r * √(F t y ⬝ᵥ F t y)) ≤ ‖(z t).2 y‖ ^ 2) →
        IsVacuumOff (fun t => r • F t) s r δ fun t => (z t).2 := by
  obtain ⟨M, hM⟩ := exists_derivSize_one_le hs
  obtain ⟨D', hD'⟩ := exists_isFieldAt he (half_pos hδ) D
  choose N hN η hη h1 using fun x => exists_nhds_norm_sub_le (V := ℍ[ℝ]) he
    (max M (‖imQCLM‖ * D)) x (by positivity : 0 < δ / 4)
  choose A hA hAN κ hκ h2 using fun x => exists_vacuum_near (he := he) (u := u) hdir hn D' (4 * E)
    (hN x) (hη x)
  obtain ⟨T, -, hT⟩ := isCompact_univ.elim_nhds_subcover A fun x _ => hA x
  refine ⟨δ / 2, 1 + (1 + δ⁻¹) * ∑ x ∈ T, κ x, half_pos hδ,
    fun F r z hr hF hFD hz hflow hE hv t y hy => ?_⟩
  obtain ⟨x, hxT, hyx⟩ : ∃ x ∈ T, y ∈ A x := by simpa using hT (mem_univ y)
  have h3 : κ x ≤ ∑ x ∈ T, κ x :=
    Finset.single_le_sum (fun x _ => zero_le_one.trans (hκ x)) hxT
  have h4 : 1 ≤ κ x := hκ x
  have h5 : 0 ≤ δ⁻¹ * ∑ x ∈ T, κ x := mul_nonneg (inv_pos.2 hδ).le (by linarith)
  have hr0 : 0 < r := by linarith
  have h6 : κ x ≤ δ * r := by
    rw [← inv_mul_le_iff₀ hδ]
    have := mul_le_mul_of_nonneg_left h3 (inv_pos.2 hδ).le
    linarith
  have h7 : √((r • F t y) ⬝ᵥ (r • F t y)) = r * √(F t y ⬝ᵥ F t y) := by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      Real.sqrt_mul (mul_self_nonneg _), Real.sqrt_mul_self hr0.le]
  refine h7.trans_le ?_
  rcases le_total (√(F t y ⬝ᵥ F t y)) δ with hF0 | hF0
  · exact (mul_comm _ _).trans_le ((mul_le_mul_of_nonneg_right hF0 hr0.le).trans
      (le_add_of_nonneg_left (sq_nonneg _)))
  have hnear {f : ℝ → Y → ℍ[ℝ]} (hf : IsSmoothFunctionFamily f)
      (hfM : ∀ t y, derivSize e 1 f t y ≤ max M (‖imQCLM‖ * D)) (hy : δ ≤ ‖f t y‖) (t' : ℝ)
      (ht' : |t' - t| ≤ η x) (q : Y) (hq : q ∈ N x) : δ / 2 ≤ ‖f t' q‖ := by
    have g1 := h1 x f hf hfM t t' ht' q hq
    have g2 := h1 x f hf hfM t t (by simpa using (hη x).le) y (hAN x hyx)
    have g3 := norm_sub_le (f t y - f t x) (f t' q - f t x)
    rw [sub_sub_sub_cancel_right] at g3
    linarith [norm_le_norm_sub_add (f t y) (f t' q)]
  obtain ⟨l, v, h8, h9⟩ := hD' F hF
  have h10 (t' : ℝ) (ht' : |t' - t| ≤ η x) (q : Y) (hq : q ∈ N x) :
      δ / 2 ≤ ‖s t' q‖ ∧ δ / 2 ≤ √(F t' q ⬝ᵥ F t' q) := by
    refine ⟨hnear hs.contMDiff (fun t y => (hM t y).trans (le_max_left _ _)) hy t' ht' q hq, ?_⟩
    rw [← norm_imQ_eq]
    refine hnear (f := fun t y => imQCLM (F t y)) (imQCLM.contMDiff.comp hF) (fun t y => ?_)
      (hF0.trans_eq (norm_imQ_eq _).symm) t' ht' q hq
    exact ((derivSize_clm_le he imQCLM 1 hF t y).trans (mul_le_mul_of_nonneg_left
      ((derivSize_mono (by norm_num) F t y).trans (hFD t y)) (norm_nonneg _))).trans
        (le_max_right _ _)
  have h11 := (h2 x l v r (fun t => ((z t).1, (√r)⁻¹ • (z t).2)) t (by linarith)
    ⟨⟨hz.1, ((√r)⁻¹ • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hz.2⟩, by simp, by simp,
      integral_energy_le he hz hr0 hE⟩ (fun t' ht' q hq => ?_) y hyx).2.1
  · have g1 : r * l t y - ‖(z t).2 y‖ ^ 2 ≤ κ x := by
      rw [← mul_defect l hr0]
      exact (mul_le_mul_of_nonneg_left (le_abs_self _) hr0.le).trans h11
    rw [(h9 t y ((half_le_self hδ.le).trans hF0)).1] at g1
    linarith
  · obtain ⟨g1, g2⟩ := h10 t' ht' q hq
    obtain ⟨g3, g4⟩ := h9 t' q g2
    refine ⟨g4 (hFD t' q), isPathAt_of_timeDeriv_eq hr0 hz hflow (.of_forall fun p => ?_), ?_⟩
    · rw [mul_smul, (h8 _ _).2]
      rfl
    · have g5 := hv t' q g1 g2
      rw [← g3] at g5
      have g6 := mul_defect l hr0 z t' q
      refine le_of_mul_le_mul_left ?_ hr0
      linarith

end SeibergWitten.MovingPath
