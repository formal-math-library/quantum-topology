/-
Chains of unit fields, and maps to the unit quaternions that are homotopic to a constant.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.UnitHomotopies

/-!
# Chains of unit fields

A quaternion with positive real part can be joined with one by a segment that misses zero. So two
unit fields that are never opposite are conjugate by a map to the unit quaternions that is homotopic
to a constant. The same holds for the ends of a homotopy of unit fields that moves only a compact
set.

## Main results

* `SeibergWitten.VortexSurface.exists_isUnitHomotopic_of_chain`
* `SeibergWitten.VortexSurface.exists_isUnitHomotopic_of_continuousOn`
-/

open Manifold Set
open scoped ContDiff Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- **Quaternions with positive real part**, divided by their norms. -/
theorem isUnitHomotopic_of_re_pos {q : M → ℍ[ℝ]} (hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ q)
    (h : ∀ x, 0 < (q x).re) : IsUnitHomotopic fun x => ‖q x‖⁻¹ • q x := by
  set F : ℝ × M → ℍ[ℝ] := fun p =>
    (1 - Real.smoothTransition p.1) • (1 : ℍ[ℝ]) + Real.smoothTransition p.1 • q p.2 with hF
  have h0 (p : ℝ × M) : F p ≠ 0 := fun h1 => by
    have h2 : (1 - Real.smoothTransition p.1) + Real.smoothTransition p.1 * (q p.2).re = 0 := by
      simpa [hF] using congrArg QuaternionAlgebra.re h1
    have h3 := Real.smoothTransition.nonneg p.1
    have h4 := Real.smoothTransition.le_one p.1
    have h5 := h p.2
    rcases h3.eq_or_lt with h6 | h6
    · rw [← h6] at h2
      norm_num at h2
    · nlinarith [mul_pos h6 h5]
  have hσ : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ fun p : ℝ × M => Real.smoothTransition p.1 :=
    Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst
  have hFs : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ F :=
    ((contMDiff_const.sub hσ).smul contMDiff_const).add (hσ.smul (hq.comp contMDiff_snd))
  refine ⟨fun p => ‖F p‖⁻¹ • F p, fun p => ?_, fun p => norm_smul_inv_norm (h0 p), fun x => ?_,
    fun x => ?_⟩
  · have h1 : ContDiffAt ℝ ∞ (fun v : ℍ[ℝ] => ‖v‖⁻¹ • v) (F p) :=
      ((contDiffAt_norm ℝ (h0 p)).inv (norm_ne_zero_iff.2 (h0 p))).smul contDiffAt_id
    exact h1.contMDiffAt.comp p (hFs p)
  · simp [hF]
  · simp [hF]

/-- A turned unit field is a unit field. -/
theorem dotProduct_self_of_imQ_eq {g : M → ℍ[ℝ]} (hg : IsUnitHomotopic g)
    {m n : M → Fin 3 → ℝ} (hm : ∀ x, m x ⬝ᵥ m x = 1)
    (h : ∀ x, imQ (n x) = star (g x) * imQ (m x) * g x) (x : M) : n x ⬝ᵥ n x = 1 := by
  have h1 : n x = conjVec (g x) (m x) := by rw [conjVec, ← h, imVec_imQ]
  rw [h1, conjVec_dotProduct_conjVec, hm, Quaternion.normSq_eq_norm_mul_self, hg.norm_eq]
  norm_num

/-- **A chain of unit fields** without opposite neighbours. -/
theorem exists_isUnitHomotopic_of_chain {k : ℕ} {G : ℕ → M → Fin 3 → ℝ}
    (hG : ∀ i ≤ k, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (G i)) (hG1 : ∀ i ≤ k, ∀ x, G i x ⬝ᵥ G i x = 1)
    (h : ∀ i < k, ∀ x, 0 < 1 + G i x ⬝ᵥ G (i + 1) x) :
    ∃ g, IsUnitHomotopic g ∧ ∀ x, imQ (G k x) = star (g x) * imQ (G 0 x) * g x := by
  induction k with
  | zero => exact ⟨fun _ => 1, ⟨fun _ => 1, contMDiff_const, by simp, by simp, by simp⟩, by simp⟩
  | succ k ih =>
    obtain ⟨g, hg, hg1⟩ := ih (fun i hi => hG i (by omega)) (fun i hi => hG1 i (by omega))
      fun i hi => h i (by omega)
    have h1 : IsUnitHomotopic fun x => ‖1 - imQ (G k x) * imQ (G (k + 1) x)‖⁻¹ •
        (1 - imQ (G k x) * imQ (G (k + 1) x)) := by
      refine isUnitHomotopic_of_re_pos (contMDiff_const.sub (contMDiff_bilin
        (ContinuousLinearMap.mul ℝ ℍ[ℝ]) (imQCLM.contMDiff.comp (hG k (by omega)))
          (imQCLM.contMDiff.comp (hG (k + 1) le_rfl)))) fun x => ?_
      have h2 := h k (by omega) x
      simp only [dotProduct, Fin.sum_univ_three] at h2
      simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
      linarith
    refine ⟨_, hg.mul h1, fun x => ?_⟩
    have h2 := (star_turn_mul_imQ_mul_turn (hG1 k (by omega) x) (hG1 (k + 1) le_rfl x)
      (h k (by omega) x)).2
    have h3 : √(2 * (1 + G k x ⬝ᵥ G (k + 1) x)) = ‖1 - imQ (G k x) * imQ (G (k + 1) x)‖ := by
      rw [← normSq_one_sub_imQ_mul_imQ (hG1 k (by omega) x) (hG1 (k + 1) le_rfl x),
        Quaternion.normSq_eq_norm_mul_self, Real.sqrt_mul_self (norm_nonneg _)]
    rw [h3] at h2
    generalize ‖1 - imQ (G k x) * imQ (G (k + 1) x)‖⁻¹ • (1 - imQ (G k x) * imQ (G (k + 1) x)) = q
      at h2 ⊢
    rw [h2, hg1, star_mul]
    simp only [mul_assoc]

/-- **The ends of a homotopy** of unit fields, which is continuous in coordinates on a compact set
and changes nothing elsewhere. -/
theorem exists_isUnitHomotopic_of_continuousOn {X : Type*} [PseudoMetricSpace X] {C : Set X}
    (hC : IsCompact C) {N : ℝ × X → Fin 3 → ℝ} (hN : ContinuousOn N (Icc 0 1 ×ˢ C))
    {G : ℝ → M → Fin 3 → ℝ} (hG : ∀ s, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (G s))
    (hG1 : ∀ s x, G s x ⬝ᵥ G s x = 1)
    (h : ∀ x, (∃ p ∈ C, ∀ s, G s x = N (s, p)) ∨ ∀ s, G s x = G 0 x) :
    ∃ g, IsUnitHomotopic g ∧ ∀ x, imQ (G 1 x) = star (g x) * imQ (G 0 x) * g x := by
  obtain ⟨δ, hδ, h1⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc.prod hC).uniformContinuousOn_of_continuous hN) 1 one_pos
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
  have hs {i : ℕ} (hi : i ≤ k + 1) : (i / (k + 1) : ℝ) ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, div_le_one_of_le₀ (mod_cast hi) (by positivity)⟩
  have h2 := exists_isUnitHomotopic_of_chain (k := k + 1) (G := fun i => G (i / (k + 1)))
    (fun i _ => hG _) (fun i _ => hG1 _) fun i hi x => ?_
  · simpa [div_self (show (k + 1 : ℝ) ≠ 0 by positivity)] using h2
  · have ha := hG1 (i / (k + 1)) x
    have hb := hG1 ((i + 1 : ℕ) / (k + 1)) x
    obtain ⟨p, hp, h3⟩ | h3 := h x
    · have h4 := h1 (i / (k + 1), p) ⟨hs hi.le, hp⟩ ((i + 1 : ℕ) / (k + 1), p) ⟨hs hi, hp⟩ (by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq, ← sub_div, abs_div,
          abs_of_pos (show (0 : ℝ) < k + 1 by positivity)]
        simpa using hk)
      rw [← h3, ← h3, dist_pi_lt_iff one_pos] at h4
      have h5 (j : Fin 3) : (G (i / (k + 1)) x j - G ((i + 1 : ℕ) / (k + 1)) x j) ^ 2 < 1 :=
        (sq_lt_one_iff_abs_lt_one _).2 (h4 j)
      simp only [dotProduct, Fin.sum_univ_three] at ha hb ⊢
      nlinarith [h5 0, h5 1, h5 2]
    · rw [h3 (_ / _), h3 (_ / _), hG1]
      norm_num

end SeibergWitten.VortexSurface
