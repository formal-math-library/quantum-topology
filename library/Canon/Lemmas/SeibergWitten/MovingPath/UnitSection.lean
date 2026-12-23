/-
Unit sections of the line bundle of the vacuum on small charts.
-/
import Canon.Lemmas.SeibergWitten.LargeField.VacuumCurvature

/-!
# Unit sections on small charts

At a point `y` the unit vector `v` gives a complex line of spinors `q` with `v q = q n`, the line of
the vacuum. On a chart where `v` and `n` vary little these lines have a common unit section: the
part of a constant spinor in the line, divided by its length.

* `SeibergWitten.MovingPath.exists_unit_section`.
-/

open Manifold FurtherProofs.MonopoleKnot Set SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.MovingPath

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

/-- The part of a spinor in the line of the vacuum changes slowly with the line. -/
theorem norm_alphaPart_sub_alphaPart_le {v n v' n' : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1)
    (hv' : v' ⬝ᵥ v' = 1) (q : ℍ[ℝ]) : ‖alphaPart v n q - alphaPart v' n' q‖ ≤
      1 / 2 * (‖imQ v - imQ v'‖ + ‖imQ n - imQ n'‖) * ‖q‖ := by
  have h : alphaPart v n q - alphaPart v' n' q =
      -(1 / 2 : ℝ) • ((imQ v - imQ v') * q * imQ n + imQ v' * q * (imQ n - imQ n')) := by
    rw [alphaPart, alphaPart, ← smul_sub, neg_smul, ← smul_neg]
    congr 1
    noncomm_ring
  rw [h, norm_smul]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)).trans_eq ?_
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_imQ hn, norm_imQ hv', norm_neg,
    Real.norm_of_nonneg (by norm_num)]
  ring

/-- **Unit sections exist on small charts.** -/
theorem exists_unit_section (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) {v : ℝ → Y → Fin 3 → ℝ}
    (hv : IsSmoothFunctionFamily v) {V : Set (ℂ × ℂ)} {Φ : ℂ × ℂ → ℝ × Y}
    (hΦ : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Φ V)
    (hv1 : ∀ p ∈ V, v (Φ p).1 (Φ p).2 ⬝ᵥ v (Φ p).1 (Φ p).2 = 1) {p₀ : ℂ × ℂ} (hp₀ : p₀ ∈ V)
    (h : ∀ p ∈ V, ‖imQ (v (Φ p).1 (Φ p).2) - imQ (v (Φ p₀).1 (Φ p₀).2)‖ +
      ‖imQ (direction he u (Φ p).2) - imQ (direction he u (Φ p₀).2)‖ ≤ 1) :
    ∃ q : ℂ × ℂ → ℍ[ℝ], ContDiffOn ℝ ∞ q V ∧ ∀ p ∈ V, ‖q p‖ = 1 ∧
      imQ (v (Φ p).1 (Φ p).2) * q p = q p * imQ (direction he u (Φ p).2) := by
  obtain ⟨q, hq⟩ := exists_alphaPart_ne_zero (v (Φ p₀).1 (Φ p₀).2) (direction he u (Φ p₀).2)
  set q₀ := alphaPart (v (Φ p₀).1 (Φ p₀).2) (direction he u (Φ p₀).2) q
  let α p := alphaPart (v (Φ p).1 (Φ p).2) (direction he u (Φ p).2) q₀
  have h0 : α p₀ = q₀ := by
    rw [show α p₀ = (1 / 2 : ℝ) • _ from rfl, imQ_mul_alphaPart (hv1 p₀ hp₀) (hn _), mul_assoc,
      imQ_mul_self_of_dotProduct_self (hn _), mul_neg_one, sub_neg_eq_add, ← two_smul ℝ, smul_smul]
    norm_num
  have hα (p) (hp : p ∈ V) : α p ≠ 0 := fun h1 => by
    have h2 := norm_alphaPart_sub_alphaPart_le (v := v (Φ p).1 (Φ p).2)
      (n' := direction he u (Φ p₀).2) (hn (Φ p).2) (hv1 p₀ hp₀) q₀
    rw [show alphaPart _ _ _ = α p from rfl, show alphaPart _ _ _ = α p₀ from rfl, h1, h0, zero_sub,
      norm_neg] at h2
    nlinarith [norm_pos_iff.2 hq, h p hp]
  have hs1 : ContDiffOn ℝ ∞ (fun p => imQ (v (Φ p).1 (Φ p).2)) V :=
    imQCLM.contDiff.comp_contDiffOn (contMDiffOn_iff_contDiffOn.1 (hv.comp_contMDiffOn hΦ))
  have hs2 : ContDiffOn ℝ ∞ (fun p => imQ (direction he u (Φ p).2)) V :=
    imQCLM.contDiff.comp_contDiffOn (contMDiffOn_iff_contDiffOn.1
      ((hdir.comp contMDiff_snd).comp_contMDiffOn hΦ))
  have hs : ContDiffOn ℝ ∞ α V :=
    (contDiffOn_const.sub ((hs1.mul contDiffOn_const).mul hs2)).const_smul _
  refine ⟨fun p => ‖α p‖⁻¹ • α p, ((hs.norm ℝ hα).inv fun p hp => norm_ne_zero_iff.2 (hα p hp)).smul
    hs, fun p hp => ⟨norm_smul_inv_norm (hα p hp), ?_⟩⟩
  rw [mul_smul_comm, smul_mul_assoc, imQ_mul_alphaPart (hv1 p hp) (hn _)]

end SeibergWitten.MovingPath

end
