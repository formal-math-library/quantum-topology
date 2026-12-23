/-
Canonical neighbourhoods just after a surgery.
-/
import Canon.Lemmas.Riemannian.Global.LocalIsometry
import Canon.Lemmas.Riemannian.Surgery.Existence.CapNeighbourhoodStatic
import Canon.Lemmas.Riemannian.Surgery.Existence.SurgeryTransfer

/-!
# Canonical neighbourhoods just after a surgery

A point of large curvature of the stage that a surgery starts is either new, and then in a cap
just put in, or old. An old point keeps the neighbourhood that it had before the surgery, at a
slightly worse quality, unless it is near the tip of a new cap, and there the neighbourhoods of
the cap apply, whose constant depends on the quality alone.

* `Riemannian.Surgery.exists_canonicalNeighbourhoods_start`.
-/

open scoped Manifold ContDiff Topology
open Bundle Set Metric

noncomputable section

set_option maxSynthPendingDepth 5

namespace Riemannian.Surgery

open Coord (Space)

/-- **Canonical neighbourhoods just after a surgery.** There is a constant `Cc(ε)` such that
neighbourhoods with parameters `ε / 2`, `C' ≥ Cc`, `2r` before a surgery of small parameters give
neighbourhoods with parameters `3ε / 4`, `C₁ > C'`, `3r / 2` after it. -/
theorem exists_canonicalNeighbourhoods_start :
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioc 0 ε₀, ∃ Cc : ℝ, ∀ C' C₁ : ℝ, Cc ≤ C' → C' < C₁ →
      ∀ r > (0 : ℝ), ∃ δ₀ > (0 : ℝ), ∃ h₀ > (0 : ℝ),
      ∀ P : SurgeryParams, 0 < P.δ → P.δ ≤ δ₀ → 0 < P.h → P.h ≤ h₀ →
      ∀ {A B : Stage.{0}} {old : OpenPartialHomeomorph B.space.carrier A.space.carrier},
        IsSurgery P A B old → A.IsValid P → B.IsValid P →
        HasCanonicalNeighbourhoods (A.metric A.finish) (ε / 2) C' (2 * r) →
          HasCanonicalNeighbourhoods (B.metric B.start) (3 / 4 * ε) C₁ (3 / 2 * r) := by
  obtain ⟨ε₁, hε₁, htransfer⟩ := IsSurgery.exists_isCanonicalAt_or_cap.{0}
  refine ⟨min ε₁ (1 / 3), lt_min hε₁ (by norm_num), fun ε hε => ?_⟩
  obtain ⟨hε0, hle⟩ := hε
  have hle₁ : 3 / 4 * ε ≤ ε₁ := by linarith [hle.trans (min_le_left _ _)]
  have hgap : (3 / 4 * ε)⁻¹ + 2 ≤ (ε / 2)⁻¹ := by
    have h3 : ε ≤ 1 / 3 := hle.trans (min_le_right _ _)
    have h4 : (3 : ℝ) ≤ ε⁻¹ := by rw [le_inv_comm₀ (by norm_num) hε0]; linarith
    rw [mul_inv, inv_div, inv_div, div_eq_mul_inv 2 ε]
    linarith
  have hε' : 0 < 3 / 4 * ε := by positivity
  obtain ⟨Cc, hCc1, hcap⟩ := exists_isCanonicalAt_surgeryCap hε'
  refine ⟨Cc, fun C' C₁ hC' hC₁ r hr => ?_⟩
  obtain ⟨δ₁, hδ₁, L, htransfer⟩ := htransfer (ε / 2) (3 / 4 * ε) C'
    (by positivity) hε' hle₁ hgap
  obtain ⟨δ₂, hδ₂, hcap⟩ := hcap (max L 1)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, 1, one_pos,
    fun P hδ hδle hh _ A B old hS _ _ hA x hx => ?_⟩
  have hR : 0 < Global.scal (B.metric B.start) x :=
    (inv_pos.2 (by positivity : 0 < (3 / 2 * r) ^ 2)).trans_le hx
  have hnew : ∀ {Q : ℝ} {ψ : Space 3 → B.space.carrier} {z : Space 3},
      (P.h ^ 2)⁻¹ / 2 ≤ Q → IsSurgeryCap (B.metric B.start) P.δ Q ψ → ‖z‖ ≤ max L 1 →
        ψ z = x → IsCanonicalAt (B.metric B.start) (3 / 4 * ε) C₁ x := by
    rintro Q ψ z hQ hψ hz rfl
    exact (hcap (B.metric B.start) hψ hδ (hδle.trans (min_le_right _ _))
      (lt_of_lt_of_le (by positivity) hQ) z (mem_closedBall_zero_iff.2 hz)).1.mono hR le_rfl
      (hC'.trans hC₁.le)
  by_cases hxs : x ∈ old.source
  · have hscal := Global.scal_comp_eq hS.contMDiffOn_old hS.isometry hxs
    have hold : IsCanonicalAt (A.metric A.finish) (ε / 2) C' (old x) := hA _ <| by
      rw [← hscal]
      exact le_trans (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity)
        (by linarith) 2)) hx
    rcases htransfer hδ (hδle.trans (min_le_left _ _)) hh hS x hxs hR hold with
      h | ⟨Q, ψ, z, hQ, -, hψ, hz, hzx⟩
    · exact h.mono hR le_rfl hC₁.le
    · exact hnew hQ hψ (hz.trans (le_max_left _ _)) hzx
  · obtain ⟨Q, ψ, -, hQ, -, hψ, ⟨z, hz, hzx⟩, -⟩ := hS.exists_cap x hxs
    exact hnew hQ hψ ((mem_closedBall_zero_iff.1 hz).trans (le_max_right _ _)) hzx

end Riemannian.Surgery

end
