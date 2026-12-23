/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.SurgeredKnot.Window
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.SurgeredKnot.Tubes
import Canon.Lemmas.Knot.Perturbation
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# General position for curves close to a knot

A periodic bump on a short arc, the openness of knots in the `C¹` topology, and small vectors
that push a curve off the cores of open tubes where a given function does not vanish.

## Main results

* `SkeinStructure.NullType.exists_periodic_bump`: the bump.
* `SkeinStructure.NullType.exists_link_of_isClose`: curves close to a knot are knots.
* `SkeinStructure.NullType.exists_vector_off_cores`: the small vector.
-/

open Set Metric Real Filter Function Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace SkeinStructure.NullType

/-- A periodic bump supported on the arc of half-width `w` round `t₀`. -/
theorem exists_periodic_bump (t₀ : ℝ) {w : ℝ} (hw : 0 < w) (hwπ : w < π) :
    ∃ β : ℝ → ℝ, ContDiff ℝ ∞ β ∧ Periodic β (2 * π) ∧ (∀ t, 0 ≤ β t) ∧
      (∀ t, |t - t₀| < w → 0 < β t) ∧
      ∀ t, (∀ m : ℤ, w ≤ |t - t₀ - m * (2 * π)|) → β t = 0 := by
  refine ⟨fun t => smoothTransition (cos (t - t₀) - cos w),
    smoothTransition.contDiff.comp ((contDiff_cos.comp (contDiff_id.sub contDiff_const)).sub
      contDiff_const), fun t => ?_, fun t => smoothTransition.nonneg _, fun t ht => ?_,
    fun t ht => smoothTransition.zero_of_nonpos (sub_nonpos.2 ?_)⟩
  · simp [add_sub_right_comm t (2 * π) t₀, cos_add_two_pi]
  · refine smoothTransition.pos_of_pos (sub_pos.2 ?_)
    rw [← cos_abs (t - t₀)]
    exact cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) hwπ.le ht
  · set m := round ((t - t₀) / (2 * π))
    have hu : |t - t₀ - m * (2 * π)| ≤ π := by
      have h := abs_sub_round ((t - t₀) / (2 * π))
      have e : t - t₀ - m * (2 * π) = ((t - t₀) / (2 * π) - m) * (2 * π) := by field_simp
      rw [e, abs_mul, abs_of_pos Real.two_pi_pos]
      nlinarith [pi_pos]
    rw [← cos_sub_int_mul_two_pi (t - t₀) m, ← cos_abs]
    exact cos_le_cos_of_nonneg_of_le_pi hw.le hu (ht m)

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : ι → ℝ × ℂ → E}

/-- Smooth periodic curves that are `C¹` close to a knot are knots. -/
theorem exists_link_of_isClose (k : Knot.Link 𝓘(ℝ, E) E 1) :
    ∃ ε > 0, ∀ γ : ℝ → E, ContDiff ℝ ∞ γ → Periodic γ (2 * π) → IsClose ε (k 0) γ →
      ∃ T : Knot.Link 𝓘(ℝ, E) E 1, ∀ t, T 0 t = γ t := by
  obtain ⟨c, hc, hcall⟩ := Knot.Perturbation.exists_pos_forall_add_embedded (k 0)
    ((k.contDiff 0).of_le ENat.LEInfty.out) (k.periodic 0) (fun s t h => (k.injective h).2)
    (k.deriv_ne_zero 0)
  refine ⟨c, hc, fun γ hγ hper hclose => ?_⟩
  obtain ⟨hd, hinj⟩ := hcall (fun t => γ t - k 0 t)
    ((hγ.sub (k.contDiff 0)).differentiable (by simp))
    (fun t => by simp only [hper t, k.periodic 0 t]) fun t => by
      rw [deriv_fun_sub (hγ.differentiable (by simp) t) ((k.contDiff 0).differentiable (by simp) t)]
      exact (hclose t).2
  simp only [add_sub_cancel] at hd hinj
  exact ⟨Knot.Link.ofContDiff (fun _ => γ) (fun _ => hγ) (fun _ => hper) (fun _ => hd)
    fun i j s t h => ⟨Subsingleton.elim _ _, hinj s t h⟩, fun t => rfl⟩

/-- **General position.** Some arbitrarily small vector `c` moves the curve `H`, by the multiples
`ρ t • c`, off the cores at every parameter at which `ρ` does not vanish. -/
theorem exists_vector_off_cores [FiniteDimensional ℝ E] (hμ : IsOpenTubes μ)
    (hE : finrank ℝ E = 3) {H : ℝ → E} {ρ : ℝ → ℝ} (hH : ContDiff ℝ ∞ H) (hρ : ContDiff ℝ ∞ ρ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : E, ‖c‖ < δ ∧ ∀ t, ρ t ≠ 0 → H t + ρ t • c ∉ Clasper.GraphClasper.tubeCores μ := by
  have := hμ.finite
  set S : Set (ℝ × ℝ) := {p | ρ p.1 ≠ 0}
  set f : ι → ℝ × ℝ → E := fun x p => (ρ p.1)⁻¹ • (μ x (p.2, 0) - H p.1)
  have hf : ∀ x, ∀ p ∈ S, ContDiffAt ℝ 1 (f x) p := by
    intro x p hp
    have hp' : (p.2, (0 : ℂ)) ∈ univ ×ˢ ball (0 : ℂ) 1 := ⟨trivial, mem_ball_self one_pos⟩
    refine (((hρ.comp contDiff_fst).contDiffAt.inv hp).smul ?_).of_le ENat.LEInfty.out
    exact (ContDiffAt.comp (g := μ x) (f := fun p : ℝ × ℝ => (p.2, (0 : ℂ))) p
      ((hμ.contDiffOn x).contDiffAt ((isOpen_univ.prod isOpen_ball).mem_nhds hp'))
      (contDiff_snd.prodMk contDiff_const).contDiffAt).sub (hH.comp contDiff_fst).contDiffAt
  have hdim : dimH (⋃ x, f x '' S) < finrank ℝ E := by
    have h2 : dimH (univ : Set (ℝ × ℝ)) = (2 : ℕ) := by
      rw [Real.dimH_univ_eq_finrank, Module.finrank_prod, Module.finrank_self]
    rw [dimH_iUnion, hE]
    refine lt_of_le_of_lt (iSup_le fun x => ?_)
      (by exact_mod_cast (by norm_num : 2 < 3) : ((2 : ℕ) : ENNReal) < (3 : ℕ))
    calc dimH (f x '' S) ≤ dimH S := dimH_image_le_of_locally_lipschitzOn fun p hp =>
          let ⟨C, u, hu, hL⟩ := (hf x p hp).exists_lipschitzOnWith
          ⟨C, u, mem_nhdsWithin_of_mem_nhds hu, hL⟩
      _ ≤ dimH (univ : Set (ℝ × ℝ)) := dimH_mono (subset_univ _)
      _ = (2 : ℕ) := h2
  obtain ⟨c, hc, hcδ⟩ := (dense_compl_of_dimH_lt_finrank hdim).exists_mem_open isOpen_ball
    ⟨0, mem_ball_self hδ⟩
  refine ⟨c, mem_ball_zero_iff.1 hcδ, fun t ht hmem => hc ?_⟩
  obtain ⟨x, s, hs⟩ := mem_iUnion.1 hmem
  refine mem_iUnion.2 ⟨x, (t, s), ht, ?_⟩
  simp only [f]
  rw [show μ x (s, 0) = H t + ρ t • c from hs, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ht,
    one_smul]

end SkeinStructure.NullType

end
