import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Homotopy.Contractible

/-!
# Extending maps from a sphere to the ball

* `ContinuousMap.exists_extend_sphere`: a continuous map from the unit sphere of a
  finite-dimensional real normed space to a contractible space extends to the closed unit ball.
-/

open Metric Set unitInterval

universe u v

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {Y : Type v} [TopologicalSpace Y]

/-- A continuous map from the unit sphere of a finite-dimensional real normed space to a
contractible space extends to the closed unit ball. -/
theorem ContinuousMap.exists_extend_sphere [ContractibleSpace Y]
    (f : C(sphere (0 : V) 1, Y)) :
    ∃ g : C(closedBall (0 : V) 1, Y),
      ∀ x : sphere (0 : V) 1, g ⟨x.1, sphere_subset_closedBall x.2⟩ = f x := by
  obtain ⟨y₀, ⟨H⟩⟩ := id_nullhomotopic Y
  rcases isEmpty_or_nonempty (sphere (0 : V) 1) with hS | hS
  · exact ⟨ContinuousMap.const _ y₀, fun x => isEmptyElim x⟩
  let q : C(I × sphere (0 : V) 1, closedBall (0 : V) 1) :=
    ⟨fun p => ⟨(1 - (p.1 : ℝ)) • (p.2 : V), by
      rw [mem_closedBall_zero_iff, norm_smul, norm_eq_of_mem_sphere p.2, mul_one,
        Real.norm_of_nonneg (one_minus_nonneg p.1)]
      exact one_minus_le_one p.1⟩, by fun_prop⟩
  have hsurj : Function.Surjective q := by
    rintro ⟨x, hx⟩
    rw [mem_closedBall_zero_iff] at hx
    by_cases h0 : x = 0
    · obtain ⟨s⟩ := hS
      exact ⟨(1, s), Subtype.ext (by simp [q, h0])⟩
    · refine ⟨(⟨1 - ‖x‖, by linarith [norm_nonneg x], by linarith [norm_nonneg x]⟩,
        ⟨‖x‖⁻¹ • x, ?_⟩), Subtype.ext ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)]
      · simp [q, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 h0)]
  have hq : Topology.IsQuotientMap q := by
    have : CompactSpace (sphere (0 : V) 1) :=
      isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
    exact q.continuous.isClosedMap.isQuotientMap q.continuous hsurj
  let F : C(I × sphere (0 : V) 1, Y) := ⟨fun p => H (p.1, f p.2), by fun_prop⟩
  have hF : Function.FactorsThrough F q := fun a b hab => by
    have h := congrArg Subtype.val hab
    simp only [q, ContinuousMap.coe_mk] at h
    have ht : a.1 = b.1 := by
      have hn := congrArg norm h
      rw [norm_smul, norm_smul, norm_eq_of_mem_sphere a.2, norm_eq_of_mem_sphere b.2, mul_one,
        mul_one, Real.norm_of_nonneg (one_minus_nonneg a.1),
        Real.norm_of_nonneg (one_minus_nonneg b.1)] at hn
      exact Subtype.ext (by linarith)
    by_cases h1 : b.1 = 1
    · change H (a.1, f a.2) = H (b.1, f b.2)
      rw [ht, h1, H.apply_one, H.apply_one]
      rfl
    · have hne : (1 - (b.1 : ℝ)) ≠ 0 := fun h' => h1 (Subtype.ext (by
        change (b.1 : ℝ) = 1; linarith))
      have h2 : a.2 = b.2 := by
        rw [ht] at h
        exact Subtype.ext (smul_right_injective V hne h)
      rw [show a = b from Prod.ext ht h2]
  refine ⟨hq.lift F hF, fun x => ?_⟩
  have e : q (0, x) = ⟨x.1, sphere_subset_closedBall x.2⟩ := Subtype.ext (by simp [q])
  have hl := congrArg (fun k : C(I × sphere (0 : V) 1, Y) => k (0, x)) (hq.lift_comp F hF)
  rw [← e]
  exact hl.trans (H.apply_zero _)
