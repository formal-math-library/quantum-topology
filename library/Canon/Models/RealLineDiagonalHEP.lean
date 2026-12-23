import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Order.ProjIcc

noncomputable section

namespace RealLineDiagonalHEP

open unitInterval

/-- The diagonal inclusion `Δℝ → ℝ × ℝ` has the homotopy extension property, against every space
`W` of the lowest universe. -/
theorem hep_diagonal (W : Type) [TopologicalSpace W] (f : C(ℝ × ℝ, W))
    (H : C(Set.diagonal ℝ × I, W)) (hH : ∀ a : Set.diagonal ℝ, H (a, 0) = f a) :
    ∃ H' : C((ℝ × ℝ) × I, W), (∀ p, H' (p, 0) = f p) ∧
      ∀ (a : Set.diagonal ℝ) t, H' (a.1, t) = H (a, t) := by
  classical
  let c : (ℝ × ℝ) × I → ℝ := fun q => max (-(q.2 : ℝ)) (min (q.1.2 - q.1.1) q.2)
  have hc : Continuous c := by fun_prop
  let F : (ℝ × ℝ) × I → W := fun q => f (q.1.1, q.1.2 - c q)
  let G : (ℝ × ℝ) × I → W := fun q =>
    H (⟨(q.1.1, q.1.1), rfl⟩, Set.projIcc 0 1 zero_le_one ((q.2 : ℝ) - |q.1.2 - q.1.1|))
  have hF : Continuous F :=
    f.continuous.comp ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).sub hc))
  have hG : Continuous G :=
    H.continuous.comp ((((continuous_fst.comp continuous_fst).prodMk
      (continuous_fst.comp continuous_fst)).subtype_mk _).prodMk
      (continuous_projIcc.comp (by fun_prop)))
  refine ⟨⟨fun q => if (q.2 : ℝ) ≤ |q.1.2 - q.1.1| then F q else G q,
    Continuous.if_le hF hG (by fun_prop) (by fun_prop) fun q hq => ?_⟩, fun p => ?_,
    fun a t => ?_⟩
  · have hcq : c q = q.1.2 - q.1.1 := by
      simp only [c, hq]
      rw [min_eq_left (le_abs_self _), max_eq_right (neg_abs_le _)]
    simp only [F, G, hcq, hq, sub_self, sub_sub_cancel, Set.projIcc_left]
    exact (hH ⟨(q.1.1, q.1.1), rfl⟩).symm
  · have h0 : c (p, 0) = 0 := by simp [c]
    simp only [ContinuousMap.coe_mk, Set.Icc.coe_zero, abs_nonneg, if_true, F, h0, sub_zero]
  · obtain ⟨⟨x, y⟩, hxy⟩ := a
    obtain rfl : x = y := hxy
    by_cases ht : (t : ℝ) ≤ 0
    · have ht0 : t = 0 := le_antisymm ht t.2.1
      subst ht0
      have h0 : c ((x, x), 0) = 0 := by simp [c]
      simp only [ContinuousMap.coe_mk, sub_self, abs_zero, Set.Icc.coe_zero, le_refl,
        if_true, F, h0, sub_zero]
      exact (hH ⟨(x, x), rfl⟩).symm
    · simp only [ContinuousMap.coe_mk, sub_self, abs_zero, ht, if_false, G, sub_zero,
        Set.projIcc_val]

/-- The diagonal of the real line is not open in the plane (the real line is not discrete). -/
theorem not_isOpen_diagonal : ¬IsOpen (Set.diagonal ℝ) := by
  intro h
  have h0 : IsOpen ((fun y : ℝ => ((0 : ℝ), y)) ⁻¹' Set.diagonal ℝ) :=
    h.preimage (continuous_const.prodMk continuous_id)
  have he : (fun y : ℝ => ((0 : ℝ), y)) ⁻¹' Set.diagonal ℝ = {0} := by
    ext y
    simp [Set.mem_diagonal_iff, eq_comm]
  exact not_isOpen_singleton (0 : ℝ) (he ▸ h0)

end RealLineDiagonalHEP

end
