/-
Vectors with small image, replaced by vectors of a finite spectral window.
-/
import Canon.Lemmas.SpectralFlow.RegularOperator

/-!
# The spectral window of an almost null vector

If a regular operator makes a vector small, its projection to the finite dimensional spectral
subspace of a window `[-s, s]` is close to it, and all powers of the operator make it small too:
this upgrades one small derivative to smallness in every order without any bound on the vector.

* `FarTopology.InstantonClosed.exists_windowProjection`: the projection.
-/

open Module
open scoped RealInnerProductSpace

namespace FarTopology.InstantonClosed

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : End ℝ S}

/-- **The projection to a spectral window**: it is at distance at most `‖T v‖ / s` from the
vector, and its iterates decay like the powers of `s`. -/
theorem exists_windowProjection (hT : SpectralFlow.RegularOperator T) {s : ℝ} (hs : 0 < s)
    (v : S) : ∃ p : S, s * ‖v - p‖ ≤ ‖T v‖ ∧ ‖p‖ ≤ ‖v‖ ∧
      ∀ k : ℕ, ‖(T ^ (k + 1)) p‖ ≤ s ^ k * ‖T v‖ := by
  set W := SpectralFlow.spectralSubspace (T.toPMap ⊤) (Set.Icc (0 - s) (0 + s))
  have : FiniteDimensional ℝ W := hT.finiteDimensional_spectralSubspace _ _
  obtain ⟨p, hp, q, hq, rfl⟩ := W.exists_add_mem_mem_orthogonal v
  have hTmem : ∀ w ∈ W, T w ∈ W := fun w hw => SpectralFlow.apply_mem_spectralSubspace hw
  have hTq : T q ∈ Wᗮ := fun w hw => by
    rw [← hT.isSymmetric w q]
    exact Submodule.inner_right_of_mem_orthogonal (hTmem w hw) hq
  have hpy : ∀ a ∈ W, ∀ b ∈ Wᗮ, ‖a‖ ≤ ‖a + b‖ ∧ ‖b‖ ≤ ‖a + b‖ := fun a ha b hb => by
    have h := norm_add_sq_real a b
    rw [Submodule.inner_right_of_mem_orthogonal ha hb] at h
    constructor <;>
      · refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
        nlinarith [sq_nonneg ‖a‖, sq_nonneg ‖b‖]
  refine ⟨p, ?_, (hpy p hp q hq).1, fun k => ?_⟩
  · obtain ⟨m, hm, -, hb⟩ := hT.exists_lt_norm_sub_of_orthogonal 0 s
    have h := hb q hq
    rw [zero_smul, sub_zero] at h
    rw [add_sub_cancel_left, map_add]
    exact ((mul_le_mul_of_nonneg_right hm.le (norm_nonneg _)).trans h).trans
      (hpy _ (hTmem p hp) _ hTq).2
  · have hmem : ∀ k, (T ^ k) p ∈ W := fun k => by
      induction k with
      | zero => simpa using hp
      | succ k ih =>
        rw [pow_succ', Module.End.mul_apply]
        exact hTmem _ ih
    induction k with
    | zero =>
      rw [zero_add, pow_one, pow_zero, one_mul, map_add]
      exact (hpy _ (hTmem p hp) _ hTq).1
    | succ k ih =>
      have h := SpectralFlow.norm_sub_smul_le_of_mem_spectralSubspace hT.isSymmetric (c := 0)
        (ρ := s) (fun μ hμ _ => by rw [sub_zero, abs_le]; constructor <;> linarith [hμ.1, hμ.2])
        (hmem (k + 1))
      rw [zero_smul, sub_zero, abs_of_pos hs] at h
      rw [pow_succ' T, Module.End.mul_apply, pow_succ' s, mul_assoc]
      exact h.trans (mul_le_mul_of_nonneg_left ih hs.le)

end FarTopology.InstantonClosed
