/-
The equation against smooth test vectors and against all vectors through the inverse of an end.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.EquationOperator
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-!
# Test vectors

The equation `v' - T₀ v + B(t) v = f` against the vectors of a space `S` is, for bounded paths in
its completion, the equation through the inverse `D` of an operator `T` of `S` onto itself, with
the term `B(t) + G`, where `G` extends `T - T₀`.  So the two have the same index.

## Main results

* `FarTopology.InstantonClosed.Cylinder.isWeak_inverse_iff`: the two equations.
* `FarTopology.InstantonClosed.Cylinder.index_inverse`: the two indices.
-/

open Set Filter Topology Module UniformSpace
open scoped RealInnerProductSpace BoundedContinuousFunction

noncomputable section

namespace FarTopology.InstantonClosed.Cylinder

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T T₀ : End ℝ S}
  {D G : Completion S →L[ℝ] Completion S} {i : S →ₗ[ℝ] Completion S}
  (hi : ∀ u, i u = (u : Completion S)) (hsurj : Function.Surjective T)
  (hDT : ∀ u, D (T u : Completion S) = (u : Completion S))
  (hG : ∀ u : S, G (u : Completion S) = (T u : Completion S) - (T₀ u : Completion S))
  (hGs : ∀ x y, ⟪G x, y⟫ = ⟪x, G y⟫)

include hi hsurj hDT hG hGs in
/-- **Both equations have the same bounded solutions.** -/
theorem isWeak_inverse_iff (B : ℝ →ᵇ (Completion S →L[ℝ] Completion S))
    (f v : ℝ →ᵇ Completion S) :
    IsWeak i (-(i ∘ₗ T₀)) B f v ↔
      IsWeak (D : Completion S →ₗ[ℝ] Completion S) (-LinearMap.id) (fun t => B t + G) f v := by
  have key : ∀ (ψ : S) (t : ℝ),
      ⟪f t, D (T ψ : Completion S)⟫ + ⟪v t, (T ψ : Completion S)⟫ -
          ⟪B t (v t) + G (v t), D (T ψ : Completion S)⟫ =
        ⟪f t, (ψ : Completion S)⟫ + ⟪v t, (T₀ ψ : Completion S)⟫ -
          ⟪B t (v t), (ψ : Completion S)⟫ := fun ψ t => by
    rw [hDT, inner_add_left, hGs, hG, inner_sub_right]
    ring
  constructor
  · intro h φ t
    have hd : φ ∈ closure (range fun u => (T u : Completion S)) := by
      rw [show (fun u => (T u : Completion S)) = ((↑) : S → Completion S) ∘ T from rfl,
        hsurj.range_comp]
      exact Completion.denseRange_coe φ
    obtain ⟨z, hz, hzφ⟩ := mem_closure_iff_seq_limit.mp hd
    choose u hu using hz
    set E : (ℝ →ᵇ Completion S) :=
      f - (mulOp B v + (ContinuousLinearMap.compLeftContinuousBounded ℝ G) v)
    have hE : ∀ s, E s = f s - (B s (v s) + G (v s)) := fun s => rfl
    simp only [ContinuousLinearMap.coe_coe, LinearMap.neg_apply, LinearMap.id_apply,
      inner_neg_right, add_apply, sub_neg_eq_add]
    refine hasDerivAt_of_tendstoUniformly (l := atTop)
      (f := fun n s => ⟪v s, D (z n)⟫) (g := fun s => ⟪v s, D φ⟫)
      (f' := fun n s => ⟪E s, D (z n)⟫ + ⟪v s, z n⟫)
      (g' := fun s => ⟪f s, D φ⟫ + ⟪v s, φ⟫ - ⟪B s (v s) + G (v s), D φ⟫) ?_
      (Eventually.of_forall fun n s => ?_) (fun s => ?_) t
    · rw [Metric.tendstoUniformly_iff]
      intro ε hε
      have hlim : Tendsto (fun n => ‖E‖ * ‖D (φ - z n)‖ + ‖v‖ * ‖φ - z n‖) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n => φ - z n) atTop (𝓝 0) := by
          simpa using (tendsto_const_nhds (x := φ)).sub hzφ
        simpa using (tendsto_const_nhds.mul ((D.continuous.tendsto 0).comp h1).norm).add
          (tendsto_const_nhds.mul h1.norm)
      filter_upwards [hlim.eventually (gt_mem_nhds hε)] with n hn s
      rw [Real.dist_eq]
      have e : ⟪f s, D φ⟫ + ⟪v s, φ⟫ - ⟪B s (v s) + G (v s), D φ⟫ -
          (⟪E s, D (z n)⟫ + ⟪v s, z n⟫) = ⟪E s, D (φ - z n)⟫ + ⟪v s, φ - z n⟫ := by
        simp only [hE, map_sub, inner_sub_left, inner_sub_right]
        ring
      rw [e]
      exact lt_of_le_of_lt ((abs_add_le _ _).trans (add_le_add
        ((abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (E.norm_coe_le_norm s) (norm_nonneg _)))
        ((abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (v.norm_coe_le_norm s) (norm_nonneg _))))) hn
    · have h1 := h (u n) s
      simp only [hi, LinearMap.neg_apply, LinearMap.comp_apply, inner_neg_right, sub_neg_eq_add]
        at h1
      rw [← hu n]
      have e := key (u n) s
      rw [hDT] at e
      simp only [hDT, hE, inner_sub_left]
      exact h1.congr_deriv (by linarith)
    · exact tendsto_const_nhds.inner ((D.continuous.tendsto φ).comp hzφ)
  · intro h ψ t
    have h1 := h (T ψ : Completion S) t
    simp only [ContinuousLinearMap.coe_coe, LinearMap.neg_apply, LinearMap.id_apply,
      inner_neg_right, add_apply, sub_neg_eq_add] at h1
    rw [key ψ t] at h1
    simp only [hDT] at h1
    simp only [hi, LinearMap.neg_apply, LinearMap.comp_apply, inner_neg_right, sub_neg_eq_add]
    exact h1

include hi hsurj hDT hG hGs in
/-- **The two indices agree.** -/
theorem index_inverse (B : ℝ →ᵇ (Completion S →L[ℝ] Completion S)) :
    index i (-(i ∘ₗ T₀)) B =
      index (D : Completion S →ₗ[ℝ] Completion S) (-LinearMap.id) fun t => B t + G := by
  have h1 : solutions i (-(i ∘ₗ T₀)) B =
      solutions (D : Completion S →ₗ[ℝ] Completion S) (-LinearMap.id) fun t => B t + G :=
    SetLike.ext fun v => isWeak_inverse_iff hi hsurj hDT hG hGs B 0 v
  have h2 : rightHandSides i (-(i ∘ₗ T₀)) B =
      rightHandSides (D : Completion S →ₗ[ℝ] Completion S) (-LinearMap.id) fun t => B t + G :=
    SetLike.ext fun f => exists_congr fun v => isWeak_inverse_iff hi hsurj hDT hG hGs B f v
  rw [index, index, h1, h2]

end FarTopology.InstantonClosed.Cylinder
