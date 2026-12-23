/-
The partial isometry of an operator between two Hilbert spaces.
-/
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-!
# The partial isometry of an operator

A bounded operator `c` between Hilbert spaces is a partial isometry after its absolute value. The
partial isometry has the kernel of `c`, the closure of its range is that of `c`, and it intertwines
whatever `c` intertwines together with the adjoints.

## Main results

* `VonNeumannAlgebra.exists_polarPart`: the partial isometry and its properties.
-/

open scoped InnerProductSpace

noncomputable section

namespace VonNeumannAlgebra

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- **The partial isometry of an operator.** -/
theorem exists_polarPart (c : H →L[ℂ] K) :
    ∃ v : H →L[ℂ] K, v ∘L ContinuousLinearMap.adjoint v ∘L v = v ∧
      (∀ x, v x = 0 ↔ c x = 0) ∧ v ∘L ContinuousLinearMap.adjoint v ∘L c = c ∧
      c ∘L ContinuousLinearMap.adjoint v ∘L v = c ∧
      (DenseRange c → v ∘L ContinuousLinearMap.adjoint v = 1) ∧
      ∀ (a : H →L[ℂ] H) (b : K →L[ℂ] K), c ∘L a = b ∘L c →
        c ∘L star a = star b ∘L c → v ∘L a = b ∘L v := by
  set d : H →L[ℂ] H := ContinuousLinearMap.adjoint c ∘L c with hd
  have hd0 : 0 ≤ d := (ContinuousLinearMap.nonneg_iff_isPositive d).2
    (ContinuousLinearMap.isPositive_adjoint_comp_self c)
  set m : H →L[ℂ] H := CFC.sqrt d with hm
  have hmm : m * m = d := CFC.sqrt_mul_sqrt_self d hd0
  have hmsa : star m = m := (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg d)).star_eq
  have hnorm : ∀ x, ‖c x‖ = ‖m x‖ := fun x => by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ),
      ← ContinuousLinearMap.adjoint_inner_right c, ← ContinuousLinearMap.comp_apply, ← hd,
      ← hmm]
    rw [mul_apply_eq_comp]
    conv_rhs => rw [← ContinuousLinearMap.adjoint_inner_right m,
      ← ContinuousLinearMap.star_eq_adjoint, hmsa]
  let W : Submodule ℂ H := (LinearMap.range (m : H →ₗ[ℂ] H)).topologicalClosure
  have : CompleteSpace W := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let e : H →ₗ[ℂ] W := (m : H →ₗ[ℂ] H).codRestrict W
    fun x => Submodule.le_topologicalClosure _ ⟨x, rfl⟩
  have he : DenseRange e := by
    intro w
    rw [closure_subtype, ← Set.range_comp]
    exact w.2
  have hb : ∃ C, ∀ x, ‖(c : H →ₗ[ℂ] K) x‖ ≤ C * ‖e x‖ :=
    ⟨1, fun x => by rw [one_mul]; exact (hnorm x).le⟩
  let v₀ : W →L[ℂ] K := (c : H →ₗ[ℂ] K).extendOfNorm e
  let v : H →L[ℂ] K := v₀ ∘L W.orthogonalProjectionOnto
  have hve : ∀ x, v₀ (e x) = c x := fun x => LinearMap.extendOfNorm_eq he hb x
  have hiso : ∀ w : W, ‖v₀ w‖ = ‖w‖ := fun w =>
    he.induction_on (p := fun w => ‖v₀ w‖ = ‖w‖) w
      (isClosed_eq v₀.continuous.norm continuous_norm) fun x => by rw [hve]; exact hnorm x
  have hvW : ∀ w : W, v (w : H) = v₀ w := fun w =>
    congrArg v₀ (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self w)
  have hvm : ∀ x, v (m x) = c x := fun x => (hvW (e x)).trans (hve x)
  have hadj : ∀ x, ContinuousLinearMap.adjoint v (v x) = (W.orthogonalProjectionOnto x : H) := by
    intro x
    refine ext_inner_left ℂ fun y => ?_
    rw [ContinuousLinearMap.adjoint_inner_right]
    let V : W →ₗᵢ[ℂ] K := ⟨v₀.toLinearMap, hiso⟩
    refine (V.inner_map_map (W.orthogonalProjectionOnto y) (W.orthogonalProjectionOnto x)).trans ?_
    rw [Submodule.coe_inner]
    exact Submodule.inner_starProjection_left_eq_right W y _ |>.trans (congrArg (⟪y, ·⟫_ℂ)
      (Submodule.starProjection_eq_self_iff.2 (W.orthogonalProjectionOnto x).2))
  have hzero : ∀ x, v x = 0 ↔ c x = 0 := fun x => by
    have h₁ : v x = 0 ↔ W.orthogonalProjectionOnto x = 0 := by
      show v₀ _ = 0 ↔ _
      rw [← norm_eq_zero, hiso, norm_eq_zero]
      exact Iff.rfl
    rw [h₁, Submodule.orthogonalProjectionOnto_eq_zero_iff, ← norm_eq_zero (a := c x), hnorm,
      norm_eq_zero]
    constructor
    · intro hx
      refine ext_inner_left ℂ fun y => ?_
      rw [inner_zero_right, ← hmsa, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_right]
      exact hx (m y) (e y).2
    · intro hx y hy
      refine Set.EqOn.closure (f := fun u => ⟪u, x⟫_ℂ) (g := fun _ => (0 : ℂ)) ?_
        (by fun_prop) continuous_const hy
      rintro _ ⟨z, rfl⟩
      show ⟪m z, x⟫_ℂ = 0
      rw [← ContinuousLinearMap.adjoint_inner_right m, ← ContinuousLinearMap.star_eq_adjoint,
        hmsa, hx, inner_zero_right]
  have hvv : v ∘L ContinuousLinearMap.adjoint v ∘L v = v := ContinuousLinearMap.ext fun x => by
    show v (ContinuousLinearMap.adjoint v (v x)) = v₀ (W.orthogonalProjectionOnto x)
    rw [hadj, hvW]
  have hcw : v ∘L ContinuousLinearMap.adjoint v ∘L c = c := ContinuousLinearMap.ext fun x => by
    show v (ContinuousLinearMap.adjoint v (c x)) = c x
    rw [← hvm]
    exact congrArg (fun T : H →L[ℂ] K => T (m x)) hvv
  refine ⟨v, hvv, hzero, hcw, ContinuousLinearMap.ext fun x => ?_, fun hc => ?_,
    fun a b hab hab' => ?_⟩
  · show c (ContinuousLinearMap.adjoint v (v x)) = c x
    refine sub_eq_zero.1 ?_
    rw [← map_sub, ← hzero, map_sub, sub_eq_zero]
    exact congrArg (fun T : H →L[ℂ] K => T x) hvv
  · refine ContinuousLinearMap.ext fun y => hc.induction_on (p := fun y => _ = y) y
      (isClosed_eq (v ∘L ContinuousLinearMap.adjoint v).continuous continuous_id) fun x => ?_
    exact congrArg (fun T : H →L[ℂ] K => T x) hcw
  have hda : Commute a d := by
    show a * (ContinuousLinearMap.adjoint c ∘L c) = (ContinuousLinearMap.adjoint c ∘L c) * a
    have h₂ := congrArg ContinuousLinearMap.adjoint hab'
    simp only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_adjoint] at h₂
    show a ∘L _ = _ ∘L a
    rw [ContinuousLinearMap.comp_assoc, hab, ← ContinuousLinearMap.comp_assoc,
      ← ContinuousLinearMap.comp_assoc, h₂]
  have hma : Commute m a := by
    rw [hm, CFC.sqrt_eq_cfc]
    exact hda.symm.cfc_nnreal _
  refine ContinuousLinearMap.ext fun x => ?_
  show v (a x) = b (v x)
  obtain ⟨w, z, hz, hx⟩ : ∃ w : W, ∃ z, c z = 0 ∧ x = (w : H) + z := by
    refine ⟨W.orthogonalProjectionOnto x, x - W.orthogonalProjectionOnto x, ?_, by abel⟩
    rw [← hzero, map_sub, hvW, sub_eq_zero]
    rfl
  have hz' : v (a z) = 0 := (hzero _).2 <| by
    rw [← ContinuousLinearMap.comp_apply, hab, ContinuousLinearMap.comp_apply, hz, map_zero]
  simp only [hx, map_add, hz', (hzero z).2 hz, add_zero]
  refine he.induction_on (p := fun w : W => v (a w) = b (v w)) w
    (isClosed_eq ((v ∘L a).continuous.comp continuous_subtype_val)
      ((b ∘L v).continuous.comp continuous_subtype_val)) fun y => ?_
  show v (a (m y)) = b (v (m y))
  rw [hvm, ← mul_apply_eq_comp, ← hma.eq, mul_apply_eq_comp, hvm]
  exact congrArg (fun T : H →L[ℂ] K => T y) hab

end VonNeumannAlgebra
