/-
The pull-back of the area form by the direction of a vector field, from the field itself.
-/
import Canon.Lemmas.Manifold.Divergence.WeakDerivative
import Canon.Lemmas.Manifold.FrameCoeff
import Canon.Lemmas.SeibergWitten.AreaPrimitive
import Canon.Lemmas.SeibergWitten.PillowField

/-!
# The area form under the direction of a field

The direction of a vector field is its vector of coordinates in a frame divided by the length.  The
triple product of a vector with two derivatives of it is multiplied by the cube of the factor.

## Main results

* `SeibergWitten.exists_pos_areaComponent_direction`: the pull-back of the area form by the
  direction is a positive multiple of the triple product of the coordinates.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {e : Fin 3 → (x : M) → TangentSpace I x}

/-- Where a field does not vanish, the pull-back of the area form by its direction is a positive
multiple of the triple product of the coordinates of the field and their derivatives. -/
theorem exists_pos_areaComponent_direction (he : IsLocalFrameOn I E ∞ e univ)
    {u : (x : M) → TangentSpace I x}
    (hu : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M))) {x : M}
    (hu0 : u x ≠ 0) (e' : Fin 3 → (x : M) → TangentSpace I x) (i j : Fin 3) :
    ∃ r : ℝ, 0 < r ∧ areaComponent e' (direction he u) i j x =
      r * areaComponent e' (fun y k => he.coeff k y (u y)) i j x := by
  let c : M → Fin 3 → ℝ := fun y k => he.coeff k y (u y)
  have hc : MDifferentiableAt I 𝓘(ℝ, Fin 3 → ℝ) c x :=
    (contMDiff_frame_coeff he hu x).mdifferentiableAt (by simp)
  have hS : 0 < ∑ k, c x k ^ 2 := by
    refine (Finset.sum_nonneg fun _ _ => sq_nonneg _).lt_of_ne' fun h0 => hu0 ?_
    have h1 : ∀ k, he.coeff k x (u x) = 0 := fun k => (pow_eq_zero_iff two_ne_zero).1
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 h0 k (Finset.mem_univ k))
    rw [he.coeff_sum_eq u (mem_univ x)]
    simp only [h1, zero_smul, Finset.sum_const_zero]
  have hd : DifferentiableAt ℝ (fun v : Fin 3 → ℝ => (Real.sqrt (∑ k, v k ^ 2))⁻¹) (c x) :=
    DifferentiableAt.inv (DifferentiableAt.sqrt (by fun_prop) hS.ne') (Real.sqrt_pos.2 hS).ne'
  have hw : MDifferentiableAt I 𝓘(ℝ) (fun y => (Real.sqrt (∑ k, c y k ^ 2))⁻¹) x :=
    hd.mdifferentiableAt.comp x hc
  refine ⟨(Real.sqrt (∑ k, c x k ^ 2))⁻¹ ^ 3, by positivity, ?_⟩
  unfold areaComponent
  rw [show direction he u = fun y => (Real.sqrt (∑ k, c y k ^ 2))⁻¹ • c y from rfl,
    frameDeriv_fun_smul e' i hw hc, frameDeriv_fun_smul e' j hw hc]
  exact smul_dotProduct_crossProduct_add_smul _ _ _ _ _ _

end SeibergWitten
