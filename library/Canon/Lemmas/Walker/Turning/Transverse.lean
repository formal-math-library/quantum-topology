/-
The angle between two Lagrangian subspaces without common vectors.
-/
import Canon.Lemmas.Walker.Turning.Angle
import Canon.Lemmas.Walker.Turning.Argument

/-!
# Transverse Lagrangian subspaces

Two families of Lagrangian subspaces have continuous arguments.  While the subspaces have no common
vectors except zero, the difference of the two arguments changes as the angle between the subspaces.

## Main result

* `ComparisonTheorems.Walker.IsArgument.sub_sub_meetingAngle_eq`
-/

open Complex Matrix
open scoped Real

namespace ComparisonTheorems.Walker

variable {g : ℕ} {F : Type*} [Group F] {a b : Fin g → F} {S : Type*} [TopologicalSpace S]

/-- While two Lagrangian subspaces have no common vectors, the difference of their arguments changes
as the angle between them. -/
theorem IsArgument.sub_sub_meetingAngle_eq [PreconnectedSpace S] {v : S → Additive F →+ ℝ}
    {L L' : S → Set (F → ℂ)} {V W : C(S, unitaryGroup (Fin g) ℂ)}
    (hV : ∀ p, HasMatrix a b (v p) (V p).1 (L p)) (hW : ∀ p, HasMatrix a b (v p) (W p).1 (L' p))
    {A D : S → ℝ} (hA : IsArgument a b v L A) (hD : IsArgument a b v L' D)
    (h : ∀ p y, (V p).1 *ᵥ y = (W p).1 *ᵥ y → y = 0) (p q : S) :
    A p - D p - meetingAngle a b (v p) (L p) (L' p) =
      A q - D q - meetingAngle a b (v q) (L q) (L' q) := by
  have h1 (p : S) : IsFixedProjection ((W p)⁻¹ * V p).1 0 := by
    refine ⟨isHermitian_zero, mul_zero _, mul_zero _, ?_⟩
    rw [add_zero, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro h0
    obtain ⟨y, hy, h2⟩ := exists_mulVec_eq_zero_iff.2 h0
    refine hy (h p y ?_)
    rw [sub_mulVec, one_mulVec, sub_eq_zero] at h2
    have h3 : (W p).1 * ((W p)⁻¹ * V p).1 = (V p).1 :=
      congrArg Subtype.val (mul_inv_cancel_left (W p) (V p))
    rw [← h3, ← mulVec_mulVec, h2]
  have h2 := isLocallyConstant_index (U := fun p => (W p)⁻¹ * V p) (by fun_prop)
    (P := fun _ => 0) continuous_const h1 (θ := fun p => A p - D p) (hA.1.sub hD.1) fun p => by
      have h3 : (W p).1.det * ((W p)⁻¹ * V p).1.det = (V p).1.det := by
        rw [← det_mul]
        exact congrArg (fun U : unitaryGroup (Fin g) ℂ => U.1.det) (mul_inv_cancel_left (W p) (V p))
      rw [hA.det_eq (hV p), hD.det_eq (hW p)] at h3
      refine Subtype.ext (mul_left_cancel₀ (exp_ne_zero (2 * π * D p * I)) (h3.trans ?_))
      rw [Circle.coe_exp, ← Complex.exp_add]
      push_cast
      ring_nf
  have h3 := h2.apply_eq_of_preconnectedSpace p q
  have h4 (p : S) : cornerAngle ((W p)⁻¹ * V p) 0 = -meetingAngle a b (v p) (L p) (L' p) := by
    rw [cornerAngle_eq (h1 p), (hV p).meetingAngle_eq (hW p), neg_div]
    rfl
  simp only [h4] at h3
  exact h3

end ComparisonTheorems.Walker
