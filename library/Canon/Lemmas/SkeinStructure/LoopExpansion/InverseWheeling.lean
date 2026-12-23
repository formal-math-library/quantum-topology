/-
The inverse of the wheeling map, term by term.
-/
import Canon.Jacobi.WheelingEquiv
import Canon.Lemmas.Jacobi.Wheeling.LegBound
import Canon.Lemmas.Jacobi.WheelingExp

/-!
# The inverse of the wheeling map on a term

On every term of a series the inverse of the wheeling map is a finite sum of operators of
diagrams with as many trivalent vertices as legs, the terms of the inverse of the wheels element.

## Main results

* `SkeinStructure.LoopExpansion.exists_component_wheelingEquiv_symm_eq`
-/

noncomputable section

namespace SkeinStructure.LoopExpansion

open Jacobi Jacobi.TangleSpace

variable {k : Type*} [Field k] [CharZero k]

/-- A term of the inverse wheeling of a series is a sum of operators of balanced combinations
applied to the term of the series. -/
theorem exists_component_wheelingEquiv_symm_eq (d : ℕ)
    (y : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk))) :
    ∃ Ω' : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk)),
      (∀ e, GradedCompletion.component _ e Ω' ∈ OpenSpace.balancedPart k e) ∧
      ∃ N, GradedCompletion.component _ d ((wheelingEquiv k).symm y) =
        (∑ e ∈ Finset.range (N + 1), diffOp k () (Or.inl rfl)
          (GradedCompletion.component _ e Ω')) (GradedCompletion.component _ d y) := by
  obtain ⟨P, hΩ, hP0, hPb, -⟩ := exists_wheelsElement_eq_exp k
  obtain ⟨Ω', h1, h2⟩ := exists_wheelsElement_inverse k
    (κ := fun _ : Unit => SiteKind.asterisk) () (Or.inl rfl)
  have hb : ∀ e, GradedCompletion.component _ e Ω' ∈ OpenSpace.balancedPart k e := by
    have hP0' : GradedCompletion.component _ 0 (-P) = 0 := by
      rw [map_neg (GradedCompletion.component _ 0) P, hP0, neg_zero]
    have h := GradedCompletion.exp_mul_exp_neg hP0'
    rw [neg_neg P, ← hΩ] at h
    rw [← left_inv_eq_right_inv h h1]
    refine GradedCompletion.component_exp_mem (-P) fun e => ?_
    rw [map_neg (GradedCompletion.component _ e) P]
    exact neg_mem (hPb e)
  obtain ⟨N, hN⟩ := exists_mem_legsLE k (fun _ : Unit => SiteKind.asterisk) ()
    (GradedCompletion.component _ d y)
  have hw : ∀ x, GradedCompletion.component _ d (wheelingEquiv k x) =
      wheelingMap k () (Or.inl rfl) (GradedCompletion.component _ d x) := fun x =>
    GradedCompletion.component_mapL (wheelingMap k () (Or.inl rfl))
      (fun _ _ hx => Jacobi.wheelingMap_mem_degreePart k () (Or.inl rfl) hx) d x
  have key : GradedCompletion.component _ d ((wheelingEquiv k).symm y) =
      (∑ e ∈ Finset.range (N + 1), diffOp k () (Or.inl rfl) (GradedCompletion.component _ e Ω'))
        (GradedCompletion.component _ d y) := by
    refine (wheelingMap_bijective (k := k) (κ := fun _ : Unit => SiteKind.asterisk) ()
      (Or.inl rfl)).1 ?_
    rw [(h2 N _ hN).2]
    rw [← hw, LinearEquiv.apply_symm_apply]
  exact ⟨Ω', hb, N, key⟩

end SkeinStructure.LoopExpansion

end
