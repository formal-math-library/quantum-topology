import Canon.Other.Proofs.DiagramAlgebra.PresentedTwoCategory.GrothendieckGroup

/-!
# Composing grading shifts in the completion

Shifting a 1-arrow of the completion twice is shifting it by the sum, and shifting by zero does
nothing, both naturally. So a power of the variable acts on classes by a shift.
-/

noncomputable section

open CategoryTheory CategoryTheory.Idempotents

namespace Canon

universe w

variable {k L X Γ : Type*} [CommRing k] [AddCommGroup X] [AddCommGroup Γ]
  {S : TwoPresentation.{w} k L X Γ} {lam mu : X}

namespace TwoPresentation.Completion

/-- Shifting by `t` and then by `u` is shifting by `v = t + u`. -/
def shiftByShiftByIso (t u v : Γ) (h : t + u = v) (F : Completion S lam mu) :
    (F.shiftBy t).shiftBy u ≅ F.shiftBy v :=
  ((Functor.mapKaroubiMatCompIso (ShiftedPath.shiftFunctor t) (ShiftedPath.shiftFunctor u)).symm ≪≫
    (functorExtension₂ _ _).mapIso
      (Functor.mapMatIso (ShiftedPath.shiftFunctorCompIso t u v h))).app F

/-- Shifting by zero does nothing. -/
def shiftByZeroIso (F : Completion S lam mu) : F.shiftBy 0 ≅ F :=
  ((functorExtension₂ _ _).mapIso
    (Functor.mapMatIso ShiftedPath.shiftFunctorZeroIso ≪≫ Functor.mapMatId)).app F

/-- A shift of 2-arrows respects scalars. -/
lemma shiftBy_map_smul (t : Γ) {F G : Completion S lam mu} (c : k) (f : F ⟶ G) :
    (shiftEquivalence t).functor.map (c • f) = c • (shiftEquivalence t).functor.map f :=
  Karoubi.hom_ext _ _ (funext fun i => funext fun j =>
    (castDegree (S := S) (by simp [ShiftedPath.shiftBy])).map_smul c (f.f i j))

/-- A shift sends a multiple of an identity to the same multiple. -/
lemma shiftBy_map_smul_id (t : Γ) (F : Completion S lam mu) (c : k) :
    (shiftEquivalence t).functor.map (c • 𝟙 F) = c • 𝟙 (F.shiftBy t) := by
  rw [shiftBy_map_smul, CategoryTheory.Functor.map_id]

end TwoPresentation.Completion

/-- A power of the variable takes the class of a 1-arrow to that of the shifted 1-arrow. -/
lemma TwoPresentation.K0.T_smul_of {S : TwoPresentation.{w} k L X ℤ}
    (A : Completion S lam mu) (n : ℤ) :
    (LaurentPolynomial.T n : LaurentPolynomial ℤ) • K0.of A = K0.of (A.shiftBy n) := by
  have hof : ∀ {M N : Completion S lam mu}, (M ≅ N) → K0.of M = K0.of N := fun e =>
    SplitK0.of_eq_of_iso e
  induction n using Int.induction_on generalizing A with
  | zero => rw [LaurentPolynomial.T_zero, one_smul, hof (Completion.shiftByZeroIso A)]
  | succ i ih =>
    rw [add_comm, LaurentPolynomial.T_add, mul_smul, ih, K0.T_one_smul_of,
      hof (Completion.shiftByShiftByIso (i : ℤ) 1 _ (add_comm _ _) A)]
  | pred i ih =>
    have h := K0.T_one_smul_of (A.shiftBy (-i - 1))
    rw [hof (Completion.shiftByShiftByIso (-i - 1 : ℤ) 1 _ (sub_add_cancel _ _) A), ← ih A] at h
    rw [sub_eq_add_neg, add_comm, LaurentPolynomial.T_add, mul_smul, ← h, ← mul_smul,
      ← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero, one_smul,
      add_comm (-1 : ℤ), ← sub_eq_add_neg]

end Canon
