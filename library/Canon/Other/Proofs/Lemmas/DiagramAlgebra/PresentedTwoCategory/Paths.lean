import Canon.Other.Proofs.DiagramAlgebra.PresentedTwoCategory.GrothendieckGroup

/-!
# Paths in the completion

The image of a path in the idempotent completion is compatible with horizontal
composition and with the grading shift, so the classes of paths multiply by
concatenation.
-/

noncomputable section

open CategoryTheory CategoryTheory.Idempotents

namespace Canon

universe w

variable {k L X Γ : Type*} [CommRing k] [AddCommGroup X] [AddCommGroup Γ]
  {S : TwoPresentation.{w} k L X Γ} {lam mu nu : X}

namespace TwoPresentation

set_option backward.isDefEq.respectTransparency false in
/-- Horizontal composition of two one-term formal sums is a one-term formal sum. -/
def hcompMatEmbeddingIso (F : S.ShiftedPath mu nu) (G : S.ShiftedPath lam mu) :
    hcompMat ((Mat_.embedding _).obj F) ((Mat_.embedding _).obj G) ≅
      (Mat_.embedding _).obj (F.hcomp G) where
  hom := fun _ _ => 𝟙 (F.hcomp G)
  inv := fun _ _ => 𝟙 (F.hcomp G)
  hom_inv_id := by
    ext ⟨⟨⟩, ⟨⟩⟩ ⟨⟨⟩, ⟨⟩⟩
    simp [Mat_.comp_apply, hcompMat, Mat_.embedding]
  inv_hom_id := by
    ext ⟨⟩ ⟨⟩
    simp [Mat_.comp_apply, hcompMat, Mat_.embedding]

namespace Completion

/-- The composite of two paths in the completion is their concatenation. -/
def hcompOfIso (F : S.ShiftedPath mu nu) (G : S.ShiftedPath lam mu) :
    hcomp (of F) (of G) ≅ of (F.hcomp G) :=
  eqToIso (Karoubi.ext (Q := (toKaroubi _).obj _) rfl
      ((Category.comp_id _).trans
        ((hcompMatHom_id ((Mat_.embedding _).obj F) ((Mat_.embedding _).obj G)).trans
          (Category.id_comp _).symm))) ≪≫
    (toKaroubi _).mapIso (hcompMatEmbeddingIso F G)

set_option backward.isDefEq.respectTransparency false in
/-- The shift of a path in the completion is the shifted path. -/
def shiftByOfIso (n : Γ) (M : S.ShiftedPath lam mu) : (of M).shiftBy n ≅ of (M.shiftBy n) :=
  Mat_.karoubiDiagonalIso (fun _ => Iso.refl _) fun i j => by
    cases i; cases j
    show (ShiftedPath.shiftFunctor n).map ((𝟙 ((Mat_.embedding _).obj M) :
      (Mat_.embedding _).obj M ⟶ _) PUnit.unit PUnit.unit) ≫ 𝟙 _ = 𝟙 _ ≫ _
    simp [Mat_.id_apply_self, Mat_.embedding]
    rfl

end Completion

namespace K0

lemma of_hcomp_of (F : S.ShiftedPath mu nu) (G : S.ShiftedPath lam mu) :
    mul S lam mu nu (of (Completion.of F)) (of (Completion.of G)) =
      of (Completion.of (F.hcomp G)) :=
  (mul_of_of _ _).trans (SplitK0.of_eq_of_iso (Completion.hcompOfIso F G))

section Graded

variable {S : TwoPresentation.{w} k L X ℤ} {lam mu : X}

lemma T_one_smul_of_path (M : S.ShiftedPath lam mu) :
    (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) • of (Completion.of M) =
      of (Completion.of (M.shiftBy 1)) :=
  (T_one_smul_of _).trans (SplitK0.of_eq_of_iso (Completion.shiftByOfIso 1 M))

lemma T_smul_of_path (M : S.ShiftedPath lam mu) (n : ℤ) :
    (LaurentPolynomial.T n : LaurentPolynomial ℤ) • of (Completion.of M) =
      of (Completion.of (M.shiftBy n)) := by
  induction n using Int.induction_on generalizing M with
  | zero => rw [LaurentPolynomial.T_zero, one_smul, ShiftedPath.shiftBy_zero]
  | succ i ih =>
    rw [add_comm, LaurentPolynomial.T_add, mul_smul, ih, T_one_smul_of_path,
      ShiftedPath.shiftBy_shiftBy (i : ℤ) (add_comm _ _)]
  | pred i ih =>
    have h := T_one_smul_of_path (M.shiftBy (-i - 1))
    rw [ShiftedPath.shiftBy_shiftBy (-i - 1 : ℤ) (sub_add_cancel _ _), ← ih M] at h
    rw [sub_eq_add_neg, add_comm, LaurentPolynomial.T_add, mul_smul, ← h, ← mul_smul,
      ← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero, one_smul,
      add_comm (-1 : ℤ), ← sub_eq_add_neg]

end Graded

lemma mul_ofPath (w w' : List L) (h : mu + S.quiver.pathWeight w = nu)
    (h' : lam + S.quiver.pathWeight w' = mu) :
    mul S lam mu nu (ofPath w h) (ofPath w' h') =
      ofPath (w ++ w') (by
        rw [GradedTwoQuiver.pathWeight_append, ← h, ← h']; abel) :=
  (of_hcomp_of _ _).trans
    (congrArg (fun M => of (Completion.of M)) (ShiftedPath.ext' rfl (add_zero 0)))

lemma one_mul_of_path (M : S.ShiftedPath lam mu) :
    mul S lam mu mu (one S mu) (of (Completion.of M)) = of (Completion.of M) :=
  (of_hcomp_of _ _).trans
    (congrArg (fun M => of (Completion.of M)) (ShiftedPath.ext' rfl (zero_add _)))

lemma mul_one_of_path (M : S.ShiftedPath lam mu) :
    mul S lam lam mu (of (Completion.of M)) (one S lam) = of (Completion.of M) :=
  (of_hcomp_of _ _).trans (congrArg (fun M => of (Completion.of M))
    (ShiftedPath.ext' (List.append_nil _) (add_zero _)))

end K0

end TwoPresentation

end Canon
