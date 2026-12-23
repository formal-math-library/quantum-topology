import Canon.Lemmas.Soergel.Normalisation
import Canon.Lemmas.StatementNotions.WebsterWilliamson.OuterComplex
import Canon.Soergel.RouquierEK

/-!
# Models of the Rouquier complexes of braid words

If the complexes of graded spaces attached to braid words arise from each other by the steps of
the letters, the complex of a word is a model of the Rouquier complex of the word in the
normalisation of Elias and Khovanov, with the degrees shifted by twice the number of the positive
letters.
-/

universe u

namespace StatementNotions.WebsterWilliamson

open Soergel Soergel.BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

/-- The Rouquier complex of a word in the normalisation of Elias and Khovanov is the model of the
word with its letters inverted in place, shifted by the number of the letters minus twice the
number of the positive letters. -/
theorem htpyEquiv_rouquierEK_shift_rouquierModel (w : List (Fin (n - 1) × Bool)) :
    HtpyEquiv (rouquierEK k n w) ((rouquierModel k n (w.map fun x => (x.1, !x.2))).shift
      (w.length - 2 * w.countP (·.2)) 0) := by
  induction w with
  | nil => exact (HtpyEquiv.shift_zero _).symm
  | cons x w ih =>
    obtain ⟨i, e⟩ := x
    refine (HtpyEquiv.tensor (HtpyEquiv.refl _) ih).trans ?_
    cases e
    · refine (HtpyEquiv.shift_tensor_shift _ _ _ _ _ _
        (e := ((i, false) :: w).length - 2 * ((i, false) :: w).countP (·.2)) (f := 0) ?_
          (add_zero _)).trans ((htpyEquiv_positiveEH_tensor_of i (HtpyEquiv.refl _)).shift _ _)
      rw [List.length_cons, List.countP_cons_of_neg (by simp)]
      push_cast
      ring
    · refine (HtpyEquiv.shift_tensor_shift _ _ _ _ _ _
        (e := ((i, true) :: w).length - 2 * ((i, true) :: w).countP (·.2)) (f := 0) ?_
          (add_zero _)).trans ((htpyEquiv_negativeEH_tensor_of i (HtpyEquiv.refl _)).shift _ _)
      rw [List.length_cons, List.countP_cons_of_pos rfl]
      push_cast
      ring

namespace OuterComplex

/-- A model of a complex is a model of the complex with its internal degrees shifted. -/
def Model.shift {M : OuterComplex.{u} k n} {B : BimoduleComplex k n} {p : ℤ} (E : Model M B p)
    {a q : ℤ} (h : p + a = q) : Model M (B.shift a 0) q where
  emb s c := (unshift B a 0).symm.toLinearMap ∘ₗ E.emb s c
  injective s c := (unshift B a 0).symm.injective.comp (E.injective s c)
  range_eq s c := by
    ext t
    rw [mem_shift_piece_iff, sub_zero, show s + q - a = s + p by omega, ← E.range_eq]
    exact Iff.rfl
  xl r c _ _ h m := E.xl r c h m
  xr r c _ _ h m := E.xr r c h m
  d s c c' h m := by
    refine (congrArg (unshift B a 0).symm (E.d s h m)).trans ?_
    rw [unshift_symm_d, Int.negOnePow_zero, Units.val_one, Int.cast_one, one_smul]
    rfl

/-- Complexes of graded spaces attached to the braid words, the complex of a longer word arising
from that of the word without its first letter by the step of the letter. -/
structure WordFamily (k : Type) [CommRing k] (n : ℕ) where
  /-- The complex of a word. -/
  obj : List (Fin (n - 1) × Bool) → OuterComplex.{u} k n
  nil : Nonempty (Model (obj []) (regular k n) 0)
  cons_true : ∀ i w, Nonempty (UnitStep (obj w) (obj ((i, true) :: w)) (lo n i) (hi n i))
  cons_false : ∀ i w, Nonempty (MulStep (obj w) (obj ((i, false) :: w)) (lo n i) (hi n i))

theorem WordFamily.nonempty_model_rouquierModel (M : WordFamily.{u} k n)
    (w : List (Fin (n - 1) × Bool)) :
    Nonempty (Model (M.obj w) (rouquierModel k n (w.map fun x => (x.1, !x.2))) (-w.length)) := by
  induction w with
  | nil => exact M.nil
  | cons x w ih =>
    obtain ⟨i, e⟩ := x
    obtain ⟨E⟩ := ih
    have hne : lo n i ≠ hi n i := fun h => by simpa [lo, hi] using congrArg Fin.val h
    have hl : (-((((i, e) :: w).length : ℕ) : ℤ)) = -(w.length : ℤ) - 1 := by
      rw [List.length_cons]
      push_cast
      ring
    rw [hl]
    cases e
    · obtain ⟨S⟩ := M.cons_false i w
      exact ⟨S.model E hne⟩
    · obtain ⟨S⟩ := M.cons_true i w
      exact ⟨S.model E hne⟩

end OuterComplex

end StatementNotions.WebsterWilliamson
