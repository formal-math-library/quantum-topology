import Canon.FoamCategories.Webster.Crossing
import Canon.Models.FurtherTheory.Webster.OneBlack.Crossing

/-!
# The degree of a diagram with one crossing of red strands

A diagram of one crossing of red strands has the degree of its other pieces less the pairing of the
two labels. So the degree in units of `1 / D` is the rational degree times `D`, rounded up by the
same amount for all diagrams. This amount is `0` if the determinant of the Cartan matrix divides
`D`.

## Main results

* `FurtherTheory.Webster.stackDegree_of_isReducedFor_crossingPerm`: the part of the red crossing.
* `FurtherTheory.Webster.crossingDegree_eq_mul_diagramDegree`: the comparison of degrees.
* `FurtherTheory.Webster.crossingPiece_eq_braidingPiece`: that of the pieces.
-/

universe u v

namespace FurtherTheory.Webster

open KLR KLR.WStendhalDiagram QuantumGroup FoamCat.Webster
open KLRAlgebra (lo hi)

variable {I : Type u} (C : CartanDatum I) {l : ℕ} {lam : Fin l → I → ℕ} {ν : Multiset I}
  {A : Type*} [AddCommGroupWithOne A] (pair : Fin l → Fin l → A)

/-- Without red crossings the pairing of red labels does not count, and the red strands stay. -/
theorem stackDegree_of_redCount_eq_zero (σ : Equiv.Perm (Fin l)) {x : List (Piece lam ν)}
    (h : (x.map Piece.redCount).sum = 0) :
    stackDegree C pair σ x = stackDegree C (fun _ _ => (0 : A)) σ x ∧ redPerm x = 1 := by
  induction x generalizing σ with
  | nil => exact ⟨rfl, rfl⟩
  | cons p x ih =>
    rw [List.map_cons, List.sum_cons, Nat.add_eq_zero_iff] at h
    rcases p with p | p
    · exact ⟨congrArg₂ (· + ·) (by rcases p with p | p | p | p <;> rfl) (ih _ h.2).1,
        (one_mul _).trans (ih σ h.2).2⟩
    · exact absurd h.1 one_ne_zero

/-- **One crossing of red strands** counts the negative of the pairing of its two labels. -/
theorem stackDegree_of_isReducedFor_crossingPerm {i : Fin (l - 1)} {x : List (Piece lam ν)}
    (h : IsReducedFor (crossingPerm i) x) :
    stackDegree C pair 1 x = stackDegree C (fun _ _ => (0 : A)) 1 x - pair (lo i) (hi i) := by
  obtain ⟨h1, h2⟩ := h
  rw [inversions_swap_lo_hi] at h2
  induction x with
  | nil => exact absurd h2 zero_ne_one
  | cons p x ih =>
    rw [List.map_cons, List.sum_cons] at h2
    rcases p with p | ⟨m, r⟩
    · have ih := ih ((one_mul _).symm.trans h1) ((zero_add _).symm.trans h2)
      have e : Piece.degree C pair 1 (Sum.inl p : Piece lam ν) =
          Piece.degree C (fun _ _ => (0 : A)) 1 (Sum.inl p : Piece lam ν) := by
        rcases p with p | p | p | p <;> rfl
      show _ + stackDegree C pair 1 x = _ + stackDegree C _ 1 x - _
      rw [ih, e, add_sub_assoc]
    · obtain ⟨h3, h4⟩ := stackDegree_of_redCount_eq_zero C pair (1 * Piece.redPerm (.inr (m, r)))
        (Nat.add_left_cancel (h2.trans (add_zero 1).symm))
      have hm : m = i := crossingPerm_injective
        (((mul_one _).symm.trans (congrArg _ h4.symm)).trans (h1.trans (Equiv.swap_inv _ _)))
      subst hm
      show -pair (lo m) (hi m) + stackDegree C pair _ x = -0 + stackDegree C _ _ x - _
      rw [h3, neg_zero, zero_add, neg_add_eq_sub]

variable {C} {D : ℕ}

/-- Apart from the red crossings the degree is in units of `1 / D` the degree times `D`. -/
theorem stackDegree_scaledDatum [NeZero D] (σ : Equiv.Perm (Fin l)) (x : List (Piece lam ν)) :
    ((stackDegree (scaledDatum C D) (fun _ _ => (0 : ℤ)) σ x : ℤ) : ℚ) =
      D * stackDegree C (fun _ _ => (0 : ℚ)) σ x := by
  induction x generalizing σ with
  | nil => simp [stackDegree]
  | cons p x ih =>
    simp only [stackDegree, Int.cast_add, ih, mul_add, add_left_inj]
    rcases p with (x | x | x | x) | x
    all_goals
      simp only [Piece.degree, Sum.elim_inl, Sum.elim_inr, Int.cast_neg, CartanDatum.pairing,
        scaledDatum, redBlackDegree]
    all_goals try split_ifs
    all_goals push_cast
    all_goals ring

variable [Fintype I] [DecidableEq I]

/-- The pairing of two red labels in units of `1 / D` is the rational one rounded down. -/
theorem redPair_eq_floor (hC : 0 < C.index) (a b : Fin l) :
    redPair C D lam a b = ⌊(D * redPairing C lam a b : ℚ)⌋ := by
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hC.le
  rw [redPairing, redPair, mul_div_assoc', hn, Int.cast_natCast, ← Rat.floor_intCast_div_natCast]
  push_cast
  rfl

/-- Nothing is rounded if the determinant divides `D`. -/
theorem fract_mul_redPairing (hC : 0 < C.index) (hD : C.index ∣ D) (a b : Fin l) :
    Int.fract (D * redPairing C lam a b) = 0 := by
  obtain ⟨n, hn⟩ := hD
  have h : (C.index : ℚ) ≠ 0 := Int.cast_ne_zero.2 hC.ne'
  refine Int.fract_eq_iff.2 ⟨le_rfl, one_pos, n * C.scaledWeightForm (fun x => (lam a x : ℤ))
    (fun x => (lam b x : ℤ)), ?_⟩
  rw [redPairing, ← Int.cast_natCast D, hn]
  push_cast
  field_simp
  ring

variable [NeZero D] {i : Fin (l - 1)}

/-- **The degree in units of `1 / D`** is `D` times the rational degree, up to the fractional part
of `D` times the pairing of the two red labels. -/
theorem crossingDegree_eq_mul_diagramDegree (hC : 0 < C.index)
    {s : StendhalTriple (lam ∘ ⇑(crossingPerm i)⁻¹) ν} {t : StendhalTriple lam ν}
    (x : WStendhalDiagram lam (crossingPerm i) s t) :
    (crossingDegree C D lam i x : ℚ) =
      D * diagramDegree C lam x + Int.fract (D * redPairing C lam (lo i) (hi i)) := by
  induction x using Quot.ind with
  | mk x =>
    show ((stackDegree (scaledDatum C D) (redPair C D lam) 1 x.1 : ℤ) : ℚ) =
      D * stackDegree C (redPairing C lam) 1 x.1 + _
    rw [stackDegree_of_isReducedFor_crossingPerm _ (redPair C D lam) x.2.2, Int.cast_sub,
      stackDegree_of_isReducedFor_crossingPerm _ (redPairing C lam) x.2.2, stackDegree_scaledDatum,
      redPair_eq_floor hC, ← Int.self_sub_fract]
    ring

/-- **The piece of degree `j` in units of `1 / D`** is that of the rational degree that differs from
`j / D` by the same fractional part. -/
theorem crossingPiece_eq_braidingPiece (hC : 0 < C.index) {k : Type v} [Field k]
    (Q : I → I → MvPolynomial (Fin 2) k) (j : ℤ) :
    crossingPiece C D Q lam i ν j = braidingPiece C Q lam (crossingPerm i) ν
      ((j - Int.fract (D * redPairing C lam (lo i) (hi i))) / D) := by
  have h (x : WStendhalModule.Index lam (crossingPerm i) ν) :
      crossingDegree C D lam i x.2.2 = j ↔ diagramDegree C lam x.2.2 =
        (j - Int.fract (D * redPairing C lam (lo i) (hi i))) / D := by
    rw [eq_div_iff (Nat.cast_ne_zero.2 (NeZero.ne D)), mul_comm, eq_sub_iff_add_eq,
      ← crossingDegree_eq_mul_diagramDegree hC, Int.cast_inj]
  simp only [crossingPiece, braidingPiece, BraidingBimodule.degreePiece, h]

end FurtherTheory.Webster
