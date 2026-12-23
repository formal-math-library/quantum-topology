/-
Parity of the opposite sums of integers at the edges of glued tetrahedra.
-/
import Canon.Lemmas.SpineCalculus.Flattening.Defect
import Mathlib.Data.ZMod.Basic

/-!
# The parity lemma

Integers `e` at the edges of the tetrahedra have a sum around every side.  If these sums agree on
glued sides and, in every tetrahedron, the sums over the three pairs of opposite edges have one
parity, then the four side sums of a tetrahedron have one parity, the same in all tetrahedra when
the gluing is connected.  Summing over the even number of faces shows that the common parities of
the opposite sums add up to an even number.
-/

noncomputable section

open Finset Equiv

namespace SpineCalculus

open TuraevViro TuraevViro.GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- The sum of values at the three edges of the side opposite to a vertex. -/
def sideSum {A : Type*} [AddCommGroup A] (e : T.Tet → Fin 4 → Fin 4 → A) (t : T.Tet) :
    Fin 4 → A :=
  ![e t 1 2 + e t 1 3 + e t 2 3, e t 0 2 + e t 0 3 + e t 2 3, e t 0 1 + e t 0 3 + e t 1 3,
    e t 0 1 + e t 0 2 + e t 1 2]

/-- The sum at a side in terms of an ordering that has its apex second. -/
theorem sideSum_eq {A : Type*} [AddCommGroup A] {e : T.Tet → Fin 4 → Fin 4 → A}
    (hs : ∀ t a b, e t a b = e t b a) (t : T.Tet) {a b c d : Fin 4} (hab : a ≠ b) (hac : a ≠ c)
    (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    sideSum e t d = e t a b + e t a c + e t b c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    first
    | exact absurd rfl hab
    | exact absurd rfl hac
    | exact absurd rfl had
    | exact absurd rfl hbc
    | exact absurd rfl hbd
    | exact absurd rfl hcd
    | (simp only [sideSum, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hs t 1 0, hs t 2 0,
          hs t 3 0, hs t 2 1, hs t 3 1, hs t 3 2]
       try abel)

/-- There are twice as many faces as tetrahedra. -/
theorem card_face_eq_two_mul (T : GluedTetrahedra M) :
    Fintype.card T.Face = 2 * Fintype.card T.Tet := by
  have := Fintype.card_congr T.side
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] at this
  omega

/-- A sum over all sides of values equal on glued sides is twice the sum over the faces. -/
theorem sum_sides_eq {A : Type*} [AddCommGroup A] (S : T.Tet → Fin 4 → A)
    (h : ∀ f : T.Face, S (T.side (f, true)).1 (T.side (f, true)).2 =
      S (T.side (f, false)).1 (T.side (f, false)).2) :
    ∑ t, ∑ d, S t d = 2 • ∑ f : T.Face, S (T.side (f, false)).1 (T.side (f, false)).2 := by
  calc ∑ t, ∑ d, S t d = ∑ x : T.Tet × Fin 4, S x.1 x.2 :=
      (Fintype.sum_prod_type fun x : T.Tet × Fin 4 => S x.1 x.2).symm
    _ = ∑ x : T.Face × Bool, S (T.side x).1 (T.side x).2 :=
      (Equiv.sum_comp T.side fun x : T.Tet × Fin 4 => S x.1 x.2).symm
    _ = _ := by simp [Fintype.sum_prod_type, h, Finset.smul_sum, two_nsmul]

/-- **The parity lemma.** -/
theorem even_sum_of_oppositeSum {e : T.Tet → Fin 4 → Fin 4 → ℤ}
    (hcusp : ∃ x, ∀ y, Relation.EqvGen T.VertexStep x y)
    (hglue : ∀ f : T.Face, sideSum e (T.side (f, true)).1 (T.side (f, true)).2 =
      sideSum e (T.side (f, false)).1 (T.side (f, false)).2)
    (a : T.Tet → ℤ) (ha : ∀ t j, (2 : ℤ) ∣ oppositeSum e t j - a t) :
    (2 : ℤ) ∣ ∑ t, a t := by
  have hopp (t : T.Tet) (j : Fin 3) : ((oppositeSum e t j : ℤ) : ZMod 2) = a t :=
    sub_eq_zero.1 (by simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 (ha t j))
  have hsix (t : T.Tet) : ((e t 0 1 + e t 0 2 + e t 0 3 + e t 1 2 + e t 1 3 + e t 2 3 : ℤ) :
      ZMod 2) = a t := by
    have : e t 0 1 + e t 0 2 + e t 0 3 + e t 1 2 + e t 1 3 + e t 2 3 =
        oppositeSum e t 0 + oppositeSum e t 1 + oppositeSum e t 2 := by
      simp [oppositeSum]
      ring
    rw [this, Int.cast_add, Int.cast_add, hopp, hopp, hopp]
    generalize (a t : ZMod 2) = x
    revert x
    decide
  set s : T.Tet → Fin 4 → ZMod 2 := fun t d => ((sideSum e t d : ℤ) : ZMod 2) with hsdef
  have hpair (t : T.Tet) (d : Fin 4) : s t d = s t 0 := by
    have h0 := hopp t 0
    have h1 := hopp t 1
    have h2 := hopp t 2
    simp only [oppositeSum, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Int.cast_add] at h0 h1 h2
    fin_cases d <;> simp only [hsdef, sideSum, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Int.cast_add] <;>
    · generalize ((e t 0 1 : ℤ) : ZMod 2) = p at *
      generalize ((e t 0 2 : ℤ) : ZMod 2) = q at *
      generalize ((e t 0 3 : ℤ) : ZMod 2) = r at *
      generalize ((e t 1 2 : ℤ) : ZMod 2) = u at *
      generalize ((e t 1 3 : ℤ) : ZMod 2) = v at *
      generalize ((e t 2 3 : ℤ) : ZMod 2) = w at *
      generalize ((a t : ℤ) : ZMod 2) = x at *
      revert p q r u v w x
      decide
  have hstep : ∀ x y, T.VertexStep x y → s x.1 0 = s y.1 0 := by
    rintro ⟨t, i⟩ _ ⟨f, rfl, hi, rfl⟩
    rw [← hpair _ (T.side (f, false)).2, ← hpair (T.side (f, true)).1 (T.side (f, true)).2]
    simp only [hsdef, hglue f]
  obtain ⟨x, hx⟩ := hcusp
  have hconst (t : T.Tet) : s t 0 = s x.1 0 :=
    (congrArg (Quot.lift (fun y : T.Tet × Fin 4 => s y.1 0) hstep)
      (Quot.eqvGen_sound (hx (t, 0)))).symm
  have hsum := sum_sides_eq (sideSum e) hglue
  have h6 (t : T.Tet) : ∑ d, sideSum e t d =
      2 • (e t 0 1 + e t 0 2 + e t 0 3 + e t 1 2 + e t 1 3 + e t 2 3) := by
    simp [Fin.sum_univ_four, sideSum]
    ring
  simp only [h6, ← Finset.smul_sum, smul_right_inj (two_ne_zero : (2 : ℕ) ≠ 0)] at hsum
  have hz := congrArg (Int.cast : ℤ → ZMod 2) hsum
  simp only [Int.cast_sum, hsix] at hz
  rw [← Int.cast_sum, sum_congr rfl (fun f _ => (hpair _ _).trans (hconst _)), sum_const,
    card_univ, card_face_eq_two_mul] at hz
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 (hz.trans (by
    rw [nsmul_eq_mul, Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 from rfl, zero_mul, zero_mul]))

end SpineCalculus

end
