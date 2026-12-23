/-
The recursion for the coefficients of the forms of the topological recursion.
-/
import Canon.Analysis.Complex.TopologicalRecursion.Basic
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.RingTheory.LaurentSeries

/-!
# The numbers of the topological recursion

In a square root coordinate `ζ` at each ramification point `a` only the even Taylor coefficients of
the Bergman kernel matter.  They are one-forms with the indices `(a, m)`, the coefficient of
`ζ ^ (2 m)`, and the forms of the recursion are finite sums of their products.  The coefficients of
these sums satisfy a recursion of their own.  Series here are series in `T = ζ ^ 2`.

## Main definitions

* `TopologicalRecursion.Symmetry.field`: the even parts of the one-forms at the ramification points.
* `TopologicalRecursion.Symmetry.number`: the coefficients of the forms `ω^h_n`.

## Main result

* `TopologicalRecursion.Symmetry.number_succ`: their recursion.
-/

noncomputable section

namespace TopologicalRecursion.Symmetry

variable {ι : Type*}

open Classical in
/-- The even part at `a` of the one-form with the index `j`: its pole, if `a` is the point of `j`,
and its regular part, given by `β`. -/
def field (β : ι × ℕ → ι × ℕ → ℂ) (j : ι × ℕ) (a : ι) : LaurentSeries ℂ :=
  (if j.1 = a then HahnSeries.single (-(j.2 : ℤ) - 1) (2 * (j.2 : ℂ) + 1) else 0) +
    HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.mk fun m => β j (a, m))

open Classical in
/-- The even part at `a` of the Bergman kernel, the coefficient of the one-form `l` in the other
point. -/
def dual (l : ι × ℕ) (a : ι) : LaurentSeries ℂ :=
  if l.1 = a then HahnSeries.single (l.2 : ℤ) 1 else 0

/-- The residue with the recursion kernel: the coefficient of the one-form `i`. -/
def mode (c : ι → PowerSeries ℂ) (i : ι × ℕ) (f : LaurentSeries ℂ) : ℂ :=
  (2 * (i.2 : ℂ) + 1)⁻¹ * (HahnSeries.ofPowerSeries ℤ ℂ (c i.1) * f).coeff (-i.2)

/-- The numbers `F^h_n`, the coefficients of the forms `ω^h_n` for `2h - 2 + n > 0`.  Here `c a` is
the series of the recursion kernel at `a`, and `β` gives the regular part of the Bergman kernel. -/
def number (c : ι → PowerSeries ℂ) (β : ι × ℕ → ι × ℕ → ℂ) : (h n : ℕ) → (Fin n → ι × ℕ) → ℂ
  | _, 0, _ => 0
  | 0, 1, _ => 0
  | 0, 2, _ => 0
  | h, n + 1, i => mode c (i 0) (
      (if _h : h = 0 then 0 else if _h' : h = 1 ∧ n = 0 then
          HahnSeries.single (-1) (1 / 4) + HahnSeries.single 0 (β ((i 0).1, 0) ((i 0).1, 0)) else
        ∑ᶠ j : (ι × ℕ) × ι × ℕ,
          HahnSeries.C (number c β (h - 1) (n + 2) (Fin.cons j.1 (Fin.cons j.2 (Fin.tail i)))) *
            (field β j.1 (i 0).1 * field β j.2 (i 0).1)) +
      ∑ k : Fin (h + 1), ∑ J : Finset (Fin n),
        if _h : (k.1 = 0 ∧ J.card = 0) ∨ (k.1 = h ∧ J.card = n) then 0 else
          (if h1 : k.1 = 0 ∧ J.card = 1 then
              dual (J.subtuple (Fin.tail i) ⟨0, by omega⟩) (i 0).1 else
            ∑ᶠ j, HahnSeries.C (number c β k (J.card + 1) (Fin.cons j (J.subtuple (Fin.tail i)))) *
              field β j (i 0).1) *
          if h1 : h - k.1 = 0 ∧ Jᶜ.card = 1 then
              dual (Jᶜ.subtuple (Fin.tail i) ⟨0, by omega⟩) (i 0).1 else
            ∑ᶠ j, HahnSeries.C (number c β (h - k) (Jᶜ.card + 1)
              (Fin.cons j (Jᶜ.subtuple (Fin.tail i)))) * field β j (i 0).1)
termination_by h n _ => 2 * h + n
decreasing_by
  all_goals first
    | omega
    | (have := k.isLt; have := J.card_le_univ; simp only [Fintype.card_fin] at *; omega)
    | (have := k.isLt; have := J.card_le_univ; rw [Finset.card_compl]
       simp only [Fintype.card_fin] at *; omega)

variable (c : ι → PowerSeries ℂ) (β : ι × ℕ → ι × ℕ → ℂ)

/-- The even part at `a` of the form `ω^k_(m+1)` in its first point, the coefficient of the
one-forms `i` in the others. -/
def factor (k : ℕ) {m : ℕ} (i : Fin m → ι × ℕ) (a : ι) : LaurentSeries ℂ :=
  if h : k = 0 ∧ m = 1 then dual (i ⟨0, by omega⟩) a else
    ∑ᶠ j, HahnSeries.C (number c β k (m + 1) (Fin.cons j i)) * field β j a

/-- The even part at `a` of the form `ω^(h-1)_(n+2)` at two conjugate points, the coefficient of the
one-forms `i` in the others. -/
def double (h : ℕ) {n : ℕ} (i : Fin n → ι × ℕ) (a : ι) : LaurentSeries ℂ :=
  if h = 0 then 0 else if h = 1 ∧ n = 0 then
      HahnSeries.single (-1) (1 / 4) + HahnSeries.single 0 (β (a, 0) (a, 0)) else
    ∑ᶠ j : (ι × ℕ) × ι × ℕ,
      HahnSeries.C (number c β (h - 1) (n + 2) (Fin.cons j.1 (Fin.cons j.2 i))) *
        (field β j.1 a * field β j.2 a)

/-- **The recursion for the numbers.** -/
theorem number_succ {h n : ℕ} (hn : 2 < 2 * h + (n + 1)) (i : Fin (n + 1) → ι × ℕ) :
    number c β h (n + 1) i = mode c (i 0) (double c β h (Fin.tail i) (i 0).1 +
      ∑ k : Fin (h + 1), ∑ J : Finset (Fin n),
        if (k.1 = 0 ∧ J.card = 0) ∨ (k.1 = h ∧ J.card = n) then 0 else
          factor c β k (J.subtuple (Fin.tail i)) (i 0).1 *
            factor c β (h - k) (Jᶜ.subtuple (Fin.tail i)) (i 0).1) :=
  number.eq_4 _ _ _ _ _ (fun h => by omega) fun _ h => by omega

end TopologicalRecursion.Symmetry
