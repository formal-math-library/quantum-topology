/-
The classes of the standard systems of curves of the once-punctured torus.
-/
import Canon.Lemmas.Skein.Punctured.Standard
import Canon.Lemmas.Skein.Punctured.Product
import Canon.Lemmas.Skein.Punctured.Central

/-!
# The classes of the standard systems

The standard system of `m` circles and `l` lines of direction `u` has the class
`∂ ^ m * x_u ^ l`; the standard system of a monomial has the monomial as its class.

The curves are peeled off one at a time, the last one first: a line has the class `x_u`, a
circle has the class `∂` of the loop round the puncture, and `∂` is central.

## Main results

* `Skein.Punctured.pClass_stdCurve`: the class of `m` circles and `l` lines of direction `u` is
  `∂ ^ m * x_u ^ l`.
* `Skein.Punctured.pClass_stdCurve_eq_mono`: the class of the standard system of a monomial is
  the monomial.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein.Punctured

open Skein.TorusProductToSum Set

variable (o' : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus)
  (R : Type*) [CommRing R] (A : Rˣ)

/-- The first `n` circles of a standard system have the class `∂ ^ n`. -/
theorem pClass_stdCurve_of_le {m : ℕ} {u : ℤ × ℤ} (hu : IsCoprime u.1 u.2) {n : ℕ}
    (hn : n ≤ m) :
    pClass o' R A (fun i : Fin n => stdCurve m u i) = punctureClass o' R A ^ n := by
  induction n with
  | zero => rw [pClass_of_isEmpty, pow_zero]
  | succ n ih =>
    rw [pClass_succAbove o' R A (isPMulti_stdCurve m hu (n + 1)) (Fin.last n)]
    obtain ⟨ρ, h0, h1, hρ⟩ := exists_stdCurve_eq_circleLoop u (Nat.lt_of_succ_le hn)
    have hlast : (![stdCurve m u ((Fin.last n : Fin (n + 1)) : ℕ)] : Fin 1 → ℝ → ℝ × ℝ) =
        ![circleLoop ρ] := by
      rw [Fin.val_last, hρ]
    have hrest : (fun j : Fin n => stdCurve m u (((Fin.last n).succAbove j : Fin (n + 1)) : ℕ)) =
        fun j : Fin n => stdCurve m u j := by
      funext j
      rw [Fin.succAbove_last, Fin.val_castSucc]
    rw [hlast, hrest, pClass_circleLoop o' R A h0 h1, ih (Nat.le_of_succ_le hn), pow_succ']

/-- **The class of a standard system**: `m` circles and `l` lines of direction `u` have the
class `∂ ^ m * x_u ^ l`. -/
theorem pClass_stdCurve (m : ℕ) {u : ℤ × ℤ} (hu : IsCoprime u.1 u.2) (l : ℕ) :
    pClass o' R A (fun i : Fin (m + l) => stdCurve m u i) =
      punctureClass o' R A ^ m * slopeClass o' R A u ^ l := by
  induction l with
  | zero =>
    rw [pow_zero, mul_one]
    exact pClass_stdCurve_of_le o' R A hu le_rfl
  | succ l ih =>
    have hcomm : slopeClass o' R A u * punctureClass o' R A ^ m =
        punctureClass o' R A ^ m * slopeClass o' R A u :=
      Subalgebra.mem_center_iff.1
        (Subalgebra.pow_mem _ (punctureClass_mem_center o' R A) m) (slopeClass o' R A u)
    have hline : stdCurve m u (m + l) = fun s : ℝ =>
        ((1 / 2 + 1 / (2 * (((m + l - m : ℕ) : ℝ) + 2))) / ((u.1 : ℝ) ^ 2 + (u.2 : ℝ) ^ 2)) •
          (-(u.2 : ℝ), (u.1 : ℝ)) + s • ((u.1 : ℝ), (u.2 : ℝ)) := by
      unfold stdCurve
      rw [if_neg (by omega)]
    have hoff := (isPLoop_stdCurve m hu (m + l)).2.2.2.1
    rw [hline] at hoff
    have hlast : (![stdCurve m u ((Fin.last (m + l) : Fin (m + l + 1)) : ℕ)] :
        Fin 1 → ℝ → ℝ × ℝ) = ![fun s : ℝ =>
          ((1 / 2 + 1 / (2 * (((m + l - m : ℕ) : ℝ) + 2))) / ((u.1 : ℝ) ^ 2 + (u.2 : ℝ) ^ 2)) •
            (-(u.2 : ℝ), (u.1 : ℝ)) + s • ((u.1 : ℝ), (u.2 : ℝ))] := by
      rw [Fin.val_last, hline]
    have hrest : (fun j : Fin (m + l) =>
        stdCurve m u (((Fin.last (m + l)).succAbove j : Fin (m + l + 1)) : ℕ)) =
        fun j : Fin (m + l) => stdCurve m u j := by
      funext j
      rw [Fin.succAbove_last, Fin.val_castSucc]
    have hstep := pClass_succAbove o' R A (isPMulti_stdCurve m hu (m + l + 1)) (Fin.last (m + l))
    rw [hlast, hrest, pClass_line o' R A hu hoff, ih] at hstep
    rw [pow_succ', ← mul_assoc, ← hcomm, mul_assoc]
    exact hstep

/-- **The standard system of a monomial has the monomial as its class.** -/
theorem pClass_stdCurve_eq_mono (q : ℕ × Option (ℕ × Slope)) :
    pClass o' R A (fun i : Fin (stdCard q) => stdCurve q.1 (stdDir q.2) i) = mono o' R A q := by
  obtain ⟨m, _ | ⟨k, u⟩⟩ := q
  · have h := pClass_stdCurve o' R A m (isCoprime_stdDir none) 0
    rw [pow_zero] at h
    exact h
  · exact pClass_stdCurve o' R A m u.2.1 (k + 1)

end Skein.Punctured
