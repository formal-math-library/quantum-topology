/-
The colouring rule of the turning trefoil in one plane orthogonal to its axis.
-/
import Canon.Lemmas.SurfaceKnot.TwistSpun.Decker
import Mathlib.Tactic.FinCases

/-!
# The rule along a double curve, counted in half turns

In a plane `x = c` the long trefoil has points at three parameters `r₁ < r₂ < r₃`; write `Nⱼ` for
the number of half turns of `φ` past the chord angle at `rⱼ`.  The two numbers that give the colour
at each point are halves of these, and the rule along each of the three double curves becomes a
statement about finitely many residues.

## Main results

* `SurfaceKnot.TwistSpun.planeShift_rule`: the rule along the three curves.
-/

namespace SurfaceKnot.TwistSpun

theorem shiftOfTurns_add (l : Bool) (n m q : ℤ) :
    shiftOfTurns l (n + 2 * q) (m + 2 * q) = shiftOfTurns l n m := by
  cases l <;> simp [shiftOfTurns, Int.even_add]

/-- The value of the colouring at the three points of a plane; the flag says that the middle
parameter is negative. -/
def planeShift (l : Bool) (N : Fin 3 → ℤ) : Fin 3 → ZMod 3 :=
  ![shiftOfTurns true ((N 1 - 1) / 2) ((N 2 - 1) / 2),
    shiftOfTurns l ((N 0 - 1) / 2) (N 2 / 2),
    shiftOfTurns false (N 0 / 2) (N 1 / 2)]

theorem planeShift_add (l : Bool) (N : Fin 3 → ℤ) (q : ℤ) :
    planeShift l (fun j => N j + 4 * q) = planeShift l N := by
  have e : ∀ x : ℤ, (x + 4 * q) / 2 = x / 2 + 2 * q := fun x => by omega
  have e' : ∀ x : ℤ, (x + 4 * q - 1) / 2 = (x - 1) / 2 + 2 * q := fun x => by omega
  simp only [planeShift, e, e', shiftOfTurns_add]

/-- The counts of half turns that occur: they are read off from the range of the angle between
the chords. -/
def IsAdmissible (l : Bool) (N : Fin 3 → ℤ) : Prop :=
  (l = true ∧ (0 ≤ N 1 - N 0 ∧ N 1 - N 0 ≤ 1) ∧ (2 ≤ N 2 - N 1 ∧ N 2 - N 1 ≤ 3) ∧
    (2 ≤ N 2 - N 0 ∧ N 2 - N 0 ≤ 3)) ∨
  ((1 ≤ N 1 - N 0 ∧ N 1 - N 0 ≤ 2) ∧ (1 ≤ N 2 - N 1 ∧ N 2 - N 1 ≤ 2) ∧
    (3 ≤ N 2 - N 0 ∧ N 2 - N 0 ≤ 4)) ∨
  (l = false ∧ (2 ≤ N 1 - N 0 ∧ N 1 - N 0 ≤ 3) ∧ (0 ≤ N 2 - N 1 ∧ N 2 - N 1 ≤ 1) ∧
    (2 ≤ N 2 - N 0 ∧ N 2 - N 0 ≤ 3))

instance (l : Bool) (N : Fin 3 → ℤ) : Decidable (IsAdmissible l N) := by
  unfold IsAdmissible; infer_instance

/-- Of the two other points of the plane, the lower one on the curve of the point `j`. -/
def lowerPoint (N : Fin 3 → ℤ) (j : Fin 3) : Fin 3 :=
  if Odd (N j) then (if j = 0 then 1 else 0) else (if j = 2 then 1 else 2)

/-- Of the two other points of the plane, the upper one on the curve of the point `j`. -/
def upperPoint (N : Fin 3 → ℤ) (j : Fin 3) : Fin 3 :=
  if Odd (N j) then (if j = 2 then 1 else 2) else (if j = 0 then 1 else 0)

/-- The number of half turns just before a curve of the point `j`. -/
def before (N : Fin 3 → ℤ) (j : Fin 3) : Fin 3 → ℤ := fun i => if i = j then N i - 1 else N i

theorem planeShift_rule_of_le : ∀ (l : Bool) (i : Fin 4) (a b : Fin 5) (j : Fin 3),
    IsAdmissible l ![(i : ℤ), i + a, i + b] → IsAdmissible l (before ![(i : ℤ), i + a, i + b] j) →
    planeShift l (before ![(i : ℤ), i + a, i + b] j) (lowerPoint ![(i : ℤ), i + a, i + b] j) +
      planeShift l ![(i : ℤ), i + a, i + b] (lowerPoint ![(i : ℤ), i + a, i + b] j) +
      planeShift l ![(i : ℤ), i + a, i + b] (upperPoint ![(i : ℤ), i + a, i + b] j) = 0 := by
  decide +kernel

/-- Along the curve of the point `j` the colours below and above and the colour of the upper
point add up to zero. -/
theorem planeShift_rule {l : Bool} {N : Fin 3 → ℤ} (j : Fin 3) (h : IsAdmissible l N)
    (h' : IsAdmissible l (before N j)) :
    planeShift l (before N j) (lowerPoint N j) + planeShift l N (lowerPoint N j) +
      planeShift l N (upperPoint N j) = 0 := by
  set q := N 0 / 4 with hq
  obtain ⟨i, hi⟩ : ∃ i : Fin 4, N 0 = i + 4 * q :=
    ⟨⟨(N 0 % 4).toNat, by omega⟩, by simp only; omega⟩
  have h0 := h
  simp only [IsAdmissible] at h0
  obtain ⟨a, ha⟩ : ∃ a : Fin 5, N 1 = N 0 + a :=
    ⟨⟨(N 1 - N 0).toNat, by omega⟩, by simp only; omega⟩
  obtain ⟨b, hb⟩ : ∃ b : Fin 5, N 2 = N 0 + b :=
    ⟨⟨(N 2 - N 0).toNat, by omega⟩, by simp only; omega⟩
  set M : Fin 3 → ℤ := ![(i : ℤ), i + a, i + b] with hM
  have eN : N = fun k => M k + 4 * q := by
    funext k; fin_cases k <;> simp [M] <;> omega
  have eB : before N j = fun k => before M j k + 4 * q := by
    funext k; simp only [before, eN]; split_ifs <;> ring
  have hadm : ∀ P : Fin 3 → ℤ, IsAdmissible l (fun k => P k + 4 * q) → IsAdmissible l P :=
    fun P hP => by simpa [IsAdmissible] using hP
  have hodd : Odd (N j) ↔ Odd (M j) := by
    rw [eN]; simp [Int.odd_add, show Even (4 : ℤ) from ⟨2, rfl⟩]
  have hlo : lowerPoint N j = lowerPoint M j := by simp only [lowerPoint, hodd]
  have hup : upperPoint N j = upperPoint M j := by simp only [upperPoint, hodd]
  rw [hlo, hup, eB, planeShift_add]
  conv_lhs => enter [1, 2]; rw [eN, planeShift_add]
  conv_lhs => enter [2]; rw [eN, planeShift_add]
  exact planeShift_rule_of_le l i a b j (hadm M (eN ▸ h)) (hadm _ (eB ▸ h'))

end SurfaceKnot.TwistSpun
