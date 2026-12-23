/-
Rectilinear runs of points that turn at every inner point.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Algebra.Module.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Rectilinear runs

A run is a list of points of the plane in which neighbours differ in exactly one coordinate and
every inner point is a turn.  Runs can be reversed and joined along a common segment.

## Main definitions and results

* `LowDimensionalTopology.IsRun`, `LowDimensionalTopology.Leaves`: runs, and runs that start in a given direction.
* `LowDimensionalTopology.dirVec`: the four directions, counterclockwise from north.
* `LowDimensionalTopology.Leaves.join_both`: a run prolonged at both ends.
-/

noncomputable section

namespace LowDimensionalTopology

/-- The two points differ in exactly one coordinate. -/
def Axis (P Q : ℝ × ℝ) : Prop := P.1 = Q.1 ∧ P.2 ≠ Q.2 ∨ P.1 ≠ Q.1 ∧ P.2 = Q.2

/-- Neighbours differ in one coordinate and every inner point is a turn; there are at least two
points. -/
def IsRun : List (ℝ × ℝ) → Prop
  | [] => False
  | [_] => False
  | [P, Q] => Axis P Q
  | P :: Q :: R :: l => Axis P Q ∧ (P.1 = Q.1 ↔ Q.1 ≠ R.1) ∧ IsRun (Q :: R :: l)

/-- The run starts with a step in the direction `u`. -/
def Leaves (u : ℝ × ℝ) (l : List (ℝ × ℝ)) : Prop :=
  IsRun l ∧ ∃ P Q r, l = P :: Q :: r ∧ ∃ t : ℝ, 0 < t ∧ Q = P + t • u

/-- The four directions, counterclockwise from north. -/
def dirVec (r : ZMod 4) : ℝ × ℝ :=
  if r = 0 then (0, 1) else if r = 1 then (-1, 0) else if r = 2 then (0, -1) else (1, 0)

/-- Two equal steps turn in the same way. -/
private theorem turn_congr {P A B R : ℝ × ℝ} (h : P.1 = A.1 ↔ A.1 ≠ B.1)
    (hBR : A.1 = B.1 ↔ A.1 = R.1) : P.1 = A.1 ↔ A.1 ≠ R.1 := by tauto

/-- Axis steps are symmetric. -/
theorem Axis.symm {P Q : ℝ × ℝ} (h : Axis P Q) : Axis Q P :=
  h.imp (fun h => ⟨h.1.symm, h.2.symm⟩) fun h => ⟨h.1.symm, h.2.symm⟩

/-- A run grows at its far end. -/
theorem IsRun.snoc : ∀ {l : List (ℝ × ℝ)} {P Q R : ℝ × ℝ}, IsRun (l ++ [P, Q]) → Axis Q R →
    (P.1 = Q.1 ↔ Q.1 ≠ R.1) → IsRun (l ++ [P, Q, R])
  | [], P, Q, R, h, h1, h2 => ⟨h, h2, h1⟩
  | [_], P, Q, R, h, h1, h2 => ⟨h.1, h.2.1, h.2.2, h2, h1⟩
  | _ :: B :: l, P, Q, R, h, h1, h2 => by
    have ih := IsRun.snoc (l := B :: l) (P := P) (Q := Q) (R := R)
    cases l with
    | nil => exact ⟨h.1, h.2.1, ih h.2.2 h1 h2⟩
    | cons C l => exact ⟨h.1, h.2.1, ih h.2.2 h1 h2⟩

/-- Runs may be reversed. -/
theorem IsRun.reverse : ∀ {l : List (ℝ × ℝ)}, IsRun l → IsRun l.reverse
  | [], h => h.elim
  | [_], h => h.elim
  | [P, Q], h => Axis.symm h
  | P :: Q :: R :: l, h => by
    have ih := IsRun.reverse h.2.2
    simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append] at ih ⊢
    refine IsRun.snoc ih h.1.symm ?_
    constructor
    · intro e1 e2
      exact (h.2.1.1 e2.symm) e1.symm
    · intro e1
      by_contra e2
      exact e1 (h.2.1.2 fun e => e2 e.symm).symm

/-- Two runs that share a step are joined. -/
theorem IsRun.join : ∀ {l : List (ℝ × ℝ)} {A B R : ℝ × ℝ} {rest : List (ℝ × ℝ)},
    IsRun (l ++ [A, B]) → IsRun (A :: R :: rest) → (A.1 = B.1 ↔ A.1 = R.1) →
      IsRun (l ++ A :: R :: rest)
  | [], _, _, _, _, _, h, _ => h
  | [_], _, _, _, _, h, h', hBR => ⟨h.1, turn_congr h.2.1 hBR, h'⟩
  | P :: Q :: l, A, B, R, rest, h, h', hBR => by
    have ih := IsRun.join (l := Q :: l) (A := A) (B := B) (R := R) (rest := rest)
    cases l with
    | nil => exact ⟨h.1, h.2.1, ih h.2.2 h' hBR⟩
    | cons C l => exact ⟨h.1, h.2.1, ih h.2.2 h' hBR⟩

/-- Positive multiples keep whether the first coordinate moves. -/
private theorem fst_eq_iff_of_smul {A v : ℝ × ℝ} {t : ℝ} (ht : 0 < t) :
    A.1 = (A + t • v).1 ↔ v.1 = 0 := by
  simp [ht.ne']

/-- Two runs are joined along a common first direction. -/
theorem Leaves.join {u v A B : ℝ × ℝ} {l F : List (ℝ × ℝ)} (h : Leaves u (l ++ [A, B]))
    (hB : ∃ t : ℝ, 0 < t ∧ B = A + t • v) (hF : Leaves v (A :: F)) : Leaves u (l ++ A :: F) := by
  obtain ⟨t, ht, rfl⟩ := hB
  obtain ⟨hrun, P', R, rest, heq, s, hs, hR⟩ := hF
  obtain ⟨rfl, rfl⟩ := List.cons.inj heq
  have hiff : A.1 = (A + t • v).1 ↔ A.1 = R.1 := by
    rw [fst_eq_iff_of_smul ht, hR, fst_eq_iff_of_smul hs]
  refine ⟨h.1.join hrun hiff, ?_⟩
  obtain ⟨-, P₀, Q₀, r₀, heq₀, a, ha, hQ₀⟩ := h
  match l, heq₀ with
  | [], heq₀ =>
    simp only [List.nil_append, List.cons.injEq] at heq₀
    obtain ⟨rfl, rfl, -⟩ := heq₀
    refine ⟨A, R, rest, rfl, s / t * a, by positivity, ?_⟩
    have hv : t • v = a • u := add_left_cancel hQ₀
    rw [hR, mul_smul, ← hv, smul_smul, div_mul_cancel₀ _ ht.ne']
  | [x], heq₀ =>
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq₀
    exact ⟨x, A, R :: rest, rfl, a, ha, by rw [heq₀.2.1, heq₀.1]; exact hQ₀⟩
  | x :: y :: l, heq₀ =>
    simp only [List.cons_append, List.cons.injEq] at heq₀
    exact ⟨x, y, _, rfl, a, ha, by rw [heq₀.2.1, heq₀.1]; exact hQ₀⟩

/-- A run whose two first points are those of a run that leaves in a direction leaves so too. -/
theorem Leaves.congr {u P Q : ℝ × ℝ} {r r' : List (ℝ × ℝ)} (h : Leaves u (P :: Q :: r))
    (h' : IsRun (P :: Q :: r')) : Leaves u (P :: Q :: r') := by
  obtain ⟨-, P₀, Q₀, r₀, heq, ht⟩ := h
  simp only [List.cons.injEq] at heq
  obtain ⟨rfl, rfl, -⟩ := heq
  exact ⟨h', P, Q, r', rfl, ht⟩

/-- **A run prolonged at both ends.**  A run from `A` to `A'`, which leaves `A` along `v` and, read
backwards, `A'` along `v'`, is prolonged by runs that reach `A` and `A'` against `v` and `v'`. -/
theorem Leaves.join_both {u u' v v' A A' : ℝ × ℝ} {l l' mid : List (ℝ × ℝ)}
    (hF : Leaves v (A :: (mid ++ [A']))) (hF' : Leaves v' (A' :: (mid.reverse ++ [A])))
    (h : Leaves u (l ++ [A, A + v])) (h' : Leaves u' (l' ++ [A', A' + v'])) :
    Leaves u (l ++ A :: (mid ++ A' :: l'.reverse)) := by
  have hX := h.join ⟨1, one_pos, by rw [one_smul]⟩ hF
  have hXr := hX.1.reverse
  have e : (l ++ A :: (mid ++ [A'])).reverse = A' :: (mid.reverse ++ A :: l.reverse) := by simp
  rw [e] at hXr
  obtain ⟨R, rest, rest', e1, e2⟩ : ∃ R rest rest', mid.reverse ++ [A] = R :: rest ∧
      mid.reverse ++ A :: l.reverse = R :: rest' := by
    cases hm : mid.reverse with
    | nil => exact ⟨A, [], l.reverse, rfl, rfl⟩
    | cons x xs => exact ⟨x, _, _, rfl, rfl⟩
  rw [e1] at hF'
  rw [e2] at hXr
  have hY := (h'.join ⟨1, one_pos, by rw [one_smul]⟩ (hF'.congr hXr)).1.reverse
  have e3 : (l' ++ A' :: R :: rest').reverse = l ++ A :: (mid ++ A' :: l'.reverse) := by
    rw [← e2]
    simp
  rw [e3] at hY
  obtain ⟨-, P₀, Q₀, r₀, heq, ht⟩ := hX
  have hpre : l ++ A :: (mid ++ A' :: l'.reverse) = P₀ :: Q₀ :: (r₀ ++ l'.reverse) := by
    rw [show P₀ :: Q₀ :: (r₀ ++ l'.reverse) = (P₀ :: Q₀ :: r₀) ++ l'.reverse from rfl, ← heq]
    simp
  exact ⟨hY, P₀, Q₀, _, hpre, ht⟩

end LowDimensionalTopology
