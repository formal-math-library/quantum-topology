/-
The matching equations of a carrier and the bound on its indecomposable weights.
-/
import Canon.Lemmas.NormalSurfaces.Hilbert.Indecomposable
import Canon.Lemmas.NormalSurfaces.Knottedness.Carrier

/-!
# Indecomposable weights

The conditions on a weight of a carrier are linear equations with coefficients at most three in
absolute value, one unknown for each point of the carrier. So a weight that is no sum of two nonzero
ones has numerals of length polynomial in the number of points.

## Main definitions

* `Carrier.equations`: the equations.
* `Carrier.IsIndecomposable`: a nonzero weight that is no sum of two nonzero ones.

## Main results

* `Carrier.IsIndecomposable.apply_le`: the bound.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Carrier

open scoped Classical

variable {C : PatternedComplex} (R : C.Carrier)

/-- The coefficients of a sum over a set of points. -/
noncomputable def sumCoeff (p : Point R.count → Prop) : Point R.count → ℤ :=
  fun x => if p x then 1 else 0

/-- The arcs from one dart to another. -/
def IsPairPoint (d e : Fin C.size) (x : Point R.count) : Prop :=
  x.1 = d ∧ (R.arc x).1 = e

/-- The conditions on a weight as linear equations. -/
noncomputable def equations : List (Point R.count → ℤ) :=
  (Finset.univ : Finset (Point R.count)).toList.map
      (fun p => R.sumCoeff (· = R.arc p) - R.sumCoeff (· = p)) ++
    (Finset.univ : Finset (Point R.count)).toList.map
      (fun p => R.sumCoeff (· = R.flipPoint p) - R.sumCoeff (· = p)) ++
    ((Finset.univ : Finset (Fin C.size × Fin C.size)).filter
      fun de => C.kind de.1 = .glued).toList.map fun de =>
        R.sumCoeff (R.IsPairPoint de.1 de.2) -
          R.sumCoeff (R.IsPairPoint (C.glue de.1) (C.glue de.2))

variable {R}

/-- A sum over a set of points as a linear form. -/
theorem sum_sumCoeff (p : Point R.count → Prop) (w : Point R.count → ℕ) :
    ∑ x, R.sumCoeff p x * (w x : ℤ) = ∑ x with p x, (w x : ℤ) := by
  simp [sumCoeff, Finset.sum_filter]

/-- The copies between two darts as a sum over points. -/
theorem sum_isPairPoint (w : Point R.count → ℕ) (d e : Fin C.size) :
    ∑ x with R.IsPairPoint d e x, (w x : ℤ) = (R.pairWeight w d e : ℤ) := by
  rw [pairWeight, Nat.cast_sum]
  refine (Finset.sum_bij (fun i _ => (⟨d, i⟩ : Point R.count))
    (fun i hi => Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl, (Finset.mem_filter.1 hi).2⟩)
    (fun i _ j _ h => eq_of_heq (Sigma.ext_iff.1 h).2) (fun x hx => ?_) fun i _ => rfl).symm
  obtain ⟨d', i⟩ := x
  obtain ⟨-, h₁, h₂⟩ := Finset.mem_filter.1 hx
  simp only at h₁
  subst h₁
  exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, h₂⟩, rfl⟩

/-- The sum over one point. -/
theorem sum_eq_apply (w : Point R.count → ℕ) (p : Point R.count)
    [DecidablePred fun x : Point R.count => x = p] :
    ∑ x with x = p, (w x : ℤ) = w p := by
  rw [Finset.sum_filter]
  refine (Finset.sum_eq_single p (fun x _ hne => if_neg hne)
    fun h => absurd (Finset.mem_univ p) h).trans (if_pos rfl)

/-- **The equations are the conditions on a weight.** -/
theorem solvesAll_equations_iff (w : Point R.count → ℕ) :
    NormalSurface.SolvesAll R.equations w ↔ R.SolvesMatching w := by
  have key : ∀ p q : Point R.count → Prop,
      ∑ x, (R.sumCoeff p - R.sumCoeff q) x * (w x : ℤ) = 0 ↔
        ∑ x with p x, (w x : ℤ) = ∑ x with q x, (w x : ℤ) := fun p q => by
    simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, sum_sumCoeff, sub_eq_zero]
  constructor
  · intro h
    refine ⟨⟨fun p => ?_, fun p => ?_⟩, fun d hd e => ?_⟩
    · have := (key _ _).1 (h _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_map.2 ⟨p, Finset.mem_toList.2 (Finset.mem_univ p), rfl⟩))))
      rw [sum_eq_apply, sum_eq_apply] at this
      exact_mod_cast this
    · have := (key _ _).1 (h _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.2 ⟨p, Finset.mem_toList.2 (Finset.mem_univ p), rfl⟩))))
      rw [sum_eq_apply, sum_eq_apply] at this
      exact_mod_cast this
    · have := (key _ _).1 (h _ (List.mem_append_right _ (List.mem_map.2 ⟨(d, e),
        Finset.mem_toList.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hd⟩), rfl⟩)))
      rw [sum_isPairPoint, sum_isPairPoint] at this
      exact_mod_cast this
  · intro h a ha
    simp only [equations, List.mem_append, List.mem_map, Finset.mem_toList] at ha
    rcases ha with (⟨p, -, rfl⟩ | ⟨p, -, rfl⟩) | ⟨de, hde, rfl⟩
    · exact (key _ _).2 (by rw [sum_eq_apply, sum_eq_apply, h.arc])
    · exact (key _ _).2 (by rw [sum_eq_apply, sum_eq_apply, h.flip])
    · exact (key _ _).2 (by
        rw [sum_isPairPoint, sum_isPairPoint, h.matching _ (Finset.mem_filter.1 hde).2])

/-- The coefficients are small. -/
theorem abs_equations_le {a : Point R.count → ℤ} (ha : a ∈ R.equations) (x : Point R.count) :
    |a x| ≤ 1 := by
  simp only [equations, List.mem_append, List.mem_map] at ha
  rcases ha with (⟨p, -, rfl⟩ | ⟨p, -, rfl⟩) | ⟨de, -, rfl⟩ <;>
    simp only [Pi.sub_apply, sumCoeff] <;> split_ifs <;> norm_num

variable (R) in
/-- A nonzero weight that is no sum of two nonzero ones. -/
def IsIndecomposable (w : Point R.count → ℕ) : Prop :=
  NormalSurface.IsIndecomposableSolution R.equations w

/-- **An indecomposable weight is short.** -/
theorem IsIndecomposable.apply_le {w : Point R.count → ℕ} (h : R.IsIndecomposable w)
    (x : Point R.count) :
    w x ≤ 2 ^ (Fintype.card (Point R.count) * (Fintype.card (Point R.count) + 3)) :=
  (apply_le_hilbertBound h (fun _ ha => abs_equations_le ha) x).trans
    (hilbertBound_le_two_pow 1 _)

end NormalSurfaces.Knottedness.PatternedComplex.Carrier
