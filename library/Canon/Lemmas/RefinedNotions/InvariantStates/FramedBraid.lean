/-
The framed braid of a diffeomorphism of a standard marked sphere that fixes the first point.
-/
import Canon.Lemmas.Braid.GeneratorInduction
import Canon.Lemmas.RefinedNotions.InvariantStates.Generation

/-!
# Framed braids of diffeomorphisms

A diffeomorphism of the standard marked sphere that fixes the first point moves the other points
like the strands of a braid, and turns the ray at each of them a number of times.

## Main definitions and results

* `RefinedNotions.InvariantStates.HasBraid φ β t`: `φ` moves the points like `β`, and the ray at the
  point `i` makes `t i` turns.
* `RefinedNotions.InvariantStates.exists_hasBraid`: every diffeomorphism that fixes the first point has
  a framed braid.
* `RefinedNotions.InvariantStates.exists_hasBraid_diffeo`: every framed braid is that of a
  diffeomorphism.
-/

open BordismB BordismB.MarkedSurface Braid
open Braid.BraidGroup (toPerm)
open FarTopology.ConformalBlocks.PlanarMotion
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions.InvariantStates

variable {n : ℕ}

/-- The diffeomorphism `φ` of the standard marked sphere fixes the first point and **has the framed
braid** `(β, t)`: up to isotopy it moves the other points, read from the last one to the first, like
the strands of the braid `β`, and turns the ray at the point `i` by `t i` full turns. -/
inductive HasBraid : Morphism.MarkedDiffeo (standardSphere (n + 1)) (standardSphere (n + 1)) →
    BraidGroup n → (Fin n → ℤ) → Prop
  | refl : HasBraid ⟨Diffeomorph.refl _ _ _, Morphism.isMarkedDiffeo_refl _⟩ 1 0
  | turn (l : Fin n) : HasBraid (pointTurn (n + 1) l.rev.succ 1) 1 fun i => if i = l then 1 else 0
  | half (hn : 2 ≤ n + 1) (i : Fin (n - 1)) :
      HasBraid (halfTurn (n + 1) hn (leftMark i).succ) (BraidGroup.σ i.rev) 0
  | trans {φ ψ : Morphism.MarkedDiffeo (standardSphere (n + 1)) (standardSphere (n + 1))}
      {β γ : BraidGroup n} {t t' : Fin n → ℤ} : HasBraid φ β t → HasBraid ψ γ t' →
        HasBraid (φ.trans ψ) (γ * β) fun i => t i + t' (toPerm n β i)
  | symm {φ : Morphism.MarkedDiffeo (standardSphere (n + 1)) (standardSphere (n + 1))}
      {β : BraidGroup n} {t : Fin n → ℤ} : HasBraid φ β t →
        HasBraid ⟨φ.1.symm, φ.2.symm⟩ β⁻¹ fun i => -t (toPerm n β⁻¹ i)
  | isotopic {φ ψ : Morphism.MarkedDiffeo (standardSphere (n + 1)) (standardSphere (n + 1))}
      {β : BraidGroup n} {t : Fin n → ℤ} : Morphism.Isotopic φ ψ → HasBraid φ β t → HasBraid ψ β t

/-- The numbers of turns matter only point by point. -/
theorem HasBraid.congr {φ : Morphism.MarkedDiffeo (standardSphere (n + 1)) (standardSphere (n + 1))}
    {β : BraidGroup n} {t t' : Fin n → ℤ} (h : HasBraid φ β t) (e : ∀ i, t i = t' i) :
    HasBraid φ β t' :=
  funext e ▸ h

/-- Every diffeomorphism that fixes the first point has a framed braid. -/
theorem exists_hasBraid
    {φ : Morphism.MarkedDiffeo (standardSphere (n + 1)) (standardSphere (n + 1))}
    (h : φ.1 (standardPoint (n + 1) 0) = standardPoint (n + 1) 0) : ∃ β t, HasBraid φ β t :=
  induction_of_apply_first (Q := fun φ => ∃ β t, HasBraid φ β t)
    (fun _ _ hi ⟨_, _, h⟩ => ⟨_, _, h.isotopic hi⟩) ⟨_, _, .refl⟩
    (fun _ _ ⟨_, _, h⟩ ⟨_, _, h'⟩ => ⟨_, _, h.trans h'⟩) (fun _ ⟨_, _, h⟩ => ⟨_, _, h.symm⟩)
    (fun l => ⟨_, _, by simpa using HasBraid.turn l.rev⟩) (fun hn i => ⟨_, _, .half hn i⟩) h

/-- Turns of the rays without a motion of the points. -/
theorem exists_hasBraid_one (t : Fin n → ℤ) :
    ∃ φ : Morphism.MarkedDiffeo (standardSphere (n + 1)) (standardSphere (n + 1)),
      HasBraid φ 1 t := by
  have hneg {φ : Morphism.MarkedDiffeo (standardSphere (n + 1)) (standardSphere (n + 1))} {t}
      (h : HasBraid φ 1 t) : HasBraid ⟨φ.1.symm, φ.2.symm⟩ 1 (-t) := by
    have := h.symm
    simp only [inv_one, map_one] at this
    exact this
  have hadd {φ ψ : Morphism.MarkedDiffeo (standardSphere (n + 1)) (standardSphere (n + 1))} {t t'}
      (h : HasBraid φ 1 t) (h' : HasBraid ψ 1 t') : HasBraid (φ.trans ψ) 1 (t + t') := by
    have := h.trans h'
    simp only [mul_one, map_one] at this
    exact this
  have hsingle (l : Fin n) (c : ℤ) :
      ∃ φ : Morphism.MarkedDiffeo (standardSphere (n + 1)) (standardSphere (n + 1)),
        HasBraid φ 1 fun i => if i = l then c else 0 := by
    induction c using Int.induction_on with
    | zero => exact ⟨_, HasBraid.refl.congr fun i => (ite_self _).symm⟩
    | succ c h =>
      obtain ⟨φ, h⟩ := h
      exact ⟨_, (hadd h (.turn l)).congr fun i => by by_cases hi : i = l <;> simp [hi]⟩
    | pred c h =>
      obtain ⟨φ, h⟩ := h
      exact ⟨_, (hadd h (hneg (.turn l))).congr fun i => by
        by_cases hi : i = l <;> simp [hi, sub_eq_add_neg]⟩
  classical
  have hs (s : Finset (Fin n)) :
      ∃ φ : Morphism.MarkedDiffeo (standardSphere (n + 1)) (standardSphere (n + 1)),
        HasBraid φ 1 fun i => if i ∈ s then t i else 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨_, HasBraid.refl.congr fun i => by simp⟩
    | insert l s hl h =>
      obtain ⟨φ, h⟩ := h
      obtain ⟨ψ, h'⟩ := hsingle l (t l)
      refine ⟨_, (hadd h h').congr fun i => ?_⟩
      by_cases hi : i = l
      · subst hi
        simp [hl]
      · simp [hi]
  simpa using hs Finset.univ

/-- Every framed braid is that of a diffeomorphism. -/
theorem exists_hasBraid_diffeo (β : BraidGroup n) (t : Fin n → ℤ) :
    ∃ φ : Morphism.MarkedDiffeo (standardSphere (n + 1)) (standardSphere (n + 1)),
      HasBraid φ β t := by
  suffices h : ∃ φ t', HasBraid φ β t' by
    obtain ⟨φ, t', h⟩ := h
    obtain ⟨ψ, h'⟩ := exists_hasBraid_one fun i => t i - t' i
    refine ⟨ψ.trans φ, ?_⟩
    have := h'.trans h
    simpa using this
  induction β using BraidGroup.induction_σ with
  | one => exact ⟨_, _, .refl⟩
  | gen i => exact ⟨_, _, by simpa using HasBraid.half (by have := i.isLt; omega) i.rev⟩
  | mul β γ h h' =>
    obtain ⟨φ, t, h⟩ := h
    obtain ⟨ψ, t', h'⟩ := h'
    exact ⟨_, _, h'.trans h⟩
  | inv β h =>
    obtain ⟨φ, t, h⟩ := h
    exact ⟨_, _, h.symm⟩

end RefinedNotions.InvariantStates
