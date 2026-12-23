/-
The algebra of paths compared off a set save their ends.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.PushedPath
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic

/-!
# Concatenations off a set

Paths that meet a set at most at their ends are put together at points outside the set, and then
their concatenations and homotopies off the set behave as usual. Paths in the complement are
homotopic off the set when they are homotopic there.

## Main definitions

* `Manifold3.SeifertIsotopy.IsOffInside`

## Main results

* `Manifold3.SeifertIsotopy.IsHomotopicOff.trans_congr`
* `Manifold3.SeifertIsotopy.IsHomotopicOff.trans_assoc`
* `Manifold3.SeifertIsotopy.IsHomotopicOff.of_homotopic_map`
-/

open Set Function Topology
open scoped unitInterval

noncomputable section

namespace Manifold3.SeifertIsotopy

variable {Y : Type*} [TopologicalSpace Y] {P : Set Y} {w x y z : Y}

/-- The inner points of the path avoid the set. -/
def IsOffInside (P : Set Y) (p : Path x y) : Prop :=
  ∀ u : I, 0 < u → u < 1 → p u ∉ P

namespace IsOffInside

variable {p : Path x y} {q : Path y z}

theorem mono {P' : Set Y} (hp : IsOffInside P p) (hP : P' ⊆ P) : IsOffInside P' p :=
  fun u h0 h1 hm => hp u h0 h1 (hP hm)

theorem symm (hp : IsOffInside P p) : IsOffInside P p.symm := fun u h0 h1 =>
  hp (σ u) (by rw [← unitInterval.symm_one]; exact unitInterval.strictAnti_symm h1)
    (by rw [← unitInterval.symm_zero]; exact unitInterval.strictAnti_symm h0)

theorem trans (hp : IsOffInside P p) (hq : IsOffInside P q) (hy : y ∉ P) :
    IsOffInside P (p.trans q) := fun u h0 h1 => by
  have h0' : (0 : ℝ) < u := h0
  have h1' : (u : ℝ) < 1 := h1
  rw [Path.trans_apply]
  split_ifs with hu
  · rcases hu.eq_or_lt with he | hlt
    · rwa [show (⟨2 * (u : ℝ), _⟩ : I) = 1 from Subtype.ext (by
        show 2 * (u : ℝ) = 1
        linarith), p.target]
    · exact hp _ (show (0 : ℝ) < 2 * u by linarith) (show 2 * (u : ℝ) < 1 by linarith)
  · exact hq _ (show (0 : ℝ) < 2 * (u : ℝ) - 1 by linarith [not_le.1 hu])
      (show 2 * (u : ℝ) - 1 < 1 by linarith)

/-- A path of the complement. -/
theorem of_forall (hp : ∀ u, p u ∉ P) : IsOffInside P p :=
  fun u _ _ => hp u

end IsOffInside

namespace IsHomotopicOff

variable {p p' : Path x y} {q q' : Path y z}

theorem left (h : IsHomotopicOff P p p') : IsOffInside P p := fun u h0 h1 => by
  obtain ⟨H, hH⟩ := h
  simpa using hH 0 u h0 h1

theorem right (h : IsHomotopicOff P p p') : IsOffInside P p' :=
  h.symm.left

/-- Homotopies off the set are put together at a point outside it. -/
theorem trans_congr (h : IsHomotopicOff P p p') (h' : IsHomotopicOff P q q') (hy : y ∉ P) :
    IsHomotopicOff P (p.trans q) (p'.trans q') := by
  obtain ⟨H, hH⟩ := h
  obtain ⟨H', hH'⟩ := h'
  refine ⟨H.hcomp H', fun s u h0 h1 => ?_⟩
  have h0' : (0 : ℝ) < u := h0
  have h1' : (u : ℝ) < 1 := h1
  rw [Path.Homotopy.hcomp_apply]
  split_ifs with hu
  · rcases hu.eq_or_lt with he | hlt
    · rwa [Path.Homotopy.eval, show (⟨2 * (u : ℝ), _⟩ : I) = 1 from Subtype.ext (by
        show 2 * (u : ℝ) = 1
        linarith), Path.target]
    · exact hH _ _ (show (0 : ℝ) < 2 * u by linarith) (show 2 * (u : ℝ) < 1 by linarith)
  · exact hH' _ _ (show (0 : ℝ) < 2 * (u : ℝ) - 1 by linarith [not_le.1 hu])
      (show 2 * (u : ℝ) - 1 < 1 by linarith)

/-- Homotopies off the set may be run backwards. -/
theorem symm₂ (h : IsHomotopicOff P p p') : IsHomotopicOff P p.symm p'.symm := by
  obtain ⟨H, hH⟩ := h
  exact ⟨H.symm₂, fun s u h0 h1 => hH _ (σ u)
    (by rw [← unitInterval.symm_one]; exact unitInterval.strictAnti_symm h1)
    (by rw [← unitInterval.symm_zero]; exact unitInterval.strictAnti_symm h0)⟩

/-- Concatenation is associative off the set. -/
theorem trans_assoc {p : Path w x} {q : Path x y} {r : Path y z}
    (h : IsOffInside P (p.trans (q.trans r))) :
    IsHomotopicOff P ((p.trans q).trans r) (p.trans (q.trans r)) := by
  refine symm ?_
  rw [Path.Homotopy.trans_assoc_reparam p q r]
  refine ⟨Path.Homotopy.reparam _ _ _ _ _, fun s u h0 h1 => h _ ?_ ?_⟩
  · have h0' : (0 : ℝ) < u := h0
    show (0 : ℝ) < (σ s : ℝ) * u + s * Path.Homotopy.transAssocReparamAux u
    have hf : 0 < Path.Homotopy.transAssocReparamAux u := by
      unfold Path.Homotopy.transAssocReparamAux
      split_ifs <;> linarith
    rw [unitInterval.coe_symm_eq]
    rcases s.2.1.eq_or_lt with he | hs
    · rw [← he]
      linarith
    · nlinarith [s.2.2, mul_pos hs hf]
  · have h1' : (u : ℝ) < 1 := h1
    show (σ s : ℝ) * u + s * Path.Homotopy.transAssocReparamAux u < 1
    have hf : Path.Homotopy.transAssocReparamAux u < 1 := by
      unfold Path.Homotopy.transAssocReparamAux
      split_ifs <;> linarith
    rw [unitInterval.coe_symm_eq]
    rcases s.2.1.eq_or_lt with he | hs
    · rw [← he]
      linarith
    · nlinarith [s.2.2, mul_lt_mul_of_pos_left hf hs]

/-- Paths that are homotopic in a space over the complement of the set. -/
theorem of_homotopic_map {X : Type*} [TopologicalSpace X] (f : C(X, Y)) (hf : ∀ a, f a ∉ P)
    {a b : X} {p p' : Path a b} (h : p.Homotopic p') :
    IsHomotopicOff P (p.map f.continuous) (p'.map f.continuous) :=
  h.elim fun H => ⟨H.map f, fun s u _ _ => hf (H (s, u))⟩

/-- A homotopy off the set between paths with renamed ends. -/
theorem cast {x' y' : Y} (h : IsHomotopicOff P p p') (hx : x' = x) (hy : y' = y) :
    IsHomotopicOff P (p.cast hx hy) (p'.cast hx hy) := by
  subst hx hy
  exact h

end IsHomotopicOff

end Manifold3.SeifertIsotopy
