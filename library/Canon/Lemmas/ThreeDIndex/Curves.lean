/-
Multicurves on the cusps of small ideal triangulations.
-/
import Canon.Lemmas.ThreeDIndex.Examples
import Canon.ThreeDIndex.NormalMulticurve

/-!
# Multicurves on small cusp triangulations

* `meridian`, `longitude`, `oppositePair`, `vertexCircle`, `circleAndMeridian`: multicurves on
  the cusp of the figure-eight knot.
* `sameComponent_iff_label`: the components of a multicurve from a labelling of its arcs.
-/

noncomputable section

open Finset Equiv

namespace TuraevViro.GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

namespace NormalMulticurve

/-- A labelling of the arcs that is constant along crossings, and joins equal labels by chains,
gives the components. -/
theorem sameComponent_iff_label (γ : T.NormalMulticurve) {κ : Type*}
    (label : T.Tet × Fin 4 × Fin 4 × ℕ → κ)
    (hinv : ∀ (f : T.Face) (π : Perm (Fin 4)), Perm.sign π = 1 → π 1 = (T.side (f, false)).2 →
      ∀ p ∈ List.zip (γ.crossingArcs (T.side (f, false)).1 π)
        (γ.crossingArcs (T.side (f, true)).1 (T.perm f * π * Equiv.swap 2 3)).reverse,
        label ((T.side (f, false)).1, π 0, p.1) =
          label ((T.side (f, true)).1, T.perm f (π 0), p.2))
    (root : κ → T.Tet × Fin 4 × Fin 4 × ℕ) (rank : T.Tet × Fin 4 × Fin 4 × ℕ → ℕ)
    (hroot : ∀ t a c, ∀ i : Fin (γ.arcs t a c).length,
      (t, a, c, (i : ℕ)) = root (label (t, a, c, i)) ∨
        ∃ t' a' c', ∃ j : Fin (γ.arcs t' a' c').length,
          rank (t', a', c', j) < rank (t, a, c, i) ∧
            (γ.ArcLink (t, a, c, i) (t', a', c', j) ∨ γ.ArcLink (t', a', c', j) (t, a, c, i)))
    {t : T.Tet} {a c : Fin 4} {i : ℕ} (hi : i < (γ.arcs t a c).length)
    {t' : T.Tet} {a' c' : Fin 4} {i' : ℕ} (hi' : i' < (γ.arcs t' a' c').length) :
    γ.SameComponent (t, a, c, i) (t', a', c', i') ↔
      label (t, a, c, i) = label (t', a', c', i') := by
  have hl : ∀ x y, γ.ArcLink x y → label x = label y := by
    rintro ⟨x, x', x''⟩ ⟨y, y', y''⟩ ⟨f, π, hs, h1, hx, hx', hy, hy', hm⟩
    obtain rfl : x = (T.side (f, false)).1 := hx
    obtain rfl : x' = π 0 := hx'
    obtain rfl : y = (T.side (f, true)).1 := hy
    obtain rfl : y' = T.perm f (π 0) := hy'
    exact hinv f π hs h1 _ hm
  have reach : ∀ n t a c, ∀ i : Fin (γ.arcs t a c).length, rank (t, a, c, i) = n →
      γ.SameComponent (t, a, c, i) (root (label (t, a, c, i))) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro t a c i hn
      obtain e | ⟨t', a', c', j, hj, hr⟩ := hroot t a c i
      · rw [← e]
        exact Relation.EqvGen.refl _
      · have h := ih _ (hn ▸ hj) t' a' c' j rfl
        obtain hr | hr := hr
        · rw [hl _ _ hr]
          exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ hr) h
        · rw [← hl _ _ hr]
          exact Relation.EqvGen.trans _ _ _
            (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hr)) h
  refine ⟨fun h => ?_, fun e => ?_⟩
  · generalize (t, a, c, i) = x, (t', a', c', i') = y at h
    induction h with
    | rel x y h => exact hl x y h
    | refl x => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih ih' => exact ih.trans ih'
  · have h := reach _ t a c ⟨i, hi⟩ rfl
    have h' := reach _ t' a' c' ⟨i', hi'⟩ rfl
    rw [e] at h
    exact Relation.EqvGen.trans _ _ _ h (Relation.EqvGen.symm _ _ h')

/-- The signed numbers of the arcs with the label `k` at the corners. -/
@[reducible] def labelWeight (γ : T.NormalMulticurve) {κ : Type*} [DecidableEq κ]
    (label : T.Tet × Fin 4 × Fin 4 × ℕ → κ) (k : κ) (t : T.Tet) (a c : Fin 4) : ℤ :=
  ∑ j : Fin (γ.arcs t a c).length,
    if k = label (t, a, c, j) then (if (γ.arcs t a c)[j] then 1 else -1) else 0

/-- The turnings of a component, from a labelling of the arcs. -/
theorem componentTurning_eq (γ : T.NormalMulticurve) {κ : Type*} [DecidableEq κ]
    (label : T.Tet × Fin 4 × Fin 4 × ℕ → κ)
    (h : ∀ {t a c i} (_ : i < (γ.arcs t a c).length) {t' a' c' i'}
      (_ : i' < (γ.arcs t' a' c').length), γ.SameComponent (t, a, c, i) (t', a', c', i') ↔
        label (t, a, c, i) = label (t', a', c', i'))
    {t : T.Tet} {a c : Fin 4} {i : ℕ} (hi : i < (γ.arcs t a c).length) :
    γ.componentTurning (t, a, c, i) = γ.labelWeight label (label (t, a, c, i)) := by
  classical
  funext t' a' c'
  refine Finset.sum_congr rfl fun j _ => ?_
  exact ite_congr (propext (h hi j.2)) (fun _ => rfl) fun _ => rfl

end NormalMulticurve

namespace IndexExamples

open IdealExamples

/-- A meridian of the figure-eight knot: the two arcs of `shortLoop`. -/
abbrev meridian : figureEight.NormalMulticurve where
  arcs t a c := if (t, a, c) = (false, 0, 1) then [true]
    else if (t, a, c) = (true, 2, 0) then [false] else []
  arcs_self := by decide
  arcs_ideal _ _ _ h := absurd trivial h
  sign_perm := by decide
  glue := by unfold sideCrossings; decide +kernel

/-- The meridian in the other direction. -/
abbrev meridianReverse : figureEight.NormalMulticurve where
  arcs t a c := if (t, a, c) = (false, 0, 1) then [false]
    else if (t, a, c) = (true, 2, 0) then [true] else []
  arcs_self := by decide
  arcs_ideal _ _ _ h := absurd trivial h
  sign_perm := by decide
  glue := by unfold sideCrossings; decide +kernel

/-- A longitude of the figure-eight knot, with one arc in each triangle. -/
abbrev longitude : figureEight.NormalMulticurve where
  arcs t a c := if c = (if t then ![1, 0, 1, 0] a else ![2, 0, 0, 2] a) then [t] else []
  arcs_self := by decide
  arcs_ideal _ _ _ h := absurd trivial h
  sign_perm := by decide
  glue := by unfold sideCrossings; decide +kernel

/-- Two parallel meridians in opposite directions. -/
abbrev oppositePair : figureEight.NormalMulticurve where
  arcs t a c := if (t, a, c) = (false, 0, 1) ∨ (t, a, c) = (true, 2, 0) then [true, false] else []
  arcs_self := by decide
  arcs_ideal _ _ _ h := absurd trivial h
  sign_perm := by decide
  glue := by unfold sideCrossings; decide +kernel

/-- Two parallel meridians in one direction. -/
abbrev doubleMeridian : figureEight.NormalMulticurve where
  arcs t a c := if (t, a, c) = (false, 0, 1) then [true, true]
    else if (t, a, c) = (true, 2, 0) then [false, false] else []
  arcs_self := by decide
  arcs_ideal _ _ _ h := absurd trivial h
  sign_perm := by decide
  glue := by unfold sideCrossings; decide +kernel

/-- The anticlockwise circle around a vertex of the cusp triangulation. -/
abbrev vertexCircle (v : Fin 4) : figureEight.NormalMulticurve where
  arcs t a c := if a ≠ c ∧ vertexNumber (t, a, c) = v then [true] else []
  arcs_self := by revert v; decide
  arcs_ideal _ _ _ h := absurd trivial h
  sign_perm := by decide
  glue := by revert v; unfold sideCrossings; decide +kernel

/-- A meridian outside a circle around a vertex that it passes. -/
abbrev circleAndMeridian : figureEight.NormalMulticurve where
  arcs t a c := (if a ≠ c ∧ vertexNumber (t, a, c) = 1 then [true] else []) ++ meridian.arcs t a c
  arcs_self := by decide
  arcs_ideal _ _ _ h := absurd trivial h
  sign_perm := by decide
  glue := by unfold sideCrossings; decide +kernel

/-- The empty multicurve. -/
abbrev emptyCurve : figureEight.NormalMulticurve where
  arcs _ _ _ := []
  arcs_self := by decide
  arcs_ideal _ _ _ h := absurd trivial h
  sign_perm := by decide
  glue := by unfold sideCrossings; decide +kernel

/-- The circle around a vertex of one of the spheres of the oriented double. -/
abbrev doubleCircle : orientedDouble.NormalMulticurve where
  arcs t a c := if (t, a, c) = (false, 0, 1) ∨ (t, a, c) = (true, 1, 0) then [true] else []
  arcs_self := by decide
  arcs_ideal _ _ _ h := absurd trivial h
  sign_perm := by decide
  glue := by unfold sideCrossings; decide +kernel

end IndexExamples

end TuraevViro.GluedTetrahedra

end
