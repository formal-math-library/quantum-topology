/-
Transversality of moving submanifolds.
-/
import Canon.Manifold.Intersection
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Transversality of moving maps

Two maps to `X` which move with a parameter in `P` are transverse as moving maps if their tracks in
`P × X` are transverse.  This is so if they are transverse at the time in question, and over a point
it is the same.

## Main results

* `SkeinsOnBranes.surjective_sumDeriv_track`: maps that are transverse at one time are so as moving
  maps.
* `SkeinsOnBranes.surjective_sumDeriv_of_track`: the converse over a point.
-/

open scoped Manifold

namespace SkeinsOnBranes

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {E HX X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace HX]
  {J : ModelWithCorners ℝ E HX} [TopologicalSpace X] [ChartedSpace HX X] [IsManifold J 1 X]
  {EA HA A : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [TopologicalSpace HA]
  {IA : ModelWithCorners ℝ EA HA} [TopologicalSpace A] [ChartedSpace HA A] [IsManifold IA 1 A]
  {EB HB B : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB 1 B]
  {f : P → A → X} {g : P → B → X} {s : P} {a : A} {b : B}

omit [IsManifold J 1 X] [IsManifold IA 1 A] in
/-- The differential of the track of a moving map. -/
theorem mfderiv_track
    (hf : MDifferentiableAt (𝓘(ℝ, P).prod IA) J (fun q : P × A => f q.1 q.2) (s, a)) (t : P)
    (v : EA) :
    (show P × E from mfderiv (𝓘(ℝ, P).prod IA) (𝓘(ℝ, P).prod J)
      (fun q : P × A => (q.1, f q.1 q.2)) (s, a) (t, v)) =
      (t, (show E from mfderiv 𝓘(ℝ, P) J (fun s => f s a) s t) +
        (show E from mfderiv IA J (f s) a v)) := by
  rw [mfderiv_prodMk mdifferentiableAt_fst hf, mfderiv_fst]
  exact Prod.ext rfl (mfderiv_prod_eq_add_apply (v := (t, v)) hf)

/-- **Maps that are transverse at one time** are transverse there as moving maps. -/
theorem surjective_sumDeriv_track
    (hf : MDifferentiableAt (𝓘(ℝ, P).prod IA) J (fun q : P × A => f q.1 q.2) (s, a))
    (hg : MDifferentiableAt (𝓘(ℝ, P).prod IB) J (fun q : P × B => g q.1 q.2) (s, b))
    (h : Function.Surjective (Manifold.sumDeriv IA IB J (f s) (g s) a b)) :
    Function.Surjective (Manifold.sumDeriv (𝓘(ℝ, P).prod IA) (𝓘(ℝ, P).prod IB) (𝓘(ℝ, P).prod J)
      (fun q : P × A => (q.1, f q.1 q.2)) (fun q : P × B => (q.1, g q.1 q.2)) (s, a) (s, b)) := by
  rintro ⟨t, x⟩
  let T : P →L[ℝ] E := mfderiv 𝓘(ℝ, P) J (fun s => f s a) s
  let T' : P →L[ℝ] E := mfderiv 𝓘(ℝ, P) J (fun s => g s b) s
  let D : EA →L[ℝ] E := mfderiv IA J (f s) a
  let D' : EB →L[ℝ] E := mfderiv IB J (g s) b
  obtain ⟨⟨v, w⟩, hvw⟩ := h (x - T t)
  replace hvw : D v + D' w = x - T t := hvw
  refine ⟨((t, v), (0, w)), (congrArg₂ (· + ·) (mfderiv_track hf t v)
    (mfderiv_track hg 0 w)).trans ?_⟩
  change (t, T t + D v) + ((0 : P), T' 0 + D' w) = (t, x)
  rw [map_zero, zero_add, Prod.mk_add_mk, add_zero, add_assoc, hvw, add_sub_cancel]

/-- Over a point, moving maps are transverse only if they are so at the one time. -/
theorem surjective_sumDeriv_of_track [Subsingleton P]
    (hf : MDifferentiableAt (𝓘(ℝ, P).prod IA) J (fun q : P × A => f q.1 q.2) (s, a))
    (hg : MDifferentiableAt (𝓘(ℝ, P).prod IB) J (fun q : P × B => g q.1 q.2) (s, b))
    (h : Function.Surjective (Manifold.sumDeriv (𝓘(ℝ, P).prod IA) (𝓘(ℝ, P).prod IB)
      (𝓘(ℝ, P).prod J) (fun q : P × A => (q.1, f q.1 q.2)) (fun q : P × B => (q.1, g q.1 q.2))
        (s, a) (s, b))) :
    Function.Surjective (Manifold.sumDeriv IA IB J (f s) (g s) a b) := by
  intro x
  let T : P →L[ℝ] E := mfderiv 𝓘(ℝ, P) J (fun s => f s a) s
  let T' : P →L[ℝ] E := mfderiv 𝓘(ℝ, P) J (fun s => g s b) s
  let D : EA →L[ℝ] E := mfderiv IA J (f s) a
  let D' : EB →L[ℝ] E := mfderiv IB J (g s) b
  obtain ⟨⟨⟨t, v⟩, t', w⟩, h⟩ := h (0, x)
  have h1 : (t, T t + D v) + (t', T' t' + D' w) = ((0 : P), x) :=
    (congrArg₂ (· + ·) (mfderiv_track hf t v) (mfderiv_track hg t' w)).symm.trans h
  refine ⟨(v, w), ?_⟩
  change D v + D' w = x
  have h2 : T t + D v + (T' t' + D' w) = x := congrArg Prod.snd h1
  rwa [Subsingleton.elim t 0, Subsingleton.elim t' 0, map_zero, map_zero, zero_add, zero_add] at h2

end SkeinsOnBranes
