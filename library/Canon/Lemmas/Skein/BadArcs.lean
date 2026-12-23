/-
Bad arcs and corner arcs with the states `-`, `+`.
-/
import Canon.Skein.ReducedStated

/-!
# Bad arcs and their corner arcs

A bad arc is a stated tangle isotopic to a corner arc with the states `-`, `+`, so the classes of
the bad arcs are those of these corner arcs.

## Main statements

* `Skein.StatedTangle.IsCornerArc.isBadArc`, `Skein.StatedTangle.IsBadArc.exists_mk_eq`,
  `Skein.StatedSkein.mem_badArcs_iff`.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S) (R : Type*) [CommRing R] (r : Rˣ)

variable {o} in
omit [FiniteDimensional ℝ E] in
/-- A corner arc with the states `-`, `+` is a bad arc. -/
theorem StatedTangle.IsCornerArc.isBadArc {T : StatedTangle I (I.boundary S) ℤˣ}
    (h : T.IsCornerArc o (-1) 1) : T.IsBadArc o :=
  ⟨T, h, rfl⟩

variable {o} in
/-- A bad arc has the class of a corner arc with the states `-`, `+` in the stated skein
algebra. -/
theorem StatedTangle.IsBadArc.exists_mk_eq {T : StatedTangle I (I.boundary S) ℤˣ}
    (h : T.IsBadArc o) :
    ∃ T₀ : StatedTangle I (I.boundary S) ℤˣ, T₀.IsCornerArc o (-1) 1 ∧
      StatedSkein.mk o R r T₀ = StatedSkein.mk o R r T :=
  h.imp fun _ hT => ⟨hT.1, congrArg (fun c => Submodule.Quotient.mk (Finsupp.single c 1)) hT.2⟩

variable {o R r} in
/-- The classes of the bad arcs are the classes of the corner arcs with the states `-`, `+`. -/
theorem StatedSkein.mem_badArcs_iff {x : StatedSkein o R r} :
    x ∈ StatedSkein.badArcs o R r ↔ ∃ T : StatedTangle I (I.boundary S) ℤˣ,
      T.IsCornerArc o (-1) 1 ∧ x = StatedSkein.mk o R r T := by
  refine ⟨fun ⟨T, hT, hx⟩ => ?_, fun ⟨T, hT, hx⟩ => ⟨T, hT.isBadArc, hx⟩⟩
  obtain ⟨T₀, hT₀, e⟩ := hT.exists_mk_eq R r
  exact ⟨T₀, hT₀, hx.trans e.symm⟩

end Skein
