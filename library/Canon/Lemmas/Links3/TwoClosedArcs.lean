/-
Oriented planar arc diagrams with two closed arcs, side by side or one inside the other.
-/
import Canon.Lemmas.BarNatan.OrientedPlanarArcDiagram
import Canon.Lemmas.BarNatan.PlanarArcDiagram

/-!
# Two closed arcs in a disk

`BarNatan.OrientedPlanarArcCode.twoClosedArcs nested a b` is a record of the disk without holes and
without marked points with two closed arcs, directed as `a` and `b` say.  The second arc lies inside
the first when `nested` is true, and beside it otherwise.
-/

namespace BarNatan

/-- Two closed arcs without their directions: the region `0` borders the outer circle, the first
arc encloses the region `1`, and the second arc encloses the region `2`. -/
def PlanarArcCode.twoClosedArcs (nested : Bool) :
    PlanarArcCode (Fin 0) (fun i => ((fun i => i.elim0 : Fin 0 → List Bool) i).length) 0 :=
  .mk ⟨fun x => x, fun _ => rfl, fun x => x.elim (fun q => q.elim0) (fun y => y.1.elim0), 2⟩
    3 (fun _ => 0) (fun _ => 0) ![s(0, 1), if nested then s(1, 2) else s(0, 2)]
    (by cases nested <;> (unfold ArcDiagram.IsRegions; decide))

/-- Two closed arcs: the first has the region that it encloses on its left when `a` is true, and the
second when `b` is true. -/
def OrientedPlanarArcCode.twoClosedArcs (nested a b : Bool) :
    OrientedPlanarArcCode (Fin 0) (fun i => i.elim0) [] :=
  .mk (PlanarArcCode.twoClosedArcs nested)
    (![if a then 1 else 0, if b then 2 else if nested then 1 else 0] : Fin 2 → Fin 3)
    (by
      cases nested <;> cases a <;> cases b <;>
      exact (show ∀ l : Fin 2, (![_, _] : Fin 2 → Fin 3) l ∈
        (![s(0, 1), _] : Fin 2 → Sym2 (Fin 3)) l by decide))
    (fun x => x.elim (fun q => q.elim0) (fun y => y.1.elim0))

/-- Two arcs side by side and one inside the other are different planar arc diagrams: in the first
both border the region at the outer circle. -/
theorem PlanarArcCode.mk_twoClosedArcs_ne :
    PlanarArcDiagram.mk (twoClosedArcs false) ≠ PlanarArcDiagram.mk (twoClosedArcs true) := by
  intro h
  obtain ⟨eL, eR, -, -, hb, hs⟩ := PlanarArcDiagram.mk_eq_mk_iff.1 h
  have h0 : (0 : Fin 3) = eR (0 : Fin 3) := hb none
  have h1 : ∀ l : Fin 2, (0 : Fin 3) ∈ (![s(0, 1), s(0, 2)] : Fin 2 → Sym2 (Fin 3)) l := by decide
  have key : ∀ l : Fin 2, (0 : Fin 3) ∈ (twoClosedArcs true).sides (eL l) := fun l => by
    rw [hs l]
    exact Sym2.mem_map.2 ⟨(0 : Fin 3), h1 l, h0.symm⟩
  obtain ⟨l, hl⟩ := eL.surjective (1 : Fin 2)
  have h2 := key l
  rw [hl] at h2
  exact absurd h2 (show (0 : Fin 3) ∉ (s(1, 2) : Sym2 (Fin 3)) by decide)

end BarNatan
