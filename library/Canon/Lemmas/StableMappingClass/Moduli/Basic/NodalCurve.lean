/-
Nodal curves with marked points, stable or not.
-/
import Canon.AlgebraicGeometry.Moduli.StableCurve.Topology

/-!
# Nodal marked curves

A nodal marked curve is given by its normalisation, a finite set of disjoint pairs of branches and
its marked points; nothing is asked of the genus, of connectedness or of stability.  Limits of
stable curves are found among these before unstable components are contracted.

## Main definitions

* `NodalCurve`, `NodalCurve.branchSet`, `NodalCurve.specialSet`, `NodalCurve.Glued`.
* `toNodalCurve`: the nodal curve of a stable curve.
-/

open Function Set
open scoped Manifold

noncomputable section

namespace StableMappingClass.Moduli

/-- A compact nodal curve with `n` marked points, by its normalisation. -/
structure NodalCurve (n : ℕ) where
  /-- The normalisation. -/
  carrier : Type
  /-- The topology of the normalisation. -/
  [topologicalSpace : TopologicalSpace carrier]
  /-- The charts of the normalisation. -/
  [chartedSpace : ChartedSpace ℂ carrier]
  /-- The normalisation is a Riemann surface. -/
  [riemannSurface : RiemannSurface carrier]
  /-- The normalisation is compact. -/
  [compactSpace : CompactSpace carrier]
  /-- The number of nodes. -/
  nodes : ℕ
  /-- The two branches of each node. -/
  node : Fin nodes → carrier × carrier
  /-- The marked points. -/
  mark : Fin n → carrier
  /-- The branches are different points. -/
  injective_branch : Injective fun p : Fin nodes × Bool =>
    if p.2 then (node p.1).2 else (node p.1).1
  /-- The marked points are different. -/
  injective_mark : Injective mark
  /-- No marked point is a branch. -/
  mark_ne_branch : ∀ i (p : Fin nodes × Bool), mark i ≠ if p.2 then (node p.1).2 else (node p.1).1

instance {n : ℕ} (C : NodalCurve n) : TopologicalSpace C.carrier :=
  C.topologicalSpace

instance {n : ℕ} (C : NodalCurve n) : ChartedSpace ℂ C.carrier :=
  C.chartedSpace

instance {n : ℕ} (C : NodalCurve n) : RiemannSurface C.carrier :=
  C.riemannSurface

instance {n : ℕ} (C : NodalCurve n) : CompactSpace C.carrier :=
  C.compactSpace

namespace NodalCurve

variable {n : ℕ} (C : NodalCurve n)

/-- The branch at an end of a node. -/
def branch (p : Fin C.nodes × Bool) : C.carrier :=
  if p.2 then (C.node p.1).2 else (C.node p.1).1

/-- The branches. -/
def branchSet : Set C.carrier :=
  range C.branch

/-- The branches and the marked points. -/
def specialSet : Set C.carrier :=
  C.branchSet ∪ range C.mark

/-- The nodes as unordered pairs of branches. -/
def nodePairs : Set (Sym2 C.carrier) :=
  range fun k => s((C.node k).1, (C.node k).2)

/-- The nodal curve itself. -/
abbrev Glued : Type :=
  Quot fun x y : C.carrier => ∃ k, C.node k = (x, y)

/-- The special points are finitely many. -/
theorem finite_specialSet : C.specialSet.Finite :=
  (finite_range _).union (finite_range _)

/-- The branches at the two ends of a node differ. -/
theorem node_fst_ne_snd (k : Fin C.nodes) : (C.node k).1 ≠ (C.node k).2 := fun h =>
  absurd (congrArg Prod.snd (C.injective_branch (a₁ := (k, false)) (a₂ := (k, true)) h))
    (by simp)

end NodalCurve

/-- The nodal marked curve of a stable curve. -/
abbrev toNodalCurve {g n : ℕ} (C : StableNodalCurve g n) : NodalCurve n :=
  haveI := C.compactSpace
  { carrier := C.carrier
    nodes := C.nodes
    node := C.node
    mark := C.mark
    injective_branch := C.injective_branch
    injective_mark := C.injective_mark
    mark_ne_branch := C.mark_ne_branch }

/-- The branch set of a stable curve is that of its nodal curve. -/
theorem toNodalCurve_branchSet {g n : ℕ} (C : StableNodalCurve g n) :
    (toNodalCurve C).branchSet = C.branchSet := by
  ext x
  simp only [NodalCurve.branchSet, NodalCurve.branch, StableNodalCurve.branchSet, mem_range,
    Prod.exists, Bool.exists_bool, mem_union, Bool.false_eq_true, if_false, if_true]
  exact exists_or

/-- A curve without nodes has no branches. -/
theorem branchSet_eq_empty {g n : ℕ} {C : StableNodalCurve g n} (hC : C.nodes = 0) :
    C.branchSet = ∅ := by
  have : IsEmpty (Fin C.nodes) := by rw [hC]; infer_instance
  rw [StableNodalCurve.branchSet, range_eq_empty, range_eq_empty, union_empty]

/-- A stable curve has a point. -/
theorem nonempty_carrier {g n : ℕ} (C : StableNodalCurve g n) : Nonempty C.carrier := by
  obtain ⟨q⟩ := C.connected.toNonempty
  exact Quot.inductionOn q fun x => ⟨x⟩

end StableMappingClass.Moduli
