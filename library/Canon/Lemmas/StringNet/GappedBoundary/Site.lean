/-
Operators of the sites of a Levin-Wen model with boundary.
-/
import Canon.StringNet.GappedBoundary.Model

/-!
# Operators of edges and vertices of a lattice with boundary

* `StringNet.SurfaceLattice.siteMap_mul`: products of site operators.
* `StringNet.SurfaceLattice.commute_siteMap`: site operators commute when their factors do.
* `StringNet.SurfaceLattice.relabel_mul`: products of changes of a label.
* `StringNet.SurfaceLattice.end_unique`: an edge has one end where it leaves and one where it
  comes in.
* `StringNet.SurfaceLattice.leftPlaquette_leg_one` and the like: the plaquettes at the
  corners of a vertex.
-/

universe w v u v₂ u₂

noncomputable section

namespace StringNet.SurfaceLattice

open CategoryTheory MonoidalCategory TensorCat
open BoundaryLattice (endEdgeOf leavesOf cornerSidesOf)

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] {V W E : Type*} {L : SurfaceLattice V W E}
  {fE gE : E → Module.End k (SimpleClass C → k)} {fW gW : W → Module.End k (SimpleClass M → k)}
  {fV gV : ∀ v, Module.End k (L.BulkSite k C v)} {fB gB : ∀ w, Module.End k (L.BoundarySite k C M w)}

/-- The product of two operators made of site operators. -/
theorem siteMap_mul (fE gE : E → Module.End k (SimpleClass C → k))
    (fW gW : W → Module.End k (SimpleClass M → k)) (fV gV : ∀ v, Module.End k (L.BulkSite k C v))
    (fB gB : ∀ w, Module.End k (L.BoundarySite k C M w)) :
    L.siteMap k C M fE fW fV fB * L.siteMap k C M gE gW gV gB =
      L.siteMap k C M (fE * gE) (fW * gW) (fV * gV) (fB * gB) := by
  simp only [siteMap, Module.End.mul_eq_comp, Pi.mul_def, PiTensorProduct.map_comp,
    TensorProduct.map_comp]
  rfl

/-- Operators made of commuting site operators commute. -/
theorem commute_siteMap (hE : ∀ e, Commute (fE e) (gE e)) (hW : ∀ w, Commute (fW w) (gW w))
    (hV : ∀ v, Commute (fV v) (gV v)) (hB : ∀ w, Commute (fB w) (gB w)) :
    Commute (L.siteMap k C M fE fW fV fB) (L.siteMap k C M gE gW gV gB) := by
  rw [Commute, SemiconjBy, siteMap_mul, siteMap_mul, (Pi.commute_iff.2 hE).eq,
    (Pi.commute_iff.2 hW).eq, (Pi.commute_iff.2 hV).eq, (Pi.commute_iff.2 hB).eq]

section Relabel

variable {I : Type*}

open Classical in
/-- The product of two changes of a label. -/
theorem relabel_mul (y y' z z' : I) :
    (relabel k z z' : Module.End k (I → k)) * relabel k y y' =
      if y' = z then relabel k y z' else 0 := by
  refine LinearMap.ext fun x => ?_
  by_cases h : y' = z
  · subst h
    simp [relabel]
  · simp [relabel, h]

/-- Keeping a label is idempotent. -/
theorem isIdempotentElem_relabel (y : I) :
    IsIdempotentElem (relabel k y y : Module.End k (I → k)) := by
  simp [IsIdempotentElem, relabel_mul]

open Classical in
/-- The operators keeping the labels sum to the identity. -/
theorem sum_relabel [Fintype I] : ∑ y : I, (relabel k y y : Module.End k (I → k)) = 1 := by
  refine LinearMap.ext fun x => ?_
  simp [relabel, Finset.univ_sum_single]

end Relabel

section Ends

/-- The ends of the bulk edges at the bulk vertices are ends with one direction each. -/
theorem end_unique (L : SurfaceLattice V W E) {x y : V × Fin 3 ⊕ W}
    (he : endEdgeOf L.leg L.boundaryLeg x = endEdgeOf L.leg L.boundaryLeg y)
    (hb : leavesOf L.split L.boundarySplit x = leavesOf L.split L.boundarySplit y) : x = y :=
  (L.existsUnique_end _ _).unique ⟨he, hb⟩ ⟨rfl, rfl⟩

/-- The plaquettes at the corner of two sides agree. -/
theorem plaquetteAt_cornerSides (L : SurfaceLattice V W E) (c : Corner V W) :
    L.plaquetteAt (L.cornerSides c).1 = L.plaquetteAt (L.cornerSides c).2 :=
  Quot.sound ⟨c, rfl⟩

/-- The plaquette on the left of an edge. -/
def leftPlaquette (L : SurfaceLattice V W E) (e : E) : L.Plaquette :=
  L.plaquetteAt (.inl (e, true))

/-- The plaquette on the right of an edge. -/
def rightPlaquette (L : SurfaceLattice V W E) (e : E) : L.Plaquette :=
  L.plaquetteAt (.inl (e, false))

/-- The plaquette next to a boundary edge. -/
def sidePlaquette (L : SurfaceLattice V W E) (w : W) : L.Plaquette :=
  L.plaquetteAt (.inr w)

/-- The plaquette on the left of the left edge at a vertex. -/
theorem leftPlaquette_leg_one (L : SurfaceLattice V W E) (v : V) :
    L.leftPlaquette (L.leg v 1) = L.leftPlaquette (L.leg v 0) :=
  (L.plaquetteAt_cornerSides (.inl (v, 2))).symm

/-- The plaquette between the left and the right edge at a vertex. -/
theorem rightPlaquette_leg_one (L : SurfaceLattice V W E) (v : V) :
    L.rightPlaquette (L.leg v 1) = L.leftPlaquette (L.leg v 2) :=
  L.plaquetteAt_cornerSides (.inl (v, 0))

/-- The plaquette on the right of the right edge at a vertex. -/
theorem rightPlaquette_leg_two (L : SurfaceLattice V W E) (v : V) :
    L.rightPlaquette (L.leg v 2) = L.rightPlaquette (L.leg v 0) :=
  (L.plaquetteAt_cornerSides (.inl (v, 1))).symm

/-- The plaquette on the left of the bulk edge at a boundary vertex. -/
theorem leftPlaquette_boundaryLeg (L : SurfaceLattice V W E) (w : W) :
    L.leftPlaquette (L.boundaryLeg w) =
      L.sidePlaquette (if L.boundarySplit w then L.next.symm w else w) := by
  refine (L.plaquetteAt_cornerSides (.inr (w, true))).trans ?_
  rfl

/-- The plaquette on the right of the bulk edge at a boundary vertex. -/
theorem rightPlaquette_boundaryLeg (L : SurfaceLattice V W E) (w : W) :
    L.rightPlaquette (L.boundaryLeg w) =
      L.sidePlaquette (if L.boundarySplit w then w else L.next.symm w) := by
  refine (L.plaquetteAt_cornerSides (.inr (w, false))).trans ?_
  cases h : L.boundarySplit w <;> simp [cornerSides, cornerSidesOf, sidePlaquette, h]

/-- The plaquettes around a bulk vertex. -/
theorem onPlaquette_iff (L : SurfaceLattice V W E) (p : L.Plaquette) (v : V) :
    L.OnPlaquette p v ↔ L.rightPlaquette (L.leg v 1) = p ∨ L.rightPlaquette (L.leg v 0) = p ∨
      L.leftPlaquette (L.leg v 0) = p := by
  simp [OnPlaquette, Fin.exists_fin_succ, cornerSides, cornerSidesOf, leftPlaquette,
    rightPlaquette]

/-- The plaquettes at a boundary vertex. -/
theorem boundaryOnPlaquette_iff (L : SurfaceLattice V W E) (p : L.Plaquette) (w : W) :
    L.BoundaryOnPlaquette p w ↔ L.leftPlaquette (L.boundaryLeg w) = p ∨
      L.rightPlaquette (L.boundaryLeg w) = p := by
  simp [BoundaryOnPlaquette, Bool.exists_bool, cornerSides, cornerSidesOf, leftPlaquette,
    rightPlaquette, or_comm]

end Ends

end StringNet.SurfaceLattice
