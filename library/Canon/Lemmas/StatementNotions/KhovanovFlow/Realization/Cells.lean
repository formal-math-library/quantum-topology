/-
The realisation of a spatial refinement is built from its cells.
-/
import Canon.Burnside.Realization
import Canon.Lemmas.BoxMap.WedgeCofibred
import Canon.Lemmas.StatementNotions.KhovanovFlow.ConeCellular

/-!
# The realisation of a spatial refinement is built from its cells

The homotopy colimit of the diagram of a spatial refinement of `F` has a cell for every vertex `u`
of the cube and every element of `F(u)`.

## Main results

* `StatementNotions.KhovanovFlow.isCellular_hocolim`: the homotopy colimit is built from the cells.
* `StatementNotions.KhovanovFlow.coneCell_extend_glue`,
  `StatementNotions.KhovanovFlow.coneCell_glue_induced`: the points of a cell over a facet of the
  permutohedron.
-/

universe u w

open CategoryTheory Burnside Burnside.CubePlus HomotopyCoherentDiagram

namespace StatementNotions.KhovanovFlow

attribute [local instance] SpatialRefinement.compactSpace_wedge

variable {n k : ℕ}

/-- The space of an extended diagram at `∗` is a point. -/
instance subsingleton_star (X : Cube n → Type w) : Subsingleton (Space X star) :=
  inferInstanceAs (Subsingleton PUnit)

/-- A wedge of spheres is built from the cubes, of which the boundaries go to the base point. -/
theorem isCellular_wedge (X : Type*) : IsCellular (fun _ : X => 0)
    (fun _ => {b : Fin k → unitInterval | ∃ j, b j = 0 ∨ b j = 1}) (BoxMap.Wedge.base)
    fun x b => (BoxMap.Wedge.mk x b : BoxMap.Wedge X k) where
  continuous x := BoxMap.Wedge.continuous_mk x
  exists_eq z hz := by
    obtain ⟨x, b, rfl⟩ := (BoxMap.Wedge.eq_base_or_eq_mk z).resolve_left hz
    exact ⟨x, b, fun hb => hz ((BoxMap.Wedge.mk_eq_base_iff x b).mpr hb), rfl⟩
  ne_pt x b hb h := hb ((BoxMap.Wedge.mk_eq_base_iff x b).mp h)
  sigma_eq x y b hb c _ h := by
    obtain ⟨rfl, rfl⟩ := ((BoxMap.Wedge.mk_eq_mk_iff x y b c).mp h).resolve_right fun h => hb h.1
    rfl
  boundary x b hb := Or.inl ((BoxMap.Wedge.mk_eq_base_iff x b).mpr hb)

/-- **The homotopy colimit of the diagram of a spatial refinement is built from cells**: one for
every vertex `u` of the cube and every element of the set of `F` at `u`. -/
theorem isCellular_hocolim
    {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube n)) FiniteSet.{u}}
    (R : SpatialRefinement F k) :
    IsCellular (fun c : Σ u : Cube n, (F.obj ⟨u⟩).carrier => c.1.weight)
      (fun c => coneBoundary c.1 {b : Fin k → unitInterval | ∃ j, b j = 0 ∨ b j = 1})
      (Hocolim (extend R.diagram)).pt fun c y =>
        coneCell (extend R.diagram) c.1 (y.1, y.2.1, BoxMap.Wedge.mk c.2 y.2.2) :=
  isCellular_coneCell (extend R.diagram) fun u => isCellular_wedge (F.obj ⟨u⟩).carrier

/-- **The points of a cell over a facet of the permutohedron** are points of a smaller cell, for the
extension of a diagram on the cube. -/
theorem coneCell_extend_glue {X : Cube n → Type w} [∀ v, TopologicalSpace (X v)] {base : ∀ v, X v}
    [∀ v, T2Space (X v)] [∀ v, CompactSpace (X v)] (G : HomotopyCoherentDiagram X base)
    {u v : Cube n} {p : Quiver.Path u v} (hp : NoIdentity p) (h0 : 0 < p.length)
    (t : ℕ → unitInterval) {s : {s : unitInterval // u = bottom n → s = 0}}
    {s' : {s : unitInterval // v = bottom n → s = 0}}
    (hs : s.1 = s'.1) {c : permutohedron (dropped u (bottom n))}
    {x : permutohedron (dropped v (bottom n))}
    (hc : c.1 = StatementNotions.glue (dropped u v) (dropped v (bottom n)) (chainPoint p t) x)
    (a : X u) : coneCell (extend G) u (s, c, a) =
      coneCell (extend G) v (s', x, G.map p (fun j => t j, a)) := by
  obtain ⟨q, hq, rfl⟩ := exists_mapPath_eq_vertex p hp
  exact coneCell_glue (extend G) hq (h0.trans_eq (length_mapPath q)) t hs hc a

/-- **The points of a cell over a facet of the permutohedron**, for a spatial refinement with little
boxes that depend only on an arrow and on a point of a permutohedron: the point of the wedge of
spheres at the smaller cell is the image under the map of these boxes. -/
theorem coneCell_glue_induced
    {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube n)) FiniteSet.{u}}
    {R : SpatialRefinement F k} {e : ∀ ⦃v w : Cube n⦄ (f : v ⟶ w),
      permutohedron (dropped v w) → BoxMap.Config k (F.map f.toLoc).source}
    (he : ∀ ⦃v w : Cube n⦄ (p : Quiver.Path v w), NoIdentity p → 0 < p.length →
      ∀ t : ℕ → unitInterval, R.boxes p (fun j => t j) =
        e (composePath p) ⟨chainPoint p t, chainPoint_mem_permutohedron p t⟩)
    {v w : Cube n} (f : v ⟶ w) (hf : w.weight < v.weight) (p : permutohedron (dropped v w))
    {q : permutohedron (dropped w (bottom n))} {c : permutohedron (dropped v (bottom n))}
    (hc : c.1 = StatementNotions.glue (dropped v w) (dropped w (bottom n)) p q)
    {s : {s : unitInterval // v = bottom n → s = 0}}
    {s' : {s : unitInterval // w = bottom n → s = 0}}
    (hs : s.1 = s'.1) (z : BoxMap.Wedge (F.obj ⟨v⟩).carrier k) :
    coneCell (extend R.diagram) v (s, c, z) = coneCell (extend R.diagram) w (s', q,
      BoxMap.induced (F.map f.toLoc).source (F.map f.toLoc).target (e f p) z) := by
  obtain ⟨r, t, hr, -, hp⟩ := exists_chainPoint_eq f p.2
  have h0 : 0 < r.length := Nat.pos_of_ne_zero fun h => by
    obtain rfl := Quiver.Path.eq_of_length_zero r h
    exact lt_irrefl _ hf
  obtain rfl : composePath r = f := Subsingleton.elim _ _
  obtain rfl : ⟨chainPoint r t, chainPoint_mem_permutohedron r t⟩ = p := Subtype.ext hp
  rw [coneCell_extend_glue R.diagram hr h0 t hs hc, R.map_eq, he r hr h0 t]

end StatementNotions.KhovanovFlow
