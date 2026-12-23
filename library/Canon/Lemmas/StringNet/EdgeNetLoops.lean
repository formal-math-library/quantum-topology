import Canon.Lemmas.StringNet.EdgeLoops
import Canon.Lemmas.StringNet.EdgeMoveOperator

/-!
# Loops around the vertices and the map of string-net spaces of the erasure of an edge

Erasing an edge with two different faces on its two sides does not change the vertices of a
cell decomposition, and the map `StringNet.eraseEdgeNet` of string-net spaces carries the loops
around the vertices of the old decomposition to the loops around the vertices of the new one.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}
  (h : M.IsEdgeErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x)) (hd : base (M.face d) = d)
  (hd' : base (M.face (M.flip d)) = M.flip d)
  (hbase : ∀ f, ι (base' f) = (M.rot⁻¹ * M.flip) d ∨ base (M.face (ι (base' f))) = ι (base' f))
  (hbase' : ∀ f, M'.face (base' f) = f)

/-- The map of string-net spaces of the erasure of an edge carries the loops coloured `a v`
around the vertices `v` of the old map to the loops with the same colours around the vertices
of the new map. -/
theorem eraseEdgeNet_comp_loops (a : V → C) :
    eraseEdgeNet k C h ho hd hd' hbase hbase' ∘ₗ loops k M o base a =
      loops k M' o' base' (fun v => a (h.vertEquiv v)) ∘ₗ
        eraseEdgeNet k C h ho hd hd' hbase hbase' :=
  comp_loops_of_forall_mk_eraseEdgeGraph k h ho hd hd' hbase _
    (fun X ψ => eraseEdgeNet_mk k h ho hd hd' hbase hbase' X ψ) a

/-- The map of string-net spaces of the erasure of an edge carries a loop around a vertex of
the old map to the loop of the same colour around that vertex of the new map. -/
theorem eraseEdgeNet_comp_loops_loopAt (p' : V') (X : C) :
    eraseEdgeNet k C h ho hd hd' hbase hbase' ∘ₗ loops k M o base (loopAt (h.vertEquiv p') X) =
      loops k M' o' base' (loopAt p' X) ∘ₗ eraseEdgeNet k C h ho hd hd' hbase hbase' :=
  comp_loops_loopAt_of_forall_mk_eraseEdgeGraph k h ho hd hd' hbase _
    (fun X ψ => eraseEdgeNet_mk k h ho hd hd' hbase hbase' X ψ) p' X

end StringNet
