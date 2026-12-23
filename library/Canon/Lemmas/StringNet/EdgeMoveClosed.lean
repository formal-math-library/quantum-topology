/-
The state sums of the erasure of an edge in the string-net spaces of the closed surfaces.
-/
import Canon.Lemmas.StringNet.CylinderLoops
import Canon.Lemmas.StringNet.EdgeMoveOperator
import Canon.Lemmas.StringNet.EdgeNetBijective
import Canon.Lemmas.StringNet.EdgeNetLoops
import Canon.Lemmas.StringNet.MoveClosed
import Canon.StringNet.EdgeMove

/-!
# Erasing an edge: the state sums and the string-net spaces of the closed surfaces

When an edge with two different faces on its two sides is erased from a cell decomposition,
the map `StringNet.eraseEdgeNet` between the string-net spaces of the surface without the
vertices induces a linear equivalence of the string-net spaces of the closed surfaces, and this
equivalence carries the maps from the state spaces to the string-net spaces of the closed
surfaces, weighted by `Dg⁻¹` for every vertex, to each other along the state sums of the
erasure of the edge and of its inverse (`StringNet.exists_linearEquiv_eraseEdge`).
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}

/-- **Erasing an edge between two faces does not change the string-net space of the closed
surface, and the state sums of the move and of its inverse are the identity there.**  Let `r i`
be a square root of the dimension of the simple object `i`.  The map of string-net spaces of
the erasure of the edge induces a linear equivalence `T` of the string-net spaces of the closed
surfaces such that the maps `Dg⁻¹ ^ |V| • toClosed ∘ weightedDualGraphMap` of the two decompositions
correspond under `T`, along the state sum of the erasure of the edge after that of the
cylinder, and along the state sum of the addition of the edge after that of the cylinder. -/
theorem exists_linearEquiv_eraseEdge (h : M.IsEdgeErasure M' ι d)
    (ho : ∀ x, o'.1 x = o.1 (ι x)) (hbaseM : ∀ f, M.face (base f) = f)
    (hd : base (M.face d) = d) (hd' : base (M.face (M.flip d)) = M.flip d)
    (hbase : ∀ f, ι (base' f) = (M.rot⁻¹ * M.flip) d ∨
      base (M.face (ι (base' f))) = ι (base' f))
    (hbase' : ∀ f, M'.face (base' f) = f) (r : SimpleClass C → k)
    (hr : ∀ i, r i ^ 2 = PivotalCategoryB.scalarDim k i.out) (Dg : k) :
    ∃ T : closedSpace k C M o base ≃ₗ[k] closedSpace k C M' o' base',
      (∀ x, T (toClosed k C M o base x) =
        toClosed k C M' o' base' (eraseEdgeNet k C h ho hd hd' hbase hbase' x)) ∧
      (Dg⁻¹ ^ Nat.card V' • toClosed k C M' o' base' ∘ₗ weightedDualGraphMap k M' o' base' r) ∘ₗ
          weightedEraseEdge k h ho hd hd' hbase hbase' r ∘ₗ weightedCylinderSum k M o base r =
        T.toLinearMap ∘ₗ (Dg⁻¹ ^ Nat.card V • toClosed k C M o base ∘ₗ
          weightedDualGraphMap k M o base r) ∧
      T.toLinearMap ∘ₗ (Dg⁻¹ ^ Nat.card V • toClosed k C M o base ∘ₗ
          weightedDualGraphMap k M o base r) ∘ₗ weightedAddEdge k h ho hd hd' hbase hbase' r ∘ₗ
            weightedCylinderSum k M' o' base' r =
        Dg⁻¹ ^ Nat.card V' • toClosed k C M' o' base' ∘ₗ weightedDualGraphMap k M' o' base' r := by
  obtain ⟨T, hT⟩ := exists_linearEquiv_of_comp_loops_of_bijective k
    (eraseEdgeNet k C h ho hd hd' hbase hbase') hbaseM hbase' h.vertEquiv
    h.vertEquiv.surjective
    (eraseEdgeNet_comp_loops_loopAt k h ho hd hd' hbase hbase')
    (bijective_eraseEdgeNet k C h ho hd hd' hbase hbase')
  refine ⟨T, hT, ?_, ?_⟩
  · exact smul_comp_comp_comp_eq_comp_smul (toClosed k C M o base) (toClosed k C M' o' base')
      (eraseEdgeNet k C h ho hd hd' hbase hbase') (weightedDualGraphMap k M o base r)
      (weightedDualGraphMap k M' o' base' r) (weightedCylinderSum k M o base r)
      (weightedEraseEdge k h ho hd hd' hbase hbase' r) T 1 (Dg⁻¹ ^ Nat.card V)
      (Dg⁻¹ ^ Nat.card V') hT
      (by rw [one_smul]
          exact weightedDualGraphMap_comp_weightedEraseEdge k h ho hd hd' hbase hbase' r)
      (toClosed_comp_weightedDualGraphMap_comp_weightedCylinderSum k M o base hbaseM r hr)
      (by rw [h.card_vert, mul_one])
  · exact comp_smul_comp_comp_eq_smul (toClosed k C M o base) (toClosed k C M' o' base')
      (eraseEdgeNet k C h ho hd hd' hbase hbase') (weightedDualGraphMap k M o base r)
      (weightedDualGraphMap k M' o' base' r) (weightedCylinderSum k M' o' base' r)
      (weightedAddEdge k h ho hd hd' hbase hbase' r) T 1 (Dg⁻¹ ^ Nat.card V)
      (Dg⁻¹ ^ Nat.card V') hT (by
        rw [one_smul]
        exact eraseEdgeNet_comp_weightedDualGraphMap_comp_weightedAddEdge k h ho hd hd' hbase hbase'
            r hr)
      (toClosed_comp_weightedDualGraphMap_comp_weightedCylinderSum k M' o' base' hbase' r hr)
      (by rw [h.card_vert, mul_one])

end StringNet
