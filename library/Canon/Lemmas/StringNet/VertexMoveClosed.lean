/-
The state sums of the erasure of a vertex in the string-net spaces of the closed surfaces.
-/
import Canon.Lemmas.StringNet.CylinderLoops
import Canon.Lemmas.StringNet.MoveClosed
import Canon.Lemmas.StringNet.VertexMoveOperator
import Canon.Lemmas.StringNet.VertexNetLoop
import Canon.Lemmas.StringNet.VertexNetSurjective
import Canon.Lemmas.StringNet.VertexPassing

/-!
# Erasing a vertex: the state sums and the string-net spaces of the closed surfaces

When a vertex of valency two is erased from a cell decomposition, the map
`StringNet.eraseVertexNetOfCompatible` that fills in the erased vertex induces a linear equivalence
of the
string-net spaces of the closed surfaces, and this equivalence carries the maps from the state
spaces to the string-net spaces of the closed surfaces, weighted by `Dg⁻¹` for every vertex,
to each other along the state sums of the erasure of the vertex and of its inverse
(`StringNet.exists_linearEquiv_eraseVertex`).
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

/-- **Erasing a vertex of valency two does not change the string-net space of the closed
surface, and the state sums of the move and of its inverse are the identity there.**  Let `r i`
be a square root of the dimension of the simple object `i` and `Dg` a square root of the sum of
the squares of the dimensions.  The map that fills in the erased vertex induces a linear
equivalence `T` of the string-net spaces of the closed surfaces such that the maps
`Dg⁻¹ ^ |V| • toClosed ∘ weightedDualGraphMap` of the two decompositions correspond under `T`, along
the state sum of the erasure of the vertex after that of the cylinder, and along the state sum of
the addition of the vertex after that of the cylinder. -/
theorem exists_linearEquiv_eraseVertex (h : M.IsVertexErasure M' ι d)
    (ho : ∀ x, o'.1 x = o.1 (ι x)) (hbaseM : ∀ f, M.face (base f) = f)
    (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f))
    (hbase' : ∀ f, M'.face (base' f) = f) (r : SimpleClass C → k)
    (hr : ∀ i, r i ^ 2 = PivotalCategoryB.scalarDim k i.out) (Dg : k)
    (hD : Dg ^ 2 = ∑ᶠ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2) :
    ∃ T : closedSpace k C M o base ≃ₗ[k] closedSpace k C M' o' base',
      (∀ x, T (toClosed k C M o base x) =
        toClosed k C M' o' base' (eraseVertexNetOfCompatible k h ho hbase hbase' x)) ∧
      (Dg⁻¹ ^ Nat.card V' • toClosed k C M' o' base' ∘ₗ weightedDualGraphMap k M' o' base' r) ∘ₗ
          weightedEraseVertex k h ho hbase hbase' r Dg ∘ₗ weightedCylinderSum k M o base r =
        T.toLinearMap ∘ₗ (Dg⁻¹ ^ Nat.card V • toClosed k C M o base ∘ₗ
          weightedDualGraphMap k M o base r) ∧
      T.toLinearMap ∘ₗ (Dg⁻¹ ^ Nat.card V • toClosed k C M o base ∘ₗ
          weightedDualGraphMap k M o base r) ∘ₗ weightedAddVertex k h ho hbase hbase' r Dg ∘ₗ
            weightedCylinderSum k M' o' base' r =
        Dg⁻¹ ^ Nat.card V' • toClosed k C M' o' base' ∘ₗ weightedDualGraphMap k M' o' base' r := by
  have hDg : Dg ≠ 0 := fun h0 => by
    have hne := PivotalCategoryB.categoryDim_out_ne_zero k (C := C)
    rw [PivotalCategoryB.categoryDim, ← hD, h0, zero_pow two_ne_zero] at hne
    exact hne rfl
  have hj : ∀ p : V, p = M.vert d ∨ ∃ p', h.vertMap p' = p := fun p => by
    by_cases hp : p = M.vert d
    · exact Or.inl hp
    · have hmem : p ∈ Set.range h.vertMap := by
        rw [h.range_vertMap]
        exact hp
      exact Or.inr hmem
  obtain ⟨T, hT⟩ := exists_linearEquiv_of_comp_loops_of_ker_le k
    (eraseVertexNetOfCompatible k h ho hbase hbase') hbaseM hbase' h.vertMap (M.vert d) hj
    (eraseVertexNetOfCompatible_comp_loops_loopAt_vertMap (C := C) k h ho hbase hbase')
    (eraseVertexNetOfCompatible_comp_loops_loopAt_vert (C := C) k h ho hbase hbase'
        IsFusion.unit_end)
    (ker_eraseVertexNetOfCompatible_le_ker_plaquette (C := C) k h ho hbase hbase')
    (eraseVertexNetOfCompatible_surjective k h ho hbase hbase')
  refine ⟨T, hT, ?_, ?_⟩
  · exact smul_comp_comp_comp_eq_comp_smul (toClosed k C M o base) (toClosed k C M' o' base')
      (eraseVertexNetOfCompatible k h ho hbase hbase') (weightedDualGraphMap k M o base r)
      (weightedDualGraphMap k M' o' base' r) (weightedCylinderSum k M o base r)
      (weightedEraseVertex k h ho hbase hbase' r Dg) T Dg⁻¹ (Dg⁻¹ ^ Nat.card V)
      (Dg⁻¹ ^ Nat.card V') hT
      (weightedDualGraphMap_comp_weightedEraseVertex k h ho hbase hbase' r hr Dg)
      (toClosed_comp_weightedDualGraphMap_comp_weightedCylinderSum k M o base hbaseM r hr)
      (by rw [← h.card_vert, pow_succ])
  · exact comp_smul_comp_comp_eq_smul (toClosed k C M o base) (toClosed k C M' o' base')
      (eraseVertexNetOfCompatible k h ho hbase hbase') (weightedDualGraphMap k M o base r)
      (weightedDualGraphMap k M' o' base' r) (weightedCylinderSum k M' o' base' r)
      (weightedAddVertex k h ho hbase hbase' r Dg) T Dg (Dg⁻¹ ^ Nat.card V)
      (Dg⁻¹ ^ Nat.card V') hT
      (eraseVertexNetOfCompatible_comp_weightedDualGraphMap_comp_weightedAddVertex k h ho hbase
          hbase' r hr Dg
          hD)
      (toClosed_comp_weightedDualGraphMap_comp_weightedCylinderSum k M' o' base' hbase' r hr)
      (by rw [← h.card_vert, pow_succ, mul_assoc, inv_mul_cancel₀ hDg, mul_one])

end StringNet
