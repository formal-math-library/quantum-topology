import Canon.Lemmas.StringNet.DualGraphMap
import Canon.Lemmas.StringNet.UnitLabel
import Canon.Lemmas.StringNet.VertexMoveState
import Canon.Lemmas.StringNet.VertexNet

/-!
# The slab operators of the erasure of a vertex and the string-net spaces

When a vertex of valency two is erased from a cell decomposition, the state-sum operators
`StringNet.weightedEraseVertex` and `StringNet.weightedAddVertex` between the two state spaces
correspond, under the maps `StringNet.weightedDualGraphMap` to the string-net spaces, to the map
`StringNet.eraseVertexNetOfCompatible` that fills in the erased vertex, up to the square root `Dg`
of the sum
of the squares of the dimensions of the simple objects.

## Main results

* `StringNet.weightedDualGraphMap_comp_weightedEraseVertex`: the operator of the erasure, followed
  by the map to string nets, is `Dg⁻¹` times the map to string nets followed by filling in the
  vertex.
* `StringNet.eraseVertexNetOfCompatible_comp_weightedDualGraphMap_comp_weightedAddVertex`: the
  operator of the
  addition of the vertex, followed by the map to string nets and by filling in the vertex, is
  `Dg` times the map to string nets.
* `StringNet.labelProj_weightedEraseVertex_labelIncl`,
  `StringNet.labelProj_weightedAddVertex_labelIncl`: the blocks of the two operators between the
  summands of the labellings.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsFusion k C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}

open Classical in
omit [IsAlgClosed k] [IsFusion k C] in
/-- Filling in the erased vertex after the map from the state space to string nets is the map
`StringNet.eraseVertexState`. -/
theorem eraseVertexNetOfCompatible_comp_weightedDualGraphMap (h : M.IsVertexErasure M' ι d)
    (ho : ∀ x, o'.1 x = o.1 (ι x)) (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f))
    (hbase' : ∀ f, M'.face (base' f) = f) (r : SimpleClass C → k) :
    eraseVertexNetOfCompatible k h ho hbase hbase' ∘ₗ weightedDualGraphMap k M o base r =
      eraseVertexState k h ho hbase hbase' r :=
  comp_eq_eraseVertexState k h ho hbase hbase' r (eraseVertexNetOfCompatible k h ho hbase hbase')
    (fun G => eraseVertexNetOfCompatible_mk k h ho hbase hbase' G.1 G.2) (weightedDualGraphMap k M
        o base r)
    (fun l ψ => weightedDualGraphMap_labelIncl_labelTprod r l ψ)

/-- **The operator of the erasure of a vertex and string nets.** The state-sum operator of the
erasure of a vertex, followed by the map from the state space of the new map to its string-net
space, is `Dg⁻¹` times the map from the state space of the old map to its string-net space
followed by the map that fills in the erased vertex. Here `r i` is a square root of the
dimension of the simple object `i`. -/
theorem weightedDualGraphMap_comp_weightedEraseVertex (h : M.IsVertexErasure M' ι d)
    (ho : ∀ x, o'.1 x = o.1 (ι x)) (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f))
    (hbase' : ∀ f, M'.face (base' f) = f) (r : SimpleClass C → k)
    (hr : ∀ i, r i ^ 2 = PivotalCategoryB.scalarDim k i.out) (Dg : k) :
    weightedDualGraphMap k M' o' base' r ∘ₗ weightedEraseVertex k h ho hbase hbase' r Dg =
      Dg⁻¹ • eraseVertexNetOfCompatible k h ho hbase hbase' ∘ₗ weightedDualGraphMap k M o base r :=
          by
  classical
  rw [eraseVertexNetOfCompatible_comp_weightedDualGraphMap]
  exact comp_weightedEraseVertex k h ho hbase hbase' r hr Dg (weightedDualGraphMap k M' o' base' r)
    (fun l ψ => weightedDualGraphMap_labelIncl_labelTprod r l ψ)

/-- **The operator of the addition of a vertex and string nets.** The state-sum operator of the
addition of a vertex of valency two, followed by the map from the state space of the map with
the vertex to its string-net space and by the map that fills in the vertex, is `Dg` times the
map from the state space of the map without the vertex to its string-net space. Here `r i` is a
square root of the dimension of the simple object `i` and `Dg` a square root of the sum of the
squares of these dimensions. -/
theorem eraseVertexNetOfCompatible_comp_weightedDualGraphMap_comp_weightedAddVertex [IsSpherical C]
    (h : M.IsVertexErasure M' ι d)
    (ho : ∀ x, o'.1 x = o.1 (ι x)) (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f))
    (hbase' : ∀ f, M'.face (base' f) = f) (r : SimpleClass C → k)
    (hr : ∀ i, r i ^ 2 = PivotalCategoryB.scalarDim k i.out) (Dg : k)
    (hD : Dg ^ 2 = ∑ᶠ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2) :
    eraseVertexNetOfCompatible k h ho hbase hbase' ∘ₗ weightedDualGraphMap k M o base r ∘ₗ
        weightedAddVertex k h ho hbase hbase' r Dg =
      Dg • weightedDualGraphMap k M' o' base' r := by
  classical
  rw [← LinearMap.comp_assoc, eraseVertexNetOfCompatible_comp_weightedDualGraphMap]
  exact eraseVertexState_comp_weightedAddVertex k h ho hbase hbase' r hr Dg hD
    (weightedDualGraphMap k M' o' base' r) (fun l ψ => weightedDualGraphMap_labelIncl_labelTprod r l
        ψ)

/-- The block of the operator of the erasure of a vertex from the summand of a labelling `l` to
the summand of a labelling `l'`: the change of colours from the colours of `l`, with the two
strands at the erased vertex taken as one, to the colours of `l'`, with the weights. -/
theorem labelProj_weightedEraseVertex_labelIncl (h : M.IsVertexErasure M' ι d)
    (ho : ∀ x, o'.1 x = o.1 (ι x)) (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f))
    (hbase' : ∀ f, M'.face (base' f) = f) (r : SimpleClass C → k) (Dg : k)
    (l : E → SimpleClass C) (l' : E' → SimpleClass C) (x : labelSpace k C M o base l) :
    labelProj k C M' o' base' l'
        (weightedEraseVertex k h ho hbase hbase' r Dg (labelIncl k C M o base l x)) =
      (Dg⁻¹ * ((∏ᶠ e, r (l e)) * ∏ᶠ e, r (l' e))) •
        project k M' o' base' (eraseVertexColour M ι d o' fun e => (l e).out)
          (fun e => (l' e).out) (eraseVertexTensor k h ho hbase hbase' (fun e => (l e).out) x) := by
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have : Finite E' := Finite.of_surjective _ M'.edge_surjective
  rw [mul_smul]
  exact (map_smul (labelProj k C M' o' base' l') Dg⁻¹ _).trans (congrArg (Dg⁻¹ • ·)
    (labelProj_toModule_finsum_smul_labelIncl k
      (fun (l : E → SimpleClass C) (l' : E' → SimpleClass C) =>
        (∏ᶠ e, r (l e)) * ∏ᶠ e, r (l' e))
      (fun l l' => project k M' o' base' (eraseVertexColour M ι d o' fun e => (l e).out)
        (fun e => (l' e).out) ∘ₗ eraseVertexTensor k h ho hbase hbase' fun e => (l e).out)
      l l' x))

/-- The block of the operator of the addition of a vertex from the summand of a labelling `l'`
to the summand of a labelling `l`: the change of colours from the colours of `l'` to the
colours of `l` with the two strands at the new vertex taken as one, followed by the map that
makes two legs of the leg across the edge with the new vertex, with the weights. -/
theorem labelProj_weightedAddVertex_labelIncl (h : M.IsVertexErasure M' ι d)
    (ho : ∀ x, o'.1 x = o.1 (ι x)) (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f))
    (hbase' : ∀ f, M'.face (base' f) = f) (r : SimpleClass C → k) (Dg : k)
    (l : E → SimpleClass C) (l' : E' → SimpleClass C) (x : labelSpace k C M' o' base' l') :
    labelProj k C M o base l
        (weightedAddVertex k h ho hbase hbase' r Dg (labelIncl k C M' o' base' l' x)) =
      (Dg⁻¹ * ((∏ᶠ e, r (l e)) * ∏ᶠ e, r (l' e))) •
        addVertexTensor k h ho hbase hbase' (fun e => (l e).out)
          (project k M' o' base' (fun e => (l' e).out)
            (eraseVertexColour M ι d o' fun e => (l e).out) x) := by
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have : Finite E := Finite.of_surjective _ M.edge_surjective
  rw [mul_smul]
  exact (map_smul (labelProj k C M o base l) Dg⁻¹ _).trans (congrArg (Dg⁻¹ • ·)
    (labelProj_toModule_finsum_smul_labelIncl k
      (fun (l' : E' → SimpleClass C) (l : E → SimpleClass C) =>
        (∏ᶠ e, r (l e)) * ∏ᶠ e, r (l' e))
      (fun l' l => addVertexTensor k h ho hbase hbase' (fun e => (l e).out) ∘ₗ
        project k M' o' base' (fun e => (l' e).out)
          (eraseVertexColour M ι d o' fun e => (l e).out))
      l' l x))

end StringNet
