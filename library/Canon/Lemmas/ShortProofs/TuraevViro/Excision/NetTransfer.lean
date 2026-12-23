/-
Isomorphisms of string-net spaces that keep the loops act on the states of extended surfaces.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Projector.AnyCharacteristic
import Canon.Lemmas.StringNet.EdgeMoveOperator
import Canon.Lemmas.StringNet.ExtendedEdgeLoops
import Canon.Lemmas.StringNet.ExtendedLabelSum
import Canon.Lemmas.StringNet.ExtendedRebase

/-!
# From string nets to state spaces of extended surfaces

An isomorphism of the spaces of coloured graphs of two cell decompositions that carries the loops
around the vertices of the one to those of the other gives, through the weighted graph maps, an
isomorphism of the state spaces that intertwines the cylinder operators. No dimension is inverted,
so this holds in every characteristic.

* `TuraevViro.Excision.netTransfer`, `TuraevViro.Excision.netTransfer_comp_cylinder`: the
  isomorphism and its compatibility with the cylinder operators.
* `TuraevViro.Excision.eraseEdgeNetEquiv`, `TuraevViro.Excision.extendedRebase_comp_loops`: the
  erasure of an edge between two ordinary 2-cells, and another first side of an ordinary 2-cell,
  as such isomorphisms.
-/

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet
open scoped TensorProduct

universe w v u t

noncomputable section

namespace TuraevViro.Excision

open ShortProofs.TuraevViroExtended

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

section GraphMap

variable {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : {b : F → D // ∀ f, M.face (b f) = f}) (Y : F → Option (DrinfeldCenter C))
  (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})

/-- The states of an extended surface with discs coloured by duals are its coloured graphs. -/
def graphMapEquiv :
    extendedStateSpace k C M o base (fun f => (Y f).map fun Z => (Zᘁ : DrinfeldCenter C)) ≃ₗ[k]
      extendedSpace k C M o base.1 Y :=
  LinearEquiv.ofBijective (extendedWeightedDualGraphMap k M o base Y r.1)
    (bijective_extendedWeightedDualGraphMap k M o base Y r.1 fun i =>
      ne_zero_of_sq_smul_id_eq_dim k (r.2 i))

omit [IsSpherical C] in
/-- The identification of states with coloured graphs, evaluated. -/
theorem graphMapEquiv_apply
    (x : extendedStateSpace k C M o base fun f => (Y f).map fun Z => (Zᘁ : DrinfeldCenter C)) :
    graphMapEquiv k M o base Y r x = extendedWeightedDualGraphMap k M o base Y r.1 x :=
  rfl

end GraphMap

section Transfer

variable {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'}
  {o : Orientation M} {o' : Orientation M'}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}}
  {Y : F → Option (DrinfeldCenter C)} {Y' : F' → Option (DrinfeldCenter C)}
  (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
  (τ : extendedSpace k C M o base.1 Y ≃ₗ[k] extendedSpace k C M' o' base'.1 Y')

/-- The map of states under an isomorphism of the spaces of coloured graphs. -/
def netTransfer :
    extendedStateSpace k C M o base (fun f => (Y f).map fun Z => (Zᘁ : DrinfeldCenter C)) ≃ₗ[k]
      extendedStateSpace k C M' o' base' fun f => (Y' f).map fun Z => (Zᘁ : DrinfeldCenter C) :=
  (graphMapEquiv k M o base Y r).trans (τ.trans (graphMapEquiv k M' o' base' Y' r).symm)

omit [IsSpherical C] in
/-- The graphs of the transferred states are the images of the graphs. -/
theorem weightedMap_netTransfer
    (x : extendedStateSpace k C M o base fun f => (Y f).map fun Z => (Zᘁ : DrinfeldCenter C)) :
    extendedWeightedDualGraphMap k M' o' base' Y' r.1 (netTransfer k r τ x) =
      τ (extendedWeightedDualGraphMap k M o base Y r.1 x) :=
  (graphMapEquiv k M' o' base' Y' r).apply_symm_apply _

/-- **Transfer of the cylinder operators.** If the isomorphism of coloured graphs carries the
loops around the vertices to the loops around the corresponding vertices, the map of states
intertwines the cylinder operators. -/
theorem netTransfer_comp_cylinder (e : V' ≃ V)
    (hτ : ∀ a : V → C, τ.toLinearMap ∘ₗ extendedLoops k M o base.1 Y a =
      extendedLoops k M' o' base'.1 Y' (fun v => a (e v)) ∘ₗ τ.toLinearMap) :
    (netTransfer k r τ).toLinearMap ∘ₗ
        cylinderOperator k M o base (fun f => (Y f).map fun Z => (Zᘁ : DrinfeldCenter C)) r =
      cylinderOperator k M' o' base' (fun f => (Y' f).map fun Z => (Zᘁ : DrinfeldCenter C)) r ∘ₗ
        (netTransfer k r τ).toLinearMap := by
  classical
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have : Finite V := Finite.of_surjective M.vert M.vert_surjective
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype V' := Fintype.ofEquiv V e.symm
  refine LinearMap.ext fun x => (graphMapEquiv k M' o' base' Y' r).injective ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, graphMapEquiv_apply,
    weightedMap_netTransfer]
  have h1 := LinearMap.congr_fun (weightedMap_comp_cylinder k M o base Y r) x
  have h2 := LinearMap.congr_fun (weightedMap_comp_cylinder k M' o' base' Y' r)
    (netTransfer k r τ x)
  simp only [LinearMap.comp_apply] at h1 h2
  rw [h1, h2, finsum_eq_sum_of_fintype (α := V → SimpleClass C),
    finsum_eq_sum_of_fintype (α := V' → SimpleClass C), Nat.card_congr e.symm]
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum, LinearMap.comp_apply,
    weightedMap_netTransfer]
  congr 1
  refine Fintype.sum_equiv (e.symm.arrowCongr (Equiv.refl _)) _ _ fun κ => ?_
  rw [← finprod_comp e e.bijective (g := fun v => PivotalCategoryB.scalarDim k (κ v).out)]
  exact congrArg ((∏ᶠ v, PivotalCategoryB.scalarDim k (κ (e v)).out) • ·)
    (LinearMap.congr_fun (hτ fun v => (κ v).out) (extendedWeightedDualGraphMap k M o base Y r.1 x))

end Transfer

section Erase

variable {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}
  (hc : EraseCompatible M M' ι d o o' base base') {Y' : F' → Option (DrinfeldCenter C)}
  (hY : Y' (hc.1.faceMap (M.face d)) = none)

omit [IsAlgClosed k] [IsSpherical C] [IsFusion k C] in
/-- The erasure of an edge between two ordinary 2-cells as an isomorphism of graphs. -/
def eraseEdgeNetEquiv :
    extendedSpace k C M o base (fun f => Y' (hc.1.faceMap f)) ≃ₗ[k]
      extendedSpace k C M' o' base' Y' :=
  LinearEquiv.ofBijective (extendedEraseEdgeNet k hc hY) (bijective_extendedEraseEdgeNet k hc hY)

omit [IsAlgClosed k] [IsSpherical C] [IsFusion k C] in
/-- The erasure of an edge carries loops to loops. -/
theorem eraseEdgeNetEquiv_comp_loops (a : V → C) :
    (eraseEdgeNetEquiv k hc hY).toLinearMap ∘ₗ
        extendedLoops k M o base (fun f => Y' (hc.1.faceMap f)) a =
      extendedLoops k M' o' base' Y' (fun v => a (hc.1.vertEquiv v)) ∘ₗ
        (eraseEdgeNetEquiv k hc hY).toLinearMap :=
  extendedEraseEdgeNet_comp_extendedLoops k hc hY a

end Erase

section Rebase

variable {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} (o : Orientation M)
  {base base' : F → D} {Y : F → Option (Center C)}
  (h : ∀ f, M.face (base f) = M.face (base' f)) (hY : ∀ f, Y f ≠ none → base f = base' f)

omit [IsAlgClosed k] [IsSpherical C] [IsFusion k C] in
/-- Other first sides of the ordinary 2-cells keep the loops around the vertices. -/
theorem extendedRebase_comp_loops (a : V → C) :
    (extendedRebase k o h hY).toLinearMap ∘ₗ extendedLoops k M o base Y a =
      extendedLoops k M o base' Y a ∘ₗ (extendedRebase k o h hY).toLinearMap := by
  refine extendedHom_ext fun X ψ => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, extendedLoops_mk, extendedRebase_mk]
  congr 1
  funext f
  unfold extendedCornerVertex
  rw [discTurn_comp_listMap (g := loopConv o a X) (h f) (Y f) (hY f), discTurn_discCornerDress]

end Rebase

end TuraevViro.Excision
