/-
The states of an extended surface as coloured graphs of the left dual colours.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Excision.RebaseState
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.TreeIso
import Canon.Lemmas.TensorCat.SphericalDimNeZero

/-!
# States as coloured graphs

The states of an extended surface are the coloured graphs of the left dual colours of its discs;
the erasure of an edge and another first side act on both alike, and the image of the cylinder
operator is the space of fixed graphs.  For a tree sphere this gives the isomorphism of the image
with the morphisms of the Drinfeld centre.

## Main definitions

* `stateNetEquiv`: the states as coloured graphs.
* `stateTreeEquiv`: the image of the cylinder operator of a tree sphere.

## Main results

* `map_range_cylinder_stateNetEquiv`: the image of the cylinder operator is `fixedNets`.
* `stateNetEquiv_eraseEdgeState`, `stateNetEquiv_rebaseState`: the moves.
* `forget_map_stateTreeEquiv`: the isomorphism is given by the evaluation.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet TuraevViro.Excision
open scoped TensorProduct

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : {b : F → D // ∀ f, M.face (b f) = f}) (Y : F → Option (Center C))
  (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})

/-- The states of an extended surface as coloured graphs of the left dual colours. -/
def stateNetEquiv : extendedStateSpace k C M o base Y ≃ₗ[k]
    extendedSpace k C M o base.1 (leftDualColours Y) :=
  (dualColourEquiv k M o base Y).trans (graphMapEquiv k M o base (leftDualColours Y) r)

/-- **The image of the cylinder operator is the space of fixed graphs.** -/
theorem map_range_cylinder_stateNetEquiv
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0) :
    (LinearMap.range (TuraevViro.cylinderOperator k M o base Y r)).map
        (stateNetEquiv k M o base Y r).toLinearMap =
      fixedNets k M o base.1 (leftDualColours Y) := by
  classical
  have : Finite V := Finite.of_surjective M.vert M.vert_surjective
  let _ : Fintype V := Fintype.ofFinite V
  have hA : (stateNetEquiv k M o base Y r).toLinearMap ∘ₗ
      TuraevViro.cylinderOperator k M o base Y r =
      Finset.univ.noncommProd (extendedPlaquette k (C := C) M o base.1 (leftDualColours Y))
        (fun p _ q _ _ => commute_extendedPlaquette k M o base.1 (leftDualColours Y) p q) ∘ₗ
          (stateNetEquiv k M o base Y r).toLinearMap := by
    rw [noncommProd_plaquettes k M o base.1 (leftDualColours Y)
      hdim]
    refine LinearMap.ext fun x => ?_
    have h1 := LinearMap.congr_fun (dualColourEquiv_comp_cylinder k M o base Y r) x
    have h2 := LinearMap.congr_fun (weightedMap_comp_cylinder k M o base (leftDualColours Y) r)
      (dualColourEquiv k M o base Y x)
    have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
    let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, stateNetEquiv, LinearEquiv.trans_apply,
      graphMapEquiv_apply] at h1 h2 ⊢
    rw [h1, h2]
    simp [finsum_eq_sum_of_fintype]
  rw [← LinearMap.range_comp, hA, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]
  exact range_noncommProd _
    (isIdempotentElem_plaquettes k M o base.1 (leftDualColours Y) hdim base.2)
    fun p q _ => commute_extendedPlaquette k M o base.1 (leftDualColours Y) p q

/-- A state in the image of the cylinder operator is a fixed graph. -/
theorem stateNetEquiv_mem_fixedNets
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)
    {x : extendedStateSpace k C M o base Y}
    (hx : x ∈ LinearMap.range (TuraevViro.cylinderOperator k M o base Y r)) :
    stateNetEquiv k M o base Y r x ∈ fixedNets k M o base.1 (leftDualColours Y) :=
  (map_range_cylinder_stateNetEquiv k M o base Y r hdim).le ⟨x, hx, rfl⟩

omit [IsSpherical C] in
/-- Equal colours give equal graphs. -/
theorem stateNetEquiv_cast {Y' : F → Option (Center C)} (h : Y = Y')
    (x : extendedStateSpace k C M o base Y) :
    stateNetEquiv k M o base Y' r (h ▸ x) = extendedPrecomp
      (fun f => eqToHom (congrArg (fun W => discSource (leftDualColours W f)) h.symm))
      (stateNetEquiv k M o base Y r x) := by
  subst h
  exact (LinearMap.congr_fun extendedPrecomp_id _).symm

variable {k M o}

section Moves

variable {base : {b : F → D // ∀ f, M.face (b f) = f}} {Y : F → Option (Center C)}

omit [IsSpherical C] in
/-- Other first sides act on states as on graphs. -/
theorem stateNetEquiv_rebaseState {base' : {b : F → D // ∀ f, M.face (b f) = f}}
    (hY : ∀ f, Y f ≠ none → base.1 f = base'.1 f) (x : extendedStateSpace k C M o base Y) :
    stateNetEquiv k M o base' Y r (rebaseState k o Y hY r x) =
      extendedRebase k o (fun f => (base.2 f).trans (base'.2 f).symm)
        (base_eq_of_leftDualColours_ne_none Y hY) (stateNetEquiv k M o base Y r x) := by
  simp only [stateNetEquiv, rebaseState, netTransfer, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply]

omit [IsSpherical C] in
/-- The erasure of an edge acts on states as on graphs. -/
theorem stateNetEquiv_eraseEdgeState {D' V' E' F' : Type t} [Finite D']
    {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D} {o' : Orientation M'}
    {b : F → D} {base' : F' → D'} (hc : EraseCompatible M M' ι d o o' b base')
    (Y' : F' → Option (Center C)) (hY : Y' (hc.1.faceMap (M.face d)) = none)
    (x : extendedStateSpace k C M o ⟨b, hc.face_base⟩ fun f => Y' (hc.1.faceMap f)) :
    stateNetEquiv k M' o' ⟨base', hc.2.2.2.2.1⟩ Y' r (eraseEdgeState k hc Y' hY r x) =
      extendedEraseEdgeNet k hc (leftDualColours_faceMap_face hc Y' hY)
        (stateNetEquiv k M o ⟨b, hc.face_base⟩ (fun f => Y' (hc.1.faceMap f)) r x) := by
  simp only [stateNetEquiv, eraseEdgeState, netTransfer, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply]
  rfl

end Moves

section Tree

variable {base : {b : F → D // ∀ f, M.face (b f) = f}} {Y : F → Option (Center C)}
  {f₀ : F} {T : TreeShape} (h : IsTreeSphere M base.1 (leftDualColours Y) f₀ T)

variable (k o)
  (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)

/-- **The image of the cylinder operator of a tree sphere** as the morphisms of the centre from
the unit to the product of the colours of the leaves. -/
def stateTreeEquiv :
    LinearMap.range (TuraevViro.cylinderOperator k M o base Y r) ≃ₗ[k]
      (𝟙_ (DrinfeldCenter C) ⟶ treeObject M base.1 (leftDualColours Y) f₀ T) :=
  ((stateNetEquiv k M o base Y r).submoduleMap _).trans
    ((LinearEquiv.ofEq _ _ (map_range_cylinder_stateNetEquiv k M o base Y r hdim)).trans
      (treeNetEquiv k o h hdim))

/-- The isomorphism is given by the evaluation. -/
theorem forget_map_stateTreeEquiv
    (x : LinearMap.range (TuraevViro.cylinderOperator k M o base Y r)) :
    (DrinfeldCenter.forget C).map (stateTreeEquiv k o r h hdim x) =
      evalTree k o h (stateNetEquiv k M o base Y r x.1) :=
  rfl

end Tree

end ShortProofs.TuraevViroExtended
