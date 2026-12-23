/-
Another orientation of the edges, on the state spaces of extended surfaces.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Bridge.FixedNets
import Canon.Lemmas.ShortProofs.TuraevViro.Excision.RebaseState
import Canon.Lemmas.StringNet.StateReorient

/-!
# The states of an extended surface for two orientations of the edges

The states of an extended surface are written for another orientation of the edges with the dual
classes on the edges that turn round, by any isomorphisms of the representatives.

## Main definitions

* `TuraevViro.Excision.reorientState`: the isomorphism of the state spaces.

## Main results

* `TuraevViro.Excision.reorientState_tprod`: its value, for any choice of those isomorphisms.
* `TuraevViro.Excision.reorientState_comp_cylinder`: it intertwines the cylinder operators.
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
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} (o o' : Orientation M)
  (base : {b : F → D // ∀ f, M.face (b f) = f}) (Y : F → Option (Center C))
  (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})

/-- The states read for another orientation of the edges. -/
def reorientState :
    extendedStateSpace k C M o base Y ≃ₗ[k] extendedStateSpace k C M o' base Y :=
  (dualColourEquiv k M o base Y).trans <|
    (netTransfer k r (extendedReorient k M o o' base.1 (leftDualColours Y))).trans
      (dualColourEquiv k M o' base Y).symm

/-- **Another orientation intertwines the cylinder operators.** -/
theorem reorientState_comp_cylinder :
    (reorientState k o o' base Y r).toLinearMap ∘ₗ cylinderOperator k M o base Y r =
      cylinderOperator k M o' base Y r ∘ₗ (reorientState k o o' base Y r).toLinearMap := by
  have h1 := dualColourEquiv_comp_cylinder k M o base Y r
  have h2 := netTransfer_comp_cylinder k r
    (extendedReorient k M o o' base.1 (leftDualColours Y)) (Equiv.refl V)
    (extendedReorient_comp_extendedLoops k o o' base.1 (leftDualColours Y))
  have h3 := dualColourEquiv_comp_cylinder k M o' base Y r
  refine LinearMap.ext fun x => (dualColourEquiv k M o' base Y).injective ?_
  have e3 := LinearMap.congr_fun h3 (reorientState k o o' base Y r x)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at e3 ⊢
  rw [e3]
  unfold reorientState
  simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  exact (congrArg _ (LinearMap.congr_fun h1 x)).trans (LinearMap.congr_fun h2 _)

omit [IsSpherical C] in
/-- **The value on the vertices of a labelling**: the legs are read for the other orientation
through any isomorphisms `g` of the representatives. -/
theorem reorientState_tprod (hr : ∀ i, r.1 (SimpleClass.dual k i) = r.1 i)
    (l : E → SimpleClass C)
    (g : ∀ e, reverseColour M o o' (fun e => (l e).out) e ≅ (reverseLabel k M o o' l e).out)
    (ψ : ∀ f, 𝟙_ C ⟶ discWord (Y f) (boundaryWord M o base.1 (fun e => (l e).out) f)) :
    reorientState k o o' base Y r (discLabelIncl k M o base Y l (PiTensorProduct.tprod k ψ)) =
      discLabelIncl k M o' base Y (reverseLabel k M o o' l) (PiTensorProduct.tprod k fun f =>
        ψ f ≫ discMap (Y f) (listMap (fun d =>
          (reverseLegIso M o o' (fun e => (l e).out) d).hom ≫ signedHom (o'.1 d) (g (M.edge d)))
          (walk M (base.1 f)))) := by
  apply (dualColourEquiv k M o' base Y).injective
  rw [reorientState, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply, dualColourEquiv_tprod, dualColourEquiv_tprod]
  apply (graphMapEquiv k M o' base (leftDualColours Y) r).injective
  rw [graphMapEquiv_apply, weightedMap_netTransfer, graphMapEquiv_apply,
    extendedWeightedDualGraphMap_discLabelIncl, extendedWeightedDualGraphMap_discLabelIncl,
    map_smul, discGraphClass_tprod, discGraphClass_tprod]
  refine congrArg₂ (fun (c : k) z => c • z) ?_
    (((extendedReorient_mk k M o o' base.1 _ _ _).trans
      (extendedMk_comp_signedHom (k := k) o' base.1 _ g _)).trans ?_)
  · refine finprod_congr fun e => ?_
    cases h : agree M o o' e
    · rw [reverseLabel_of_agree_eq_false k M o o' l h, hr]
    · rw [reverseLabel_of_agree k M o o' l h]
  · congr 1
    funext f
    rw [Category.assoc, ← listMap_comp, Category.assoc, discMap_comp_discWordMap,
      ← Category.assoc (ψ f)]
    exact (discAdjunct_comp_discMap _ _ _).symm

end TuraevViro.Excision
