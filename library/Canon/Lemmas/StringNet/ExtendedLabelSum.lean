import Canon.Lemmas.StringNet.ExtendedDualGraphMap
import Canon.Lemmas.StringNet.ExtendedGraphBimodule
import Canon.Lemmas.StringNet.LabelSum

/-!
# The string-net space of an extended surface for a fusion category

For a fusion category `C` over an algebraically closed field, the string-net space of a cell
decomposition of an extended surface without the vertices of the decomposition is the direct
sum, over the labellings of the edges by classes of simple objects, of the tensor products over
the faces of the spaces of vertices
(`StringNet.bijective_of_apply_lof_tprod_out_extendedMk`). With the identification of the
vertex colours of the embedded discs coloured by the dual objects with the vertices of string
nets (`StringNet.discAdjunctEquiv`) this says that the map
`StringNet.extendedWeightedDualGraphMap` from the state space of the extended surface whose
discs are coloured by the dual objects is bijective when the weights of the simple objects are
not zero (`StringNet.bijective_extendedWeightedDualGraphMap`).
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory TensorCat
open scoped TensorProduct

section Space

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [IsFusion k C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : F → D) (Y : F → Option (Center C))

/-- **The string-net space of a cell decomposition of an extended surface is the direct sum
over the labellings by simple objects**, the analogue of Lemma 5.3 of Kirillov for a surface
with embedded discs. For a fusion category over an algebraically closed field, a linear map
from the direct sum, over the labellings `l` of the edges by classes of simple objects, of the
tensor products over the faces of the spaces of vertices, to the string-net space, which sends
a pure tensor with labelling `l` to a non-zero multiple of the class of the coloured graph, is
bijective. -/
theorem bijective_of_apply_lof_tprod_out_extendedMk (hbase : ∀ f, M.face (base f) = f)
    [DecidableEq (E → SimpleClass C)]
    (Φ : (DirectSum (E → SimpleClass C) fun l =>
      ⨂[k] f : F, (discSource (Y f) ⟶ boundaryWord M o base (fun e => (l e).out) f)) →ₗ[k]
        extendedSpace k C M o base Y)
    (w : (E → SimpleClass C) → k) (hw : ∀ l, w l ≠ 0)
    (hΦ : ∀ (l : E → SimpleClass C)
      (ψ : ∀ f : F, discSource (Y f) ⟶ boundaryWord M o base (fun e => (l e).out) f),
      Φ (DirectSum.lof k (E → SimpleClass C)
          (fun l => ⨂[k] f : F,
            (discSource (Y f) ⟶ boundaryWord M o base (fun e => (l e).out) f)) l
          (PiTensorProduct.tprod k ψ)) =
        w l • extendedMk k M o base Y (fun e => (l e).out) ψ) :
    Function.Bijective Φ := by
  have hker : Limits.HasKernels C := IsLocallyFinite.hasKernels k C
  exact bijective_of_apply_lof_tprod_extendedMk k M o base Y hbase
    (fun a : SimpleClass C => a.out) SimpleClass.homOrthogonal_out
    (fun a f => IsLocallyFinite.exists_eq_smul_id_of_simple k a.out inferInstance f)
    (fun X => nonempty_decomposition_out k X) Φ w hw hΦ

end Space

section Map

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsFusion k C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : {b : F → D // ∀ f, M.face (b f) = f}) (Y : F → Option (DrinfeldCenter C))

/-- **The map from the state space of an extended surface to the string-net space of the
surface without the vertices is bijective**, for a fusion category over an algebraically
closed field and non-zero weights `r i` of the classes of simple objects: the state space of
the surface whose embedded discs are coloured by the duals of the objects `Y f` of the
Drinfeld centre is the string-net space of the cell decomposition with the boundary values
`Y f`. -/
theorem bijective_extendedWeightedDualGraphMap (r : SimpleClass C → k) (hr : ∀ i, r i ≠ 0) :
    Function.Bijective (extendedWeightedDualGraphMap k M o base Y r) := by
  classical
  have hw : ∀ l : E → SimpleClass C, (∏ᶠ e, r (l e)) ≠ 0 := fun l => by
    have hfinE : Finite E := Finite.of_surjective M.edge M.edge_surjective
    let _ : Fintype E := Fintype.ofFinite E
    rw [finprod_eq_prod_of_fintype]
    exact Finset.prod_ne_zero_iff.2 fun e _ => hr (l e)
  obtain ⟨T, hT⟩ := DirectSum.exists_linearEquiv_lof (R := k)
    (fun l : E → SimpleClass C =>
      ⨂[k] f : F, (discSource (Y f) ⟶ boundaryWord M o base.1 (fun e => (l e).out) f))
    (fun l : E → SimpleClass C => extendedLabelledStateSpace k M o base
      (fun f => (Y f).map fun X => (Xᘁ : DrinfeldCenter C)) fun e => (l e).out)
    (Equiv.refl _)
    (fun l => PiTensorProduct.congr fun f =>
      (discAdjunctEquiv k (Y f) (boundaryWord M o base.1 (fun e => (l e).out) f)).symm)
  let Φ : (DirectSum (E → SimpleClass C) fun l =>
      ⨂[k] f : F, (discSource (Y f) ⟶ boundaryWord M o base.1 (fun e => (l e).out) f)) →ₗ[k]
        extendedSpace k C M o base.1 Y :=
    (extendedWeightedDualGraphMap k M o base Y r).comp T.toLinearMap
  have hΦ : Function.Bijective Φ := by
    refine bijective_of_apply_lof_tprod_out_extendedMk k M o base.1 Y base.2 Φ _ hw
      fun l ψ => ?_
    refine (congrArg (extendedWeightedDualGraphMap k M o base Y r)
      ((hT l _).trans (congrArg _ (PiTensorProduct.congr_tprod _ ψ)))).trans ?_
    refine (extendedWeightedDualGraphMap_discLabelIncl k M o base Y r l _).trans ?_
    refine congrArg (fun x : extendedSpace k C M o base.1 Y => (∏ᶠ e, r (l e)) • x) ?_
    refine (discGraphClass_tprod k M o base.1 Y _ _).trans ?_
    congr 1
    funext f
    exact LinearEquiv.apply_symm_apply
      (discAdjunctEquiv k (Y f) (boundaryWord M o base.1 (fun e => (l e).out) f)) (ψ f)
  have h : Function.Bijective (Φ ∘ T.symm) := hΦ.comp T.symm.bijective
  have e : Φ ∘ T.symm = extendedWeightedDualGraphMap k M o base Y r :=
    funext fun x => congrArg (extendedWeightedDualGraphMap k M o base Y r)
      (T.apply_symm_apply x)
  rwa [e] at h

end Map

end StringNet
