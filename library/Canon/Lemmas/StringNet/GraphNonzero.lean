import Canon.Lemmas.StringNet.GraphBimodule
import Canon.Lemmas.StringNet.Multilinear
import Canon.Lemmas.StringNet.UnitLabel
import Canon.Lemmas.TensorCat.FusionSubcategory
import Canon.Lemmas.TensorCat.SplitSimple

/-!
# Coloured graphs that are not zero as string nets

For a fusion category over an algebraically closed field, a graph dual to a cell decomposition
whose strands carry representatives of classes of simple objects and whose vertices carry
nonzero colours is not zero in the string-net space of the surface without the vertices. In
particular this space is not zero: the graph coloured by the unit object is an example.

## Main results

* `StringNet.mk_out_ne_zero`: such a graph is not zero.
* `StringNet.exists_mk_out_ne_zero`: such a graph exists.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory TensorCat
open scoped TensorProduct

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsFusion k C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : F → D)

/-- A graph with simple strands and nonzero colours at all vertices is not zero as a string
net. -/
theorem mk_out_ne_zero (hbase : ∀ f, M.face (base f) = f) (l : E → SimpleClass C)
    (ψ : ∀ f : F, 𝟙_ C ⟶ boundaryWord M o base (fun e => (l e).out) f) (hψ : ∀ f, ψ f ≠ 0) :
    mk k M o base (fun e => (l e).out) ψ ≠ 0 := by
  classical
  have : Finite F := Finite.of_surjective _ M.face_surjective
  have hker : Limits.HasKernels C := IsLocallyFinite.hasKernels k C
  let Φ : (DirectSum (E → SimpleClass C) fun l =>
      ⨂[k] f : F, (𝟙_ C ⟶ boundaryWord M o base (fun e => (l e).out) f)) →ₗ[k]
        space k C M o base :=
    DirectSum.toModule k _ _ fun l =>
      PiTensorProduct.lift (mkMultilinear k M o base fun e => (l e).out)
  have hΦ : ∀ (l : E → SimpleClass C)
      (ψ : ∀ f : F, 𝟙_ C ⟶ boundaryWord M o base (fun e => (l e).out) f),
      Φ (DirectSum.lof k (E → SimpleClass C)
        (fun l => ⨂[k] f : F, (𝟙_ C ⟶ boundaryWord M o base (fun e => (l e).out) f)) l
        (PiTensorProduct.tprod k ψ)) = (1 : k) • mk k M o base (fun e => (l e).out) ψ :=
    fun l ψ => by
      rw [one_smul]
      exact (DirectSum.toModule_lof k l _).trans (PiTensorProduct.lift.tprod ψ)
  have hbij := bijective_of_apply_lof_tprod k M o base hbase (fun a : SimpleClass C => a.out)
    SimpleClass.homOrthogonal_out
    (fun a f => IsLocallyFinite.exists_eq_smul_id_of_simple k a.out inferInstance f)
    (fun X => nonempty_decomposition_out k X) Φ (fun _ => 1) (fun _ => one_ne_zero) hΦ
  intro h0
  refine PiTensorProduct.tprod_ne_zero (K := k) hψ (DFinsupp.single_eq_zero.1 (hbij.1 ?_))
  exact (hΦ l ψ).trans (by rw [one_smul, h0, map_zero])

/-- For a fusion category the string-net space of the surface without the vertices is not zero:
some graph with simple strands is not zero. -/
theorem exists_mk_out_ne_zero (hbase : ∀ f, M.face (base f) = f) :
    ∃ (l : E → SimpleClass C)
      (ψ : ∀ f : F, 𝟙_ C ⟶ boundaryWord M o base (fun e => (l e).out) f),
      mk k M o base (fun e => (l e).out) ψ ≠ 0 := by
  have h1 : 𝟙 (𝟙_ C) ≠ 0 :=
    id_ne_zero_of_bijective_algebraMap (IsFusion.unit_end (k := k) (C := C))
  obtain ⟨e1⟩ := SimpleClass.nonempty_unit_out_iso k (C := C)
  choose ψ hψ using exists_hom_boundaryWord_ne_zero M o base h1
    (fun _ : E => (SimpleClass.unit k C).out) (fun _ => ⟨e1⟩)
  exact ⟨fun _ => SimpleClass.unit k C, ψ, mk_out_ne_zero k M o base hbase _ ψ hψ⟩

end StringNet
