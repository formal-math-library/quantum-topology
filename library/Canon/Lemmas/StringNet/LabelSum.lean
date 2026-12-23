/-
The string-net space of a cell decomposition for a fusion category.
-/
import Canon.Lemmas.StringNet.DualGraphMap
import Canon.Lemmas.StringNet.GraphBimodule
import Canon.Lemmas.TensorCat.FusionSubcategory
import Canon.Lemmas.TensorCat.SplitSimple

/-!
# The string-net space of a cell decomposition for a fusion category

For a fusion category `C` over an algebraically closed field, the string-net space of a cell
decomposition of a surface without the vertices of the decomposition is the direct sum, over the
labellings of the edges by classes of simple objects, of the tensor products over the faces of
the spaces of vertex colours.  This is Lemma 5.3 of Kirillov's *String-net model of
Turaev–Viro invariants*, in the form `StringNet.bijective_of_apply_lof_tprod_out`: a linear map
from that direct sum to the string-net space which sends a pure tensor with labelling `l` to a
non-zero multiple of the class of the corresponding coloured graph is bijective.  In particular
the map `StringNet.weightedDualGraphMap` from the state space is bijective when the weights of the
simple objects are not zero (`StringNet.bijective_weightedDualGraphMap`).
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory TensorCat
open scoped TensorProduct

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C]
  [PivotalCategoryB C] [IsFusion k C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : F → D)

/-- **The string-net space of a cell decomposition is the direct sum over the labellings by
simple objects** (Kirillov, Lemma 5.3).  For a fusion category over an algebraically closed
field, a linear map from the direct sum, over the labellings `l` of the edges by classes of
simple objects, of the tensor products over the faces of the spaces of vertex colours, to the
string-net space, which sends a pure tensor with labelling `l` to a non-zero multiple of the
class of the coloured graph, is bijective. -/
theorem bijective_of_apply_lof_tprod_out (hbase : ∀ f, M.face (base f) = f)
    [DecidableEq (E → SimpleClass C)]
    (Φ : (DirectSum (E → SimpleClass C) fun l =>
      ⨂[k] f : F, (𝟙_ C ⟶ boundaryWord M o base (fun e => (l e).out) f)) →ₗ[k]
        space k C M o base)
    (w : (E → SimpleClass C) → k) (hw : ∀ l, w l ≠ 0)
    (hΦ : ∀ (l : E → SimpleClass C)
      (ψ : ∀ f : F, 𝟙_ C ⟶ boundaryWord M o base (fun e => (l e).out) f),
      Φ (DirectSum.lof k (E → SimpleClass C)
          (fun l => ⨂[k] f : F, (𝟙_ C ⟶ boundaryWord M o base (fun e => (l e).out) f)) l
          (PiTensorProduct.tprod k ψ)) = w l • mk k M o base (fun e => (l e).out) ψ) :
    Function.Bijective Φ := by
  have hker : Limits.HasKernels C := IsLocallyFinite.hasKernels k C
  exact bijective_of_apply_lof_tprod k M o base hbase (fun a : SimpleClass C => a.out)
    SimpleClass.homOrthogonal_out
    (fun a f => IsLocallyFinite.exists_eq_smul_id_of_simple k a.out inferInstance f)
    (fun X => nonempty_decomposition_out k X) Φ w hw hΦ

/-- **The map from the state space to the string-net space of the surface without the vertices
is bijective** (Kirillov, Lemma 5.3), for a fusion category over an algebraically closed field
and non-zero weights `r i` of the classes of simple objects. -/
theorem bijective_weightedDualGraphMap (hbase : ∀ f, M.face (base f) = f) (r : SimpleClass C → k)
    (hr : ∀ i, r i ≠ 0) : Function.Bijective (weightedDualGraphMap k M o base r) := by
  have hw : ∀ l : E → SimpleClass C, (∏ᶠ e, r (l e)) ≠ 0 := fun l => by
    have hfinE : Finite E := Finite.of_surjective M.edge M.edge_surjective
    let _ : Fintype E := Fintype.ofFinite E
    rw [finprod_eq_prod_of_fintype]
    exact Finset.prod_ne_zero_iff.2 fun e _ => hr (l e)
  classical
  exact bijective_of_apply_lof_tprod_out k M o base hbase (weightedDualGraphMap k M o base r) _ hw
    fun l ψ => weightedDualGraphMap_labelIncl_labelTprod r l ψ

end StringNet
