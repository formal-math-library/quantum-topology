import Canon.Lemmas.StringNet.LabelSum
import Canon.Lemmas.StringNet.LoopSphere
import Canon.Lemmas.StringNet.PlaquetteAlgebra
import Canon.Lemmas.StringNet.Project
import Canon.Lemmas.StringNet.Resolution
import Canon.Lemmas.StringNet.UnitLabel

/-!
# State sums over loops around the vertices, in the string-net space

The map from the state space of a cell decomposition to the string-net space of the surface
without the vertices sends a vector with the labelling `l` to the dual graph coloured by it,
times the product of weights of the labels.  An operator on the state space that sends a vector
with the labelling `l` to a weighted sum, over the labellings `l'` of the edges and the
colourings `κ` of the vertices by classes of simple objects, of the vertex colours with a loop
coloured `κ v` around every vertex `v` followed by the change of colours to `l'`, is carried by
this map to a weighted sum of the operators that add the loops
(`StringNet.weightedDualGraphMap_comp_eq_finsum_smul_loops_comp`): the sum over `l'` and over the
dual bases is the completeness relation on every strand of the graph with the loops.  On the sphere
with one vertex and one edge, where a loop around the vertex is the multiplication by its
dimension, such an operator is a multiple of the identity on every summand
(`StringNet.apply_labelIncl_loopSphere`).

## Main statements

* `StringNet.weightedDualGraphMap_comp_eq_finsum_smul_loops_comp`: the image in the string-net space
  of a state sum over loops around the vertices.
* `StringNet.apply_labelIncl_loopSphere`: a state sum over loops on the sphere with one vertex.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat CombinatorialMapB
open scoped TensorProduct

section Loops

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : F → D)

/-- The class of the vertex colours of the graph with loops is the image of the class of the
vertex colours of the graph under the operator that adds the loops. -/
theorem graphClass_toMixedSpace_loopsTensor (a : V → C) (X : E → C)
    (x : ⨂[k] f : F, (𝟙_ C ⟶ boundaryWord M o base X f)) :
    graphClass k M o base (loopColour o a X)
        (toMixedSpace k M o base (loopColour o a X) (loopsTensor k M o base a X x)) =
      loops k M o base a (graphClass k M o base X (toMixedSpace k M o base X x)) := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod c ψ =>
    simp only [map_smul]
    congr 1
    have h : loopsTensor k M o base a X (PiTensorProduct.tprod k ψ) =
        PiTensorProduct.tprod k fun f =>
          cornerVertex o base a (fun d => η_ (a (M.vert ((M.rot⁻¹ * M.flip) d))) _) X f (ψ f) :=
      PiTensorProduct.map_tprod _ _
    rw [h, graphClass_toMixedSpace_tprod, graphClass_toMixedSpace_tprod]
    exact (loops_mk k M o base a ⟨X, ψ⟩).symm
  | add x y hx hy => simp only [map_add, hx, hy]

end Loops

section StateSum

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsFusion k C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : F → D) (hbase : ∀ f, M.face (base f) = f)

omit [IsAlgClosed k] [IsFusion k C] in
/-- The map from the state space to the string-net space on the summand of a labelling `l`: the
class of the vertex colours, times the product of the numbers `r (l e)`. -/
theorem weightedDualGraphMap_labelIncl (r : SimpleClass C → k) (l : E → SimpleClass C)
    (x : ⨂[k] f : F, (𝟙_ C ⟶ boundaryWord M o base (fun e => (l e).out) f)) :
    weightedDualGraphMap k M o base r (labelIncl k C M o base l x) =
      (∏ᶠ e, r (l e)) • graphClass k M o base (fun e => (l e).out)
        (toMixedSpace k M o base (fun e => (l e).out) x) := by
  have h : weightedDualGraphMap k M o base r ∘ₗ labelIncl k C M o base l =
      (∏ᶠ e, r (l e)) • (graphClass k M o base (fun e => (l e).out) ∘ₗ
        (toMixedSpace k M o base (fun e => (l e).out)).toLinearMap) :=
    labelSpace_hom_ext fun ψ => by
      rw [LinearMap.comp_apply, weightedDualGraphMap_labelIncl_labelTprod]
      exact congrArg (fun y : space k C M o base => (∏ᶠ e, r (l e)) • y)
        (graphClass_toMixedSpace_tprod k M o base _ ψ).symm
  exact congrArg (fun f : labelSpace k C M o base l →ₗ[k] space k C M o base => f x) h

include hbase in
/-- **A state sum over loops around the vertices, in the string-net space.**  Let `T` be an
operator on the state space that sends a vector with the labelling `l` to the sum, over the
labellings `l'` of the edges and the colourings `κ` of the vertices by classes of simple
objects, of its vertex colours with a loop coloured `κ v` around every vertex `v`, followed by
the change of colours to `l'`, with the weight `u κ` times the product over the edges of
`r₁ (l e) * r₂ (l' e)`.  If `r₂ i * ρ i` is the dimension of `i` for every class `i`, the map
from the state space to the string-net space with the weights `ρ` carries `T` to the sum over
`κ` of the operators that add the loops coloured by `κ`, weighted by `u κ`, after the map with
the weights `r₁`. -/
theorem weightedDualGraphMap_comp_eq_finsum_smul_loops_comp (ρ r₁ r₂ : SimpleClass C → k)
    (hρ : ∀ i, r₂ i * ρ i = PivotalCategoryB.scalarDim k i.out)
    (u : (V → SimpleClass C) → k)
    (T : labelSumSpace k C M o base →ₗ[k] labelSumSpace k C M o base)
    (hT : ∀ (l : E → SimpleClass C)
      (x : ⨂[k] f : F, (𝟙_ C ⟶ boundaryWord M o base (fun e => (l e).out) f)),
      T (labelIncl k C M o base l x) =
        (∑ᶠ l' : E → SimpleClass C, ∑ᶠ κ : V → SimpleClass C,
          (u κ * ∏ᶠ e, r₁ (l e) * r₂ (l' e)) •
            (labelIncl k C M o base l' ∘ₗ
              project k M o base (loopColour o (fun v => (κ v).out) fun e => (l e).out)
                (fun e => (l' e).out) ∘ₗ
              loopsTensor k M o base (fun v => (κ v).out) fun e => (l e).out)) x) :
    weightedDualGraphMap k M o base ρ ∘ₗ T =
      ∑ᶠ κ : V → SimpleClass C, u κ •
        (loops k M o base (fun v => (κ v).out) ∘ₗ weightedDualGraphMap k M o base r₁) := by
  classical
  refine stateSpace_hom_ext fun l ψ => ?_
  have hfinS : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have hfinE : Finite E := Finite.of_surjective M.edge M.edge_surjective
  have hfinV : Finite V := Finite.of_surjective M.vert M.vert_surjective
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  let _ : Fintype E := Fintype.ofFinite E
  let _ : Fintype V := Fintype.ofFinite V
  have hTl : ∀ x : ⨂[k] f : F, (𝟙_ C ⟶ boundaryWord M o base (fun e => (l e).out) f),
      T (labelIncl k C M o base l x) =
        ∑ l' : E → SimpleClass C, ∑ κ : V → SimpleClass C,
          (u κ * ∏ e, r₁ (l e) * r₂ (l' e)) •
            labelIncl k C M o base l'
              (project k M o base (loopColour o (fun v => (κ v).out) fun e => (l e).out)
                (fun e => (l' e).out)
                (loopsTensor k M o base (fun v => (κ v).out) (fun e => (l e).out) x)) := by
    intro x
    refine (hT l x).trans ?_
    simp only [finsum_eq_sum_of_fintype, finprod_eq_prod_of_fintype, LinearMap.sum_apply,
      LinearMap.smul_apply]
    rfl
  have key : ∀ x : ⨂[k] f : F, (𝟙_ C ⟶ boundaryWord M o base (fun e => (l e).out) f),
      weightedDualGraphMap k M o base ρ (T (labelIncl k C M o base l x)) =
        ∑ κ : V → SimpleClass C, u κ •
          loops k M o base (fun v => (κ v).out)
            (weightedDualGraphMap k M o base r₁ (labelIncl k C M o base l x)) := by
    intro x
    rw [hTl]
    simp only [map_smul, map_sum, finprod_eq_prod_of_fintype, weightedDualGraphMap_labelIncl]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [← graphClass_toMixedSpace_loopsTensor,
      ← sum_prod_smul_graphClass_project k M o base hbase
        (loopColour o (fun v => (κ v).out) fun e => (l e).out)
        (loopsTensor k M o base (fun v => (κ v).out) (fun e => (l e).out) x),
      Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l' _ => ?_
    rw [smul_smul, smul_smul, smul_smul]
    congr 1
    rw [Finset.prod_mul_distrib]
    simp only [← hρ, Finset.prod_mul_distrib]
    ring
  simp only [finsum_eq_sum_of_fintype, LinearMap.comp_apply, LinearMap.smul_apply,
    LinearMap.sum_apply]
  exact key (PiTensorProduct.tprod k ψ)

/-- **A state sum over loops on the sphere with one vertex.**  On the sphere with one vertex,
one edge and two faces, an operator `T` on the state space that sends a vector with the
labelling `l` to the sum, over the labellings `l'` of the edge and the classes `κ` of simple
objects, of its vertex colours with a loop coloured `κ` around the vertex, followed by the
change of colours to `l'`, with the weight `u κ * (r₁ l * r₂ l')`, is on the summand of every
labelling `l` the multiplication by the sum over `κ` of `u κ` times the dimension of `κ`, times
`r₁ l / ρ l`, for any nowhere zero `ρ` with `r₂ i * ρ i` the dimension of `i`: the loop around
the vertex bounds a disc on the other side. -/
theorem apply_labelIncl_loopSphere (ρ r₁ r₂ : SimpleClass C → k)
    (hρ : ∀ i, r₂ i * ρ i = PivotalCategoryB.scalarDim k i.out) (hρ0 : ∀ i, ρ i ≠ 0)
    (u : SimpleClass C → k)
    (w : (Fin 1 → SimpleClass C) → (Fin 1 → SimpleClass C) → (Fin 1 → SimpleClass C) → k)
    (hw : ∀ l l' κ, w l l' κ = u (κ 0) * (r₁ (l 0) * r₂ (l' 0)))
    (T : labelSumSpace k C loopSphere loopSphereOrientation id →ₗ[k]
      labelSumSpace k C loopSphere loopSphereOrientation id)
    (hT : ∀ (l : Fin 1 → SimpleClass C)
      (x : ⨂[k] f : Fin 2, (𝟙_ C ⟶
        boundaryWord loopSphere loopSphereOrientation id (fun e => (l e).out) f)),
      T (labelIncl k C loopSphere loopSphereOrientation id l x) =
        (∑ᶠ l' : Fin 1 → SimpleClass C, ∑ᶠ κ : Fin 1 → SimpleClass C, w l l' κ •
            (labelIncl k C loopSphere loopSphereOrientation id l' ∘ₗ
              project k loopSphere loopSphereOrientation id
                (loopColour loopSphereOrientation (fun v => (κ v).out) fun e => (l e).out)
                (fun e => (l' e).out) ∘ₗ
              loopsTensor k loopSphere loopSphereOrientation id (fun v => (κ v).out)
                fun e => (l e).out)) x)
    (l : Fin 1 → SimpleClass C)
    (x : ⨂[k] f : Fin 2, (𝟙_ C ⟶
      boundaryWord loopSphere loopSphereOrientation id (fun e => (l e).out) f)) :
    T (labelIncl k C loopSphere loopSphereOrientation id l x) =
      ((∑ᶠ i : SimpleClass C, u i * PivotalCategoryB.scalarDim k i.out) *
        (r₁ (l 0) / ρ (l 0))) • labelIncl k C loopSphere loopSphereOrientation id l x := by
  have hbase : ∀ f : Fin 2, loopSphere.face (id f) = f := by decide
  have hfinS : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  obtain rfl : w = fun l l' κ => u (κ 0) * ∏ᶠ e, r₁ (l e) * r₂ (l' e) := by
    funext l l' κ
    rw [hw, finprod_unique]
    rfl
  refine (bijective_weightedDualGraphMap k loopSphere loopSphereOrientation id hbase ρ hρ0).1 ?_
  have h := congrArg (fun S : labelSumSpace k C loopSphere loopSphereOrientation id →ₗ[k]
      space k C loopSphere loopSphereOrientation id =>
      S (labelIncl k C loopSphere loopSphereOrientation id l x))
    (weightedDualGraphMap_comp_eq_finsum_smul_loops_comp k loopSphere loopSphereOrientation id hbase
      ρ r₁ r₂ hρ (fun κ => u (κ 0)) T hT)
  simp only [LinearMap.comp_apply, finsum_eq_sum_of_fintype, LinearMap.sum_apply,
    LinearMap.smul_apply, loops_loopSphere k (IsFusion.unit_end (k := k) (C := C)),
    LinearMap.id_apply] at h
  have hπ : ∀ r : SimpleClass C → k,
      weightedDualGraphMap k loopSphere loopSphereOrientation id r
          (labelIncl k C loopSphere loopSphereOrientation id l x) =
        r (l 0) • graphClass k loopSphere loopSphereOrientation id (fun e => (l e).out)
          (toMixedSpace k loopSphere loopSphereOrientation id (fun e => (l e).out) x) :=
    fun r => (weightedDualGraphMap_labelIncl k loopSphere loopSphereOrientation id r l x).trans
      (by rw [finprod_unique]; rfl)
  rw [h, map_smul, hπ, hπ, finsum_eq_sum_of_fintype]
  simp only [smul_smul, ← Finset.sum_smul]
  congr 1
  rw [mul_assoc, div_mul_cancel₀ _ (hρ0 (l 0)), Finset.sum_mul,
    ← (Equiv.funUnique (Fin 1) (SimpleClass C)).sum_comp]
  exact Finset.sum_congr rfl fun κ _ => (mul_assoc _ _ _).symm

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [PivotalCategoryB C]
  [IsFusion k C] in
/-- A linear map on the state space that is given on the summand of every labelling `l` by a
linear map `S l`, on a vector of the summand of `l`. -/
theorem toModule_apply_labelIncl [DecidableEq (E → SimpleClass C)] {N : Type*}
    [AddCommGroup N] [Module k N]
    (S : ∀ l : E → SimpleClass C,
      (⨂[k] f : F, (𝟙_ C ⟶ boundaryWord M o base (fun e => (l e).out) f)) →ₗ[k] N)
    (l : E → SimpleClass C)
    (x : ⨂[k] f : F, (𝟙_ C ⟶ boundaryWord M o base (fun e => (l e).out) f)) :
    (DirectSum.toModule k (E → SimpleClass C) N S : labelSumSpace k C M o base →ₗ[k] N)
        (labelIncl k C M o base l x) = S l x := by
  obtain rfl : ‹DecidableEq (E → SimpleClass C)› = fun a b => Classical.propDecidable (a = b) :=
    Subsingleton.elim _ _
  classical exact DirectSum.toModule_lof (M := fun l : E → SimpleClass C =>
    ⨂[k] f : F, (𝟙_ C ⟶ boundaryWord M o base (fun e => (l e).out) f)) k l x

/-- **A state sum over loops on the sphere with one vertex**, for the operator given by its
blocks: the operator on the state space of the sphere with one vertex, one edge and two faces
that is, on the summand of every labelling `l`, the sum over the labellings `l'` of the edge
and the classes `κ` of simple objects of the vertex colours with a loop coloured `κ` around the
vertex followed by the change of colours to `l'`, with the weight `u κ * (r₁ l * r₂ l')`, is on
the summand of `l` the multiplication by the sum over `κ` of `u κ` times the dimension of `κ`,
times `r₁ l / ρ l`, for any nowhere zero `ρ` with `r₂ i * ρ i` the dimension of `i`. -/
theorem toModule_apply_labelIncl_loopSphere [DecidableEq (Fin 1 → SimpleClass C)]
    (ρ r₁ r₂ : SimpleClass C → k)
    (hρ : ∀ i, r₂ i * ρ i = PivotalCategoryB.scalarDim k i.out) (hρ0 : ∀ i, ρ i ≠ 0)
    (u : SimpleClass C → k)
    (w : (Fin 1 → SimpleClass C) → (Fin 1 → SimpleClass C) → (Fin 1 → SimpleClass C) → k)
    (hw : ∀ l l' κ, w l l' κ = u (κ 0) * (r₁ (l 0) * r₂ (l' 0)))
    (l : Fin 1 → SimpleClass C)
    (x : ⨂[k] f : Fin 2, (𝟙_ C ⟶
      boundaryWord loopSphere loopSphereOrientation id (fun e => (l e).out) f)) :
    (DirectSum.toModule k (Fin 1 → SimpleClass C)
          (labelSumSpace k C loopSphere loopSphereOrientation id) fun l =>
        ∑ᶠ l' : Fin 1 → SimpleClass C, ∑ᶠ κ : Fin 1 → SimpleClass C, w l l' κ •
          (labelIncl k C loopSphere loopSphereOrientation id l' ∘ₗ
            project k loopSphere loopSphereOrientation id
              (loopColour loopSphereOrientation (fun v => (κ v).out) fun e => (l e).out)
              (fun e => (l' e).out) ∘ₗ
            loopsTensor k loopSphere loopSphereOrientation id (fun v => (κ v).out)
              fun e => (l e).out) :
        labelSumSpace k C loopSphere loopSphereOrientation id →ₗ[k]
          labelSumSpace k C loopSphere loopSphereOrientation id)
        (labelIncl k C loopSphere loopSphereOrientation id l x) =
      ((∑ᶠ i : SimpleClass C, u i * PivotalCategoryB.scalarDim k i.out) *
        (r₁ (l 0) / ρ (l 0))) • labelIncl k C loopSphere loopSphereOrientation id l x :=
  apply_labelIncl_loopSphere k ρ r₁ r₂ hρ hρ0 u w hw _
    (fun l x => toModule_apply_labelIncl k loopSphere loopSphereOrientation id _ l x) l x

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [PivotalCategoryB C] in
/-- The state space of a fusion category is not zero: the summand of a labelling of the edges
by classes of objects isomorphic to the unit object has a vector that is not zero. -/
theorem exists_labelIncl_ne_zero (l : E → SimpleClass C)
    (hl : ∀ e, Nonempty ((l e).out ≅ 𝟙_ C)) :
    ∃ x : ⨂[k] f : F, (𝟙_ C ⟶ boundaryWord M o base (fun e => (l e).out) f),
      labelIncl k C M o base l x ≠ 0 := by
  have hfinF : Finite F := Finite.of_surjective M.face M.face_surjective
  choose ψ hψ using exists_hom_boundaryWord_ne_zero M o base
    (id_ne_zero_of_bijective_algebraMap (IsFusion.unit_end (k := k) (C := C)))
    (fun e => (l e).out) hl
  exact ⟨PiTensorProduct.tprod k ψ, fun h => PiTensorProduct.tprod_ne_zero hψ
    (labelIncl_injective l (h.trans (map_zero _).symm))⟩

end StateSum

end StringNet
