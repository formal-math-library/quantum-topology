import Canon.Lemmas.StringNet.LabelSum
import Canon.Lemmas.StringNet.UnitLabel
import Canon.Lemmas.StringNet.VertexMoveOperator
import Canon.Lemmas.TensorCat.SphericalDimNeZero

/-!
# The weights of the operators of the erasure and of the addition of a vertex

Let `G` and `H` be the operators `StringNet.weightedEraseVertex` and
`StringNet.weightedAddVertex` that the Turaev–Viro state sum assigns to the cells of the erasure
of a vertex of valency two of a cell decomposition and of its inverse, with weights `r` for the
labels of the edges and `Dg` for the vertex.

## Main statements

* `StringNet.weightedEraseVertex_comp_weightedAddVertex`: `G ∘ H` is the identity when `r` and
  `Dg` are square roots of the dimensions and of the sum of their squares; so `G` is surjective
  and `H` is injective.
* `StringNet.weightedEraseVertex_mul`, `StringNet.weightedAddVertex_mul`: `G` and `H` are
  homogeneous of degree `-1` in `Dg`.
* `StringNet.weightedEraseVertex_smul`, `StringNet.weightedAddVertex_smul`: `G` and `H` are
  homogeneous in `r`, of degree the number of edges of the two decompositions.
* `StringNet.weightedEraseVertex_ne_zero`, `StringNet.weightedAddVertex_ne_zero`: neither
  operator vanishes, in any pivotal fusion category, when the weights are not zero.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory TensorCat
open scoped TensorProduct

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsFusion k C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}

/-- Adding a vertex on an edge and erasing it again is the identity of the state space: the
operator of the erasure is a left inverse of the operator of the addition. -/
theorem weightedEraseVertex_comp_weightedAddVertex [IsSpherical C] [CharZero k]
    (h : M.IsVertexErasure M' ι d)
    (ho : ∀ x, o'.1 x = o.1 (ι x)) (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f))
    (hbase' : ∀ f, M'.face (base' f) = f) (r : SimpleClass C → k)
    (hr : ∀ i, r i ^ 2 = PivotalCategoryB.scalarDim k i.out) (Dg : k)
    (hD : Dg ^ 2 = ∑ᶠ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2) :
    weightedEraseVertex k h ho hbase hbase' r Dg ∘ₗ weightedAddVertex k h ho hbase hbase' r Dg =
      LinearMap.id := by
  have hr0 : ∀ i : SimpleClass C, r i ≠ 0 := fun i h0 => by
    have h1 := hr i
    rw [h0, zero_pow two_ne_zero] at h1
    exact scalarDim_ne_zero_of_simple k ‹IsFusion k C› i.out h1.symm
  have hD0 : Dg ≠ 0 := fun h0 => by
    rw [h0, zero_pow two_ne_zero] at hD
    exact PivotalCategoryB.categoryDim_out_ne_zero k (C := C) hD.symm
  have hinj := (bijective_weightedDualGraphMap k M' o' base' hbase' r hr0).1
  refine LinearMap.ext fun x => hinj ?_
  have h1 := congrArg (fun T => T (weightedAddVertex k h ho hbase hbase' r Dg x))
    (weightedDualGraphMap_comp_weightedEraseVertex k h ho hbase hbase' r hr Dg)
  have h2 := congrArg (fun T => T x)
    (eraseVertexNetOfCompatible_comp_weightedDualGraphMap_comp_weightedAddVertex k h ho hbase
        hbase' r hr Dg hD)
  simp only [LinearMap.comp_apply, LinearMap.smul_apply] at h1 h2
  rw [LinearMap.comp_apply, h1, h2, smul_smul, inv_mul_cancel₀ hD0, one_smul,
    LinearMap.id_apply]

/-- The operator of the erasure of a vertex is surjective: every vector of the state space of
the new decomposition is the image of the vector obtained from it by adding the vertex. -/
theorem weightedEraseVertex_surjective [IsSpherical C] [CharZero k]
    (h : M.IsVertexErasure M' ι d)
    (ho : ∀ x, o'.1 x = o.1 (ι x)) (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f))
    (hbase' : ∀ f, M'.face (base' f) = f) (r : SimpleClass C → k)
    (hr : ∀ i, r i ^ 2 = PivotalCategoryB.scalarDim k i.out) (Dg : k)
    (hD : Dg ^ 2 = ∑ᶠ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2) :
    Function.Surjective (weightedEraseVertex k h ho hbase hbase' r Dg) := fun y =>
  ⟨weightedAddVertex k h ho hbase hbase' r Dg y, congrArg (fun T => T y)
    (weightedEraseVertex_comp_weightedAddVertex k h ho hbase hbase' r hr Dg hD)⟩

/-- The operator of the addition of a vertex is injective. -/
theorem weightedAddVertex_injective [IsSpherical C] [CharZero k]
    (h : M.IsVertexErasure M' ι d)
    (ho : ∀ x, o'.1 x = o.1 (ι x)) (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f))
    (hbase' : ∀ f, M'.face (base' f) = f) (r : SimpleClass C → k)
    (hr : ∀ i, r i ^ 2 = PivotalCategoryB.scalarDim k i.out) (Dg : k)
    (hD : Dg ^ 2 = ∑ᶠ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2) :
    Function.Injective (weightedAddVertex k h ho hbase hbase' r Dg) := fun x y hxy => by
  have h1 := fun z => congrArg (fun T => T z)
    (weightedEraseVertex_comp_weightedAddVertex k h ho hbase hbase' r hr Dg hD)
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at h1
  rw [← h1 x, ← h1 y, hxy]

/-- The weight of the erased vertex: the operator of the erasure is homogeneous of degree `-1`
in the square root `Dg` of the sum of the squares of the dimensions. -/
theorem weightedEraseVertex_mul (h : M.IsVertexErasure M' ι d)
    (ho : ∀ x, o'.1 x = o.1 (ι x)) (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f))
    (hbase' : ∀ f, M'.face (base' f) = f) (r : SimpleClass C → k) (c Dg : k) :
    weightedEraseVertex k h ho hbase hbase' r (c * Dg) =
      c⁻¹ • weightedEraseVertex k h ho hbase hbase' r Dg := by
  refine stateSpace_hom_ext' fun l => LinearMap.ext fun x => stateSpace_ext fun l' => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.smul_apply, map_smul,
    labelProj_weightedEraseVertex_labelIncl, labelProj_weightedEraseVertex_labelIncl]
  refine Eq.trans ?_ (mul_smul _ _ _)
  congr 1
  rw [mul_inv, mul_assoc]

/-- The weight of the new vertex: the operator of the addition of a vertex is homogeneous of
degree `-1` in the square root `Dg` of the sum of the squares of the dimensions. -/
theorem weightedAddVertex_mul (h : M.IsVertexErasure M' ι d)
    (ho : ∀ x, o'.1 x = o.1 (ι x)) (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f))
    (hbase' : ∀ f, M'.face (base' f) = f) (r : SimpleClass C → k) (c Dg : k) :
    weightedAddVertex k h ho hbase hbase' r (c * Dg) =
      c⁻¹ • weightedAddVertex k h ho hbase hbase' r Dg := by
  refine stateSpace_hom_ext' fun l' => LinearMap.ext fun x => stateSpace_ext fun l => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.smul_apply, map_smul,
    labelProj_weightedAddVertex_labelIncl, labelProj_weightedAddVertex_labelIncl]
  refine Eq.trans ?_ (mul_smul _ _ _)
  congr 1
  rw [mul_inv, mul_assoc]

/-- The weights of the edges: the operator of the erasure of a vertex is homogeneous in the
square roots `r` of the dimensions, of degree the number of edges of the old decomposition
plus the number of edges of the new one. -/
theorem weightedEraseVertex_smul (h : M.IsVertexErasure M' ι d)
    (ho : ∀ x, o'.1 x = o.1 (ι x)) (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f))
    (hbase' : ∀ f, M'.face (base' f) = f) (r : SimpleClass C → k) (c Dg : k) :
    weightedEraseVertex k h ho hbase hbase' (c • r) Dg =
      c ^ (Nat.card E + Nat.card E') • weightedEraseVertex k h ho hbase hbase' r Dg := by
  have : Finite E := Finite.of_surjective _ M.edge_surjective
  have : Finite E' := Finite.of_surjective _ M'.edge_surjective
  refine stateSpace_hom_ext' fun l => LinearMap.ext fun x => stateSpace_ext fun l' => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.smul_apply, map_smul,
    labelProj_weightedEraseVertex_labelIncl, labelProj_weightedEraseVertex_labelIncl]
  simp only [Pi.smul_apply, smul_eq_mul, finprod_const_mul_eq_pow_card_mul]
  refine Eq.trans ?_ (mul_smul _ _ _)
  congr 1
  ring

/-- The weights of the edges: the operator of the addition of a vertex is homogeneous in the
square roots `r` of the dimensions, of degree the number of edges of the old decomposition
plus the number of edges of the new one. -/
theorem weightedAddVertex_smul (h : M.IsVertexErasure M' ι d)
    (ho : ∀ x, o'.1 x = o.1 (ι x)) (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f))
    (hbase' : ∀ f, M'.face (base' f) = f) (r : SimpleClass C → k) (c Dg : k) :
    weightedAddVertex k h ho hbase hbase' (c • r) Dg =
      c ^ (Nat.card E + Nat.card E') • weightedAddVertex k h ho hbase hbase' r Dg := by
  have : Finite E := Finite.of_surjective _ M.edge_surjective
  have : Finite E' := Finite.of_surjective _ M'.edge_surjective
  refine stateSpace_hom_ext' fun l' => LinearMap.ext fun x => stateSpace_ext fun l => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.smul_apply, map_smul,
    labelProj_weightedAddVertex_labelIncl, labelProj_weightedAddVertex_labelIncl]
  simp only [Pi.smul_apply, smul_eq_mul, finprod_const_mul_eq_pow_card_mul]
  refine Eq.trans ?_ (mul_smul _ _ _)
  congr 1
  ring

/-- The operator of the erasure of a vertex is not zero, in any pivotal fusion category, when
the weights are not zero: for the labelling of all edges by the unit object, a tensor product
of nonzero vertex colours has a nonzero part in the summand of the labelling of the edges of
the new decomposition by the unit object. -/
theorem weightedEraseVertex_ne_zero (h : M.IsVertexErasure M' ι d)
    (ho : ∀ x, o'.1 x = o.1 (ι x)) (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f))
    (hbase' : ∀ f, M'.face (base' f) = f) (r : SimpleClass C → k) (hr : ∀ i, r i ≠ 0)
    (Dg : k) (hD : Dg ≠ 0) : weightedEraseVertex k h ho hbase hbase' r Dg ≠ 0 := by
  have : Finite E := Finite.of_surjective _ M.edge_surjective
  have : Finite E' := Finite.of_surjective _ M'.edge_surjective
  have h1 : 𝟙 (𝟙_ C) ≠ 0 :=
    id_ne_zero_of_bijective_algebraMap (IsFusion.unit_end (k := k) (C := C))
  obtain ⟨e1⟩ := SimpleClass.nonempty_unit_out_iso k (C := C)
  choose ψ hψ using exists_hom_boundaryWord_ne_zero M o base h1
    (fun _ : E => (SimpleClass.unit k C).out) (fun _ => ⟨e1⟩)
  have hφ : ∀ e, Nonempty (eraseVertexColour M ι d o' (fun _ : E => (SimpleClass.unit k C).out) e ≅
      (SimpleClass.unit k C).out) := fun e => by
    unfold eraseVertexColour
    cases isMerged M ι d (posDart M' o' e)
    · exact ⟨Iso.refl _⟩
    · exact ⟨(e1 ⊗ᵢ e1) ≪≫ λ_ _ ≪≫ e1.symm⟩
  let χ : ∀ f : F', 𝟙_ C ⟶ boundaryWord M' o' base'
      (eraseVertexColour M ι d o' fun _ : E => (SimpleClass.unit k C).out) f := fun f =>
    ψ (M.face (ι (base' f))) ≫
      (wordIso h ho hbase (fun _ : E => (SimpleClass.unit k C).out) f).hom
  have hχ : ∀ f, χ f ≠ 0 := fun f hf => hψ _ (by
    rw [← cancel_mono (wordIso h ho hbase (fun _ : E => (SimpleClass.unit k C).out) f).hom]
    exact hf.trans Limits.zero_comp.symm)
  have hT : eraseVertexTensor k h ho hbase hbase' (fun _ : E => (SimpleClass.unit k C).out)
      (PiTensorProduct.tprod k ψ) = PiTensorProduct.tprod k χ :=
    (congrArg (PiTensorProduct.map fun f : F' => Linear.rightComp k (𝟙_ C)
        (wordIso h ho hbase (fun _ : E => (SimpleClass.unit k C).out) f).hom)
      (PiTensorProduct.reindex_tprod (R := k)
        (s := fun f : F => (𝟙_ C ⟶ boundaryWord M o base
          (fun _ : E => (SimpleClass.unit k C).out) f))
        (firstSideFace h hbase').symm ψ)).trans (PiTensorProduct.map_tprod _ _)
  have hP := project_tprod_ne_zero k M' o' base' hbase' _
    (fun _ : E' => (SimpleClass.unit k C).out) (fun e => Simple.of_iso (hφ e).some) hφ χ hχ
  intro h0
  refine smul_ne_zero (mul_ne_zero (inv_ne_zero hD) (mul_ne_zero
      (finprod_ne_zero_of_forall_ne_zero _ fun _ : E => hr (SimpleClass.unit k C))
      (finprod_ne_zero_of_forall_ne_zero _ fun _ : E' => hr (SimpleClass.unit k C)))) hP ?_
  rw [← hT]
  exact (labelProj_weightedEraseVertex_labelIncl k h ho hbase hbase' r Dg
    (fun _ => SimpleClass.unit k C) (fun _ => SimpleClass.unit k C)
    (PiTensorProduct.tprod k ψ)).symm.trans
    ((congrArg (fun T : labelSumSpace k C M o base →ₗ[k] labelSumSpace k C M' o' base' =>
      labelProj k C M' o' base' (fun _ => SimpleClass.unit k C)
        (T (labelIncl k C M o base (fun _ => SimpleClass.unit k C)
          (PiTensorProduct.tprod k ψ)))) h0).trans (map_zero _))

/-- The operator of the addition of a vertex is not zero, in any pivotal fusion category, when
the weights are not zero: for the labelling of all edges by the unit object, a tensor product
of nonzero vertex colours has a nonzero part in the summand of the labelling of the edges of
the decomposition with the new vertex by the unit object. -/
theorem weightedAddVertex_ne_zero (h : M.IsVertexErasure M' ι d)
    (ho : ∀ x, o'.1 x = o.1 (ι x)) (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f))
    (hbase' : ∀ f, M'.face (base' f) = f) (r : SimpleClass C → k) (hr : ∀ i, r i ≠ 0)
    (Dg : k) (hD : Dg ≠ 0) : weightedAddVertex k h ho hbase hbase' r Dg ≠ 0 := by
  have : Finite E := Finite.of_surjective _ M.edge_surjective
  have : Finite E' := Finite.of_surjective _ M'.edge_surjective
  have : Finite F' := Finite.of_surjective _ M'.face_surjective
  have h1 : 𝟙 (𝟙_ C) ≠ 0 :=
    id_ne_zero_of_bijective_algebraMap (IsFusion.unit_end (k := k) (C := C))
  obtain ⟨e1⟩ := SimpleClass.nonempty_unit_out_iso k (C := C)
  choose ψ hψ using exists_hom_boundaryWord_ne_zero M' o' base' h1
    (fun _ : E' => (SimpleClass.unit k C).out) (fun _ => ⟨e1⟩)
  have hφ : ∀ e, Nonempty ((SimpleClass.unit k C).out ≅
      eraseVertexColour M ι d o' (fun _ : E => (SimpleClass.unit k C).out) e) := fun e => by
    unfold eraseVertexColour
    cases isMerged M ι d (posDart M' o' e)
    · exact ⟨Iso.refl _⟩
    · exact ⟨e1 ≪≫ (λ_ _).symm ≪≫ (e1 ⊗ᵢ e1).symm⟩
  obtain ⟨J, hJ⟩ := exists_iso_project_tprod k M' o' base' hbase'
    (fun _ : E' => (SimpleClass.unit k C).out)
    (eraseVertexColour M ι d o' fun _ : E => (SimpleClass.unit k C).out)
    (fun _ => inferInstance) fun e => (hφ e).some
  have hz : PiTensorProduct.map (fun f : F' => Linear.rightComp k (𝟙_ C)
      (wordIso h ho hbase (fun _ : E => (SimpleClass.unit k C).out) f).inv)
      (PiTensorProduct.tprod k fun f => ψ f ≫ (J f).hom) ≠ 0 := by
    rw [PiTensorProduct.map_tprod]
    refine PiTensorProduct.tprod_ne_zero fun f hf => hψ f ?_
    rw [← cancel_mono ((J f).hom ≫
      (wordIso h ho hbase (fun _ : E => (SimpleClass.unit k C).out) f).inv), ← Category.assoc]
    exact hf.trans Limits.zero_comp.symm
  have hA : addVertexTensor k h ho hbase hbase' (fun _ : E => (SimpleClass.unit k C).out)
      (project k M' o' base' (fun _ : E' => (SimpleClass.unit k C).out)
        (eraseVertexColour M ι d o' fun _ : E => (SimpleClass.unit k C).out)
        (PiTensorProduct.tprod k ψ)) ≠ 0 := by
    rw [hJ]
    exact fun h0 => hz ((LinearEquiv.map_eq_zero_iff
      (PiTensorProduct.reindex k (fun f : F => (𝟙_ C ⟶ boundaryWord M o base
        (fun _ : E => (SimpleClass.unit k C).out) f)) (firstSideFace h hbase').symm).symm).1 h0)
  intro h0
  refine smul_ne_zero (mul_ne_zero (inv_ne_zero hD) (mul_ne_zero
      (finprod_ne_zero_of_forall_ne_zero _ fun _ : E => hr (SimpleClass.unit k C))
      (finprod_ne_zero_of_forall_ne_zero _ fun _ : E' => hr (SimpleClass.unit k C)))) hA ?_
  exact (labelProj_weightedAddVertex_labelIncl k h ho hbase hbase' r Dg
    (fun _ => SimpleClass.unit k C) (fun _ => SimpleClass.unit k C)
    (PiTensorProduct.tprod k ψ)).symm.trans
    ((congrArg (fun T : labelSumSpace k C M' o' base' →ₗ[k] labelSumSpace k C M o base =>
      labelProj k C M o base (fun _ => SimpleClass.unit k C)
        (T (labelIncl k C M' o' base' (fun _ => SimpleClass.unit k C)
          (PiTensorProduct.tprod k ψ)))) h0).trans (map_zero _))

/-- Changing the sign of the weight `Dg` of the vertex changes the sign of the operator of the
erasure of a vertex. -/
theorem weightedEraseVertex_neg (h : M.IsVertexErasure M' ι d)
    (ho : ∀ x, o'.1 x = o.1 (ι x)) (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f))
    (hbase' : ∀ f, M'.face (base' f) = f) (r : SimpleClass C → k) (Dg : k) :
    weightedEraseVertex k h ho hbase hbase' r (-Dg) =
      -weightedEraseVertex k h ho hbase hbase' r Dg := by
  have h1 := weightedEraseVertex_mul k h ho hbase hbase' r (-1) Dg
  rwa [neg_one_mul, inv_neg_one, neg_one_smul] at h1

/-- Changing the sign of the weight `Dg` of the vertex changes the sign of the operator of the
addition of a vertex. -/
theorem weightedAddVertex_neg (h : M.IsVertexErasure M' ι d)
    (ho : ∀ x, o'.1 x = o.1 (ι x)) (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f))
    (hbase' : ∀ f, M'.face (base' f) = f) (r : SimpleClass C → k) (Dg : k) :
    weightedAddVertex k h ho hbase hbase' r (-Dg) =
      -weightedAddVertex k h ho hbase hbase' r Dg := by
  have h1 := weightedAddVertex_mul k h ho hbase hbase' r (-1) Dg
  rwa [neg_one_mul, inv_neg_one, neg_one_smul] at h1

/-- Changing the signs of all weights `r` of the labels multiplies the operator of the erasure
of a vertex by `-1` for every edge of the two decompositions. -/
theorem weightedEraseVertex_neg_weights (h : M.IsVertexErasure M' ι d)
    (ho : ∀ x, o'.1 x = o.1 (ι x)) (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f))
    (hbase' : ∀ f, M'.face (base' f) = f) (r : SimpleClass C → k) (Dg : k) :
    weightedEraseVertex k h ho hbase hbase' (-r) Dg =
      (-1 : k) ^ (Nat.card E + Nat.card E') • weightedEraseVertex k h ho hbase hbase' r Dg := by
  have h1 := weightedEraseVertex_smul k h ho hbase hbase' r (-1) Dg
  rwa [neg_one_smul] at h1

/-- Changing the signs of all weights `r` of the labels multiplies the operator of the addition
of a vertex by `-1` for every edge of the two decompositions. -/
theorem weightedAddVertex_neg_weights (h : M.IsVertexErasure M' ι d)
    (ho : ∀ x, o'.1 x = o.1 (ι x)) (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f))
    (hbase' : ∀ f, M'.face (base' f) = f) (r : SimpleClass C → k) (Dg : k) :
    weightedAddVertex k h ho hbase hbase' (-r) Dg =
      (-1 : k) ^ (Nat.card E + Nat.card E') • weightedAddVertex k h ho hbase hbase' r Dg := by
  have h1 := weightedAddVertex_smul k h ho hbase hbase' r (-1) Dg
  rwa [neg_one_smul] at h1

end StringNet
