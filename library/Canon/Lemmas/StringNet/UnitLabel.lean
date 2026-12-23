import Canon.Lemmas.StringNet.Project
import Canon.Lemmas.StringNet.StateSpace
import Canon.Lemmas.TensorCat.FusionRules

/-!
# Vertex colours that the change of colours does not kill

The change of colours `StringNet.project` between two colourings of the strands by isomorphic
simple objects is, on tensor products of vertex colours, the composition with an isomorphism at
every vertex. So it does not kill a tensor product of vertex colours that are not zero, and
such vertex colours exist when all the strands are coloured by objects isomorphic to the unit
object. This gives vectors on which the state-sum operators between state spaces, which are
sums of such changes of colours over the labellings, do not vanish.

## Main results

* `StringNet.exists_iso_project_tprod`: the change of colours along isomorphisms of simple
  objects, on tensor products of vertex colours.
* `StringNet.project_tprod_ne_zero`: it does not kill a tensor product of nonzero vertex
  colours.
* `StringNet.exists_hom_boundaryWord_ne_zero`: nonzero vertex colours for strands coloured by
  objects isomorphic to the unit object.
-/

universe w v u t

/-- The product over a finite type of the multiples of a family by a constant is the product of
the family times the power of the constant by the number of elements. -/
theorem finprod_const_mul_eq_pow_card_mul {X K : Type*} [Finite X] [CommMonoid K] (c : K)
    (g : X → K) : ∏ᶠ e, c * g e = c ^ Nat.card X * ∏ᶠ e, g e := by
  have := Fintype.ofFinite X
  rw [finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype, Nat.card_eq_fintype_card,
    ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]

/-- A product over a finite type of nonzero elements of a field is not zero. -/
theorem finprod_ne_zero_of_forall_ne_zero {X K : Type*} [Finite X] [Field K] (g : X → K)
    (hg : ∀ e, g e ≠ 0) : ∏ᶠ e, g e ≠ 0 := by
  have := Fintype.ofFinite X
  rw [finprod_eq_prod_of_fintype]
  exact Finset.prod_ne_zero_iff.2 fun e _ => hg e

namespace PiTensorProduct

open scoped TensorProduct

/-- Over a field, a tensor product of finitely many nonzero vectors is not zero. -/
theorem tprod_ne_zero {K : Type*} [Field K] {ι : Type*} [Finite ι] {s : ι → Type*}
    [∀ i, AddCommGroup (s i)] [∀ i, Module K (s i)] {x : ∀ i, s i} (hx : ∀ i, x i ≠ 0) :
    tprod K x ≠ 0 := by
  have := Fintype.ofFinite ι
  have hφ : ∀ i, ∃ φ : Module.Dual K (s i), φ (x i) ≠ 0 := fun i => by
    by_contra hcon
    exact hx i ((Module.forall_dual_apply_eq_zero_iff K (x i)).1 fun φ =>
      not_not.1 fun h => hcon ⟨φ, h⟩)
  choose φ hφ using hφ
  intro h0
  have h1 := congrArg (lift ((MultilinearMap.mkPiRing K ι (1 : K)).compLinearMap φ)) h0
  rw [lift.tprod, map_zero, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiRing_apply, smul_eq_mul, mul_one] at h1
  exact Finset.prod_ne_zero_iff.2 (fun i _ => hφ i) h1

end PiTensorProduct

namespace StringNet

open CategoryTheory MonoidalCategory Function Autonomous TensorCat TensorNetwork StateSum
open scoped TensorProduct

section Sign

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The action of pairs of morphisms on a signed strand is compatible with composition: the
first morphisms are composed in their order and the second ones in the other order. -/
theorem signedMap_comp (b : Bool) {X Y Z : C} (β : X ⟶ Y) (γ : Y ⟶ X) (β' : Y ⟶ Z)
    (γ' : Z ⟶ Y) :
    signedMap b β γ ≫ signedMap b β' γ' = signedMap b (β ≫ β') (γ' ≫ γ) := by
  cases b
  · exact (comp_rightAdjointMate (f := γ') (g := γ)).symm
  · rfl

omit [RightRigidCategory C] in
/-- A tensor product of a list of objects, each isomorphic to the unit object, is isomorphic to
the unit object. -/
theorem nonempty_listObj_iso_unit {ι : Type*} (a : ι → C) (h : ∀ i, Nonempty (a i ≅ 𝟙_ C))
    (L : List ι) : Nonempty (listObj a L ≅ 𝟙_ C) := by
  induction L with
  | nil => exact ⟨Iso.refl _⟩
  | cons x L ih =>
    obtain ⟨e⟩ := h x
    obtain ⟨f⟩ := ih
    exact ⟨(e ⊗ᵢ f) ≪≫ λ_ _⟩

/-- A signed strand whose colour is isomorphic to the unit object is isomorphic to the unit
object. -/
theorem nonempty_signed_iso_unit (b : Bool) {X : C} (h : Nonempty (X ≅ 𝟙_ C)) :
    Nonempty (signed b X ≅ 𝟙_ C) := by
  obtain ⟨e⟩ := h
  cases b
  · have e' : (Xᘁ : C) ≅ (𝟙_ C)ᘁ :=
      ⟨(e.inv)ᘁ, (e.hom)ᘁ, by rw [← comp_rightAdjointMate, e.hom_inv_id, rightAdjointMate_id],
        by rw [← comp_rightAdjointMate, e.inv_hom_id, rightAdjointMate_id]⟩
    exact ⟨e' ≪≫ rightDualIso inferInstance (exactPairingUnit (C := C))⟩
  · exact ⟨e⟩

end Sign

section Project

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsFusion k C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : F → D)

/-- For an isomorphism `φ` from a simple object `S` of a pivotal fusion category to an object
`T`, the morphism `φ` and the multiple of its inverse by the inverse of the dimension of `S`
are a dual pair for the trace pairing of the morphisms `S ⟶ T` with the morphisms `T ⟶ S`. -/
theorem isDualPair_iso_smul_inv {S T : C} [Simple S] (φ : S ≅ T) :
    IsDualPair (tracePairing (scalarTraceForm k) S T) (fun _ : Unit => φ.hom)
      (fun _ : Unit => (PivotalCategoryB.scalarDim k S)⁻¹ • φ.inv) := by
  have hd : PivotalCategoryB.scalarDim k S ≠ 0 := scalarDim_ne_zero_of_simple k ‹_› S
  have hid : scalarTraceForm k S (𝟙 S) = PivotalCategoryB.scalarDim k S :=
    scalarTraceForm_id k (IsFusion.unit_end (k := k) (C := C)) S
  refine ⟨fun x => ?_, fun y => ?_⟩
  · obtain ⟨c, hc⟩ := IsLocallyFinite.exists_eq_smul_id_of_simple k S inferInstance (x ≫ φ.inv)
    have hx : x = c • φ.hom := by
      rw [← Category.comp_id x, ← φ.inv_hom_id, ← Category.assoc, hc, Linear.smul_comp,
        Category.id_comp]
    rw [Fintype.sum_unique, tracePairing_apply, Linear.comp_smul, hc, map_smul, map_smul, hid,
      smul_eq_mul, smul_eq_mul, mul_comm c, inv_mul_cancel_left₀ hd]
    exact hx.symm
  · obtain ⟨c, hc⟩ := IsLocallyFinite.exists_eq_smul_id_of_simple k S inferInstance (φ.hom ≫ y)
    have hy : y = c • φ.inv := by
      rw [← Category.id_comp y, ← φ.inv_hom_id, Category.assoc, hc, Linear.comp_smul,
        Category.comp_id]
    rw [Fintype.sum_unique, tracePairing_apply, hc, map_smul, hid, smul_eq_mul, smul_smul,
      mul_assoc, mul_inv_cancel₀ hd, mul_one, ← hy]

variable (hbase : ∀ f, M.face (base f) = f)
include hbase

/-- The change of colours between two colourings of the strands by isomorphic simple objects
is, on a tensor product of vertex colours, the composition of every vertex colour with an
isomorphism. -/
theorem exists_iso_project_tprod (X Y : E → C) (hX : ∀ e, Simple (X e)) (φ : ∀ e, X e ≅ Y e) :
    ∃ J : ∀ f, boundaryWord M o base X f ≅ boundaryWord M o base Y f,
      ∀ ψ : ∀ f, 𝟙_ C ⟶ boundaryWord M o base X f,
        project k M o base X Y (PiTensorProduct.tprod k ψ) =
          PiTensorProduct.tprod k fun f => ψ f ≫ (J f).hom := by
  classical
  have : Finite E := Finite.of_surjective _ M.edge_surjective
  have := Fintype.ofFinite E
  have hd : ∀ e, PivotalCategoryB.scalarDim k (X e) ≠ 0 := fun e =>
    scalarDim_ne_zero_of_simple k ‹_› (X e)
  let g : ∀ d : D, leg M o X d ⟶ leg M o Y d := fun d =>
    signedMap (o.1 d) (φ (M.edge d)).hom
      ((PivotalCategoryB.scalarDim k (X (M.edge d)))⁻¹ • (φ (M.edge d)).inv)
  let g' : ∀ d : D, leg M o Y d ⟶ leg M o X d := fun d =>
    signedMap (o.1 d) (φ (M.edge d)).inv
      (PivotalCategoryB.scalarDim k (X (M.edge d)) • (φ (M.edge d)).hom)
  have h1 : ∀ d, g d ≫ g' d = 𝟙 _ := fun d => by
    simp only [g, g']
    rw [signedMap_comp, Iso.hom_inv_id, Linear.smul_comp, Linear.comp_smul, Iso.hom_inv_id,
      smul_smul, mul_inv_cancel₀ (hd _), one_smul, signedMap_id]
  have h2 : ∀ d, g' d ≫ g d = 𝟙 _ := fun d => by
    simp only [g, g']
    rw [signedMap_comp, Iso.inv_hom_id, Linear.smul_comp, Linear.comp_smul, Iso.inv_hom_id,
      smul_smul, inv_mul_cancel₀ (hd _), one_smul, signedMap_id]
  refine ⟨fun f => ⟨listMap g (walk M (base f)), listMap g' (walk M (base f)), ?_, ?_⟩,
    fun ψ => ?_⟩
  · rw [← listMap_comp, funext h1, listMap_id]
  · rw [← listMap_comp, funext h2, listMap_id]
  · rw [project_eq_sum k M o base hbase X Y (fun e (_ : Unit) => (φ e).hom)
      (fun e (_ : Unit) => (PivotalCategoryB.scalarDim k (X e))⁻¹ • (φ e).inv)
      (fun e => haveI := hX e; isDualPair_iso_smul_inv k (φ e)), Fintype.sum_unique,
      PiTensorProduct.map_tprod]
    rfl

/-- The change of colours between two colourings of the strands by isomorphic simple objects
does not kill a tensor product of vertex colours that are not zero. -/
theorem project_tprod_ne_zero (X Y : E → C) (hX : ∀ e, Simple (X e))
    (φ : ∀ e, Nonempty (X e ≅ Y e)) (ψ : ∀ f, 𝟙_ C ⟶ boundaryWord M o base X f)
    (hψ : ∀ f, ψ f ≠ 0) : project k M o base X Y (PiTensorProduct.tprod k ψ) ≠ 0 := by
  have : Finite F := Finite.of_surjective _ M.face_surjective
  obtain ⟨J, hJ⟩ := exists_iso_project_tprod k M o base hbase X Y hX fun e => (φ e).some
  rw [hJ]
  refine PiTensorProduct.tprod_ne_zero fun f h0 => hψ f ?_
  rw [← cancel_mono (J f).hom, h0, Limits.zero_comp]

omit hbase in
omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [PivotalCategoryB C]
  [IsFusion k C] in
/-- When every strand is coloured by an object isomorphic to the unit object, and the identity
of the unit object is not zero, every face has a vertex colour that is not zero. -/
theorem exists_hom_boundaryWord_ne_zero (h1 : 𝟙 (𝟙_ C) ≠ 0) (X : E → C)
    (hX : ∀ e, Nonempty (X e ≅ 𝟙_ C)) (f : F) :
    ∃ ψ : 𝟙_ C ⟶ boundaryWord M o base X f, ψ ≠ 0 := by
  obtain ⟨e⟩ := nonempty_listObj_iso_unit (leg M o X)
    (fun d => nonempty_signed_iso_unit (o.1 d) (hX (M.edge d))) (walk M (base f))
  exact ⟨e.inv, fun h0 => h1 (by rw [← e.inv_hom_id, h0, Limits.zero_comp])⟩

end Project

section Operator

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}

open Classical in
/-- The blocks of an operator between two state spaces that is given, on the summand of every
labelling `l`, as the sum over the labellings `l'` of linear maps to the summand of `l'` with
weights `a l l'`: the part in the summand of `l'` of the image of a vector of the summand of
`l`. -/
theorem labelProj_toModule_finsum_smul_labelIncl [Finite (E' → SimpleClass C)]
    (a : (E → SimpleClass C) → (E' → SimpleClass C) → k)
    (P : ∀ (l : E → SimpleClass C) (l' : E' → SimpleClass C),
      labelSpace k C M o base l →ₗ[k] labelSpace k C M' o' base' l')
    (l : E → SimpleClass C) (l' : E' → SimpleClass C) (x : labelSpace k C M o base l) :
    labelProj k C M' o' base' l'
        ((DirectSum.toModule k (E → SimpleClass C) (labelSumSpace k C M' o' base') fun l =>
            ∑ᶠ l' : E' → SimpleClass C, a l l' • (labelIncl k C M' o' base' l' ∘ₗ P l l') :
          labelSumSpace k C M o base →ₗ[k] labelSumSpace k C M' o' base')
          (labelIncl k C M o base l x)) =
      a l l' • P l l' x := by
  have := Fintype.ofFinite (E' → SimpleClass C)
  have h1 : (DirectSum.toModule k (E → SimpleClass C) (labelSumSpace k C M' o' base') fun l =>
        ∑ᶠ l' : E' → SimpleClass C, a l l' • (labelIncl k C M' o' base' l' ∘ₗ P l l') :
      labelSumSpace k C M o base →ₗ[k] labelSumSpace k C M' o' base')
      (labelIncl k C M o base l x) =
      (∑ᶠ l' : E' → SimpleClass C, a l l' • (labelIncl k C M' o' base' l' ∘ₗ P l l')) x :=
    DirectSum.toModule_lof k l x
  rw [h1, finsum_eq_sum_of_fintype, LinearMap.sum_apply, map_sum, Finset.sum_eq_single l']
  · rw [LinearMap.smul_apply, LinearMap.comp_apply, map_smul, labelProj_labelIncl_self]
  · intro l'' _ hne
    rw [LinearMap.smul_apply, LinearMap.comp_apply, map_smul, labelProj_labelIncl_of_ne hne,
      smul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

end Operator

end StringNet
