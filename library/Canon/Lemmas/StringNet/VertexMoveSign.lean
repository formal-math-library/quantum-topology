/-
A sign at the vertex in one face changes the sign of the operators of the cells of the erasure
and of the addition of a vertex.
-/
import Canon.Lemmas.StringNet.VertexMoveCells

/-!
# Erasing a vertex: a sign at the vertex in one face

The operators of the cells of the erasure and of the addition of a vertex
(`StringNet.weightedEraseVertex`, `StringNet.weightedAddVertex`) are sums of tensor products
over the faces of the maps that make one leg of the two legs across the merged edge, or two
legs of that leg. This file shows that these operators change their sign when the map of the
face of the erased dart is taken with the sign `-1`.

## Main statements

* `StringNet.toModule_finsum_sign_eraseVertex_eq_neg`: the formula of
  `StringNet.weightedEraseVertex` with the sign `-1` at the face of the erased dart is
  `-StringNet.weightedEraseVertex`.
* `StringNet.toModule_finsum_sign_addVertex_eq_neg`: the same for
  `StringNet.weightedAddVertex`.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsFusion k C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [PivotalCategoryB C]
  [IsFusion k C] in
open Classical in
/-- The tensor product over the faces of the maps that make one leg of the two legs across the
merged edge, with the sign `-1` at the face of the erased dart, is the negative of
`StringNet.eraseVertexTensor`. -/
theorem map_sign_comp_reindex_eq_neg_eraseVertexTensor (h : M.IsVertexErasure M' ι d)
    (ho : ∀ x, o'.1 x = o.1 (ι x)) (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f))
    (hbase' : ∀ f, M'.face (base' f) = f) (X : E → C) :
    (PiTensorProduct.map fun f : F' =>
        (if M.face (ι (base' f)) = M.face d then (-1 : k) else 1) •
          Linear.rightComp k (𝟙_ C) (wordIso h ho hbase X f).hom) ∘ₗ
      (PiTensorProduct.reindex k (fun f : F => (𝟙_ C ⟶ boundaryWord M o base X f))
        (firstSideFace h hbase').symm).toLinearMap =
      -eraseVertexTensor k h ho hbase hbase' X := by
  have hf₀ : ∀ f : F', M.face (ι (base' f)) = M.face d ↔
      f = (firstSideFace h hbase').symm (M.face d) := fun f =>
    ⟨fun hf => (firstSideFace h hbase').injective
        (hf.trans ((firstSideFace h hbase').apply_symm_apply _).symm),
      fun hf => by rw [hf]; exact (firstSideFace h hbase').apply_symm_apply _⟩
  have e0 : (fun f : F' => (if M.face (ι (base' f)) = M.face d then (-1 : k) else 1) •
        Linear.rightComp k (𝟙_ C) (wordIso h ho hbase X f).hom) =
      Function.update (fun f : F' => Linear.rightComp k (𝟙_ C) (wordIso h ho hbase X f).hom)
        ((firstSideFace h hbase').symm (M.face d))
        ((-1 : k) • Linear.rightComp k (𝟙_ C)
          (wordIso h ho hbase X ((firstSideFace h hbase').symm (M.face d))).hom) := by
    funext f
    by_cases hf : f = (firstSideFace h hbase').symm (M.face d)
    · rw [hf, Function.update_self, if_pos ((hf₀ _).2 rfl)]
    · rw [Function.update_of_ne hf, if_neg fun h' => hf ((hf₀ f).1 h'), one_smul]
  have e1 : (PiTensorProduct.map fun f : F' =>
        (if M.face (ι (base' f)) = M.face d then (-1 : k) else 1) •
          Linear.rightComp k (𝟙_ C) (wordIso h ho hbase X f).hom) =
      -PiTensorProduct.map fun f : F' =>
        Linear.rightComp k (𝟙_ C) (wordIso h ho hbase X f).hom := by
    rw [e0, PiTensorProduct.map_update_smul, Function.update_eq_self]
    exact neg_one_smul k (PiTensorProduct.map fun f : F' =>
      Linear.rightComp k (𝟙_ C) (wordIso h ho hbase X f).hom)
  exact LinearMap.ext fun x => LinearMap.congr_fun e1 _

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [PivotalCategoryB C]
  [IsFusion k C] in
open Classical in
/-- The tensor product over the faces of the maps that make two legs of the leg across the
merged edge, with the sign `-1` at the face of the erased dart, is the negative of
`StringNet.addVertexTensor`. -/
theorem reindex_symm_comp_map_sign_eq_neg_addVertexTensor (h : M.IsVertexErasure M' ι d)
    (ho : ∀ x, o'.1 x = o.1 (ι x)) (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f))
    (hbase' : ∀ f, M'.face (base' f) = f) (X : E → C) :
    (PiTensorProduct.reindex k (fun f : F => (𝟙_ C ⟶ boundaryWord M o base X f))
        (firstSideFace h hbase').symm).symm.toLinearMap ∘ₗ
      (PiTensorProduct.map fun f : F' =>
        (if M.face (ι (base' f)) = M.face d then (-1 : k) else 1) •
          Linear.rightComp k (𝟙_ C) (wordIso h ho hbase X f).inv) =
      -addVertexTensor k h ho hbase hbase' X := by
  have hf₀ : ∀ f : F', M.face (ι (base' f)) = M.face d ↔
      f = (firstSideFace h hbase').symm (M.face d) := fun f =>
    ⟨fun hf => (firstSideFace h hbase').injective
        (hf.trans ((firstSideFace h hbase').apply_symm_apply _).symm),
      fun hf => by rw [hf]; exact (firstSideFace h hbase').apply_symm_apply _⟩
  have e0 : (fun f : F' => (if M.face (ι (base' f)) = M.face d then (-1 : k) else 1) •
        Linear.rightComp k (𝟙_ C) (wordIso h ho hbase X f).inv) =
      Function.update (fun f : F' => Linear.rightComp k (𝟙_ C) (wordIso h ho hbase X f).inv)
        ((firstSideFace h hbase').symm (M.face d))
        ((-1 : k) • Linear.rightComp k (𝟙_ C)
          (wordIso h ho hbase X ((firstSideFace h hbase').symm (M.face d))).inv) := by
    funext f
    by_cases hf : f = (firstSideFace h hbase').symm (M.face d)
    · rw [hf, Function.update_self, if_pos ((hf₀ _).2 rfl)]
    · rw [Function.update_of_ne hf, if_neg fun h' => hf ((hf₀ f).1 h'), one_smul]
  have e1 : (PiTensorProduct.map fun f : F' =>
        (if M.face (ι (base' f)) = M.face d then (-1 : k) else 1) •
          Linear.rightComp k (𝟙_ C) (wordIso h ho hbase X f).inv) =
      -PiTensorProduct.map fun f : F' =>
        Linear.rightComp k (𝟙_ C) (wordIso h ho hbase X f).inv := by
    rw [e0, PiTensorProduct.map_update_smul, Function.update_eq_self]
    exact neg_one_smul k (PiTensorProduct.map fun f : F' =>
      Linear.rightComp k (𝟙_ C) (wordIso h ho hbase X f).inv)
  refine LinearMap.ext fun x => ?_
  have e2 := LinearMap.congr_fun e1 x
  exact (congrArg (PiTensorProduct.reindex k (fun f : F => (𝟙_ C ⟶ boundaryWord M o base X f))
    (firstSideFace h hbase').symm).symm e2).trans (map_neg _ _)

/-- The linear map out of a direct sum given by the negatives of a family of linear maps is the
negative of the linear map given by the family. -/
theorem toModule_neg {R ι N : Type*} [Ring R] [DecidableEq ι] {A : ι → Type*}
    [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)] [AddCommGroup N] [Module R N]
    (φ : ∀ i, A i →ₗ[R] N) :
    DirectSum.toModule R ι N (fun i => -φ i) = -DirectSum.toModule R ι N φ := by
  refine DirectSum.linearMap_ext R fun i => LinearMap.ext fun x => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.neg_apply, DirectSum.toModule_lof,
    DirectSum.toModule_lof, LinearMap.neg_apply]

open Classical in
/-- The formula of `StringNet.weightedEraseVertex` with the sign `-1` at the vertex in the face
of the erased dart is the negative of `StringNet.weightedEraseVertex`. -/
theorem toModule_finsum_sign_eraseVertex_eq_neg (h : M.IsVertexErasure M' ι d)
    (ho : ∀ x, o'.1 x = o.1 (ι x)) (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f))
    (hbase' : ∀ f, M'.face (base' f) = f) (r : SimpleClass C → k) (Dg : k) :
    (Dg⁻¹ • DirectSum.toModule k (E → SimpleClass C) (labelSumSpace k C M' o' base') fun l =>
      ∑ᶠ l' : E' → SimpleClass C, ((∏ᶠ e, r (l e)) * ∏ᶠ e, r (l' e)) •
        (labelIncl k C M' o' base' l' ∘ₗ
          project k M' o' base' (eraseVertexColour M ι d o' fun e => (l e).out)
            (fun e => (l' e).out) ∘ₗ
          (PiTensorProduct.map fun f : F' =>
            (if M.face (ι (base' f)) = M.face d then (-1 : k) else 1) •
              Linear.rightComp k (𝟙_ C) (wordIso h ho hbase (fun e => (l e).out) f).hom) ∘ₗ
          (PiTensorProduct.reindex k
            (fun f : F => (𝟙_ C ⟶ boundaryWord M o base (fun e => (l e).out) f))
            (firstSideFace h hbase').symm).toLinearMap)) =
      -weightedEraseVertex k h ho hbase hbase' r Dg := by
  have hfam : (fun l : E → SimpleClass C =>
      ∑ᶠ l' : E' → SimpleClass C, ((∏ᶠ e, r (l e)) * ∏ᶠ e, r (l' e)) •
        (labelIncl k C M' o' base' l' ∘ₗ
          project k M' o' base' (eraseVertexColour M ι d o' fun e => (l e).out)
            (fun e => (l' e).out) ∘ₗ
          (PiTensorProduct.map fun f : F' =>
            (if M.face (ι (base' f)) = M.face d then (-1 : k) else 1) •
              Linear.rightComp k (𝟙_ C) (wordIso h ho hbase (fun e => (l e).out) f).hom) ∘ₗ
          (PiTensorProduct.reindex k
            (fun f : F => (𝟙_ C ⟶ boundaryWord M o base (fun e => (l e).out) f))
            (firstSideFace h hbase').symm).toLinearMap)) =
      fun l => -∑ᶠ l' : E' → SimpleClass C, ((∏ᶠ e, r (l e)) * ∏ᶠ e, r (l' e)) •
        (labelIncl k C M' o' base' l' ∘ₗ
          project k M' o' base' (eraseVertexColour M ι d o' fun e => (l e).out)
            (fun e => (l' e).out) ∘ₗ
          eraseVertexTensor k h ho hbase hbase' fun e => (l e).out) := by
    funext l
    rw [← finsum_neg_distrib]
    refine finsum_congr fun l' => ?_
    rw [map_sign_comp_reindex_eq_neg_eraseVertexTensor k h ho hbase hbase'
      fun e => (l e).out]
    refine LinearMap.ext fun x => ?_
    change ((∏ᶠ e, r (l e)) * ∏ᶠ e, r (l' e)) • labelIncl k C M' o' base' l'
        (project k M' o' base' _ _
          (-(eraseVertexTensor k h ho hbase hbase' (fun e => (l e).out) x))) =
      -(((∏ᶠ e, r (l e)) * ∏ᶠ e, r (l' e)) • labelIncl k C M' o' base' l'
        (project k M' o' base' _ _
          (eraseVertexTensor k h ho hbase hbase' (fun e => (l e).out) x)))
    exact (congrArg (fun z => ((∏ᶠ e, r (l e)) * ∏ᶠ e, r (l' e)) • labelIncl k C M' o' base' l' z)
      (map_neg (project k M' o' base' _ _) _)).trans
        ((congrArg (fun z => ((∏ᶠ e, r (l e)) * ∏ᶠ e, r (l' e)) • z)
          (map_neg (labelIncl k C M' o' base' l') _)).trans (smul_neg _ _))
  rw [hfam, toModule_neg, smul_neg]
  rfl

open Classical in
/-- The formula of `StringNet.weightedAddVertex` with the sign `-1` at the vertex in the face
of the erased dart is the negative of `StringNet.weightedAddVertex`. -/
theorem toModule_finsum_sign_addVertex_eq_neg (h : M.IsVertexErasure M' ι d)
    (ho : ∀ x, o'.1 x = o.1 (ι x)) (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f))
    (hbase' : ∀ f, M'.face (base' f) = f) (r : SimpleClass C → k) (Dg : k) :
    (Dg⁻¹ • DirectSum.toModule k (E' → SimpleClass C) (labelSumSpace k C M o base) fun l' =>
      ∑ᶠ l : E → SimpleClass C, ((∏ᶠ e, r (l e)) * ∏ᶠ e, r (l' e)) •
        (labelIncl k C M o base l ∘ₗ
          ((PiTensorProduct.reindex k
            (fun f : F => (𝟙_ C ⟶ boundaryWord M o base (fun e => (l e).out) f))
            (firstSideFace h hbase').symm).symm.toLinearMap ∘ₗ
          PiTensorProduct.map fun f : F' =>
            (if M.face (ι (base' f)) = M.face d then (-1 : k) else 1) •
              Linear.rightComp k (𝟙_ C) (wordIso h ho hbase (fun e => (l e).out) f).inv) ∘ₗ
          project k M' o' base' (fun e => (l' e).out)
            (eraseVertexColour M ι d o' fun e => (l e).out))) =
      -weightedAddVertex k h ho hbase hbase' r Dg := by
  have hfam : (fun l' : E' → SimpleClass C =>
      ∑ᶠ l : E → SimpleClass C, ((∏ᶠ e, r (l e)) * ∏ᶠ e, r (l' e)) •
        (labelIncl k C M o base l ∘ₗ
          ((PiTensorProduct.reindex k
            (fun f : F => (𝟙_ C ⟶ boundaryWord M o base (fun e => (l e).out) f))
            (firstSideFace h hbase').symm).symm.toLinearMap ∘ₗ
          PiTensorProduct.map fun f : F' =>
            (if M.face (ι (base' f)) = M.face d then (-1 : k) else 1) •
              Linear.rightComp k (𝟙_ C) (wordIso h ho hbase (fun e => (l e).out) f).inv) ∘ₗ
          project k M' o' base' (fun e => (l' e).out)
            (eraseVertexColour M ι d o' fun e => (l e).out))) =
      fun l' => -∑ᶠ l : E → SimpleClass C, ((∏ᶠ e, r (l e)) * ∏ᶠ e, r (l' e)) •
        (labelIncl k C M o base l ∘ₗ
          addVertexTensor k h ho hbase hbase' (fun e => (l e).out) ∘ₗ
          project k M' o' base' (fun e => (l' e).out)
            (eraseVertexColour M ι d o' fun e => (l e).out)) := by
    funext l'
    rw [← finsum_neg_distrib]
    refine finsum_congr fun l => ?_
    refine LinearMap.ext fun x => ?_
    have e := LinearMap.congr_fun (reindex_symm_comp_map_sign_eq_neg_addVertexTensor k h ho hbase
      hbase' fun e => (l e).out) (project k M' o' base' (fun e => (l' e).out)
        (eraseVertexColour M ι d o' fun e => (l e).out) x)
    exact (congrArg (fun z => ((∏ᶠ e, r (l e)) * ∏ᶠ e, r (l' e)) • labelIncl k C M o base l z)
      e).trans ((congrArg (fun z => ((∏ᶠ e, r (l e)) * ∏ᶠ e, r (l' e)) • z)
        (map_neg (labelIncl k C M o base l) _)).trans (smul_neg _ _))
  rw [hfam, toModule_neg, smul_neg]
  rfl

end StringNet
