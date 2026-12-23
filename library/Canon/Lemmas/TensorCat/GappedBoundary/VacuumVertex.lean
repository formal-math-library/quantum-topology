/-
The vacuum coefficient of a vertex with inserted loops.
-/
import Canon.Lemmas.TensorCat.FusionRules
import Canon.Lemmas.TensorCat.GappedBoundary.Vacuum
import Canon.Lemmas.TensorCat.SplitSimple
import Mathlib.LinearAlgebra.PiTensorProduct.Basic

/-!
# The vacuum coefficient at a vertex

* `TensorCat.GappedBoundary.splitCoeff_eq`, `mergeCoeff_eq`, `inCoeff_eq`, `outCoeff_eq`: the
  coefficient of the unitor after inserting loops of one colour at a vertex of unitor spins.
* `TensorCat.GappedBoundary.idx_ne_unit`, `exists_smul_vac`: the vacuum components of an edge
  between loops of simple colours.
* `TensorCat.GappedBoundary.bdryEntry_decomp`: the entries at a boundary vertex are `0` or `1`.
* `TensorCat.GappedBoundary.mulFun_piFun_map_tprod`: products of functionals on pure tensors over
  four families of vertices.
-/

universe w v u v' u'

open CategoryTheory MonoidalCategory MonoidalLeftAction
open PivotalCategoryB (scalarDim)
open scoped TensorProduct

noncomputable section

namespace TensorCat.GappedBoundary

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- The scalar of an endomorphism, as a linear map, on an object with scalar endomorphisms. -/
def scalarMap {X : C} (h : Function.Bijective (algebraMap k (End X))) : (X ⟶ X) →ₗ[k] k where
  toFun f := endScalar k f
  map_add' := endScalar_add h
  map_smul' := endScalar_smul h

variable [MonoidalCategory C] [RightRigidCategory C]

/-- The cup into an edge between equal colours, for labels isomorphic to the unit object. -/
def vacIn {A X l r : C} (u : A ≅ 𝟙_ C) (x : X ≅ 𝟙_ C) (h : l = r) : A ⟶ bulkEdge l r X :=
  u.hom ≫ unitEdgeIn l ≫ bulkMap (𝟙 l) (eqToHom h.symm) x.inv

variable [MonoidalPreadditive C] [MonoidalLinear k C] [PivotalCategoryB C]

/-- The projection dual to `vacIn`. -/
def vacOut {A X l r : C} (u : A ≅ 𝟙_ C) (x : X ≅ 𝟙_ C) (h : l = r) : bulkEdge l r X ⟶ A :=
  bulkMap (𝟙 l) (eqToHom h) x.hom ≫ unitEdgeProj k l ≫ u.inv

variable (C) in
/-- The endomorphisms of the unit object are the scalars. -/
abbrev UnitScalar : Prop :=
  Function.Bijective (algebraMap k (End (𝟙_ C)))

variable {k} [IsSpherical C] (hu : UnitScalar k C)

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
include hu in
/-- `vacOut` is dual to `vacIn`. -/
theorem vacIn_comp_vacOut {A X l r : C} (u : A ≅ 𝟙_ C) (x : X ≅ 𝟙_ C) (h : l = r)
    (hd : scalarDim k l ≠ 0) : vacIn u x h ≫ vacOut k u x h = 𝟙 A := by
  subst h
  simp only [vacIn, vacOut, eqToHom_refl, Category.assoc]
  rw [← Category.assoc (bulkMap _ _ x.inv), bulkMap_comp, Category.comp_id, Iso.inv_hom_id,
    bulkMap_id, Category.id_comp, reassoc_of% unitEdgeIn_comp_unitEdgeProj k hu hd,
    Iso.hom_inv_id]

/-- The coefficient of the unitor in a splitting spin. -/
def splitCoeff {a b c : C} (ua : a ≅ 𝟙_ C) (ub : b ≅ 𝟙_ C) (uc : c ≅ 𝟙_ C) :
    (a ⟶ b ⊗ c) →ₗ[k] k :=
  scalarMap k hu ∘ₗ Linear.leftComp k _ ua.inv ∘ₗ
    Linear.rightComp k _ ((ub.hom ⊗ₘ uc.hom) ≫ (λ_ (𝟙_ C)).hom)

/-- The coefficient of the unitor in a merging spin. -/
def mergeCoeff {a b c : C} (ua : a ≅ 𝟙_ C) (ub : b ≅ 𝟙_ C) (uc : c ≅ 𝟙_ C) :
    (b ⊗ c ⟶ a) →ₗ[k] k :=
  scalarMap k hu ∘ₗ Linear.leftComp k _ ((λ_ (𝟙_ C)).inv ≫ (ub.inv ⊗ₘ uc.inv)) ∘ₗ
    Linear.rightComp k _ ua.hom

/-- The unitor as a splitting spin. -/
def splitUnitor {a b c : C} (ua : a ≅ 𝟙_ C) (ub : b ≅ 𝟙_ C) (uc : c ≅ 𝟙_ C) : a ⟶ b ⊗ c :=
  ua.hom ≫ (λ_ (𝟙_ C)).inv ≫ (ub.inv ⊗ₘ uc.inv)

/-- The unitor as a merging spin. -/
def mergeUnitor {a b c : C} (ua : a ≅ 𝟙_ C) (ub : b ≅ 𝟙_ C) (uc : c ≅ 𝟙_ C) : b ⊗ c ⟶ a :=
  (ub.hom ⊗ₘ uc.hom) ≫ (λ_ (𝟙_ C)).hom ≫ ua.inv

/-- **The coefficient of a splitting vertex.** -/
theorem splitCoeff_eq {lA rA lB rB lC rC A B D a b c : C} (hA : lA = rA) (hB : lB = rB)
    (hC : lC = rC) (h1 : lA = lB) (h2 : rB = lC) (h3 : rA = rC) (hd : scalarDim k lA ≠ 0)
    (ua : A ≅ 𝟙_ C) (ub : B ≅ 𝟙_ C) (uc : D ≅ 𝟙_ C) (xa : a ≅ 𝟙_ C) (xb : b ≅ 𝟙_ C)
    (xc : c ≅ 𝟙_ C) :
    splitCoeff hu ua ub uc (vacIn ua xa hA ≫
      (splitInsert lA lC rA (splitUnitor xa xb xc) ≫
          (bulkMap (eqToHom h1) (eqToHom h2) (𝟙 b) ⊗ₘ bulkMap (𝟙 lC) (eqToHom h3.symm) (𝟙 c))) ≫
        (vacOut k ub xb hB ⊗ₘ vacOut k uc xc hC)) = (scalarDim k lA)⁻¹ := by
  subst hA hB hC h1 h2
  have nat := splitInsert_naturality (sL := lA) (sM := lA) (sR := lA) (𝟙 lA) (𝟙 lA) (𝟙 lA)
    (𝟙 lA) xa.hom xb.hom xc.hom (φ := splitUnitor xa xb xc) (φ' := (λ_ (𝟙_ C)).inv)
    (by simp [splitUnitor])
  simp only [bulkMap_id, Category.comp_id, id_tensorHom_id] at nat
  simp only [splitCoeff, scalarMap, vacIn, vacOut, eqToHom_refl, bulkMap_id,
    id_tensorHom_id, Category.comp_id, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
    Linear.leftComp_apply, Linear.rightComp_apply, Category.assoc]
  rw [← tensorHom_comp_tensorHom, Category.assoc, reassoc_of% nat, ← Category.assoc (bulkMap _ _ xa.inv),
    bulkMap_comp, Category.comp_id, Iso.inv_hom_id, bulkMap_id, Category.id_comp,
    Iso.inv_hom_id_assoc, tensorHom_comp_tensorHom_assoc,
    Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, reassoc_of% splitInsert_vacuum k hu hd, Linear.smul_comp, Iso.inv_hom_id,
    endScalar_smul_id k (id_ne_zero_of_bijective_algebraMap hu)]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- **The coefficient of a merging vertex.** -/
theorem mergeCoeff_eq {lA rA lB rB lC rC A B D a b c : C} (hA : lA = rA) (hB : lB = rB)
    (hC : lC = rC) (h1 : lB = lA) (h2 : lC = rB) (h3 : rA = rC) (hd : scalarDim k lA ≠ 0)
    (ua : A ≅ 𝟙_ C) (ub : B ≅ 𝟙_ C) (uc : D ≅ 𝟙_ C) (xa : a ≅ 𝟙_ C) (xb : b ≅ 𝟙_ C)
    (xc : c ≅ 𝟙_ C) :
    mergeCoeff hu ua ub uc ((vacIn ub xb hB ⊗ₘ vacIn uc xc hC) ≫
      ((bulkMap (eqToHom h1) (eqToHom h2) (𝟙 b) ⊗ₘ bulkMap (𝟙 lC) (eqToHom h3) (𝟙 c)) ≫
          mergeInsert lA lC rA (mergeUnitor xa xb xc)) ≫
        vacOut k ua xa hA) = 1 := by
  subst hA hB hC h1 h2
  have nat := mergeInsert_naturality (sL := lC) (sM := lC) (sR := lC) (𝟙 lC) (𝟙 lC) (𝟙 lC)
    (𝟙 lC) xa.inv xb.inv xc.inv (φ := (λ_ (𝟙_ C)).hom) (φ' := mergeUnitor xa xb xc)
    (by simp [mergeUnitor])
  simp only [bulkMap_id, Category.comp_id, id_tensorHom_id, Category.id_comp] at nat
  simp only [mergeCoeff, scalarMap, vacIn, vacOut, eqToHom_refl, bulkMap_id,
    id_tensorHom_id, Category.id_comp, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
    Linear.leftComp_apply, Linear.rightComp_apply, Category.assoc]
  simp only [← tensorHom_comp_tensorHom, Category.assoc, reassoc_of% nat]
  rw [← Category.assoc (bulkMap _ _ xa.inv), bulkMap_comp, Category.comp_id, Iso.inv_hom_id,
    bulkMap_id, Category.id_comp, Iso.inv_hom_id, Category.comp_id,
    tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id, Iso.inv_hom_id, id_tensorHom_id,
    Category.id_comp, mergeInsert_vacuum k hu hd, Iso.inv_hom_id,
    endScalar_id k (id_ne_zero_of_bijective_algebraMap hu)]

variable {M : Type u'} [Category.{v'} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
  {y : M} (hy : Function.Bijective (algebraMap k (End y)))

variable (k) in
/-- The matrix entry of two components of a boundary edge label on the two sides of a vertex. -/
def bdryEntry {A B : C} {mb ma : M} (h : B = A) (vb : mb ≅ y) (va : ma ≅ y) (j : mb ⟶ B ⊙ₗ y)
    (q : A ⊙ₗ y ⟶ ma) : k :=
  endScalar k (vb.inv ≫ j ≫ eqToHom (by rw [h]) ≫ q ≫ va.hom)

/-- The coefficient of the unitor in a spin where a bulk edge enters the boundary. -/
def inCoeff {a : C} {mb ma : M} (ua : a ≅ 𝟙_ C) (vb : mb ≅ y) (va : ma ≅ y) :
    (a ⊙ₗ mb ⟶ ma) →ₗ[k] k :=
  scalarMap k hy ∘ₗ Linear.leftComp k _ ((λₗ[C] y).inv ≫ (ua.inv ⊙ₗₘ vb.inv)) ∘ₗ
    Linear.rightComp k _ va.hom

/-- The coefficient of the unitor in a spin where a bulk edge leaves the boundary. -/
def outCoeff {a : C} {mb ma : M} (ua : a ≅ 𝟙_ C) (vb : mb ≅ y) (va : ma ≅ y) :
    (mb ⟶ a ⊙ₗ ma) →ₗ[k] k :=
  scalarMap k hy ∘ₗ Linear.leftComp k _ vb.inv ∘ₗ
    Linear.rightComp k _ ((ua.hom ⊙ₗₘ va.hom) ≫ (λₗ[C] y).hom)

variable [ActionLinear k C M]

omit [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [PivotalCategoryB C] [IsSpherical C] [ActionLinear k C M] in
/-- **The coefficient of a vertex where a bulk edge enters the boundary.** -/
theorem inCoeff_eq {l r A B D a : C} {mb ma : M} (hl : l = r) (h1 : l = A) (h2 : B = r)
    (ua : D ≅ 𝟙_ C) (xa : a ≅ 𝟙_ C) (vb : mb ≅ y) (va : ma ≅ y) (j : mb ⟶ B ⊙ₗ y)
    (q : A ⊙ₗ y ⟶ ma) :
    inCoeff hy ua vb va ((vacIn ua xa hl ⊙ₗₘ j) ≫
      ((bulkMap (eqToHom h1) (eqToHom h2) (𝟙 a) ⊙ₗₘ 𝟙 (B ⊙ₗ y)) ≫
          inInsert A B (xa.hom ⊵ₗ y ≫ (λₗ[C] y).hom)) ≫ q) =
      bdryEntry k (h2.trans (hl.symm.trans h1)) vb va j q := by
  subst hl h1 h2
  have nat := inInsert_naturality (A := B) (A' := B) (B := B) (𝟙 B) (𝟙 B) (𝟙 B) xa.inv (𝟙 y)
    (𝟙 y) (φ := (λₗ[C] y).hom) (φ' := xa.hom ⊵ₗ y ≫ (λₗ[C] y).hom) (by simp)
  simp only [Category.comp_id, actionHomRight_id, actionHom_id,
    id_actionHomLeft, Category.id_comp] at nat
  simp only [inCoeff, bdryEntry, scalarMap, vacIn, eqToHom_refl, bulkMap_id,
    actionHomRight_id, Category.id_comp, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
    Linear.leftComp_apply, Linear.rightComp_apply, Category.assoc, actionHom_def,
    comp_actionHomLeft]
  rw [id_actionHomLeft, Category.id_comp, ← action_exchange_assoc (bulkMap _ _ xa.inv),
    reassoc_of% nat, ← action_exchange_assoc (unitEdgeIn B),
    reassoc_of% inInsert_unitEdge, unit_actionHomRight, action_exchange_assoc ua.hom,
    unit_actionHomRight]
  simp

omit [MonoidalPreadditive C] [MonoidalLinear k C] [IsSpherical C] in
/-- **The coefficient of a vertex where a bulk edge leaves the boundary.** -/
theorem outCoeff_eq {l r A B D a : C} {mb ma : M} (hl : l = r) (h1 : B = l) (h2 : r = A)
    (ua : D ≅ 𝟙_ C) (xa : a ≅ 𝟙_ C) (vb : mb ≅ y) (va : ma ≅ y) (j : mb ⟶ B ⊙ₗ y)
    (q : A ⊙ₗ y ⟶ ma) :
    outCoeff hy ua vb va (j ≫ (outInsert B A ((λₗ[C] y).inv ≫ xa.inv ⊵ₗ y) ≫
        (bulkMap (eqToHom h1) (eqToHom h2) (𝟙 a) ⊙ₗₘ 𝟙 (A ⊙ₗ y))) ≫
          (vacOut k ua xa hl ⊙ₗₘ q)) =
      (scalarDim k l)⁻¹ * bdryEntry k (h1.trans (hl.trans h2)) vb va j q := by
  subst hl h1 h2
  have nat := outInsert_naturality (A := B) (A' := B) (B := B) (𝟙 B) (𝟙 B) (𝟙 B) xa.hom (𝟙 y)
    (𝟙 y) (φ := (λₗ[C] y).inv ≫ xa.inv ⊵ₗ y) (φ' := (λₗ[C] y).inv) (by simp)
  simp only [Category.comp_id, actionHomRight_id, actionHom_id, id_actionHomLeft,
    Category.id_comp] at nat
  simp only [outCoeff, bdryEntry, scalarMap, vacOut, eqToHom_refl, bulkMap_id,
    actionHomRight_id, Category.id_comp, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
    Linear.leftComp_apply, Linear.rightComp_apply, Category.assoc, actionHom_def,
    comp_actionHomLeft]
  rw [id_actionHomLeft, Category.id_comp, reassoc_of% nat, unitEdgeProj,
    ActionLinear.smul_actionHomLeft]
  simp only [Linear.smul_comp, Linear.comp_smul]
  rw [reassoc_of% outInsert_unitEdge, action_exchange_assoc ua.hom, unit_actionHomRight,
    endScalar_smul hy]
  congr 2
  simp [← comp_actionHomLeft_assoc]

section Edge

omit hu in
/-- The chosen representative of the unit class is the unit object. -/
def unitOutIso [IsFusion k C] : (SimpleClass.unit k C).out ≅ 𝟙_ C :=
  (SimpleClass.nonempty_unit_out_iso k).some

omit hu in
/-- The representative of a class equal to the unit class is the unit object. -/
def unitIsoOf [IsFusion k C] {c : SimpleClass C} (h : c = SimpleClass.unit k C) :
    c.out ≅ 𝟙_ C :=
  eqToIso (congrArg SimpleClass.out h) ≪≫ unitOutIso

variable [IsFusion k C] [Limits.HasKernels C] {l r X : C} [Simple l] (x : X ≅ 𝟙_ C)
  (D : Semisimple.Decomposition (fun a : SimpleClass C => a.out) (bulkEdge l r X))

omit [MonoidalLinear k C] [PivotalCategoryB C] [IsSpherical C] hu in
include x in
/-- No component of an edge between different colours is the vacuum. -/
theorem idx_ne_unit [Simple r] (hlr : IsEmpty (r ≅ l)) (i : Fin D.n) :
    D.idx i ≠ SimpleClass.unit k C := by
  intro h
  have h0 := eq_zero_of_unit_to_bulkEdge hlr
    ((unitIsoOf h).inv ≫ D.ι i ≫ bulkMap (𝟙 l) (𝟙 r) x.hom)
  have hi : D.ι i = 0 := by
    have : D.ι i = (unitIsoOf h).hom ≫
        ((unitIsoOf h).inv ≫ D.ι i ≫ bulkMap (𝟙 l) (𝟙 r) x.hom) ≫
          bulkMap (𝟙 l) (𝟙 r) x.inv := by
      simp [bulkMap_comp, bulkMap_id]
    rw [this, h0]
    simp
  exact SimpleClass.id_out_ne_zero (D.idx i) (by rw [← D.ι_π i, hi, Limits.zero_comp])

variable [IsAlgClosed k]

omit [Limits.HasKernels C] in
include hu in
/-- A vacuum component of an edge between equal colours is the cup and the dual projection up to
inverse scalars. -/
theorem exists_smul_vac (hlr : l = r) (hd : scalarDim k l ≠ 0) (i : Fin D.n)
    (h : D.idx i = SimpleClass.unit k C) :
    ∃ a b : k, a * b = 1 ∧ D.ι i = a • vacIn (unitIsoOf h) x hlr ∧
      D.π i = b • vacOut k (unitIsoOf h) x hlr := by
  subst hlr
  have hs : ∀ g : l ⟶ l, ∃ c : k, g = c • 𝟙 l := exists_eq_smul_id_of_surjective_algebraMap
    (IsLocallyFinite.bijective_algebraMap_end k l).2
  obtain ⟨a, ha⟩ := exists_smul_unitEdgeIn hs
    ((unitIsoOf h).inv ≫ D.ι i ≫ bulkMap (𝟙 l) (𝟙 l) x.hom)
  obtain ⟨b, hb⟩ := exists_smul_unitEdgeOut hs
    (bulkMap (𝟙 l) (𝟙 l) x.inv ≫ D.π i ≫ (unitIsoOf h).hom)
  have h1 : D.ι i = a • vacIn (unitIsoOf h) x rfl := by
    have : D.ι i = (unitIsoOf h).hom ≫
        ((unitIsoOf h).inv ≫ D.ι i ≫ bulkMap (𝟙 l) (𝟙 l) x.hom) ≫
          bulkMap (𝟙 l) (𝟙 l) x.inv := by
      simp [bulkMap_comp, bulkMap_id]
    rw [this, ha]
    simp [vacIn]
  have h2 : D.π i = (b * scalarDim k l) • vacOut k (unitIsoOf h) x rfl := by
    have : D.π i = bulkMap (𝟙 l) (𝟙 l) x.hom ≫
        (bulkMap (𝟙 l) (𝟙 l) x.inv ≫ D.π i ≫ (unitIsoOf h).hom) ≫ (unitIsoOf h).inv := by
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
      rw [← Category.assoc, bulkMap_comp]
      simp [bulkMap_id]
    rw [this, hb]
    simp [vacOut, unitEdgeProj, smul_smul, mul_assoc, mul_inv_cancel₀ hd]
  refine ⟨a, b * scalarDim k l, ?_, h1, h2⟩
  have h3 := D.ι_π i
  rw [h1, h2, Linear.smul_comp, Linear.comp_smul, vacIn_comp_vacOut hu _ _ _ hd, smul_smul] at h3
  exact smul_id_injective k (SimpleClass.id_out_ne_zero _) (h3.trans (one_smul _ _).symm)

end Edge

section Boundary

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {M : Type u'} [Category.{v'} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]

open Classical in
/-- The entry of two components of the decompositions of one object is `0` or `1`, and it is
`1` for a component with itself. -/
theorem bdryEntry_decomp (m₀ : SimpleClass M)
    (hy : Function.Bijective (algebraMap k (End m₀.out)))
    (D : ∀ X : M, Semisimple.Decomposition (fun a : SimpleClass M => a.out) X) {A B : C}
    (h : B = A) (i : Fin (D (B ⊙ₗ m₀.out)).n) (j : Fin (D (A ⊙ₗ m₀.out)).n)
    (hi : (D (B ⊙ₗ m₀.out)).idx i = m₀) (hj : (D (A ⊙ₗ m₀.out)).idx j = m₀) :
    bdryEntry k h (eqToIso (congrArg SimpleClass.out hi)) (eqToIso (congrArg SimpleClass.out hj))
      ((D (B ⊙ₗ m₀.out)).ι i) ((D (A ⊙ₗ m₀.out)).π j) = if HEq i j then 1 else 0 := by
  subst h
  by_cases hij : i = j
  · subst hij
    rw [if_pos HEq.rfl]
    simp [bdryEntry, reassoc_of% (D _).ι_π i, endScalar_id k
      (id_ne_zero_of_bijective_algebraMap hy)]
  · rw [if_neg fun h => hij (eq_of_heq h)]
    simp [bdryEntry, reassoc_of% (D _).ι_π_ne i j hij, endScalar_zero]

end Boundary

section Tensor

variable {k : Type w} [Field k]

/-- The product of two functionals. -/
def mulFun {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (f : V →ₗ[k] k) (g : W →ₗ[k] k) : V ⊗[k] W →ₗ[k] k :=
  LinearMap.mul' k k ∘ₗ TensorProduct.map f g

/-- The product of a family of functionals. -/
def piFun {ι : Type*} [Fintype ι] {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    (f : ∀ i, V i →ₗ[k] k) : (⨂[k] i, V i) →ₗ[k] k :=
  PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra k ι k).compLinearMap f)

/-- The products of functionals on two rounds of maps of a pure tensor. -/
theorem mulFun_piFun_map_tprod {ι₁ ι₂ ι₃ ι₄ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    [Fintype ι₄] {U₁ V₁ W₁ : ι₁ → Type v} {U₂ V₂ W₂ : ι₂ → Type v} {U₃ V₃ W₃ : ι₃ → Type v'}
    {U₄ V₄ W₄ : ι₄ → Type v'} [∀ i, AddCommGroup (U₁ i)] [∀ i, Module k (U₁ i)]
    [∀ i, AddCommGroup (V₁ i)] [∀ i, Module k (V₁ i)] [∀ i, AddCommGroup (W₁ i)]
    [∀ i, Module k (W₁ i)] [∀ i, AddCommGroup (U₂ i)] [∀ i, Module k (U₂ i)]
    [∀ i, AddCommGroup (V₂ i)] [∀ i, Module k (V₂ i)] [∀ i, AddCommGroup (W₂ i)]
    [∀ i, Module k (W₂ i)] [∀ i, AddCommGroup (U₃ i)] [∀ i, Module k (U₃ i)]
    [∀ i, AddCommGroup (V₃ i)] [∀ i, Module k (V₃ i)] [∀ i, AddCommGroup (W₃ i)]
    [∀ i, Module k (W₃ i)] [∀ i, AddCommGroup (U₄ i)] [∀ i, Module k (U₄ i)]
    [∀ i, AddCommGroup (V₄ i)] [∀ i, Module k (V₄ i)] [∀ i, AddCommGroup (W₄ i)]
    [∀ i, Module k (W₄ i)]
    (f₁ : ∀ i, W₁ i →ₗ[k] k) (f₂ : ∀ i, W₂ i →ₗ[k] k) (f₃ : ∀ i, W₃ i →ₗ[k] k)
    (f₄ : ∀ i, W₄ i →ₗ[k] k) (g₁ : ∀ i, V₁ i →ₗ[k] W₁ i) (g₂ : ∀ i, V₂ i →ₗ[k] W₂ i)
    (g₃ : ∀ i, V₃ i →ₗ[k] W₃ i) (g₄ : ∀ i, V₄ i →ₗ[k] W₄ i) (h₁ : ∀ i, U₁ i →ₗ[k] V₁ i)
    (h₂ : ∀ i, U₂ i →ₗ[k] V₂ i) (h₃ : ∀ i, U₃ i →ₗ[k] V₃ i) (h₄ : ∀ i, U₄ i →ₗ[k] V₄ i)
    (x₁ : ∀ i, U₁ i) (x₂ : ∀ i, U₂ i) (x₃ : ∀ i, U₃ i) (x₄ : ∀ i, U₄ i) :
    mulFun (mulFun (mulFun (piFun f₁) (piFun f₂)) (piFun f₃)) (piFun f₄)
        (TensorProduct.map (TensorProduct.map (TensorProduct.map (PiTensorProduct.map g₁)
            (PiTensorProduct.map g₂)) (PiTensorProduct.map g₃)) (PiTensorProduct.map g₄)
          (TensorProduct.map (TensorProduct.map (TensorProduct.map (PiTensorProduct.map h₁)
              (PiTensorProduct.map h₂)) (PiTensorProduct.map h₃)) (PiTensorProduct.map h₄)
            (PiTensorProduct.tprod k x₁ ⊗ₜ PiTensorProduct.tprod k x₂ ⊗ₜ
              PiTensorProduct.tprod k x₃ ⊗ₜ PiTensorProduct.tprod k x₄))) =
      (∏ i, f₁ i (g₁ i (h₁ i (x₁ i)))) * (∏ i, f₂ i (g₂ i (h₂ i (x₂ i)))) *
        (∏ i, f₃ i (g₃ i (h₃ i (x₃ i)))) * ∏ i, f₄ i (g₄ i (h₄ i (x₄ i))) := by
  simp [mulFun, piFun]

end Tensor

/-- An object with a nonzero map from a representative has a component of that class. -/
theorem exists_idx_eq_of_ne_zero {D : Type*} [Category D] [Preadditive D] [Limits.HasKernels D]
    {X : D} (d : Semisimple.Decomposition (fun a : SimpleClass D => a.out) X)
    (a : SimpleClass D) (f : a.out ⟶ X) (hf : f ≠ 0) : ∃ i, d.idx i = a := by
  by_contra h
  push Not at h
  refine hf ((d.comp_total f).symm.trans (Finset.sum_eq_zero fun i _ => ?_))
  rw [SimpleClass.homOrthogonal_out.eq_zero (h i).symm (f ≫ d.π i), Limits.zero_comp]

end TensorCat.GappedBoundary
