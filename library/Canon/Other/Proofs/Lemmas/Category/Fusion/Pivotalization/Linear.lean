import Canon.Other.Proofs.Category.Fusion.Pivotalization.Monoidal
import Canon.Other.Proofs.Lemmas.Category.Modular.Balancing
import Canon.Other.Proofs.Lemmas.Category.QuantumTrace.Pairing
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# The linear structure of the pivotalization

Morphisms of the pivotalization form subspaces of the spaces of morphisms of the fusion category,
the fixed points of the involution `f ↦ ψ ≫ fᘁᘁ ≫ ψ⁻¹`. The pivotalization has finite biproducts
and split idempotents, with the underlying objects of the fusion category.
-/

open CategoryTheory MonoidalCategory Limits

namespace Canon.Pivotalization

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [IsFusionCategory k C]

omit [RigidCategory C] [MonoidalLinear k C] in
theorem rightAdjointMate_sum [RightRigidCategory C] {ι : Type*} {A B : C} (s : Finset ι)
    (f : ι → (A ⟶ B)) : (∑ i ∈ s, f i)ᘁ = ∑ i ∈ s, (f i)ᘁ :=
  map_sum (AddMonoidHom.mk' (fun f : A ⟶ B => fᘁ) rightAdjointMate_add) f s

variable (X Y : Pivotalization k C)

/-- The double dual, read through the isomorphisms of two objects of the pivotalization. -/
noncomputable def doubleDualConj : (X.obj ⟶ Y.obj) →ₗ[k] (X.obj ⟶ Y.obj) where
  toFun f := X.iso.hom ≫ (fᘁ)ᘁ ≫ Y.iso.inv
  map_add' f g := by simp [rightAdjointMate_add]
  map_smul' c f := by simp [rightAdjointMate_smul]

variable {X Y}

theorem doubleDualConj_apply (f : X.obj ⟶ Y.obj) :
    doubleDualConj X Y f = X.iso.hom ≫ (fᘁ)ᘁ ≫ Y.iso.inv :=
  rfl

/-- The morphisms are the fixed points. -/
theorem doubleDualConj_eq_self_iff {f : X.obj ⟶ Y.obj} :
    doubleDualConj X Y f = f ↔ f ≫ Y.iso.hom = X.iso.hom ≫ (fᘁ)ᘁ := by
  rw [doubleDualConj_apply, ← Category.assoc, Iso.comp_inv_eq, eq_comm]

@[simp]
theorem doubleDualConj_hom (f : X ⟶ Y) : doubleDualConj X Y f.hom = f.hom :=
  doubleDualConj_eq_self_iff.2 f.comm

/-- It is an involution, by naturality of the isomorphism with the fourth dual. -/
theorem doubleDualConj_doubleDualConj (f : X.obj ⟶ Y.obj) :
    doubleDualConj X Y (doubleDualConj X Y f) = f := by
  have hY : ((Y.iso.invᘁ)ᘁ) ≫ Y.iso.inv = (fourthDualComponent k Y.obj).inv := by
    rw [← cancel_mono (fourthDualComponent k Y.obj).hom, Iso.inv_hom_id, ← Y.iso_comp_component,
      Category.assoc,
      Iso.inv_hom_id_assoc, ← comp_rightAdjointMate, ← comp_rightAdjointMate, Y.iso.inv_hom_id,
      rightAdjointMate_id, rightAdjointMate_id]
  simp only [doubleDualConj_apply, comp_rightAdjointMate, Category.assoc]
  rw [reassoc_of% X.iso_comp_component, hY, ← fourthDualComponent_naturality_assoc, Iso.hom_inv_id,
    Category.comp_id]

/-- A composite is carried to the composite. -/
theorem doubleDualConj_comp {Z : Pivotalization k C} (f : X.obj ⟶ Y.obj) (g : Y.obj ⟶ Z.obj) :
    doubleDualConj X Z (f ≫ g) = doubleDualConj X Y f ≫ doubleDualConj Y Z g := by
  simp [doubleDualConj_apply, comp_rightAdjointMate]

variable (X Y) in
/-- The morphisms of the pivotalization, among the morphisms of `C`. -/
noncomputable def homSubmodule : Submodule k (X.obj ⟶ Y.obj) :=
  LinearMap.eqLocus (doubleDualConj X Y) LinearMap.id

variable (X Y) in
/-- The morphisms of the pivotalization are the fixed points of the involution. -/
noncomputable def homEquivSubmodule : (X ⟶ Y) ≃ homSubmodule X Y where
  toFun f := ⟨f.hom, doubleDualConj_hom f⟩
  invFun f := ⟨f.1, doubleDualConj_eq_self_iff.1 f.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance (X Y : Pivotalization k C) : AddCommGroup (X ⟶ Y) :=
  (homEquivSubmodule X Y).addCommGroup

noncomputable instance (X Y : Pivotalization k C) : Module k (X ⟶ Y) :=
  (homEquivSubmodule X Y).module k

@[simp]
theorem zero_hom (X Y : Pivotalization k C) : (0 : X ⟶ Y).hom = 0 :=
  rfl

@[simp]
theorem add_hom (f g : X ⟶ Y) : (f + g).hom = f.hom + g.hom :=
  rfl

@[simp]
theorem smul_hom (c : k) (f : X ⟶ Y) : (c • f).hom = c • f.hom :=
  rfl

noncomputable instance : Preadditive (Pivotalization k C) where
  add_comp _ _ _ f f' g := hom_ext (by simp)
  comp_add _ _ _ f g g' := hom_ext (by simp)

noncomputable instance : Linear k (Pivotalization k C) where
  smul_comp _ _ _ c f g := hom_ext (by simp)
  comp_smul _ _ _ f c g := hom_ext (by simp)

variable (X Y) in
/-- Taking underlying morphisms is linear. -/
noncomputable def homLinearMap : (X ⟶ Y) →ₗ[k] (X.obj ⟶ Y.obj) where
  toFun f := f.hom
  map_add' := add_hom
  map_smul' := smul_hom

instance (X Y : Pivotalization k C) : Module.Finite k (X ⟶ Y) :=
  Module.Finite.of_injective (homLinearMap X Y) fun _ _ => hom_ext

theorem sum_hom {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ Y)) :
    (∑ i ∈ s, f i).hom = ∑ i ∈ s, (f i).hom :=
  map_sum (homLinearMap X Y) f s

instance : MonoidalPreadditive (Pivotalization k C) where
  whiskerLeft_zero := hom_ext (by simp)
  zero_whiskerRight := hom_ext (by simp)
  whiskerLeft_add f g := hom_ext (by simp)
  add_whiskerRight f g := hom_ext (by simp)

instance : MonoidalLinear k (Pivotalization k C) where
  whiskerLeft_smul _ _ _ c f := hom_ext (by simp)
  smul_whiskerRight c _ _ f _ := hom_ext (by simp)

/-- A retract of the underlying object whose idempotent is a morphism carries a structure. -/
theorem exists_retract {X : Pivotalization k C} {A : C} (i : A ⟶ X.obj) (p : X.obj ⟶ A)
    (hip : i ≫ p = 𝟙 A) (e : X ⟶ X) (he : p ≫ i = e.hom) :
    ∃ (P : Pivotalization k C) (i' : P ⟶ X) (p' : X ⟶ P), i' ≫ p' = 𝟙 P ∧ p' ≫ i' = e := by
  have hc : p ≫ i ≫ X.iso.hom = X.iso.hom ≫ (pᘁ)ᘁ ≫ (iᘁ)ᘁ := by
    simpa [← he, comp_rightAdjointMate] using e.comm
  have hip' : (iᘁ)ᘁ ≫ (pᘁ)ᘁ = 𝟙 ((Aᘁ)ᘁ : C) := by
    rw [← comp_rightAdjointMate, ← comp_rightAdjointMate, hip, rightAdjointMate_id,
      rightAdjointMate_id]
  let ψ : A ≅ (Aᘁ)ᘁ :=
    { hom := i ≫ X.iso.hom ≫ (pᘁ)ᘁ
      inv := (iᘁ)ᘁ ≫ X.iso.inv ≫ p
      hom_inv_id := by
        simp only [Category.assoc]
        rw [← reassoc_of% hc, Iso.hom_inv_id_assoc, reassoc_of% hip, hip]
      inv_hom_id := by
        simp only [Category.assoc]
        rw [reassoc_of% hc, Iso.inv_hom_id_assoc, reassoc_of% hip', hip'] }
  have hp : p ≫ ψ.hom = X.iso.hom ≫ (pᘁ)ᘁ := by
    change p ≫ i ≫ X.iso.hom ≫ (pᘁ)ᘁ = _
    rw [reassoc_of% hc, hip', Category.comp_id]
  have hi : i ≫ X.iso.hom = ψ.hom ≫ (iᘁ)ᘁ := by
    change _ = (i ≫ X.iso.hom ≫ (pᘁ)ᘁ) ≫ (iᘁ)ᘁ
    rw [Category.assoc, Category.assoc, ← hc, reassoc_of% hip]
  refine ⟨⟨A, ψ, ?_⟩, ⟨i, hi⟩, ⟨p, hp⟩, hom_ext hip, hom_ext he⟩
  change (i ≫ X.iso.hom ≫ (pᘁ)ᘁ) ≫ ((ψ.homᘁ)ᘁ) = (fourthDualComponent k A).hom
  rw [Category.assoc, Category.assoc, ← comp_rightAdjointMate, ← comp_rightAdjointMate, hp,
    comp_rightAdjointMate, comp_rightAdjointMate, reassoc_of% X.iso_comp_component,
    ← fourthDualComponent_naturality, reassoc_of% hip]

instance : IsIdempotentComplete (Pivotalization k C) where
  idempotents_split X e he := by
    obtain ⟨A, i, p, hip, hpi⟩ :=
      IsIdempotentComplete.idempotents_split X.obj e.hom (congrArg Hom.hom he)
    exact exists_retract i p hip e hpi

/-- A finite biproduct of underlying objects carries a structure making it a biproduct. -/
theorem hasBiproduct {J : Type} [Fintype J] (F : J → Pivotalization k C) : HasBiproduct F := by
  classical
  have : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
  let b := biproduct.bicone fun j => (F j).obj
  have htot : ∑ j, b.π j ≫ b.ι j = 𝟙 b.pt := IsBilimit.total (biproduct.isBilimit _)
  have htot' : ∑ j, ((b.π j)ᘁ)ᘁ ≫ ((b.ι j)ᘁ)ᘁ = 𝟙 ((b.ptᘁ)ᘁ : C) := by
    simp only [← comp_rightAdjointMate, ← rightAdjointMate_sum, htot, rightAdjointMate_id]
  have hι : ∀ i j, b.ι i ≫ b.π j ≫ (F j).iso.hom =
      (F i).iso.hom ≫ ((b.ι i)ᘁ)ᘁ ≫ ((b.π j)ᘁ)ᘁ := fun i j => by
    by_cases h : i = j
    · subst h
      simp [← comp_rightAdjointMate]
    · simp [← comp_rightAdjointMate, bicone_ι_π_ne_assoc b h, bicone_ι_π_ne b h,
        rightAdjointMate_zero]
  have hι' : ∀ i j, ((b.ι i)ᘁ)ᘁ ≫ ((b.π j)ᘁ)ᘁ ≫ (F j).iso.inv =
      (F i).iso.inv ≫ b.ι i ≫ b.π j := fun i j => by
    rw [← cancel_epi (F i).iso.hom, ← reassoc_of% hι i j]
    simp
  let ψ : b.pt ≅ (b.ptᘁ)ᘁ :=
    { hom := ∑ j, b.π j ≫ (F j).iso.hom ≫ ((b.ι j)ᘁ)ᘁ
      inv := ∑ j, ((b.π j)ᘁ)ᘁ ≫ (F j).iso.inv ≫ b.ι j
      hom_inv_id := by
        simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc,
          reassoc_of% hι', Iso.hom_inv_id_assoc]
        rw [Finset.sum_comm]
        simp only [← Category.assoc (b.π _) (b.ι _), ← Preadditive.comp_sum, htot,
          Category.comp_id]
      inv_hom_id := by
        simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc,
          reassoc_of% hι, Iso.inv_hom_id_assoc]
        rw [Finset.sum_comm]
        simp only [← Category.assoc (((b.π _)ᘁ)ᘁ) (((b.ι _)ᘁ)ᘁ), ← Preadditive.comp_sum, htot',
          Category.comp_id] }
  have hπψ : ∀ j, b.π j ≫ (F j).iso.hom = ψ.hom ≫ ((b.π j)ᘁ)ᘁ := fun j => by
    simp only [ψ, Preadditive.sum_comp, Category.assoc, ← hι]
    simp only [← Category.assoc (b.π _) (b.ι _), ← Preadditive.sum_comp, htot, Category.id_comp]
  have hιψ : ∀ j, b.ι j ≫ ψ.hom = (F j).iso.hom ≫ ((b.ι j)ᘁ)ᘁ := fun j => by
    simp only [ψ, Preadditive.comp_sum, reassoc_of% hι]
    simp only [← Preadditive.comp_sum, htot', Category.comp_id]
  have hj : ∀ j, b.ι j ≫ ψ.hom ≫ ((ψ.homᘁ)ᘁ) =
      b.ι j ≫ (fourthDualComponent k b.pt).hom := fun j => by
    rw [reassoc_of% hιψ j, ← comp_rightAdjointMate, ← comp_rightAdjointMate, hιψ j,
      comp_rightAdjointMate, comp_rightAdjointMate, reassoc_of% (F j).iso_comp_component,
      ← fourthDualComponent_naturality]
  have hcomp : ψ.hom ≫ ((ψ.homᘁ)ᘁ) = (fourthDualComponent k b.pt).hom := by
    rw [← Category.id_comp (ψ.hom ≫ _), ← Category.id_comp (fourthDualComponent k b.pt).hom, ← htot]
    simp only [Preadditive.sum_comp, Category.assoc, hj]
  let b' : Bicone F :=
    { pt := ⟨b.pt, ψ, hcomp⟩
      π := fun j => ⟨b.π j, hπψ j⟩
      ι := fun j => ⟨b.ι j, hιψ j⟩
      ι_π := fun i j => hom_ext (by
        change b.ι i ≫ b.π j = _
        by_cases h : i = j
        · subst h
          simp
        · rw [dif_neg h, bicone_ι_π_ne b h]
          rfl) }
  exact hasBiproduct_of_total b' (hom_ext (by
    rw [sum_hom]
    exact htot))

instance : HasFiniteBiproducts (Pivotalization k C) :=
  ⟨fun _ => ⟨fun F => hasBiproduct F⟩⟩

end Canon.Pivotalization
