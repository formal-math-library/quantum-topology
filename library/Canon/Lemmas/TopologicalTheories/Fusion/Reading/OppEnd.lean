/-
Readings of the cells of the opposite tensor product.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.OppositeEnd.Cells
import Canon.Lemmas.TopologicalTheories.Fusion.Reading.Basic

/-!
# Readings of the opposite tensor product at an object

At an object `m` the tensor `f ⊗ 𝟙` of the opposite product is `f` at `Y m`, the tensor `𝟙 ⊗ g`
is the image of `g` at `m`, and the associators are identities. The 2-morphisms built from them
read as the corresponding cells.

* `FarTopology.Fusion.OppEnd.readRight`, `FarTopology.Fusion.OppEnd.readLeft`,
  `FarTopology.Fusion.OppEnd.readAssoc`, `FarTopology.Fusion.OppEnd.readAssocInv`: the readings.
* `FarTopology.Fusion.OppEnd.reads_tensorNat_right`,
  `FarTopology.Fusion.OppEnd.reads_tensorNat_left`: tensors of squares with identities.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion.OppEnd

open ModuleTwoFunctor
open HigherFusion.LinearModuleEnd (cellApp cellIso)

section Plain

variable {Q : Type u₂} [Bicategory.{w₂, v₂} Q] {a b c : Q}

/-- The comparison of composites of `f ⊗ x` and `k ⊗ y` over trivialised factors. -/
theorem core_readRight_comp {f : a ⟶ b} {k : b ⟶ c} {x y x₂ : a ⟶ a} {y' : b ⟶ b}
    (mc : x₂ ≅ x ≫ y) (i : x ≅ 𝟙 a) (i'' : y ≅ 𝟙 a) (i' : y' ≅ 𝟙 b) (j : x₂ ≅ 𝟙 a)
    (n : y ≫ f ⟶ f ≫ y')
    (hn : n ≫ f ◁ i'.hom = i''.hom ▷ f ≫ (λ_ f).hom ≫ (ρ_ f).inv)
    (hj : j.hom = mc.hom ≫ i.hom ▷ y ≫ (λ_ y).hom ≫ i''.hom) :
    Reads (mc.hom ▷ (f ≫ k) ≫ (α_ _ _ _).hom ≫
        x ◁ ((α_ _ _ _).inv ≫ n ▷ k ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv)
      (whiskerRightIso j (f ≫ k) ≪≫ λ_ (f ≫ k))
      (readComp (whiskerRightIso i f ≪≫ λ_ f) (whiskerRightIso i' k ≪≫ λ_ k))
      (𝟙 (f ≫ k)) := by
  simp only [Reads, readComp, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Category.comp_id]
  calc
    _ = 𝟙 _ ⊗≫ mc.hom ▷ (f ≫ k) ⊗≫ (x ◁ (n ▷ k) ≫ i.hom ▷ ((f ≫ y') ≫ k)) ⊗≫
          (f ◁ i'.hom) ▷ k ⊗≫ 𝟙 (f ≫ k) := by bicategory
    _ = 𝟙 _ ⊗≫ mc.hom ▷ (f ≫ k) ⊗≫ i.hom ▷ ((y ≫ f) ≫ k) ⊗≫
          (n ≫ f ◁ i'.hom) ▷ k ⊗≫ 𝟙 (f ≫ k) := by rw [whisker_exchange]; bicategory
    _ = _ := by rw [hn, hj]; bicategory

/-- A 2-morphism of trivial factors reads as an identity. -/
theorem core_readRight_id {f : a ⟶ b} {x x' : a ⟶ a} (φ : x ⟶ x') (i : x ≅ 𝟙 a) (i' : x' ≅ 𝟙 a)
    (h : φ ≫ i'.hom = i.hom) :
    Reads (φ ▷ f ≫ x' ◁ 𝟙 f) (whiskerRightIso i f ≪≫ λ_ f) (whiskerRightIso i' f ≪≫ λ_ f)
      (𝟙 f) := by
  simp only [Reads, Iso.trans_hom, whiskerRightIso_hom, ← h]
  bicategory

/-- A 2-morphism next to identities reads as its conjugate. -/
theorem core_readLeft_map {z z' : a ⟶ c} {y : a ⟶ b} {y' : b ⟶ c} {d : Q} {y₂ : a ⟶ d}
    {y₂' : d ⟶ c} (φ : z ⟶ z') (mc : z ≅ y ≫ y') (mc' : z' ≅ y₂ ≫ y₂') :
    Reads (φ ▷ (𝟙 c ≫ 𝟙 c) ≫ z' ◁ 𝟙 (𝟙 c ≫ 𝟙 c))
      (whiskerLeftIso z (λ_ (𝟙 c)) ≪≫ ρ_ z ≪≫ mc)
      (whiskerLeftIso z' (λ_ (𝟙 c)) ≪≫ ρ_ z' ≪≫ mc')
      (mc.inv ≫ φ ≫ mc'.hom) := by
  simp only [Reads, Iso.trans_hom, whiskerLeftIso_hom, Category.assoc, Iso.hom_inv_id_assoc]
  bicategory

/-- A unit reads as a unitor along a trivialisation of one factor and the induced one of the
other. -/
theorem core_readCancel {o : Q} {p q : o ⟶ o} (e : p ≅ 𝟙 o) (u : 𝟙 o ≅ p ≫ q) :
    Reads u.hom (Iso.refl (𝟙 o))
      (readComp e ((λ_ q).symm ≪≫ whiskerRightIso e.symm q ≪≫ u.symm))
      (λ_ (𝟙 o)).inv := by
  simp only [Reads, readComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, Category.id_comp,
    whiskerRightIso_hom, whiskerLeftIso_hom]
  calc
    _ = u.hom ≫ (e.hom ≫ e.inv) ▷ q ≫ u.inv ≫ (λ_ (𝟙 o)).inv := by bicategory
    _ = _ := by simp

/-- The comparison of composites of `𝟙 ⊗ g` and `𝟙 ⊗ g'` over identities. -/
theorem core_readLeft_comp {z : a ⟶ c} {y : a ⟶ b} {y' : b ⟶ c} (mc : z ≅ y ≫ y') :
    Reads (mc.hom ▷ (𝟙 c ≫ 𝟙 c) ≫ (α_ _ _ _).hom ≫
        y ◁ ((α_ _ _ _).inv ≫ ((ρ_ y').hom ≫ (λ_ y').inv) ▷ 𝟙 c ≫ (α_ _ _ _).hom) ≫
          (α_ _ _ _).inv)
      (whiskerLeftIso z (λ_ (𝟙 c)) ≪≫ ρ_ z ≪≫ mc)
      (readComp (ρ_ y) (ρ_ y')) (𝟙 (y ≫ y')) := by
  simp only [Reads, readComp, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Category.comp_id]
  bicategory

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (k : Type w) [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] (A : ModuleTwoCategory MC M)
  {X X' X'' Y Y' Y'' Z : LinearModuleEnd k A}

/-- `f ⊗ g` at an object where `g` is an identity. -/
def readRightVia (f : X ⟶ X') {g : Y ⟶ Y} (m : M) (e : g.hom.trans.app m ≅ 𝟙 (Y.1.obj m)) :
    ((tensorAssociator k A).tensorHom f g).hom.trans.app m ≅ f.hom.trans.app (Y.1.obj m) :=
  whiskerRightIso (X.1.map₂Iso e ≪≫ X.1.mapId _) (f.hom.trans.app (Y.1.obj m)) ≪≫ λ_ _

/-- `f ⊗ 𝟙` at an object. -/
def readRight (f : X ⟶ X') (Y : LinearModuleEnd k A) (m : M) :
    ((tensorAssociator k A).tensorHom f (𝟙 Y)).hom.trans.app m ≅ f.hom.trans.app (Y.1.obj m) :=
  whiskerRightIso (X.1.mapId (Y.1.obj m)) (f.hom.trans.app (Y.1.obj m)) ≪≫ λ_ _

/-- `f ⊗ (𝟙 ≫ 𝟙)` at an object. -/
def readRightTwice (f : X ⟶ X') (Y : LinearModuleEnd k A) (m : M) :
    ((tensorAssociator k A).tensorHom f (𝟙 Y ≫ 𝟙 Y)).hom.trans.app m ≅
      f.hom.trans.app (Y.1.obj m) :=
  readRightVia k A f m (λ_ (𝟙 (Y.1.obj m)))

/-- `𝟙 ⊗ g` at an object. -/
def readLeft (X : LinearModuleEnd k A) (g : Y ⟶ Y') (m : M) :
    ((tensorAssociator k A).tensorHom (𝟙 X) g).hom.trans.app m ≅ X.1.map (g.hom.trans.app m) :=
  ρ_ _

/-- The associator at an object. -/
def readAssoc (X Y Z : LinearModuleEnd k A) (m : M) :
    ((tensorAssociator k A).assocApp X Y Z).hom.trans.app m ≅
      𝟙 (X.1.obj (Y.1.obj (Z.1.obj m))) :=
  Iso.refl _

/-- The inverse associator at an object. -/
def readAssocInv (X Y Z : LinearModuleEnd k A) (m : M) :
    ((tensorAssociator k A).assocInvApp X Y Z).hom.trans.app m ≅
      𝟙 (X.1.obj (Y.1.obj (Z.1.obj m))) :=
  (λ_ _).symm ≪≫ whiskerRightIso (readAssoc k A X Y Z m).symm _ ≪≫
    (cellIso k A ((tensorAssociator k A).assocUnitIso X Y Z) m).symm

/-- The unit of the associators reads as a unitor. -/
theorem reads_assocUnitIso (X Y Z : LinearModuleEnd k A) (m : M) :
    Reads (cellApp k A ((tensorAssociator k A).assocUnitIso X Y Z).hom m) (Iso.refl (𝟙 _))
      (readComp (readAssoc k A X Y Z m) (readAssocInv k A X Y Z m))
      (λ_ (𝟙 (X.1.obj (Y.1.obj (Z.1.obj m))))).inv :=
  core_readCancel (readAssoc k A X Y Z m)
    (cellIso k A ((tensorAssociator k A).assocUnitIso X Y Z) m)

/-- Composites of `f ⊗ 𝟙` read as composites. -/
theorem reads_tensorator_right (f : X ⟶ X') (f' : X' ⟶ X'') (Y : LinearModuleEnd k A) (m : M) :
    Reads (cellApp k A (tensorator (tensorAssociator k A).tensor f f' (𝟙 Y) (𝟙 Y)).hom m)
      (readComp (readRight k A f Y m) (readRight k A f' Y m))
      (readRightTwice k A (f ≫ f') Y m)
      (𝟙 (f.hom.trans.app (Y.1.obj m) ≫ f'.hom.trans.app (Y.1.obj m))) := by
  have h : Reads (cellIso k A
      ((tensorAssociator k A).tensor.mapComp (f ×ₘ 𝟙 Y) (f' ×ₘ 𝟙 Y)) m).hom
      (readRightTwice k A (f ≫ f') Y m)
      (readComp (readRight k A f Y m) (readRight k A f' Y m))
      (Iso.refl (f.hom.trans.app (Y.1.obj m) ≫ f'.hom.trans.app (Y.1.obj m))).hom := by
    rw [HigherFusion.LinearModuleEnd.cellIso_hom, cellApp_mapComp]
    refine core_readRight_comp (X.1.mapComp (𝟙 (Y.1.obj m)) (𝟙 (Y.1.obj m)))
      (X.1.mapId _) (X.1.mapId _) (X'.1.mapId _) (X.1.map₂Iso (λ_ (𝟙 (Y.1.obj m))) ≪≫ X.1.mapId _)
      (f.hom.trans.naturality (𝟙 (Y.1.obj m))).hom ?_ ?_
    · exact f.hom.trans.naturality_id (Y.1.obj m)
    · simp only [Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Pseudofunctor.map₂_left_unitor,
        Category.assoc]
  rw [cellApp_tensorator_hom]
  exact Reads.inv h

/-- Composites of `𝟙 ⊗ g` read as composites. -/
theorem reads_tensorator_left (X : LinearModuleEnd k A) (g : Y ⟶ Y') (g' : Y' ⟶ Y'') (m : M) :
    Reads (cellApp k A (tensorator (tensorAssociator k A).tensor (𝟙 X) (𝟙 X) g g').hom m)
      (readComp (readLeft k A X g m) (readLeft k A X g' m))
      (whiskerLeftIso (X.1.map (g.hom.trans.app m ≫ g'.hom.trans.app m))
          (λ_ (𝟙 (X.1.obj (Y''.1.obj m)))) ≪≫
        ρ_ _ ≪≫ X.1.mapComp (g.hom.trans.app m) (g'.hom.trans.app m))
      (𝟙 (X.1.map (g.hom.trans.app m) ≫ X.1.map (g'.hom.trans.app m))) := by
  have h : Reads (cellIso k A
      ((tensorAssociator k A).tensor.mapComp (𝟙 X ×ₘ g) (𝟙 X ×ₘ g')) m).hom
      (whiskerLeftIso (X.1.map (g.hom.trans.app m ≫ g'.hom.trans.app m))
          (λ_ (𝟙 (X.1.obj (Y''.1.obj m)))) ≪≫
        ρ_ _ ≪≫ X.1.mapComp (g.hom.trans.app m) (g'.hom.trans.app m))
      (readComp (readLeft k A X g m) (readLeft k A X g' m))
      (Iso.refl (X.1.map (g.hom.trans.app m) ≫ X.1.map (g'.hom.trans.app m))).hom := by
    rw [HigherFusion.LinearModuleEnd.cellIso_hom, cellApp_mapComp]
    exact core_readLeft_comp (X.1.mapComp (g.hom.trans.app m) (g'.hom.trans.app m))
  rw [cellApp_tensorator_hom]
  exact Reads.inv h

/-- **The tensor of a square with an identity square reads as the square.** -/
theorem reads_tensorNat_right {a b a' b' : LinearModuleEnd k A} {u : a ⟶ a'} {u' : b ⟶ b'}
    {x : a ⟶ b} {x' : a' ⟶ b'} (σ : u ≫ x' ≅ x ≫ u') (Y : LinearModuleEnd k A) (m : M) :
    Reads (cellApp k A
        ((tensorAssociator k A).tensorNat σ (Iso.refl (𝟙 Y ≫ 𝟙 Y))).hom m)
      (readComp (readRight k A u Y m) (readRight k A x' Y m))
      (readComp (readRight k A x Y m) (readRight k A u' Y m))
      (cellApp k A σ.hom (Y.1.obj m)) := by
  have h : Reads (cellApp k A
      ((tensorAssociator k A).tensorHomIso σ (Iso.refl (𝟙 Y ≫ 𝟙 Y))).hom m)
      (readRightTwice k A (u ≫ x') Y m) (readRightTwice k A (x ≫ u') Y m)
      (cellApp k A σ.hom (Y.1.obj m)) := by
    rw [cellApp_tensorHomIso]
    simp only [Reads, readRightTwice, readRightVia]
    erw [a.1.map₂_id, id_whiskerRight, Category.id_comp, whisker_exchange_assoc,
      leftUnitor_naturality]
    exact (Category.assoc _ _ _).symm
  refine ((reads_tensorator_right k A u x' Y m).comp
    (h.comp (Reads.inv (η := cellIso k A (tensorator (tensorAssociator k A).tensor x u' (𝟙 Y)
      (𝟙 Y)) m) (η' := Iso.refl _) (reads_tensorator_right k A x u' Y m)))).of_eq rfl ?_
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- **The tensor of an identity square with a square reads as its image.** -/
theorem reads_tensorNat_left {c d c' d' : LinearModuleEnd k A} {v : c ⟶ c'} {v' : d ⟶ d'}
    {y : c ⟶ d} {y' : c' ⟶ d'} (X : LinearModuleEnd k A) (τ : v ≫ y' ≅ y ≫ v') (m : M) :
    Reads (cellApp k A
        ((tensorAssociator k A).tensorNat (Iso.refl (𝟙 X ≫ 𝟙 X)) τ).hom m)
      (readComp (readLeft k A X v m) (readLeft k A X y' m))
      (readComp (readLeft k A X y m) (readLeft k A X v' m))
      (X.1.toPseudofunctor.mapSquare (cellIso k A τ m)).hom := by
  have h : Reads (cellApp k A
      ((tensorAssociator k A).tensorHomIso (Iso.refl (𝟙 X ≫ 𝟙 X)) τ).hom m)
      (whiskerLeftIso (X.1.map (v.hom.trans.app m ≫ y'.hom.trans.app m))
          (λ_ (𝟙 (X.1.obj (d'.1.obj m)))) ≪≫
        ρ_ _ ≪≫ X.1.mapComp (v.hom.trans.app m) (y'.hom.trans.app m))
      (whiskerLeftIso (X.1.map (y.hom.trans.app m ≫ v'.hom.trans.app m))
          (λ_ (𝟙 (X.1.obj (d'.1.obj m)))) ≪≫
        ρ_ _ ≪≫ X.1.mapComp (y.hom.trans.app m) (v'.hom.trans.app m))
      (X.1.toPseudofunctor.mapSquare (cellIso k A τ m)).hom := by
    rw [cellApp_tensorHomIso]
    exact core_readLeft_map _ (X.1.mapComp _ _) (X.1.mapComp _ _)
  refine ((reads_tensorator_left k A X v y' m).comp
    (h.comp (Reads.inv (η := cellIso k A (tensorator (tensorAssociator k A).tensor (𝟙 X) (𝟙 X)
      y v') m) (η' := Iso.refl _) (reads_tensorator_left k A X y v' m)))).of_eq rfl ?_
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- Replacing the identity factor reads as an identity. -/
theorem reads_tensorHomIso_right (f : X ⟶ X') {g g' : Y ⟶ Y} (e : g ≅ g') (m : M)
    (eg : g.hom.trans.app m ≅ 𝟙 (Y.1.obj m)) (eg' : g'.hom.trans.app m ≅ 𝟙 (Y.1.obj m))
    (h : cellApp k A e.hom m ≫ eg'.hom = eg.hom) :
    Reads (cellApp k A ((tensorAssociator k A).tensorHomIso (Iso.refl f) e).hom m)
      (readRightVia k A f m eg) (readRightVia k A f m eg') (𝟙 _) := by
  rw [cellApp_tensorHomIso]
  exact core_readRight_id _ (X.1.map₂Iso eg ≪≫ X.1.mapId _) (X.1.map₂Iso eg' ≪≫ X.1.mapId _)
    (by simp [← h])

end FarTopology.Fusion.OppEnd

end
