/-
The hexagonator of the centre, read at an object.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.Reading.BraidPasting
import Canon.Lemmas.TopologicalTheories.Fusion.Reading.HexagonEnd
import Canon.Lemmas.TopologicalTheories.Fusion.Reading.OmegaStar
import Canon.Lemmas.TopologicalTheories.Fusion.Reading.TensorCell
import Canon.Lemmas.TopologicalTheories.Fusion.Reading.TensorMonoidalityCore

/-!
# The hexagonator of the centre at an object

Freed of its outer associators, the composite family of a tensor product reads as the two
families, rebracketed.

* `FarTopology.Fusion.OppEnd.reads_hexagonCell`: the reading.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans
open HigherFusion.LinearModuleEnd (cellApp cellIso)

noncomputable section

namespace FarTopology.Fusion

section Plain

variable {Q : Type u₂} [Bicategory.{w₂, v₂} Q]

/-- Two cancellations around a composite read as rebracketing it. -/
theorem core_hexagonPasting {o p q : Q} {T₁ A₁ : o ⟶ o} {L : o ⟶ p} {J : p ⟶ p} {R : p ⟶ q}
    {A₂ T₂ : q ⟶ q} {l : o ⟶ p} {r : p ⟶ q} (t₁ : T₁ ≅ 𝟙 o) (a₁ : A₁ ≅ 𝟙 o) (eL : L ≅ l)
    (eJ : J ≅ 𝟙 p) (eR : R ≅ r) (a₂ : A₂ ≅ 𝟙 q) (t₂ : T₂ ≅ 𝟙 q) (ε : T₁ ≫ A₁ ≅ 𝟙 o)
    (u : 𝟙 q ≅ A₂ ≫ T₂) (hε : Reads ε.hom (readComp t₁ a₁) (Iso.refl _) (λ_ (𝟙 o)).hom)
    (hu : Reads u.hom (Iso.refl _) (readComp a₂ t₂) (λ_ (𝟙 q)).symm.hom)
    {e₀ : A₁ ≫ L ≫ J ≫ R ≫ A₂ ≅ l ≫ r}
    (he : e₀ = readComp a₁ (readComp eL (readComp eJ (readComp eR a₂))) ≪≫ readDrop l r) :
    Reads (show T₁ ≫ (A₁ ≫ L ≫ J ≫ R ≫ A₂) ≫ T₂ ≅ L ≫ J ≫ R from
      Iso.refl _ ≪⊗≫ whiskerRightIso ε (L ≫ J ≫ R ≫ A₂ ≫ T₂) ≪⊗≫
        whiskerLeftIso (L ≫ J ≫ R) u.symm ≪⊗≫ Iso.refl _).hom
      (readComp t₁ (readComp e₀ t₂)) (readComp eL (readComp eJ eR)) (middleUnit l r) := by
  subst he
  have h : Reads (show T₁ ≫ (A₁ ≫ L ≫ J ≫ R ≫ A₂) ≫ T₂ ≅ L ≫ J ≫ R from
      Iso.refl _ ≪⊗≫ whiskerRightIso ε (L ≫ J ≫ R ≫ A₂ ≫ T₂) ≪⊗≫
        whiskerLeftIso (L ≫ J ≫ R) u.symm ≪⊗≫ Iso.refl _).hom
      (readComp t₁ (readComp (readComp a₁ (readComp eL (readComp eJ (readComp eR a₂)))) t₂))
      (readComp eL (readComp eJ eR))
      (𝟙 (𝟙 o ≫ (𝟙 o ≫ l ≫ 𝟙 p ≫ r ≫ 𝟙 q) ≫ 𝟙 q) ⊗≫ 𝟙 (l ≫ 𝟙 p ≫ r)) := by
    simp only [bicategoricalIsoComp, BicategoricalCoherence.iso, Iso.trans_hom, Iso.refl_hom,
      whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Category.id_comp, Category.comp_id,
      Category.assoc]
    apply Reads.of_eq
    case e => rfl
    case h =>
      repeat' first
        | with_reducible exact hε
        | with_reducible exact Reads.inv hu
        | with_reducible exact Reads.associator
        | with_reducible exact Reads.associator_inv
        | with_reducible exact Reads.leftUnitor
        | with_reducible exact Reads.leftUnitor_inv
        | with_reducible exact Reads.rightUnitor
        | with_reducible exact Reads.rightUnitor_inv
        | with_reducible exact Reads.id
        | with_reducible apply Reads.comp
        | with_reducible apply Reads.whiskerLeft
        | with_reducible apply Reads.whiskerRight
    case e' =>
      simp only [Iso.symm_inv]
      bicategory
  have hs : ∀ {a b c d : Q} {f f' : a ⟶ b} {g g' g'' : b ⟶ c} {h h' : c ⟶ d} (i : f ≅ f')
      (e : g ≅ g') (s : g' ≅ g'') (j : h ≅ h'), (readComp i (readComp (e ≪≫ s) j)).hom =
        (readComp i (readComp e j)).hom ≫ f' ◁ (s.hom ▷ h') :=
    fun i e s j => by
      simp [readComp, whisker_exchange, ← Bicategory.whiskerLeft_comp]
  unfold Reads at h ⊢
  rw [hs, h, Category.assoc]
  congr 1
  simp only [middleUnit, readDrop, Iso.trans_hom, whiskerLeftIso_hom]
  bicategory

end Plain

namespace OppEnd

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}
  {a b : LinearModuleEnd k A}

/-- **The hexagonator of the centre reads as a rebracketing.** -/
theorem reads_hexagonCell (h : BraidFamily (monoidal k A).toTensorAssociator a)
    (h₂ : BraidFamily (monoidal k A).toTensorAssociator b) (X : LinearModuleEnd k A) (m : M)
    {l : b.1.obj (X.1.obj m) ⟶ X.1.obj (b.1.obj m)}
    {r : a.1.obj (X.1.obj (b.1.obj m)) ⟶ X.1.obj (a.1.obj (b.1.obj m))}
    (el : (h₂ X).hom.trans.app m ≅ l) (er : (h X).hom.trans.app (b.1.obj m) ≅ r) :
    Reads (cellApp k A (hexagonCell h h₂ X).hom m)
      (readComp (readAssocInv k A a b X m) (readComp (readTensorFamily k A h h₂ X m ≪≫
        readComp (a.1.toPseudofunctor.map₂Iso el) er) (readAssocInv k A X a b m)))
      (readComp (readLeft k A a (h₂ X) m ≪≫ a.1.toPseudofunctor.map₂Iso el)
        (readComp (readAssocInv k A a X b m) (readRight k A (h X) b m ≪≫ er)))
      (middleUnit (a.1.map l) r) := by
  refine Reads.of_eq (core_hexagonPasting (readAssocInv k A a b X m) (readAssoc k A a b X m)
    (readLeft k A a (h₂ X) m ≪≫ a.1.toPseudofunctor.map₂Iso el) (readAssocInv k A a X b m)
    (readRight k A (h X) b m ≪≫ er) (readAssoc k A X a b m) (readAssocInv k A X a b m)
    (cellIso k A ((tensorAssociator k A).assocCounitIso a b X) m)
    (cellIso k A ((tensorAssociator k A).assocUnitIso X a b) m)
    (reads_assocCounitIso k A a b X m) (reads_assocUnitIso k A X a b m)
    (core_readDrop (readAssoc k A a b X m) (readLeft k A a (h₂ X) m)
      (a.1.toPseudofunctor.map₂Iso el) (readAssocInv k A a X b m) (readRight k A (h X) b m) er
      (readAssoc k A X a b m)).symm) ?_ rfl
  rfl

end OppEnd

end FarTopology.Fusion

end
