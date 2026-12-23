/-
Simplices of nerves under pseudofunctors.
-/
import Canon.Lemmas.StatementNotions.Tricategory.BicategoryNerve

/-!
# Simplices of nerves under pseudofunctors

* `StatementNotions.NerveSimplex.image Φ x`: the values of a pseudofunctor `Φ` on a simplex `x`.
-/

universe w v u w' v' u'

noncomputable section

open CategoryTheory Bicategory

namespace StatementNotions

variable {A : Type u} [Bicategory.{w, v} A] {B : Type u'} [Bicategory.{w', v'} B] (Φ : A ⥤ᵖ B)

namespace NerveSimplex

variable {n : ℕ} {v : Fin (n + 1) → A} (x : NerveSimplex v) {y : NerveSimplex v}
  {i j k l : Fin (n + 1)}

/-- The value of an identity is an identity. -/
def valueId (i : Fin (n + 1)) : 𝟙 (Φ.obj (v i)) ≅ Φ.map (x.map (le_refl i)) :=
  (Φ.map₂Iso (x.mapId i) ≪≫ Φ.mapId (v i)).symm

/-- The value of a composite is the composite of the values. -/
def valueComp (ij : i ≤ j) (jk : j ≤ k) :
    Φ.map (x.map ij) ≫ Φ.map (x.map jk) ≅ Φ.map (x.map (ij.trans jk)) :=
  (Φ.mapComp _ _).symm ≪≫ Φ.map₂Iso (x.mapComp ij jk)

variable {x}

theorem valueId_naturality (f : x ⟶ y) (i : Fin (n + 1)) :
    𝟙 _ ≫ (y.valueId Φ i).hom = (x.valueId Φ i).hom ≫ Φ.map₂ (f.app (le_refl i)) := by
  rw [← Iso.inv_comp_eq]
  simp [valueId, ← f.mapId i]

theorem valueComp_naturality (f : x ⟶ y) (ij : i ≤ j) (jk : j ≤ k) :
    (Φ.map₂ (f.app ij) ▷ Φ.map (x.map jk) ≫ Φ.map (y.map ij) ◁ Φ.map₂ (f.app jk)) ≫
        (y.valueComp Φ ij jk).hom =
      (x.valueComp Φ ij jk).hom ≫ Φ.map₂ (f.app (ij.trans jk)) := by
  simp only [valueComp, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Category.assoc,
    ← Φ.map₂_comp, f.mapComp]
  simp

variable (x)

theorem valueComp_assoc (ij : i ≤ j) (jk : j ≤ k) (kl : k ≤ l) :
    (α_ (Φ.map (x.map ij)) (Φ.map (x.map jk)) (Φ.map (x.map kl))).hom ≫
        (𝟙 _ ▷ _ ≫ Φ.map (x.map ij) ◁ (x.valueComp Φ jk kl).hom) ≫
          (x.valueComp Φ ij (jk.trans kl)).hom =
      ((x.valueComp Φ ij jk).hom ▷ Φ.map (x.map kl) ≫ _ ◁ 𝟙 _) ≫
        (x.valueComp Φ (ij.trans jk) kl).hom := by
  have h := congrArg Φ.map₂ (x.assoc ij jk kl)
  simp only [PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_associator,
    Pseudofunctor.map₂_whisker_left, Category.assoc, Iso.inv_hom_id_assoc,
    Pseudofunctor.map₂_whisker_right, Iso.cancel_iso_hom_left] at h
  simp [valueComp, ← h]

theorem valueId_comp (ij : i ≤ j) :
    ((x.valueId Φ i).hom ▷ Φ.map (x.map ij) ≫ _ ◁ 𝟙 _) ≫ (x.valueComp Φ (le_refl i) ij).hom =
      (λ_ (Φ.map (x.map ij))).hom := by
  have h : (x.valueComp Φ (le_refl i) ij).hom =
      (x.valueId Φ i).inv ▷ Φ.map (x.map ij) ≫ (λ_ (Φ.map (x.map ij))).hom := by
    simp [valueComp, valueId, x.id_comp]
  simp [h]

theorem comp_valueId (ij : i ≤ j) :
    (𝟙 _ ▷ _ ≫ Φ.map (x.map ij) ◁ (x.valueId Φ j).hom) ≫ (x.valueComp Φ ij (le_refl j)).hom =
      (ρ_ (Φ.map (x.map ij))).hom := by
  have h : (x.valueComp Φ ij (le_refl j)).hom =
      Φ.map (x.map ij) ◁ (x.valueId Φ j).inv ≫ (ρ_ (Φ.map (x.map ij))).hom := by
    simp [valueComp, valueId, x.comp_id]
  simp [h]

/-- The values of a pseudofunctor on a simplex. -/
def image : NerveSimplex (Φ.obj ∘ v) where
  map ij := Φ.map (x.map ij)
  mapId i := (x.valueId Φ i).symm
  mapComp ij jk := x.valueComp Φ ij jk
  assoc ij jk kl := by simpa using x.valueComp_assoc Φ ij jk kl
  id_comp ij := by simp [valueComp, valueId, x.id_comp]
  comp_id ij := by simp [valueComp, valueId, x.comp_id]

end NerveSimplex

end StatementNotions
