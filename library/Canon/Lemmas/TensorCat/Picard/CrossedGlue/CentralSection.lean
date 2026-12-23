/-
The section of the relative centre given by a central structure.
-/
import Canon.Lemmas.TensorCat.GCentre.CrossingExists
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.Data

/-!
# The section of a central structure

A central structure on an extension `E` sends an object to itself with its half-braiding, a
monoidal fully faithful functor into the centre of `E` relative to the trivial component. The
crossings of these objects have again the half-braidings of the central structure.

* `TensorCat.GradedExtension.CentralStructure.toGCentre`: the functor.
* `TensorCat.GradedExtension.CentralStructure.β_crossing_pt`: the crossed objects lie in its image.
* `TensorCat.GradedExtension.CentralStructure.crossingPtIso`: as an isomorphism.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w t

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} [BraidedCategory C.carrier]
  {G : Type t} [Group G] {E : GradedExtension C G}

namespace GradedExtension.CentralStructure

variable (κ : E.CentralStructure)

/-- An object with its half-braiding. -/
def toGCentreObj (X : E.total.carrier) : E.grading.GCentre :=
  ⟨X, κ.σ X⟩

/-- The half-braiding of the unit object is the unit constraint. -/
theorem σ_unit (U : E.total.carrier) (hU : E.grading.component 1 U) :
    ((κ.σ (𝟙_ E.total.carrier)).β U hU).hom = (λ_ U).hom ≫ (ρ_ U).inv := by
  set b := (κ.σ (𝟙_ E.total.carrier)).β U hU
  have n := κ.naturality (λ_ (𝟙_ E.total.carrier)).hom U hU
  rw [κ.tensor] at n
  -- `b` is idempotent up to the unit constraints, so it is the unit constraint
  have e : b.hom ≫ (ρ_ U).hom = (λ_ U).hom := by
    rw [← whiskerLeft_iff, ← cancel_epi (α_ (𝟙_ _) (𝟙_ _) U).hom, ← cancel_mono b.hom]
    calc ((α_ (𝟙_ _) (𝟙_ _) U).hom ≫ 𝟙_ _ ◁ (b.hom ≫ (ρ_ U).hom)) ≫ b.hom
        = ((α_ (𝟙_ _) (𝟙_ _) U).hom ≫ 𝟙_ _ ◁ b.hom ≫ (α_ (𝟙_ _) U (𝟙_ _)).inv ≫
            b.hom ▷ 𝟙_ _ ≫ (α_ U (𝟙_ _) (𝟙_ _)).hom) ≫ U ◁ (λ_ (𝟙_ E.total.carrier)).hom := by
          rw [MonoidalCategory.whiskerRight_id]; monoidal
      _ = _ := by rw [← n]; monoidal
  rw [← e]
  simp

/-- Objects with their half-braidings, functorially. -/
def toGCentre : E.total.carrier ⥤ E.grading.GCentre where
  obj := κ.toGCentreObj
  map f := ⟨f, fun U hU => κ.naturality f U hU⟩
  map_id _ := Grading.GCentre.hom_ext rfl
  map_comp _ _ := Grading.GCentre.hom_ext rfl

@[simp]
theorem toGCentre_map_f {X Y : E.total.carrier} (f : X ⟶ Y) : (κ.toGCentre.map f).f = f :=
  rfl

@[simp]
theorem toGCentre_obj_fst (X : E.total.carrier) : (κ.toGCentre.obj X).1 = X :=
  rfl

/-- The half-braiding of a tensor product is that of the product in the centre. -/
def toGCentreμIso (X Y : E.total.carrier) :
    κ.toGCentre.obj X ⊗ κ.toGCentre.obj Y ≅ κ.toGCentre.obj (X ⊗ Y) :=
  RelativeCenter.isoMk (Iso.refl (X ⊗ Y)) fun U hU => by
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (MonoidalCategory.whiskerLeft_id U (X ⊗ Y)).symm)
    simp only [Iso.refl_hom]
    refine ((congrArg (· ≫ _) (id_whiskerRight (X ⊗ Y) U)).trans (Category.id_comp _)).trans ?_
    refine Eq.trans ?_ (Category.comp_id _).symm
    exact κ.tensor X Y U hU

/-- The unit is carried to the unit. -/
def toGCentreεIso : 𝟙_ E.grading.GCentre ≅ κ.toGCentre.obj (𝟙_ E.total.carrier) :=
  RelativeCenter.isoMk (Iso.refl (𝟙_ E.total.carrier)) fun U hU => by
    refine Eq.trans ?_ (congrArg (_ ≫ ·)
      (MonoidalCategory.whiskerLeft_id U (𝟙_ E.total.carrier)).symm)
    simp only [Iso.refl_hom]
    refine ((congrArg (· ≫ _) (id_whiskerRight (𝟙_ E.total.carrier) U)).trans
      (Category.id_comp _)).trans ?_
    refine Eq.trans ?_ (Category.comp_id _).symm
    exact κ.σ_unit U hU

/-- The section is monoidal, with identities as structure maps. -/
instance toGCentreMonoidal : κ.toGCentre.Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := κ.toGCentreεIso
      μIso := κ.toGCentreμIso
      μIso_hom_natural_left := fun f X' => Grading.GCentre.hom_ext
        ((Category.comp_id _).trans (Category.id_comp _).symm)
      μIso_hom_natural_right := fun X' f => Grading.GCentre.hom_ext
        ((Category.comp_id _).trans (Category.id_comp _).symm)
      associativity := fun X Y Z => Grading.GCentre.hom_ext (by
        change 𝟙 (X ⊗ Y) ▷ Z ≫ 𝟙 _ ≫ (α_ X Y Z).hom =
          (α_ X Y Z).hom ≫ X ◁ 𝟙 (Y ⊗ Z) ≫ 𝟙 _
        simp)
      left_unitality := fun X => Grading.GCentre.hom_ext (by
        change (λ_ X).hom = 𝟙 (𝟙_ _) ▷ X ≫ 𝟙 _ ≫ (λ_ X).hom
        simp)
      right_unitality := fun X => Grading.GCentre.hom_ext (by
        change (ρ_ X).hom = X ◁ 𝟙 (𝟙_ _) ≫ 𝟙 _ ≫ (ρ_ X).hom
        simp) }

@[simp]
theorem toGCentre_μ_f (X Y : E.total.carrier) :
    (Functor.LaxMonoidal.μ κ.toGCentre X Y).f = 𝟙 (X ⊗ Y) :=
  rfl

@[simp]
theorem toGCentre_δ_f (X Y : E.total.carrier) :
    (Functor.OplaxMonoidal.δ κ.toGCentre X Y).f = 𝟙 (X ⊗ Y) :=
  rfl

/-- **The crossed object of an object with its half-braiding has again the half-braiding of the
central structure.** -/
theorem β_crossing_pt {g : G} (a : Grading.Anchor k E.grading g) {X : E.total.carrier}
    (c : Grading.Crossing E.grading g (κ.toGCentre.obj X)) (U : E.total.carrier)
    (hU : E.grading.component 1 U) :
    (c.pt.2.β U hU).hom = ((κ.σ c.pt.1).β U hU).hom := by
  have hUW : E.grading.component g (U ⊗ a.V) := by simpa using E.grading.tensor_mem hU a.mem
  have hWU : E.grading.component g (a.V ⊗ U) := by simpa using E.grading.tensor_mem a.mem hU
  suffices h : ((κ.σ c.pt.1).β U hU).inv = (c.pt.2.β U hU).inv from
    congrArg Iso.hom (Iso.ext_inv h.symm)
  refine a.eq_of_whiskerRight ?_
  -- naturality of the crossing at the half-braiding of the anchor
  have h₁ := c.natural hWU hUW ((κ.σ a.V).β U hU).hom
  rw [c.tensor_left U a.V hU a.mem hUW, c.tensor_right a.V U a.mem hU hWU] at h₁
  -- naturality of the central structure at the crossing
  have h₂ := κ.naturality (c.e a.V a.mem).hom U hU
  rw [κ.tensor, κ.tensor] at h₂
  set e : a.V ⊗ X ≅ c.pt.1 ⊗ a.V := c.e a.V a.mem
  dsimp only [toGCentre_obj_fst] at h₁ h₂
  simp only [Category.assoc] at h₂
  have h₂' : e.hom ▷ U = (α_ a.V X U).hom ≫ a.V ◁ ((κ.σ X).β U hU).hom ≫ (α_ a.V U X).inv ≫
      ((κ.σ a.V).β U hU).hom ▷ X ≫ (α_ U a.V X).hom ≫ U ◁ e.hom ≫ (α_ U c.pt.1 a.V).inv ≫
      ((κ.σ c.pt.1).β U hU).inv ▷ a.V ≫ (α_ c.pt.1 U a.V).hom ≫
        c.pt.1 ◁ ((κ.σ a.V).β U hU).inv ≫ (α_ c.pt.1 a.V U).inv := by
    rw [← reassoc_of% h₂]
    simp
  have hσ : ((κ.toGCentre.obj X).2.β U hU) = (κ.σ X).β U hU := rfl
  rw [h₂', hσ] at h₁
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc,
    whiskerLeft_inv_hom_assoc, ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id,
    MonoidalCategory.whiskerLeft_id, Category.comp_id] at h₁
  simp only [cancel_epi] at h₁
  exact ((cancel_mono (α_ c.pt.1 U a.V).hom).1 h₁).symm

/-- A crossed object as the image of its underlying object. -/
def crossingPtIso {g : G} (a : Grading.Anchor k E.grading g) {X : E.total.carrier}
    (c : Grading.Crossing E.grading g (κ.toGCentre.obj X)) :
    κ.toGCentre.obj c.pt.1 ≅ c.pt :=
  RelativeCenter.isoMk (Iso.refl c.pt.1) fun U hU => by
    simp only [Iso.refl_hom]
    refine ((congrArg (· ≫ _) (id_whiskerRight c.pt.1 U)).trans (Category.id_comp _)).trans ?_
    refine Eq.trans ?_ ((congrArg (_ ≫ ·) (MonoidalCategory.whiskerLeft_id U c.pt.1)).trans
      (Category.comp_id _)).symm
    exact κ.β_crossing_pt a c U hU

@[simp]
theorem crossingPtIso_hom_f {g : G} (a : Grading.Anchor k E.grading g) {X : E.total.carrier}
    (c : Grading.Crossing E.grading g (κ.toGCentre.obj X)) :
    (κ.crossingPtIso a c).hom.f = 𝟙 c.pt.1 :=
  rfl

@[simp]
theorem crossingPtIso_inv_f {g : G} (a : Grading.Anchor k E.grading g) {X : E.total.carrier}
    (c : Grading.Crossing E.grading g (κ.toGCentre.obj X)) :
    (κ.crossingPtIso a c).inv.f = 𝟙 c.pt.1 :=
  rfl

end GradedExtension.CentralStructure

end TensorCat

end
