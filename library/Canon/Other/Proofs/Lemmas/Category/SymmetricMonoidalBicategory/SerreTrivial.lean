import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory.SerreComparison
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.ClassCategory
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.TensorAdjunction

/-!
# Trivial Serre automorphisms

The Serre automorphism is trivial exactly when the right adjoint of the evaluation is the
coevaluation with its ends exchanged. In that case the same 1-morphism is left adjoint to the
evaluation as soon as there is a left adjoint at all.
-/

namespace Canon

open CategoryTheory

universe w v u

section Symmetric

open MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

/-- In a symmetric monoidal category the composite defining the Serre automorphism is the zigzag
of the turned evaluation. -/
theorem serre_eq_turnedEv {X D : C} (e : X ⊗ D ⟶ 𝟙_ C) (R : 𝟙_ C ⟶ X ⊗ D) :
    (ρ_ X).inv ≫ X ◁ R ≫ (α_ X X D).inv ≫ (β_ X X).hom ▷ D ≫ (α_ X X D).hom ≫ X ◁ e ≫
        (ρ_ X).hom =
      (λ_ X).inv ≫ R ▷ X ≫ (α_ X D X).hom ≫ X ◁ ((β_ D X).hom ≫ e) ≫ (ρ_ X).hom := by
  have h : R ▷ X = (β_ (𝟙_ C) X).hom ≫ X ◁ R ≫ (β_ X (X ⊗ D)).hom := by
    rw [← BraidedCategory.braiding_naturality_left_assoc, SymmetricCategory.symmetry,
      Category.comp_id]
  rw [h]
  simp only [BraidedCategory.braiding_tensor_right_hom, braiding_tensorUnit_left,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc X (β_ X D).hom, SymmetricCategory.symmetry,
    MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- In a symmetric monoidal category the composite defining the Serre automorphism is the zigzag
of the turned right adjoint. -/
theorem serre_eq_turnedCoev {X D : C} (e : X ⊗ D ⟶ 𝟙_ C) (R : 𝟙_ C ⟶ X ⊗ D) :
    (ρ_ X).inv ≫ X ◁ R ≫ (α_ X X D).inv ≫ (β_ X X).hom ▷ D ≫ (α_ X X D).hom ≫ X ◁ e ≫
        (ρ_ X).hom =
      (ρ_ X).inv ≫ X ◁ (R ≫ (β_ X D).hom) ≫ (α_ X D X).inv ≫ e ▷ X ≫ (λ_ X).hom := by
  have h : e ▷ X = (β_ (X ⊗ D) X).hom ≫ X ◁ e ≫ (β_ X (𝟙_ C)).hom := by
    rw [← BraidedCategory.braiding_naturality_left_assoc, SymmetricCategory.symmetry,
      Category.comp_id]
  rw [h]
  simp only [BraidedCategory.braiding_tensor_left_hom, braiding_tensorUnit_right,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
    Category.comp_id]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc X (β_ X D).hom, SymmetricCategory.symmetry,
    MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- Turning both arrows of a pairing exchanges its two zigzags. -/
theorem zigzag_turn {a b : C} (e : a ⊗ b ⟶ 𝟙_ C) (c : 𝟙_ C ⟶ b ⊗ a) :
    (λ_ a).inv ≫ (c ≫ (β_ b a).hom) ▷ a ≫ (α_ a b a).hom ≫ a ◁ ((β_ b a).hom ≫ e) ≫ (ρ_ a).hom =
      (ρ_ a).inv ≫ a ◁ c ≫ (α_ a b a).inv ≫ e ▷ a ≫ (λ_ a).hom := by
  rw [← serre_eq_turnedEv, serre_eq_turnedCoev, Category.assoc, SymmetricCategory.symmetry,
    Category.comp_id]

omit [SymmetricCategory C] in
/-- A coevaluation satisfying one zigzag equation equals one satisfying the other. -/
theorem coev_unique {a b : C} (e : a ⊗ b ⟶ 𝟙_ C) (c c' : 𝟙_ C ⟶ b ⊗ a)
    (h : (λ_ b).inv ≫ c ▷ b ≫ (α_ b a b).hom ≫ b ◁ e ≫ (ρ_ b).hom = 𝟙 b)
    (h' : (ρ_ a).inv ≫ a ◁ c' ≫ (α_ a b a).inv ≫ e ▷ a ≫ (λ_ a).hom = 𝟙 a) : c' = c := by
  calc c' = c' ≫ ((λ_ b).inv ≫ c ▷ b ≫ (α_ b a b).hom ≫ b ◁ e ≫ (ρ_ b).hom) ▷ a := by
        rw [h, id_whiskerRight, Category.comp_id]
    _ = 𝟙 _ ⊗≫ ((𝟙_ C) ◁ c' ≫ c ▷ (b ⊗ a)) ⊗≫ b ◁ e ▷ a ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (c ▷ (𝟙_ C) ≫ (b ⊗ a) ◁ c') ⊗≫ b ◁ e ▷ a ⊗≫ 𝟙 _ := by rw [whisker_exchange]
    _ = c ≫ b ◁ ((ρ_ a).inv ≫ a ◁ c' ≫ (α_ a b a).inv ≫ e ▷ a ≫ (λ_ a).hom) := by monoidal
    _ = c := by rw [h', MonoidalCategory.whiskerLeft_id, Category.comp_id]

end Symmetric

open SymmetricMonoidalBicategoryData ClassCategory MonoidalCategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {X : B}

/-- If the Serre automorphism is trivial, the right adjoint of the evaluation is the turned
coevaluation. -/
theorem SerreData.nonempty_evRight_iso (d : SerreData X) (t : serreAutomorphism d ≅ 𝟙 X) :
    Nonempty (d.evRight ≅ d.coev ≫ braiding d.dual X) := by
  obtain ⟨z'⟩ := d.zigzag'
  let x : ClassCategory B := ⟨X⟩
  let y : ClassCategory B := ⟨d.dual⟩
  have ht : (ρ_ x).inv ≫ x ◁ cls d.evRight ≫ (α_ x x y).inv ≫ (β_ x x).hom ▷ y ≫ (α_ x x y).hom ≫
      x ◁ cls d.ev ≫ (ρ_ x).hom = 𝟙 x := cls_eq t
  have ht' := (serre_eq_turnedCoev (X := x) (D := y) (cls d.ev) (cls d.evRight)).symm.trans ht
  have h : cls d.evRight ≫ (β_ x y).hom = cls d.coev :=
    coev_unique (a := x) (b := y) (cls d.ev) (cls d.coev) _ (cls_eq z') ht'
  have h' : cls d.evRight = cls d.coev ≫ (β_ y x).hom := by
    rw [← h, Category.assoc, SymmetricCategory.symmetry]
    exact (Category.comp_id _).symm
  exact nonempty_iso h'

open scoped Bicategory in
/-- If the turned coevaluation is right adjoint to the evaluation, every left adjoint of the
evaluation is isomorphic to it. -/
theorem DualData.nonempty_leftAdjoint_iso (d : DualData X)
    (adj : d.ev ⊣ d.coev ≫ braiding d.dual X)
    {L : unit ⟶ tensorObj X d.dual} (adjL : L ⊣ d.ev) :
    Nonempty (L ≅ d.coev ≫ braiding d.dual X) := by
  obtain ⟨z⟩ := d.zigzag
  obtain ⟨z'⟩ := d.zigzag'
  let c := d.coev ≫ braiding d.dual X
  let i : c ≫ braiding X d.dual ≅ d.coev :=
    Bicategory.associator _ _ _ ≪≫
      Bicategory.whiskerLeftIso _ (syllepsis d.dual X).symm ≪≫ Bicategory.rightUnitor _
  let adjc : braiding d.dual X ≫ d.ev ⊣ d.coev :=
    BicatAdjunction.ofIsoRight ((BicatAdjunction.braiding d.dual X).comp adj) i
  let adjz :=
    (Equivalence.invAdjunction (SymmetricMonoidalBicategoryData.leftUnitor X)).comp
      ((BicatAdjunction.tensor adjL (Bicategory.Adjunction.id X)).comp
        ((Equivalence.homAdjunction (SymmetricMonoidalBicategoryData.associator X d.dual X)).comp
          ((BicatAdjunction.tensor (Bicategory.Adjunction.id X) adjc).comp
            (Equivalence.invAdjunction (SymmetricMonoidalBicategoryData.rightUnitor X)))))
  let j := BicatAdjunction.leftAdjointIso
    (BicatAdjunction.ofIsoRight adjz (Iso.refl _ ≪⊗≫ z)) (Bicategory.Adjunction.id X)
  let x : ClassCategory B := ⟨X⟩
  let y : ClassCategory B := ⟨d.dual⟩
  have hL : (λ_ x).inv ≫ cls L ▷ x ≫ (α_ x y x).hom ≫ x ◁ ((β_ y x).hom ≫ cls d.ev) ≫ (ρ_ x).hom =
      𝟙 x := cls_eq j
  have hT : (ρ_ y).inv ≫ y ◁ cls c ≫ (α_ y x y).inv ≫ ((β_ y x).hom ≫ cls d.ev) ▷ y ≫ (λ_ y).hom =
      𝟙 y := by
    refine (zigzag_turn (a := y) (b := x) ((β_ y x).hom ≫ cls d.ev) (cls c)).symm.trans ?_
    have e₁ : cls c ≫ (β_ x y).hom = cls d.coev := cls_eq i
    rw [e₁, SymmetricCategory.symmetry_assoc]
    exact cls_eq z'
  exact nonempty_iso
      (coev_unique (a := y) (b := x) ((β_ y x).hom ≫ cls d.ev) (cls L) (cls c) hL hT).symm

open scoped Bicategory in
/-- If the turned coevaluation is right adjoint to the evaluation, the Serre automorphism is
trivial. -/
theorem DualData.nonempty_serreAutomorphism_iso (d : DualData X)
    (adj : d.ev ⊣ d.coev ≫ braiding d.dual X) :
    Nonempty (serreAutomorphism { toDualData := d, evRight := _, adj := adj } ≅ 𝟙 X) := by
  obtain ⟨z⟩ := d.zigzag
  let x : ClassCategory B := ⟨X⟩
  let y : ClassCategory B := ⟨d.dual⟩
  have e₁ : (cls d.coev ≫ (β_ y x).hom) ≫ (β_ x y).hom = cls d.coev := by
    rw [Category.assoc, SymmetricCategory.symmetry]
    exact Category.comp_id _
  refine nonempty_iso ((serre_eq_turnedCoev (X := x) (D := y) (cls d.ev)
    (cls d.coev ≫ (β_ y x).hom)).trans ?_)
  rw [e₁]
  exact cls_eq z

end Canon
