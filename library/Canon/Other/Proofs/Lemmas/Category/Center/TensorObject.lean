/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/CategoryTheory/Monoidal/Braided/Basic.lean
  Copyright (c) 2020 Kim Morrison. Authors: Kim Morrison
-/
import Canon.Other.Proofs.Category.Center.Dual
import Canon.Other.Proofs.Category.MiddleBalance

/-!
# The tensor product of a central object and an object

For a monoidal category `C`, the tensor product is a monoidal functor from pairs of an object of
the Drinfeld centre and an object of `C`, in either order: the half-braiding of the central object
interchanges the middle factors. Its restrictions to the two factors are the forgetful functor and
the identity.
-/

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Prod

namespace Canon

universe v u v' u'

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section

variable (C' : Type u') [Category.{v'} C'] [MonoidalCategory C'] (D : Type u) [Category.{v} D]
  [MonoidalCategory D]

omit [MonoidalCategory C'] in
/-- The constant functor at the unit has the unit as value. -/
theorem constUnit_obj (X : C') : (constUnit C' D).obj X = 𝟙_ D :=
  rfl

omit [MonoidalCategory C'] in
/-- The constant functor at the unit sends morphisms to the identity. -/
theorem constUnit_map {X Y : C'} (f : X ⟶ Y) : (constUnit C' D).map f = 𝟙 (𝟙_ D) :=
  rfl

/-- The unit comparison of the constant functor at the unit is the identity. -/
theorem constUnit_ε : ε (constUnit C' D) = 𝟙 (𝟙_ D) :=
  rfl

/-- The tensor comparison of the constant functor at the unit is the unitor. -/
theorem constUnit_μ (X Y : C') : μ (constUnit C' D) X Y = (λ_ (𝟙_ D)).hom :=
  rfl

end

/-- The exchange of the middle factors of four by an isomorphism. -/
def middleInterchange (X : C) {a Y : C} (σ : a ⊗ Y ≅ Y ⊗ a) (b : C) :
    (X ⊗ a) ⊗ Y ⊗ b ≅ (X ⊗ Y) ⊗ a ⊗ b :=
  α_ _ _ _ ≪≫ whiskerLeftIso X ((α_ _ _ _).symm ≪≫ whiskerRightIso σ b ≪≫ α_ _ _ _) ≪≫
    (α_ _ _ _).symm

/-- The exchange of middle factors is natural where the two isomorphisms correspond. -/
theorem middleInterchange_natural {X X' a a' Y Y' b b' : C} (f : X ⟶ X') (g : a ⟶ a')
    (h : Y ⟶ Y') (j : b ⟶ b') (σ : a ⊗ Y ≅ Y ⊗ a) (σ' : a' ⊗ Y' ≅ Y' ⊗ a')
    (e : (g ⊗ₘ h) ≫ σ'.hom = σ.hom ≫ (h ⊗ₘ g)) :
    ((f ⊗ₘ g) ⊗ₘ (h ⊗ₘ j)) ≫ (middleInterchange X' σ' b').hom =
      (middleInterchange X σ b).hom ≫ ((f ⊗ₘ h) ⊗ₘ (g ⊗ₘ j)) := by
  have e' : (g ⊗ₘ h ⊗ₘ j) ≫ (α_ a' Y' b').inv ≫ σ'.hom ▷ b' ≫ (α_ Y' a' b').hom =
      ((α_ a Y b).inv ≫ σ.hom ▷ b ≫ (α_ Y a b).hom) ≫ (h ⊗ₘ g ⊗ₘ j) := by
    simp only [← tensorHom_id, Category.assoc, associator_inv_naturality_assoc,
      tensorHom_comp_tensorHom_assoc, e, Category.comp_id]
    rw [← associator_naturality, tensorHom_comp_tensorHom_assoc, Category.id_comp]
  simp only [middleInterchange, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.assoc, associator_naturality_assoc]
  rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, e', Category.comp_id,
    ← associator_inv_naturality, tensorHom_comp_tensorHom_assoc, Category.id_comp]

/-- The exchanges of middle factors are associative when the exchanges with tensor products are
composed of those with the factors. -/
theorem middleInterchange_associativity (X : C) {a b Y Z : C} (c : C) (σ₁ : a ⊗ Y ≅ Y ⊗ a)
    (σ₂ : b ⊗ Z ≅ Z ⊗ b) (σ₃ : a ⊗ Z ≅ Z ⊗ a) (s₁ : (a ⊗ b) ⊗ Z ≅ Z ⊗ a ⊗ b)
    (s₂ : a ⊗ Y ⊗ Z ≅ (Y ⊗ Z) ⊗ a)
    (h₁ : s₁.hom = (α_ a b Z).hom ≫ a ◁ σ₂.hom ≫ (α_ a Z b).inv ≫ σ₃.hom ▷ b ≫ (α_ Z a b).hom)
    (h₂ : s₂.hom = (α_ a Y Z).inv ≫ σ₁.hom ▷ Z ≫ (α_ Y a Z).hom ≫ Y ◁ σ₃.hom ≫ (α_ Y Z a).inv) :
    (middleInterchange X σ₁ b).hom ▷ (Z ⊗ c) ≫ (middleInterchange (X ⊗ Y) s₁ c).hom ≫
        ((α_ X Y Z).hom ⊗ₘ (α_ a b c).hom) =
      (α_ (X ⊗ a) (Y ⊗ b) (Z ⊗ c)).hom ≫ (X ⊗ a) ◁ (middleInterchange Y σ₂ c).hom ≫
        (middleInterchange X s₂ (b ⊗ c)).hom := by
  calc _ = 𝟙 _ ⊗≫ X ◁ (σ₁.hom ▷ (b ⊗ Z) ≫ (Y ⊗ a) ◁ σ₂.hom) ▷ c ⊗≫
        X ◁ Y ◁ σ₃.hom ▷ (b ⊗ c) ⊗≫ 𝟙 _ := by
        simp only [middleInterchange, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
          whiskerRightIso_hom, h₁]
        monoidal
    _ = _ := by
        rw [← whisker_exchange]
        simp only [middleInterchange, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
          whiskerRightIso_hom, h₂]
        monoidal

/-- The exchange of a unit in the middle is coherence, on the left. -/
theorem middleInterchange_left_unitality {Y : C} (σ : 𝟙_ C ⊗ Y ≅ Y ⊗ 𝟙_ C) (b : C)
    (e : σ.hom = (λ_ Y).hom ≫ (ρ_ Y).inv) :
    (λ_ (Y ⊗ b)).hom = (λ_ (𝟙_ C)).inv ▷ (Y ⊗ b) ≫ (middleInterchange (𝟙_ C) σ b).hom ≫
      ((λ_ Y).hom ⊗ₘ (λ_ b).hom) := by
  simp only [middleInterchange, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, e]
  monoidal

/-- The exchange of a unit in the middle is coherence, on the right. -/
theorem middleInterchange_right_unitality (X : C) {a : C} (σ : a ⊗ 𝟙_ C ≅ 𝟙_ C ⊗ a)
    (e : σ.hom = (ρ_ a).hom ≫ (λ_ a).inv) :
    (ρ_ (X ⊗ a)).hom = (X ⊗ a) ◁ (λ_ (𝟙_ C)).inv ≫ (middleInterchange X σ (𝟙_ C)).hom ≫
      ((ρ_ X).hom ⊗ₘ (ρ_ a).hom) := by
  simp only [middleInterchange, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, e]
  monoidal

namespace DrinfeldCenter

/-- The tensor comparison of the forgetful functor is the identity. -/
theorem forget_μ (Z Z' : DrinfeldCenter C) : μ (forget C) Z Z' = 𝟙 (Z.1 ⊗ Z'.1) :=
  rfl

/-- The inverse half-braiding is natural in the object crossed. -/
@[reassoc]
theorem β_inv_naturality (Z : DrinfeldCenter C) {U U' : C} (f : U ⟶ U') :
    f ▷ Z.1 ≫ (Z.2.β U').inv = (Z.2.β U).inv ≫ Z.1 ◁ f := by
  rw [Iso.comp_inv_eq, Category.assoc, Z.2.naturality, Iso.inv_hom_id_assoc]

/-- Morphisms of the centre commute with the inverse half-braidings. -/
@[reassoc]
theorem comm_inv {Z Z' : DrinfeldCenter C} (f : Z ⟶ Z') (U : C) :
    U ◁ f.f ≫ (Z'.2.β U).inv = (Z.2.β U).inv ≫ f.f ▷ U := by
  rw [Iso.comp_inv_eq, Category.assoc, f.comm, Iso.inv_hom_id_assoc]

/-- The inverse half-braiding at the unit is coherence. -/
theorem β_inv_unit (Z : DrinfeldCenter C) :
    (Z.2.β (𝟙_ C)).inv = (λ_ Z.1).hom ≫ (ρ_ Z.1).inv := by
  rw [← cancel_epi (Z.2.β (𝟙_ C)).hom, Iso.hom_inv_id, halfBraiding_unit Z.2]
  simp

/-- The inverse half-braiding at a tensor product crosses the last factor first. -/
theorem β_inv_tensor (Z : DrinfeldCenter C) (U U' : C) :
    (Z.2.β (U ⊗ U')).inv = (α_ U U' Z.1).hom ≫ U ◁ (Z.2.β U').inv ≫ (α_ U Z.1 U').inv ≫
      (Z.2.β U).inv ▷ U' ≫ (α_ Z.1 U U').hom := by
  rw [← cancel_epi (Z.2.β (U ⊗ U')).hom, Iso.hom_inv_id, Z.2.monoidal]
  simp

variable (C) in
/-- The tensor product of a central object with an object. -/
noncomputable def tensorLeftPair : DrinfeldCenter C × C ⥤ C :=
  (forget C).prod (𝟭 C) ⋙ tensor C

variable (C) in
/-- The tensor product of an object with a central object. -/
noncomputable def tensorRightPair : C × DrinfeldCenter C ⥤ C :=
  (𝟭 C).prod (forget C) ⋙ tensor C

noncomputable instance : (tensorLeftPair C).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := (λ_ (𝟙_ C)).symm
      μIso := fun p q ↦ middleInterchange p.1.1 (q.1.2.β p.2).symm q.2
      μIso_hom_natural_left := fun {p p'} f q ↦ by
        change (f.1.f ⊗ₘ f.2) ▷ (q.1.1 ⊗ q.2) ≫ _ = _ ≫ (f.1.f ▷ q.1.1 ⊗ₘ f.2 ▷ q.2)
        simpa using middleInterchange_natural f.1.f f.2 (𝟙 q.1.1) (𝟙 q.2) (q.1.2.β p.2).symm
          (q.1.2.β p'.2).symm (by simpa using β_inv_naturality q.1 f.2)
      μIso_hom_natural_right := fun {q q'} p f ↦ by
        change (p.1.1 ⊗ p.2) ◁ (f.1.f ⊗ₘ f.2) ≫ _ = _ ≫ (p.1.1 ◁ f.1.f ⊗ₘ p.2 ◁ f.2)
        simpa using middleInterchange_natural (𝟙 p.1.1) (𝟙 p.2) f.1.f f.2 (q.1.2.β p.2).symm
          (q'.1.2.β p.2).symm (by simpa using comm_inv f.1 p.2)
      associativity := fun p q r ↦
        middleInterchange_associativity p.1.1 r.2 (q.1.2.β p.2).symm (r.1.2.β q.2).symm
          (r.1.2.β p.2).symm (r.1.2.β (p.2 ⊗ q.2)).symm ((q.1 ⊗ r.1).2.β p.2).symm
          (β_inv_tensor r.1 p.2 q.2) (by
            change ((q.1 ⊗ r.1).2.β p.2).inv = _
            simp only [tensor_β, Iso.trans_inv, whiskerLeftIso_inv, whiskerRightIso_inv,
              Iso.symm_inv, Iso.symm_hom, Category.assoc]
            rfl)
      left_unitality := fun p ↦
        middleInterchange_left_unitality (p.1.2.β (𝟙_ C)).symm p.2 (β_inv_unit p.1)
      right_unitality := fun p ↦
        middleInterchange_right_unitality p.1.1 ((𝟙_ (DrinfeldCenter C)).2.β p.2).symm (by
          change ((𝟙_ (DrinfeldCenter C)).2.β p.2).inv = _
          simp only [tensorUnit_β, Iso.trans_inv, Iso.symm_inv]
          rfl) }

noncomputable instance : (tensorRightPair C).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := (λ_ (𝟙_ C)).symm
      μIso := fun p q ↦ middleInterchange p.1 (p.2.2.β q.1) q.2.1
      μIso_hom_natural_left := fun {p p'} f q ↦ by
        change (f.1 ⊗ₘ f.2.f) ▷ (q.1 ⊗ q.2.1) ≫ _ = _ ≫ (f.1 ▷ q.1 ⊗ₘ f.2.f ▷ q.2.1)
        simpa using middleInterchange_natural f.1 f.2.f (𝟙 q.1) (𝟙 q.2.1) (p.2.2.β q.1)
          (p'.2.2.β q.1) (by simpa using f.2.comm q.1)
      μIso_hom_natural_right := fun {q q'} p f ↦ by
        change (p.1 ⊗ p.2.1) ◁ (f.1 ⊗ₘ f.2.f) ≫ _ = _ ≫ (p.1 ◁ f.1 ⊗ₘ p.2.1 ◁ f.2.f)
        simpa using middleInterchange_natural (𝟙 p.1) (𝟙 p.2.1) f.1 f.2.f (p.2.2.β q.1)
          (p.2.2.β q'.1) (by simp)
      associativity := fun p q r ↦
        middleInterchange_associativity p.1 r.2.1 (p.2.2.β q.1) (q.2.2.β r.1) (p.2.2.β r.1)
          ((p.2 ⊗ q.2).2.β r.1) (p.2.2.β (q.1 ⊗ r.1)) (by
            simp only [tensor_β, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
              Iso.symm_hom, tensor_fst])
          (p.2.2.monoidal q.1 r.1)
      left_unitality := fun p ↦
        middleInterchange_left_unitality ((𝟙_ (DrinfeldCenter C)).2.β p.1) p.2.1 (by
          simp only [tensorUnit_β, Iso.trans_hom, Iso.symm_hom, tensorUnit_fst])
      right_unitality := fun p ↦
        middleInterchange_right_unitality p.1 (p.2.2.β (𝟙_ C)) (halfBraiding_unit p.2.2) }

@[simp]
theorem tensorLeftPair_obj (p : DrinfeldCenter C × C) :
    (tensorLeftPair C).obj p = p.1.1 ⊗ p.2 :=
  rfl

@[simp]
theorem tensorLeftPair_map {p q : DrinfeldCenter C × C} (f : p ⟶ q) :
    (tensorLeftPair C).map f = f.1.f ⊗ₘ f.2 :=
  rfl

@[simp]
theorem tensorLeftPair_ε : ε (tensorLeftPair C) = (λ_ (𝟙_ C)).inv :=
  rfl

@[simp]
theorem tensorLeftPair_μ (p q : DrinfeldCenter C × C) :
    μ (tensorLeftPair C) p q = (middleInterchange p.1.1 (q.1.2.β p.2).symm q.2).hom :=
  rfl

@[simp]
theorem tensorLeftPair_δ (p q : DrinfeldCenter C × C) :
    δ (tensorLeftPair C) p q = (middleInterchange p.1.1 (q.1.2.β p.2).symm q.2).inv :=
  rfl

@[simp]
theorem tensorRightPair_obj (p : C × DrinfeldCenter C) :
    (tensorRightPair C).obj p = p.1 ⊗ p.2.1 :=
  rfl

@[simp]
theorem tensorRightPair_map {p q : C × DrinfeldCenter C} (f : p ⟶ q) :
    (tensorRightPair C).map f = f.1 ⊗ₘ f.2.f :=
  rfl

@[simp]
theorem tensorRightPair_ε : ε (tensorRightPair C) = (λ_ (𝟙_ C)).inv :=
  rfl

@[simp]
theorem tensorRightPair_μ (p q : C × DrinfeldCenter C) :
    μ (tensorRightPair C) p q = (middleInterchange p.1 (p.2.2.β q.1) q.2.1).hom :=
  rfl

@[simp]
theorem tensorRightPair_δ (p q : C × DrinfeldCenter C) :
    δ (tensorRightPair C) p q = (middleInterchange p.1 (p.2.2.β q.1) q.2.1).inv :=
  rfl

section

variable {X : Type u'} [Category.{v'} X] [MonoidalCategory X] (F : X ⥤ DrinfeldCenter C)

/-- The tensor product of the image of an object with an object. -/
noncomputable abbrev leftPair : X × C ⥤ C :=
  F.prod (𝟭 C) ⋙ tensorLeftPair C

/-- The tensor product of an object with the image of an object. -/
noncomputable abbrev rightPair : C × X ⥤ C :=
  (𝟭 C).prod F ⋙ tensorRightPair C

omit [MonoidalCategory X] in
/-- `leftPair` sends a pair of morphisms to their tensor product. -/
theorem leftPair_map {p q : X × C} (f : p ⟶ q) :
    (leftPair F).map f = (F.map f.1).f ⊗ₘ f.2 :=
  rfl

omit [MonoidalCategory X] in
/-- `rightPair` sends a pair of morphisms to their tensor product. -/
theorem rightPair_map {p q : C × X} (f : p ⟶ q) :
    (rightPair F).map f = f.1 ⊗ₘ (F.map f.2).f :=
  rfl

variable [F.Monoidal]

/-- The image of the unit, as an object of `C`, is the unit. -/
noncomputable def unitImageIso : 𝟙_ C ≅ (F.obj (𝟙_ X)).1 :=
  (forget C).mapIso (Functor.Monoidal.εIso F)

/-- The unit comparison of `leftPair`. -/
theorem leftPair_ε : ε (leftPair F) = (λ_ (𝟙_ C)).inv ≫ ((ε F).f ⊗ₘ 𝟙 (𝟙_ C)) :=
  rfl

/-- The tensor comparison of `leftPair`. -/
theorem leftPair_μ (p q : X × C) :
    μ (leftPair F) p q = (middleInterchange (F.obj p.1).1 ((F.obj q.1).2.β p.2).symm q.2).hom ≫
      ((μ F p.1 q.1).f ⊗ₘ 𝟙 (p.2 ⊗ q.2)) :=
  rfl

/-- The unit comparison of `rightPair`. -/
theorem rightPair_ε : ε (rightPair F) = (λ_ (𝟙_ C)).inv ≫ (𝟙 (𝟙_ C) ⊗ₘ (ε F).f) :=
  rfl

/-- The tensor comparison of `rightPair`. -/
theorem rightPair_μ (p q : C × X) :
    μ (rightPair F) p q = (middleInterchange p.1 ((F.obj p.2).2.β q.1) (F.obj q.2).1).hom ≫
      (𝟙 (p.1 ⊗ q.1) ⊗ₘ (μ F p.2 q.2).f) :=
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The restriction of `leftPair` to the second factor is the identity. -/
noncomputable def inclRightLeftPairIso : 𝟭 C ≅ inclRight X C ⋙ leftPair F :=
  NatIso.ofComponents (fun c ↦ (λ_ c).symm ≪≫ whiskerRightIso (unitImageIso F) c) fun f ↦ by
    change f ≫ (λ_ _).inv ≫ (ε F).f ▷ _ =
      ((λ_ _).inv ≫ (ε F).f ▷ _) ≫ ((F.map (𝟙 (𝟙_ X))).f ⊗ₘ f)
    simp only [CategoryTheory.Functor.map_id, id_f, id_tensorHom, Category.assoc]
    rw [leftUnitor_inv_naturality_assoc, whisker_exchange]

/-- The restriction of `leftPair` to the first factor is the functor. -/
noncomputable def inclLeftLeftPairIso : F ⋙ forget C ≅ inclLeft X C ⋙ leftPair F :=
  NatIso.ofComponents (fun x ↦ (ρ_ (F.obj x).1).symm) fun f ↦ by
    simp [constUnit_map, constUnit_obj]

set_option backward.isDefEq.respectTransparency false in
/-- The restriction of `rightPair` to the first factor is the identity. -/
noncomputable def inclLeftRightPairIso : 𝟭 C ≅ inclLeft C X ⋙ rightPair F :=
  NatIso.ofComponents (fun c ↦ (ρ_ c).symm ≪≫ whiskerLeftIso c (unitImageIso F)) fun f ↦ by
    change f ≫ (ρ_ _).inv ≫ _ ◁ (ε F).f =
      ((ρ_ _).inv ≫ _ ◁ (ε F).f) ≫ (f ⊗ₘ (F.map (𝟙 (𝟙_ X))).f)
    simp only [CategoryTheory.Functor.map_id, id_f, tensorHom_id, Category.assoc]
    rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange]

/-- The restriction of `rightPair` to the second factor is the functor. -/
noncomputable def inclRightRightPairIso : F ⋙ forget C ≅ inclRight C X ⋙ rightPair F :=
  NatIso.ofComponents (fun x ↦ (λ_ (F.obj x).1).symm) fun f ↦ by
    simp [constUnit_map, constUnit_obj]

/-- The components of the restriction of `leftPair` to the second factor. -/
theorem inclRightLeftPairIso_hom_app (c : C) :
    (inclRightLeftPairIso F).hom.app c = (λ_ c).inv ≫ (ε F).f ▷ c :=
  rfl

omit [MonoidalCategory X] [F.Monoidal] in
/-- The components of the restriction of `leftPair` to the first factor. -/
theorem inclLeftLeftPairIso_hom_app (x : X) :
    (inclLeftLeftPairIso F).hom.app x = (ρ_ (F.obj x).1).inv :=
  rfl

/-- The components of the restriction of `rightPair` to the first factor. -/
theorem inclLeftRightPairIso_hom_app (c : C) :
    (inclLeftRightPairIso F).hom.app c = (ρ_ c).inv ≫ c ◁ (ε F).f :=
  rfl

omit [MonoidalCategory X] [F.Monoidal] in
/-- The components of the restriction of `rightPair` to the second factor. -/
theorem inclRightRightPairIso_hom_app (x : X) :
    (inclRightRightPairIso F).hom.app x = (λ_ (F.obj x).1).inv :=
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The comparisons of `F` with the unit multiply to one comparison with the unit. -/
theorem ε_tensorHom_ε : ((ε F).f ⊗ₘ (ε F).f) ≫ (μ F (𝟙_ X) (𝟙_ X)).f ≫ (F.map (λ_ (𝟙_ X)).hom).f =
    (λ_ (𝟙_ C)).hom ≫ (ε F).f := by
  have h := congr(($(Functor.LaxMonoidal.left_unitality F (𝟙_ X))).f)
  simp only [comp_f, whiskerRight_f, leftUnitor_hom_f] at h
  rw [tensorHom_def', Category.assoc]
  erw [← h]
  exact leftUnitor_naturality _

set_option backward.isDefEq.respectTransparency false in
instance : NatTrans.IsMonoidal (inclRightLeftPairIso F).hom where
  unit := by
    rw [inclRightLeftPairIso_hom_app, Functor.LaxMonoidal.id_ε, Functor.LaxMonoidal.comp_ε,
      leftPair_ε, leftPair_map, Functor.prod'_ε_fst, Functor.prod'_ε_snd, constUnit_ε]
    change 𝟙 _ ≫ (λ_ (𝟙_ C)).inv ≫ (ε F).f ▷ 𝟙_ C =
      ((λ_ (𝟙_ C)).inv ≫ ((ε F).f ⊗ₘ 𝟙 (𝟙_ C))) ≫ ((F.map (𝟙 (𝟙_ X))).f ⊗ₘ 𝟙 (𝟙_ C))
    simp only [CategoryTheory.Functor.map_id, id_f, tensorHom_id, id_whiskerRight]
    monoidal
  tensor x y := by
    have h := middleInterchange_natural (ε F).f (𝟙 x) (ε F).f (𝟙 y)
      ((𝟙_ (DrinfeldCenter C)).2.β x).symm ((F.obj (𝟙_ X)).2.β x).symm (by
        rw [id_tensorHom, tensorHom_id]
        exact comm_inv (ε F) x)
    simp only [tensorHom_id, id_whiskerRight] at h
    rw [inclRightLeftPairIso_hom_app, inclRightLeftPairIso_hom_app, inclRightLeftPairIso_hom_app,
      Functor.LaxMonoidal.id_μ, Functor.LaxMonoidal.comp_μ, leftPair_μ, leftPair_map,
      Functor.prod'_μ_fst, Functor.prod'_μ_snd, constUnit_μ]
    change 𝟙 _ ≫ (λ_ (x ⊗ y)).inv ≫ (ε F).f ▷ (x ⊗ y) =
      (((λ_ x).inv ≫ (ε F).f ▷ x) ⊗ₘ ((λ_ y).inv ≫ (ε F).f ▷ y)) ≫
        ((middleInterchange (F.obj (𝟙_ X)).1 ((F.obj (𝟙_ X)).2.β x).symm y).hom ≫
          ((μ F (𝟙_ X) (𝟙_ X)).f ⊗ₘ 𝟙 (x ⊗ y))) ≫ ((F.map (λ_ (𝟙_ X)).hom).f ⊗ₘ 𝟙 (x ⊗ y))
    rw [← tensorHom_comp_tensorHom]
    simp only [Category.assoc, tensorHom_id]
    erw [reassoc_of% h, ← comp_whiskerRight, ← comp_whiskerRight, ε_tensorHom_ε]
    simp [middleInterchange]
    monoidal

set_option backward.isDefEq.respectTransparency false in
instance : NatTrans.IsMonoidal (inclLeftRightPairIso F).hom where
  unit := by
    rw [inclLeftRightPairIso_hom_app, Functor.LaxMonoidal.id_ε, Functor.LaxMonoidal.comp_ε,
      rightPair_ε, rightPair_map, Functor.prod'_ε_fst, Functor.prod'_ε_snd, constUnit_ε]
    change 𝟙 _ ≫ (ρ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ (ε F).f =
      ((λ_ (𝟙_ C)).inv ≫ (𝟙 (𝟙_ C) ⊗ₘ (ε F).f)) ≫ (𝟙 (𝟙_ C) ⊗ₘ (F.map (𝟙 (𝟙_ X))).f)
    simp only [CategoryTheory.Functor.map_id, id_f, tensorHom_id, id_tensorHom, id_whiskerRight]
    monoidal
  tensor x y := by
    have h := middleInterchange_natural (𝟙 x) (ε F).f (𝟙 y) (ε F).f
      ((𝟙_ (DrinfeldCenter C)).2.β y) ((F.obj (𝟙_ X)).2.β y) (by
        rw [id_tensorHom, tensorHom_id]
        exact (ε F).comm y)
    simp only [id_tensorHom, whiskerLeft_id] at h
    rw [inclLeftRightPairIso_hom_app, inclLeftRightPairIso_hom_app, inclLeftRightPairIso_hom_app,
      Functor.LaxMonoidal.id_μ, Functor.LaxMonoidal.comp_μ, rightPair_μ, rightPair_map,
      Functor.prod'_μ_fst, Functor.prod'_μ_snd, constUnit_μ]
    change 𝟙 _ ≫ (ρ_ (x ⊗ y)).inv ≫ (x ⊗ y) ◁ (ε F).f =
      (((ρ_ x).inv ≫ x ◁ (ε F).f) ⊗ₘ ((ρ_ y).inv ≫ y ◁ (ε F).f)) ≫
        ((middleInterchange x ((F.obj (𝟙_ X)).2.β y) (F.obj (𝟙_ X)).1).hom ≫
          (𝟙 (x ⊗ y) ⊗ₘ (μ F (𝟙_ X) (𝟙_ X)).f)) ≫ (𝟙 (x ⊗ y) ⊗ₘ (F.map (λ_ (𝟙_ X)).hom).f)
    rw [← tensorHom_comp_tensorHom]
    simp only [Category.assoc, id_tensorHom]
    erw [reassoc_of% h, ← MonoidalCategory.whiskerLeft_comp,
      ← MonoidalCategory.whiskerLeft_comp, ε_tensorHom_ε]
    simp [middleInterchange]
    monoidal

set_option backward.isDefEq.respectTransparency false in
instance : NatTrans.IsMonoidal (inclLeftLeftPairIso F).hom where
  unit := by
    rw [inclLeftLeftPairIso_hom_app, Functor.LaxMonoidal.comp_ε, Functor.LaxMonoidal.comp_ε,
      leftPair_ε, leftPair_map, Functor.prod'_ε_fst, Functor.prod'_ε_snd, constUnit_ε]
    change (𝟙 _ ≫ (ε F).f) ≫ (ρ_ (F.obj (𝟙_ X)).1).inv =
      ((λ_ (𝟙_ C)).inv ≫ ((ε F).f ⊗ₘ 𝟙 (𝟙_ C))) ≫ ((F.map (𝟙 (𝟙_ X))).f ⊗ₘ 𝟙 (𝟙_ C))
    simp only [CategoryTheory.Functor.map_id, id_f, tensorHom_id, id_whiskerRight]
    monoidal
  tensor x y := by
    rw [inclLeftLeftPairIso_hom_app, inclLeftLeftPairIso_hom_app, inclLeftLeftPairIso_hom_app,
      Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.comp_μ, leftPair_μ, leftPair_map,
      Functor.prod'_μ_fst, Functor.prod'_μ_snd, constUnit_μ, forget_μ]
    simp [middleInterchange, constUnit_obj, β_inv_unit, tensorHom_def]

set_option backward.isDefEq.respectTransparency false in
instance : NatTrans.IsMonoidal (inclRightRightPairIso F).hom where
  unit := by
    rw [inclRightRightPairIso_hom_app, Functor.LaxMonoidal.comp_ε, Functor.LaxMonoidal.comp_ε,
      rightPair_ε, rightPair_map, Functor.prod'_ε_fst, Functor.prod'_ε_snd, constUnit_ε]
    change (𝟙 _ ≫ (ε F).f) ≫ (λ_ (F.obj (𝟙_ X)).1).inv =
      ((λ_ (𝟙_ C)).inv ≫ (𝟙 (𝟙_ C) ⊗ₘ (ε F).f)) ≫ (𝟙 (𝟙_ C) ⊗ₘ (F.map (𝟙 (𝟙_ X))).f)
    simp only [CategoryTheory.Functor.map_id, id_f, tensorHom_id, id_tensorHom, id_whiskerRight]
    monoidal
  tensor x y := by
    rw [inclRightRightPairIso_hom_app, inclRightRightPairIso_hom_app,
      inclRightRightPairIso_hom_app, Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.comp_μ,
      rightPair_μ, rightPair_map, Functor.prod'_μ_fst, Functor.prod'_μ_snd, constUnit_μ, forget_μ]
    simp [middleInterchange, constUnit_obj, halfBraiding_unit, tensorHom_def]

set_option backward.isDefEq.respectTransparency false in
/-- The image under `leftPair` of a pair of crossings, between the two comparisons. -/
theorem leftPair_crossing {a x : X} (g : a ⊗ x ⟶ x ⊗ a) {w c : C} (h : w ⊗ c ⟶ c ⊗ w) :
    Eq (α := ((F.obj a).1 ⊗ w) ⊗ (F.obj x).1 ⊗ c ⟶ ((F.obj x).1 ⊗ c) ⊗ (F.obj a).1 ⊗ w)
      (μ (leftPair F) (a, w) (x, c) ≫ (leftPair F).map (g ×ₘ h) ≫ δ (leftPair F) (x, c) (a, w))
      (𝟙 _ ⊗≫ (F.obj a).1 ◁ ((F.obj x).2.β w).inv ▷ c ⊗≫
        (((μ F a x).f ≫ (F.map g).f ≫ (δ F x a).f :
            (F.obj a).1 ⊗ (F.obj x).1 ⟶ (F.obj x).1 ⊗ (F.obj a).1)) ▷ (w ⊗ c) ⊗≫
          (F.obj x).1 ◁ (F.obj a).1 ◁ h ⊗≫
            (F.obj x).1 ◁ ((F.obj a).2.β c).hom ▷ w ⊗≫ 𝟙 _) := by
  change ((middleInterchange (F.obj a).1 ((F.obj x).2.β w).symm c).hom ≫
      ((μ F a x).f ⊗ₘ 𝟙 (w ⊗ c))) ≫ ((F.map g).f ⊗ₘ h) ≫ ((δ F x a).f ⊗ₘ 𝟙 (c ⊗ w)) ≫
        (middleInterchange (F.obj x).1 ((F.obj a).2.β c).symm w).inv = _
  simp only [middleInterchange, tensorHom_def, whiskerLeft_id,
    Category.comp_id, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc]
  rw [whisker_exchange_assoc ((δ F x a).f)]
  monoidal

set_option backward.isDefEq.respectTransparency false in
/-- The image under `rightPair` of a pair of crossings, between the two comparisons. -/
theorem rightPair_crossing {a x : X} (g : a ⊗ x ⟶ x ⊗ a) {w c : C} (h : w ⊗ c ⟶ c ⊗ w) :
    Eq (α := (w ⊗ (F.obj a).1) ⊗ c ⊗ (F.obj x).1 ⟶ (c ⊗ (F.obj x).1) ⊗ w ⊗ (F.obj a).1)
      (μ (rightPair F) (w, a) (c, x) ≫ (rightPair F).map (h ×ₘ g) ≫ δ (rightPair F) (c, x) (w, a))
      (𝟙 _ ⊗≫ w ◁ ((F.obj a).2.β c).hom ▷ (F.obj x).1 ⊗≫
        h ▷ ((F.obj a).1 ⊗ (F.obj x).1) ⊗≫
          c ◁ w ◁ (((μ F a x).f ≫ (F.map g).f ≫ (δ F x a).f :
              (F.obj a).1 ⊗ (F.obj x).1 ⟶ (F.obj x).1 ⊗ (F.obj a).1)) ⊗≫
            c ◁ ((F.obj x).2.β w).inv ▷ (F.obj a).1 ⊗≫ 𝟙 _) := by
  change ((middleInterchange w ((F.obj a).2.β c) (F.obj x).1).hom ≫
      (𝟙 (w ⊗ c) ⊗ₘ (μ F a x).f)) ≫ (h ⊗ₘ (F.map g).f) ≫ (𝟙 (c ⊗ w) ⊗ₘ (δ F x a).f) ≫
        (middleInterchange c ((F.obj x).2.β w) (F.obj a).1).inv = _
  simp only [middleInterchange, tensorHom_def, MonoidalCategory.whiskerLeft_comp,
    id_whiskerRight, Category.id_comp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv,
        Category.assoc]
  rw [whisker_exchange_assoc h]
  monoidal

end

section Braided

variable {X : Type u'} [Category.{v'} X] [MonoidalCategory X] [BraidedCategory X]
  (F : X ⥤ DrinfeldCenter C) [F.Braided]

/-- The inverse of the braiding of the centre is the inverse half-braiding. -/
theorem braiding_inv_f (Z W : DrinfeldCenter C) : (β_ Z W).inv.f = (Z.2.β W.1).inv := by
  exact (cancel_epi (Z.2.β W.1).hom).1
    ((congrArg (fun f ↦ f.f) (β_ Z W).hom_inv_id).trans (Iso.hom_inv_id _).symm)

/-- A braided functor carries the braiding, between the comparisons, to the half-braiding. -/
theorem map_braiding_conj (a x : X) :
    (μ F a x).f ≫ (F.map (β_ a x).hom).f ≫ (δ F x a).f = ((F.obj a).2.β (F.obj x).1).hom := by
  rw [← comp_f, ← comp_f, Functor.map_braiding F a x]
  simp

/-- A braided functor carries the inverse braiding, between the comparisons, to the inverse
half-braiding. -/
theorem map_braiding_inv_conj (a x : X) :
    (μ F a x).f ≫ (F.map (β_ x a).inv).f ≫ (δ F x a).f = ((F.obj x).2.β (F.obj a).1).inv := by
  have h : μ F a x ≫ F.map (β_ x a).inv ≫ δ F x a = (β_ (F.obj x) (F.obj a)).inv := by
    rw [← cancel_epi (β_ (F.obj x) (F.obj a)).hom, Iso.hom_inv_id,
      ← reassoc_of% (Functor.LaxBraided.braided (F := F) x a), Iso.map_hom_inv_id_assoc,
      Functor.Monoidal.μ_δ]
  rw [← comp_f, ← comp_f, h, braiding_inv_f]

set_option backward.isDefEq.respectTransparency false in
/-- The crossing of a pair at the first factor is the half-braiding of its image. -/
theorem leftPair_crossing_fst (a x : X) (c : C) :
    Eq (α := (F.obj a).1 ⊗ (F.obj x).1 ⊗ c ⟶ ((F.obj x).1 ⊗ c) ⊗ (F.obj a).1 ⊗ 𝟙_ C)
      ((ρ_ (F.obj a).1).inv ▷ ((F.obj x).1 ⊗ c) ≫ μ (leftPair F) (a, 𝟙_ C) (x, c) ≫
        (leftPair F).map ((β_ a x).hom ×ₘ ((𝟙_ (DrinfeldCenter C)).2.β c).hom) ≫
          δ (leftPair F) (x, c) (a, 𝟙_ C))
      (((F.obj a).2.β ((F.obj x).1 ⊗ c)).hom ≫ ((F.obj x).1 ⊗ c) ◁ (ρ_ (F.obj a).1).inv) := by
  erw [leftPair_crossing F (β_ a x).hom (w := 𝟙_ C) (c := c)]
  rw [map_braiding_conj, β_inv_unit, (F.obj a).2.monoidal]
  simp only [tensorUnit_β, Iso.trans_hom, Iso.symm_hom]
  monoidal

/-- The image of the unit crosses every object by coherence. -/
theorem unitImageIso_hom_comm (c : C) :
    (unitImageIso F).hom ▷ c ≫ ((F.obj (𝟙_ X)).2.β c).hom =
      (λ_ c).hom ≫ (ρ_ c).inv ≫ c ◁ (unitImageIso F).hom :=
  ((ε F).comm c).trans (by simp; rfl)

set_option backward.isDefEq.respectTransparency false in
/-- A pair whose first component is the unit crosses by its second component. -/
theorem leftPair_crossing_snd (Y : DrinfeldCenter C) (x : X) (c : C) :
    Eq (α := Y.1 ⊗ (F.obj x).1 ⊗ c ⟶ ((F.obj x).1 ⊗ c) ⊗ (F.obj (𝟙_ X)).1 ⊗ Y.1)
      (((λ_ Y.1).inv ≫ (unitImageIso F).hom ▷ Y.1) ▷ ((F.obj x).1 ⊗ c) ≫ μ (leftPair F) (𝟙_ X, Y.1)
          (x, c) ≫
        (leftPair F).map (((λ_ x).hom ≫ (ρ_ x).inv) ×ₘ (Y.2.β c).hom) ≫
          δ (leftPair F) (x, c) (𝟙_ X, Y.1))
      (𝟙 _ ⊗≫ ((F.obj x).2.β Y.1).inv ▷ c ⊗≫ (F.obj x).1 ◁ (Y.2.β c).hom ⊗≫
        ((F.obj x).1 ⊗ c) ◁ ((λ_ Y.1).inv ≫ (unitImageIso F).hom ▷ Y.1)) := by
  erw [leftPair_crossing F ((λ_ x).hom ≫ (ρ_ x).inv) (w := Y.1) (c := c)]
  rw [show (λ_ x).hom ≫ (ρ_ x).inv = (β_ (𝟙_ X) x).hom by simp, map_braiding_conj]
  calc _ = 𝟙 _ ⊗≫ ((unitImageIso F).hom ▷ (Y.1 ⊗ (F.obj x).1) ≫
          (F.obj (𝟙_ X)).1 ◁ ((F.obj x).2.β Y.1).inv) ▷ c ⊗≫
        ((F.obj (𝟙_ X)).2.β (F.obj x).1).hom ▷ (Y.1 ⊗ c) ⊗≫
          (F.obj x).1 ◁ (F.obj (𝟙_ X)).1 ◁ (Y.2.β c).hom ⊗≫
            (F.obj x).1 ◁ ((F.obj (𝟙_ X)).2.β c).hom ▷ Y.1 ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ ((F.obj x).2.β Y.1).inv ▷ c ⊗≫
        ((unitImageIso F).hom ▷ (F.obj x).1 ≫ ((F.obj (𝟙_ X)).2.β (F.obj x).1).hom) ▷ (Y.1 ⊗ c) ⊗≫
          (F.obj x).1 ◁ (F.obj (𝟙_ X)).1 ◁ (Y.2.β c).hom ⊗≫
            (F.obj x).1 ◁ ((F.obj (𝟙_ X)).2.β c).hom ▷ Y.1 ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ ((F.obj x).2.β Y.1).inv ▷ c ⊗≫
        (F.obj x).1 ◁ ((unitImageIso F).hom ▷ (Y.1 ⊗ c) ≫ (F.obj (𝟙_ X)).1 ◁ (Y.2.β c).hom) ⊗≫
            (F.obj x).1 ◁ ((F.obj (𝟙_ X)).2.β c).hom ▷ Y.1 ⊗≫ 𝟙 _ := by
      rw [unitImageIso_hom_comm]
      monoidal
    _ = 𝟙 _ ⊗≫ ((F.obj x).2.β Y.1).inv ▷ c ⊗≫ (F.obj x).1 ◁ (Y.2.β c).hom ⊗≫
        (F.obj x).1 ◁ ((unitImageIso F).hom ▷ c ≫ ((F.obj (𝟙_ X)).2.β c).hom) ▷ Y.1 ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by
      rw [unitImageIso_hom_comm]
      monoidal

set_option backward.isDefEq.respectTransparency false in
/-- The crossing by the inverse braiding at the first factor. -/
theorem leftPair_crossing_fst_inv (b x : X) (c : C) :
    Eq (α := ((F.obj b).1 ⊗ 𝟙_ C) ⊗ (F.obj x).1 ⊗ c ⟶ ((F.obj x).1 ⊗ c) ⊗ (F.obj b).1 ⊗ 𝟙_ C)
      (μ (leftPair F) (b, 𝟙_ C) (x, c) ≫
        (leftPair F).map ((β_ x b).inv ×ₘ ((𝟙_ (DrinfeldCenter C)).2.β c).hom) ≫
          δ (leftPair F) (x, c) (b, 𝟙_ C))
      ((ρ_ (F.obj b).1).hom ▷ ((F.obj x).1 ⊗ c) ⊗≫ ((F.obj x).2.β (F.obj b).1).inv ▷ c ⊗≫
        (F.obj x).1 ◁ ((F.obj b).2.β c).hom ⊗≫ ((F.obj x).1 ⊗ c) ◁ (ρ_ (F.obj b).1).inv) := by
  erw [leftPair_crossing F (β_ x b).inv (w := 𝟙_ C) (c := c)]
  rw [map_braiding_inv_conj, β_inv_unit]
  simp only [tensorUnit_β, Iso.trans_hom, Iso.symm_hom]
  monoidal

set_option backward.isDefEq.respectTransparency false in
/-- A pair whose second component is the unit crosses by its first component. -/
theorem rightPair_crossing_fst (Y : DrinfeldCenter C) (x : X) (c : C) :
    Eq (α := Y.1 ⊗ c ⊗ (F.obj x).1 ⟶ (c ⊗ (F.obj x).1) ⊗ Y.1 ⊗ (F.obj (𝟙_ X)).1)
      (((ρ_ Y.1).inv ≫ Y.1 ◁ (unitImageIso F).hom) ▷ (c ⊗ (F.obj x).1) ≫
        μ (rightPair F) (Y.1, 𝟙_ X) (c, x) ≫
          (rightPair F).map ((Y.2.β c).hom ×ₘ ((λ_ x).hom ≫ (ρ_ x).inv)) ≫
            δ (rightPair F) (c, x) (Y.1, 𝟙_ X))
      (𝟙 _ ⊗≫ (Y.2.β c).hom ▷ (F.obj x).1 ⊗≫ c ◁ ((F.obj x).2.β Y.1).inv ⊗≫
        (c ⊗ (F.obj x).1) ◁ ((ρ_ Y.1).inv ≫ Y.1 ◁ (unitImageIso F).hom)) := by
  erw [rightPair_crossing F ((λ_ x).hom ≫ (ρ_ x).inv) (w := Y.1) (c := c)]
  rw [show (λ_ x).hom ≫ (ρ_ x).inv = (β_ (𝟙_ X) x).hom by simp, map_braiding_conj]
  calc _ = 𝟙 _ ⊗≫ Y.1 ◁ ((unitImageIso F).hom ▷ c ≫ ((F.obj (𝟙_ X)).2.β c).hom) ▷ (F.obj x).1 ⊗≫
        (Y.2.β c).hom ▷ ((F.obj (𝟙_ X)).1 ⊗ (F.obj x).1) ⊗≫
          c ◁ Y.1 ◁ ((F.obj (𝟙_ X)).2.β (F.obj x).1).hom ⊗≫
            c ◁ ((F.obj x).2.β Y.1).inv ▷ (F.obj (𝟙_ X)).1 ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ ((Y.1 ⊗ c) ◁ (unitImageIso F).hom ≫ (Y.2.β c).hom ▷ (F.obj (𝟙_ X)).1) ▷ (F.obj x).1
        ⊗≫ c ◁ Y.1 ◁ ((F.obj (𝟙_ X)).2.β (F.obj x).1).hom ⊗≫
            c ◁ ((F.obj x).2.β Y.1).inv ▷ (F.obj (𝟙_ X)).1 ⊗≫ 𝟙 _ := by
      rw [unitImageIso_hom_comm]
      monoidal
    _ = 𝟙 _ ⊗≫ (Y.2.β c).hom ▷ (F.obj x).1 ⊗≫
        c ◁ Y.1 ◁ ((unitImageIso F).hom ▷ (F.obj x).1 ≫
          ((F.obj (𝟙_ X)).2.β (F.obj x).1).hom) ⊗≫
            c ◁ ((F.obj x).2.β Y.1).inv ▷ (F.obj (𝟙_ X)).1 ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
      monoidal
    _ = 𝟙 _ ⊗≫ (Y.2.β c).hom ▷ (F.obj x).1 ⊗≫
        c ◁ ((Y.1 ⊗ (F.obj x).1) ◁ (unitImageIso F).hom ≫
          ((F.obj x).2.β Y.1).inv ▷ (F.obj (𝟙_ X)).1) ⊗≫ 𝟙 _ := by
      rw [unitImageIso_hom_comm]
      monoidal
    _ = _ := by
      rw [whisker_exchange]
      monoidal

set_option backward.isDefEq.respectTransparency false in
/-- The crossing of a pair at the second factor by the braiding. -/
theorem rightPair_crossing_snd (b x : X) (c : C) :
    Eq (α := (F.obj b).1 ⊗ c ⊗ (F.obj x).1 ⟶ (c ⊗ (F.obj x).1) ⊗ 𝟙_ C ⊗ (F.obj b).1)
      ((λ_ (F.obj b).1).inv ▷ (c ⊗ (F.obj x).1) ≫ μ (rightPair F) (𝟙_ C, b) (c, x) ≫
        (rightPair F).map (((𝟙_ (DrinfeldCenter C)).2.β c).hom ×ₘ (β_ b x).hom) ≫
          δ (rightPair F) (c, x) (𝟙_ C, b))
      (((F.obj b).2.β (c ⊗ (F.obj x).1)).hom ≫
        (c ⊗ (F.obj x).1) ◁ (λ_ (F.obj b).1).inv) := by
  erw [rightPair_crossing F (β_ b x).hom (w := 𝟙_ C) (c := c)]
  rw [map_braiding_conj, β_inv_unit, (F.obj b).2.monoidal]
  simp only [tensorUnit_β, Iso.trans_hom, Iso.symm_hom]
  monoidal

set_option backward.isDefEq.respectTransparency false in
/-- The crossing of a pair at the second factor by the inverse braiding. -/
theorem rightPair_crossing_snd_inv (b x : X) (c : C) :
    Eq (α := (F.obj b).1 ⊗ c ⊗ (F.obj x).1 ⟶ (c ⊗ (F.obj x).1) ⊗ 𝟙_ C ⊗ (F.obj b).1)
      ((λ_ (F.obj b).1).inv ▷ (c ⊗ (F.obj x).1) ≫ μ (rightPair F) (𝟙_ C, b) (c, x) ≫
        (rightPair F).map (((𝟙_ (DrinfeldCenter C)).2.β c).hom ×ₘ (β_ x b).inv) ≫
          δ (rightPair F) (c, x) (𝟙_ C, b))
      (𝟙 _ ⊗≫ ((F.obj b).2.β c).hom ▷ (F.obj x).1 ⊗≫
        c ◁ ((F.obj x).2.β (F.obj b).1).inv ⊗≫ (c ⊗ (F.obj x).1) ◁ (λ_ (F.obj b).1).inv) := by
  erw [rightPair_crossing F (β_ x b).inv (w := 𝟙_ C) (c := c)]
  rw [map_braiding_inv_conj, β_inv_unit]
  simp only [tensorUnit_β, Iso.trans_hom, Iso.symm_hom]
  monoidal

end Braided

end DrinfeldCenter

end Canon
