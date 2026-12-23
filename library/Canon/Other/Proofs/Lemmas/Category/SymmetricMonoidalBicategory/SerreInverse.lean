import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.DualEquivalence
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.SerreTrivial
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

/-!
# The inverse of the Serre automorphism

If the evaluation of a dual has a left adjoint `L` and a right adjoint `R`, the composites defining
the Serre automorphism from `R` and from `L` are inverse to each other, and the coevaluation, the
evaluation and their translates by equivalences are closed under left and right adjoints. The first
is proved with adjunctions between categories of 1-morphisms, where only the uniqueness of adjoint
functors is used.
-/

namespace Canon

open CategoryTheory

universe w v u

section Bicategory

open Bicategory

variable {B : Type u} [Bicategory.{w, v} B]

/-- An adjunction `f ⊣ g` makes composition with `g` in front left adjoint to composition with `f`
in front. -/
def precompAdjunction {a b : B} {f : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g) (x : B) :
    CategoryTheory.Adjunction (precomp x g) (precomp x f) :=
  CategoryTheory.Adjunction.mkOfUnitCounit
    { unit := { app := fun k => (λ_ k).inv ≫ adj.unit ▷ k ≫ (α_ f g k).hom
                naturality := fun k l η => by
                  dsimp [precomp]
                  calc η ≫ (λ_ l).inv ≫ adj.unit ▷ l ≫ (α_ f g l).hom
                      = 𝟙 _ ⊗≫ (𝟙 a ◁ η ≫ adj.unit ▷ l) ⊗≫ 𝟙 _ := by bicategory
                    _ = _ := by rw [whisker_exchange]; bicategory }
      counit := { app := fun k => (α_ g f k).inv ≫ adj.counit ▷ k ≫ (λ_ k).hom
                  naturality := fun k l η => by
                    dsimp [precomp]
                    calc g ◁ f ◁ η ≫ (α_ g f l).inv ≫ adj.counit ▷ l ≫ (λ_ l).hom
                        = 𝟙 _ ⊗≫ ((g ≫ f) ◁ η ≫ adj.counit ▷ l) ⊗≫ 𝟙 _ := by bicategory
                      _ = _ := by rw [whisker_exchange]; bicategory }
      left_triangle := by
        ext k
        dsimp [precomp]
        calc _ = 𝟙 _ ⊗≫ rightZigzag adj.unit adj.counit ▷ k ⊗≫ 𝟙 _ := by
              dsimp [rightZigzag]; bicategory
          _ = _ := by rw [adj.right_triangle]; bicategory
      right_triangle := by
        ext k
        dsimp [precomp]
        calc _ = 𝟙 _ ⊗≫ leftZigzag adj.unit adj.counit ▷ k ⊗≫ 𝟙 _ := by
              dsimp [leftZigzag]; bicategory
          _ = _ := by rw [adj.left_triangle]; bicategory }

/-- An adjunction `f ⊣ g` makes composition with `f` behind left adjoint to composition with `g`
behind. -/
def postcompAdjunction {a b : B} {f : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g) (x : B) :
    CategoryTheory.Adjunction (postcomp x f) (postcomp x g) :=
  CategoryTheory.Adjunction.mkOfUnitCounit
    { unit := { app := fun k => (ρ_ k).inv ≫ k ◁ adj.unit ≫ (α_ k f g).inv
                naturality := fun k l η => by
                  dsimp [postcomp]
                  calc η ≫ (ρ_ l).inv ≫ l ◁ adj.unit ≫ (α_ l f g).inv
                      = 𝟙 _ ⊗≫ (η ▷ 𝟙 a ≫ l ◁ adj.unit) ⊗≫ 𝟙 _ := by bicategory
                    _ = _ := by rw [← whisker_exchange]; bicategory }
      counit := { app := fun k => (α_ k g f).hom ≫ k ◁ adj.counit ≫ (ρ_ k).hom
                  naturality := fun k l η => by
                    dsimp [postcomp]
                    calc η ▷ g ▷ f ≫ (α_ l g f).hom ≫ l ◁ adj.counit ≫ (ρ_ l).hom
                        = 𝟙 _ ⊗≫ (η ▷ (g ≫ f) ≫ l ◁ adj.counit) ⊗≫ 𝟙 _ := by bicategory
                      _ = _ := by rw [← whisker_exchange]; bicategory }
      left_triangle := by
        ext k
        dsimp [postcomp]
        calc _ = 𝟙 _ ⊗≫ k ◁ leftZigzag adj.unit adj.counit ⊗≫ 𝟙 _ := by
              dsimp [leftZigzag]; bicategory
          _ = _ := by rw [adj.left_triangle]; bicategory
      right_triangle := by
        ext k
        dsimp [postcomp]
        calc _ = 𝟙 _ ⊗≫ k ◁ rightZigzag adj.unit adj.counit ⊗≫ 𝟙 _ := by
              dsimp [rightZigzag]; bicategory
          _ = _ := by rw [adj.right_triangle]; bicategory }

end Bicategory

section Symmetric

open MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

/-- The turned coevaluation followed by the transpose of `f` is `f`. -/
theorem turned_transpose {x y : C} (e : x ⊗ y ⟶ 𝟙_ C) (c : 𝟙_ C ⟶ y ⊗ x)
    (h : (ρ_ x).inv ≫ x ◁ c ≫ (α_ x y x).inv ≫ e ▷ x ≫ (λ_ x).hom = 𝟙 x) (f : 𝟙_ C ⟶ x ⊗ y) :
    (c ≫ (β_ y x).hom) ≫
        x ◁ ((λ_ y).inv ≫ (f ≫ (β_ x y).hom) ▷ y ≫ (α_ y x y).hom ≫ y ◁ e ≫ (ρ_ y).hom) = f := by
  have k : c ≫ ((λ_ y).inv ≫ (f ≫ (β_ x y).hom) ▷ y ≫ (α_ y x y).hom ≫ y ◁ e ≫ (ρ_ y).hom) ▷ x =
      f ≫ (β_ x y).hom := by
    calc _ = 𝟙 _ ⊗≫ ((𝟙_ C) ◁ c ≫ (f ≫ (β_ x y).hom) ▷ (y ⊗ x)) ⊗≫ y ◁ e ▷ x ⊗≫ 𝟙 _ := by
          monoidal
      _ = 𝟙 _ ⊗≫ ((f ≫ (β_ x y).hom) ▷ (𝟙_ C) ≫ (y ⊗ x) ◁ c) ⊗≫ y ◁ e ▷ x ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]
      _ = (f ≫ (β_ x y).hom) ≫ y ◁ ((ρ_ x).inv ≫ x ◁ c ≫ (α_ x y x).inv ≫ e ▷ x ≫ (λ_ x).hom) := by
          monoidal
      _ = _ := by rw [h, MonoidalCategory.whiskerLeft_id, Category.comp_id]
  rw [Category.assoc, ← BraidedCategory.braiding_naturality_left, ← Category.assoc, k,
    Category.assoc, SymmetricCategory.symmetry, Category.comp_id]

/-- The contraction used to compare the two equivalences is the right unitor. -/
theorem contraction_eq {x y : C} (e : x ⊗ y ⟶ 𝟙_ C) (c : 𝟙_ C ⟶ y ⊗ x)
    (h : (λ_ y).inv ≫ c ▷ y ≫ (α_ y x y).hom ≫ y ◁ e ≫ (ρ_ y).hom = 𝟙 y) :
    ((x ⊗ y) ◁ (c ≫ (β_ y x).hom) ≫ (α_ (x ⊗ y) x y).inv) ≫
        ((α_ x y x).hom ≫ x ◁ ((β_ y x).hom ≫ e) ≫ (ρ_ x).hom) ▷ y =
      (ρ_ (x ⊗ y)).hom := by
  have t := (zigzag_turn (a := y) (b := x) ((β_ y x).hom ≫ e) (c ≫ (β_ y x).hom)).symm
  rw [Category.assoc, SymmetricCategory.symmetry, Category.comp_id,
    SymmetricCategory.symmetry_assoc, h] at t
  calc _ = 𝟙 _ ⊗≫ x ◁ ((ρ_ y).inv ≫ y ◁ (c ≫ (β_ y x).hom) ≫ (α_ y x y).inv ≫
        ((β_ y x).hom ≫ e) ▷ y ≫ (λ_ y).hom) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [t]; monoidal

end Symmetric

open SymmetricMonoidalBicategoryData ClassCategory HomFunctor MonoidalCategory
open CategoryTheory.Bicategory (precomp postcomp)

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {X : B}

namespace DualData

variable (d : DualData X)

/-- A dual gives an exact pairing in the category of classes of 1-morphisms. -/
@[instance_reducible]
noncomputable def exactPairing : ExactPairing (⟨d.dual⟩ : ClassCategory B) ⟨X⟩ :=
  let x : ClassCategory B := ⟨X⟩
  let y : ClassCategory B := ⟨d.dual⟩
  have h : (ρ_ x).inv ≫ x ◁ cls d.coev ≫ (α_ x y x).inv ≫ cls d.ev ▷ x ≫ (λ_ x).hom = 𝟙 x :=
    cls_eq d.zigzag.some
  have h' : (λ_ y).inv ≫ cls d.coev ▷ y ≫ (α_ y x y).hom ≫ y ◁ cls d.ev ≫ (ρ_ y).hom = 𝟙 y :=
    cls_eq d.zigzag'.some
  { coevaluation' := cls d.coev
    evaluation' := cls d.ev
    coevaluation_evaluation' := by
      rw [← cancel_mono (λ_ x).hom, ← cancel_epi (ρ_ x).inv]
      simpa using h
    evaluation_coevaluation' := by
      rw [← cancel_mono (ρ_ y).hom, ← cancel_epi (λ_ y).inv]
      simpa using h' }

/-- A pairing that is exact on classes gives a dual. -/
noncomputable abbrev ofExactPairing {a b : B} (e : tensorObj a b ⟶ unit)
    (p : ExactPairing (⟨b⟩ : ClassCategory B) ⟨a⟩) (h : p.evaluation' = cls e) : DualData a where
  dual := b
  ev := e
  coev := Quotient.out p.coevaluation'
  zigzag := by
    let x : ClassCategory B := ⟨a⟩
    let y : ClassCategory B := ⟨b⟩
    have q : Quotient.mk _ (Quotient.out p.coevaluation') = p.coevaluation' := Quotient.out_eq _
    refine nonempty_iso ?_
    change (ρ_ x).inv ≫ x ◁ (Quotient.mk _ (Quotient.out p.coevaluation') : 𝟙_ _ ⟶ y ⊗ x) ≫
      (α_ x y x).inv ≫ (cls e : x ⊗ y ⟶ 𝟙_ _) ▷ x ≫ (λ_ x).hom = 𝟙 x
    rw [q, ← h, reassoc_of% p.coevaluation_evaluation']
    simp
  zigzag' := by
    let x : ClassCategory B := ⟨a⟩
    let y : ClassCategory B := ⟨b⟩
    have q : Quotient.mk _ (Quotient.out p.coevaluation') = p.coevaluation' := Quotient.out_eq _
    refine nonempty_iso ?_
    change (λ_ y).inv ≫ (Quotient.mk _ (Quotient.out p.coevaluation') : 𝟙_ _ ⟶ y ⊗ x) ▷ y ≫
      (α_ y x y).hom ≫ y ◁ (cls e : x ⊗ y ⟶ 𝟙_ _) ≫ (ρ_ y).hom = 𝟙 y
    rw [q, ← h, reassoc_of% p.evaluation_coevaluation']
    simp

/-- The dual with evaluation and coevaluation turned: `X` is a dual of its dual. -/
abbrev turn : DualData d.dual where
  dual := X
  ev := SymmetricMonoidalBicategoryData.braiding d.dual X ≫ d.ev
  coev := d.coev ≫ SymmetricMonoidalBicategoryData.braiding d.dual X
  zigzag := by
    obtain ⟨z⟩ := d.zigzag'
    let x : ClassCategory B := ⟨X⟩
    let y : ClassCategory B := ⟨d.dual⟩
    let e : x ⊗ y ⟶ 𝟙_ _ := cls d.ev
    let c : 𝟙_ _ ⟶ y ⊗ x := cls d.coev
    refine nonempty_iso ?_
    change (ρ_ y).inv ≫ y ◁ (c ≫ (β_ y x).hom) ≫ (α_ y x y).inv ≫ ((β_ y x).hom ≫ e) ▷ y ≫
      (λ_ y).hom = 𝟙 y
    rw [← zigzag_turn, Category.assoc, SymmetricCategory.symmetry, Category.comp_id,
      SymmetricCategory.symmetry_assoc]
    exact cls_eq z
  zigzag' := by
    obtain ⟨z⟩ := d.zigzag
    let x : ClassCategory B := ⟨X⟩
    let y : ClassCategory B := ⟨d.dual⟩
    let e : x ⊗ y ⟶ 𝟙_ _ := cls d.ev
    let c : 𝟙_ _ ⟶ y ⊗ x := cls d.coev
    refine nonempty_iso ?_
    change (λ_ x).inv ≫ (c ≫ (β_ y x).hom) ▷ x ≫ (α_ x y x).hom ≫ x ◁ ((β_ y x).hom ≫ e) ≫
      (ρ_ x).hom = 𝟙 x
    rw [zigzag_turn]
    exact cls_eq z

/-- The coevaluation with its ends exchanged. -/
abbrev turnedCoev : (unit : B) ⟶ tensorObj X d.dual :=
  d.coev ≫ SymmetricMonoidalBicategoryData.braiding d.dual X

/-- The transpose of `f : 1 ⟶ X ⊗ X'`, a 1-morphism of the dual. -/
abbrev transpose (f : (unit : B) ⟶ tensorObj X d.dual) : d.dual ⟶ d.dual :=
  (SymmetricMonoidalBicategoryData.leftUnitor d.dual).inv ≫
    tensorHom (f ≫ SymmetricMonoidalBicategoryData.braiding X d.dual) (𝟙 d.dual) ≫
      (SymmetricMonoidalBicategoryData.associator d.dual X d.dual).hom ≫
        tensorHom (𝟙 d.dual) d.ev ≫ (SymmetricMonoidalBicategoryData.rightUnitor d.dual).inv

/-- A 1-morphism `f : 1 ⟶ X ⊗ X'` is the turned coevaluation followed by its transpose. -/
theorem nonempty_iso_turnedCoev (f : (unit : B) ⟶ tensorObj X d.dual) :
    Nonempty (f ≅ d.turnedCoev ≫ tensorHom (𝟙 X) (d.transpose f)) :=
  nonempty_iso (turned_transpose (x := (⟨X⟩ : ClassCategory B)) (y := ⟨d.dual⟩) (cls d.ev)
    (cls d.coev) (cls_eq d.zigzag.some) (cls f)).symm

/-- Sends `g` to the turned coevaluation followed by `X ⊗ g`. -/
abbrev turnedCoevFunctor : (d.dual ⟶ d.dual) ⥤ ((unit : B) ⟶ tensorObj X d.dual) :=
  tensorLeft X d.dual d.dual ⋙ precomp _ d.turnedCoev

/-- The contraction `(X ⊗ X') ⊗ X ⟶ X`. -/
abbrev contraction : tensorObj (tensorObj X d.dual) X ⟶ X :=
  (SymmetricMonoidalBicategoryData.associator X d.dual X).hom ≫
    tensorHom (𝟙 X) (SymmetricMonoidalBicategoryData.braiding d.dual X ≫ d.ev) ≫
      (SymmetricMonoidalBicategoryData.rightUnitor X).inv

/-- `X ⊗ X'` is dual to itself. -/
noncomputable abbrev square : DualData (tensorObj X d.dual) :=
  ofExactPairing (b := tensorObj X d.dual)
    ((SymmetricMonoidalBicategoryData.associator (tensorObj X d.dual) X d.dual).inv ≫
      tensorHom d.contraction (𝟙 d.dual) ≫ d.ev)
    (let x : ClassCategory B := ⟨X⟩
     let y : ClassCategory B := ⟨d.dual⟩
     @ExactPairing.tensor _ _ _ x y y x
      (@BraidedCategory.exactPairing_swap _ _ _ _ _ _ d.exactPairing) d.exactPairing)
    (by
      let x : ClassCategory B := ⟨X⟩
      let y : ClassCategory B := ⟨d.dual⟩
      let e : x ⊗ y ⟶ 𝟙_ _ := cls d.ev
      change 𝟙 ((x ⊗ y) ⊗ (x ⊗ y)) ⊗≫ x ◁ (((β_ y x).hom ≫ e) ▷ y) ⊗≫ e =
        (α_ (x ⊗ y) x y).inv ≫ ((α_ x y x).hom ≫ x ◁ ((β_ y x).hom ≫ e) ≫ (ρ_ x).hom) ▷ y ≫ e
      monoidal)

/-- Sending `g` to the turned coevaluation followed by `X ⊗ g` is an equivalence of categories. -/
theorem isEquivalence_turnedCoevFunctor : d.turnedCoevFunctor.IsEquivalence := by
  let Z := tensorObj X d.dual
  let T := SymmetricMonoidalBicategoryData.associator Z X d.dual
  let g := tensorHom d.contraction (𝟙 d.dual)
  let h := tensorHom (𝟙 Z) d.turnedCoev ≫ T.inv
  obtain ⟨j⟩ : Nonempty (h ≫ g ≅ (SymmetricMonoidalBicategoryData.rightUnitor Z).inv) :=
    nonempty_iso (contraction_eq (x := (⟨X⟩ : ClassCategory B)) (y := ⟨d.dual⟩) (cls d.ev)
      (cls d.coev) (cls_eq d.zigzag'.some))
  have i₁ : tensorLeft X d.dual d.dual ⋙ tensorLeft Z _ _ ⋙ postcomp _ T.inv ≅
      tensorLeft (tensorObj Z X) d.dual d.dual ⋙ precomp _ T.inv :=
    Functor.isoWhiskerLeft _ (Functor.isoWhiskerLeft _
        ((Functor.leftUnitor _).symm ≪≫ Functor.isoWhiskerRight ((precompId _ _).symm ≪≫
          precompCongr T.counit.symm _ ≪≫ (precompComp _ _ _).symm) _)) ≪≫
      (Iso.refl _ : _ ≅ (tensorLeft X d.dual d.dual ⋙ tensorLeft Z _ _ ⋙ precomp _ T.hom) ⋙
        (precomp _ T.inv ⋙ postcomp _ T.inv)) ≪≫
      Functor.isoWhiskerRight (tensorLeftAssociator _ _ _ _) _ ≪≫
      (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (Functor.isoWhiskerLeft _
        (precompPostcomp _ _) ≪≫ (Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight (postcompComp _ _ _ ≪≫ postcompCongr _ T.unit.symm ≪≫
            postcompId _ _) _ ≪≫ Functor.leftUnitor _))
  have i : d.turnedCoevFunctor ⋙ d.square.evFunctor unit ≅
      d.evFunctor d.dual ⋙ precomp _ (h ≫ g) :=
    calc d.turnedCoevFunctor ⋙ d.square.evFunctor unit
        ≅ tensorLeft X d.dual d.dual ⋙ (precomp _ d.turnedCoev ⋙ tensorLeft Z unit Z) ⋙
            postcomp _ (T.inv ≫ g ≫ d.ev) := Iso.refl _
      _ ≅ tensorLeft X d.dual d.dual ⋙
            (tensorLeft Z Z Z ⋙ precomp _ (tensorHom (𝟙 Z) d.turnedCoev)) ⋙
              (postcomp _ T.inv ⋙ postcomp _ g ⋙ postcomp _ d.ev) :=
          Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight (tensorLeftPrecomp _ _ _) _ ≪≫
            Functor.isoWhiskerLeft _ ((postcompComp _ _ _).symm ≪≫
              Functor.isoWhiskerLeft _ (postcompComp _ _ _).symm))
      _ ≅ (tensorLeft X d.dual d.dual ⋙ tensorLeft Z _ _) ⋙
            (precomp _ (tensorHom (𝟙 Z) d.turnedCoev) ⋙ postcomp _ T.inv) ⋙
              postcomp _ g ⋙ postcomp _ d.ev := Iso.refl _
      _ ≅ (tensorLeft X d.dual d.dual ⋙ tensorLeft Z _ _) ⋙
            (postcomp _ T.inv ⋙ precomp _ (tensorHom (𝟙 Z) d.turnedCoev)) ⋙
              postcomp _ g ⋙ postcomp _ d.ev :=
          Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight (precompPostcomp _ _) _)
      _ ≅ (tensorLeft X d.dual d.dual ⋙ tensorLeft Z _ _ ⋙ postcomp _ T.inv) ⋙
            precomp _ (tensorHom (𝟙 Z) d.turnedCoev) ⋙ postcomp _ g ⋙ postcomp _ d.ev :=
          Iso.refl _
      _ ≅ (tensorLeft (tensorObj Z X) d.dual d.dual ⋙ precomp _ T.inv) ⋙
            precomp _ (tensorHom (𝟙 Z) d.turnedCoev) ⋙ postcomp _ g ⋙ postcomp _ d.ev :=
          Functor.isoWhiskerRight i₁ _
      _ ≅ tensorLeft (tensorObj Z X) d.dual d.dual ⋙
            ((precomp _ T.inv ⋙ precomp _ (tensorHom (𝟙 Z) d.turnedCoev)) ⋙ postcomp _ g) ⋙
              postcomp _ d.ev := Iso.refl _
      _ ≅ tensorLeft (tensorObj Z X) d.dual d.dual ⋙
            (postcomp _ g ⋙ precomp _ h) ⋙ postcomp _ d.ev :=
          Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight
            (Functor.isoWhiskerRight (precompComp _ _ _) _ ≪≫ precompPostcomp _ _) _)
      _ ≅ (tensorLeft (tensorObj Z X) d.dual d.dual ⋙ postcomp _ g) ⋙
            (precomp _ h ⋙ postcomp _ d.ev) := Iso.refl _
      _ ≅ (tensorLeft X d.dual d.dual ⋙ precomp _ g) ⋙ (postcomp _ d.ev ⋙ precomp _ h) :=
          Functor.isoWhiskerRight (tensorLeftInterchange _ _ _).symm _ ≪≫
            Functor.isoWhiskerLeft _ (precompPostcomp _ _)
      _ ≅ tensorLeft X d.dual d.dual ⋙ (precomp _ g ⋙ postcomp _ d.ev) ⋙ precomp _ h :=
          Iso.refl _
      _ ≅ tensorLeft X d.dual d.dual ⋙ (postcomp _ d.ev ⋙ precomp _ g) ⋙ precomp _ h :=
          Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight (precompPostcomp _ _) _)
      _ ≅ d.evFunctor d.dual ⋙ precomp _ g ⋙ precomp _ h := Iso.refl _
      _ ≅ d.evFunctor d.dual ⋙ precomp _ (h ≫ g) :=
          Functor.isoWhiskerLeft _ (precompComp _ _ _)
  have := d.isEquivalence_evFunctor d.dual
  have hS : (d.square.evFunctor unit).IsEquivalence := d.square.isEquivalence_evFunctor unit
  have := isEquivalence_precomp
    (WeakInverse.ofEquivalence (SymmetricMonoidalBicategoryData.rightUnitor Z)).symm (unit : B)
  have : (precomp (unit : B) (h ≫ g)).IsEquivalence :=
    Functor.isEquivalence_of_iso (precompCongr j.symm _)
  have : (d.turnedCoevFunctor ⋙ d.square.evFunctor unit).IsEquivalence :=
    Functor.isEquivalence_of_iso i.symm
  exact Functor.isEquivalence_of_comp_right d.turnedCoevFunctor (d.square.evFunctor unit)

variable {R L : (unit : B) ⟶ tensorObj X d.dual}

/-- Transposes of a left and a right adjoint of the evaluation are adjoint. -/
theorem nonempty_adjunction_transpose (adjL : Bicategory.Adjunction L d.ev)
    (adjR : Bicategory.Adjunction d.ev R) :
    Nonempty (Bicategory.Adjunction (d.transpose L) (d.transpose R)) := by
  let adj :=
    (Equivalence.invAdjunction (SymmetricMonoidalBicategoryData.leftUnitor d.dual)).comp
      ((BicatAdjunction.tensor (adjL.comp (BicatAdjunction.braiding X d.dual))
          (Bicategory.Adjunction.id d.dual)).comp
        ((Equivalence.homAdjunction
            (SymmetricMonoidalBicategoryData.associator d.dual X d.dual)).comp
          ((BicatAdjunction.tensor (Bicategory.Adjunction.id d.dual) adjR).comp
            (Equivalence.invAdjunction (SymmetricMonoidalBicategoryData.rightUnitor d.dual)))))
  obtain ⟨i⟩ : Nonempty (_ ≅ d.transpose R) := nonempty_iso (f := (((((
      SymmetricMonoidalBicategoryData.rightUnitor d.dual).hom ≫ tensorHom (𝟙 d.dual) R) ≫
      (SymmetricMonoidalBicategoryData.associator d.dual X d.dual).inv) ≫
      tensorHom (SymmetricMonoidalBicategoryData.braiding d.dual X ≫ d.ev) (𝟙 d.dual)) ≫
      (SymmetricMonoidalBicategoryData.leftUnitor d.dual).hom)) (g := d.transpose R) (by
    let x : ClassCategory B := ⟨X⟩
    let y : ClassCategory B := ⟨d.dual⟩
    change ((((ρ_ y).inv ≫ y ◁ cls R) ≫ (α_ y x y).inv) ≫ ((β_ y x).hom ≫ cls d.ev) ▷ y) ≫
        (λ_ y).hom =
      (λ_ y).inv ≫ (cls R ≫ (β_ x y).hom) ▷ y ≫ (α_ y x y).hom ≫ y ◁ cls d.ev ≫ (ρ_ y).hom
    have t := zigzag_turn (a := y) (b := x) ((β_ y x).hom ≫ cls d.ev) (cls R)
    rw [SymmetricCategory.symmetry_assoc] at t
    simp only [Category.assoc]
    exact t.symm)
  exact ⟨BicatAdjunction.ofIsoRight adj i⟩

/-- The transposes of a right and a left adjoint of the evaluation are inverse. -/
theorem nonempty_inverse_transpose (adjL : Bicategory.Adjunction L d.ev)
    (adjR : Bicategory.Adjunction d.ev R) :
    Nonempty (d.transpose R ≫ d.transpose L ≅ 𝟙 d.dual) ∧
      Nonempty (d.transpose L ≫ d.transpose R ≅ 𝟙 d.dual) := by
  obtain ⟨a⟩ := d.nonempty_adjunction_transpose adjL adjR
  obtain ⟨iL⟩ := d.nonempty_iso_turnedCoev L
  obtain ⟨iR⟩ := d.nonempty_iso_turnedCoev R
  have := d.isEquivalence_evFunctor d.dual
  have := d.isEquivalence_turnedCoevFunctor
  let Ψ := (d.evFunctor d.dual).asEquivalence
  let Φ := d.turnedCoevFunctor.asEquivalence
  let cyclic (f : d.dual ⟶ d.dual) (F : (unit : B) ⟶ tensorObj X d.dual)
      (k : F ≅ d.turnedCoev ≫ tensorHom (𝟙 X) f) :
      d.evFunctor d.dual ⋙ precomp unit F ≅
        precomp d.dual f ⋙ d.turnedCoevFunctor ⋙ postcomp unit d.ev :=
    calc d.evFunctor d.dual ⋙ precomp unit F
        ≅ tensorLeft X d.dual d.dual ⋙ (postcomp _ d.ev ⋙
            precomp _ (d.turnedCoev ≫ tensorHom (𝟙 X) f)) :=
          Functor.isoWhiskerLeft _ (precompCongr k _)
      _ ≅ tensorLeft X d.dual d.dual ⋙ ((precomp _ (tensorHom (𝟙 X) f) ⋙
            precomp _ d.turnedCoev) ⋙ postcomp _ d.ev) :=
          Functor.isoWhiskerLeft _ ((precompPostcomp _ _).symm ≪≫
            Functor.isoWhiskerRight (precompComp _ _ _).symm _)
      _ ≅ (tensorLeft X d.dual d.dual ⋙ precomp _ (tensorHom (𝟙 X) f)) ⋙
            precomp _ d.turnedCoev ⋙ postcomp _ d.ev := Iso.refl _
      _ ≅ (precomp d.dual f ⋙ tensorLeft X d.dual d.dual) ⋙
            precomp _ d.turnedCoev ⋙ postcomp _ d.ev :=
          Functor.isoWhiskerRight (tensorLeftPrecomp _ _ _).symm _
      _ ≅ precomp d.dual f ⋙ d.turnedCoevFunctor ⋙ postcomp unit d.ev := Iso.refl _
  let one : Ψ.inverse.obj (d.ev ≫ 𝟙 unit) ≅ 𝟙 d.dual :=
    Ψ.inverse.mapIso (Bicategory.rightUnitor d.ev ≪≫
      (Bicategory.whiskerRightIso (tensorId X d.dual) d.ev ≪≫
        Bicategory.leftUnitor d.ev).symm) ≪≫ (Ψ.unitIso.app (𝟙 d.dual)).symm
  refine ⟨?_, ?_⟩
  · let adj₁ := ((postcompAdjunction adjL unit).comp Φ.symm.toAdjunction).comp
      (precompAdjunction a d.dual)
    let adj₂ := ((precompAdjunction adjL unit).comp Ψ.symm.toAdjunction).ofNatIsoRight
      (cyclic _ L iL)
    let u := (CategoryTheory.Adjunction.leftAdjointUniq adj₁ adj₂).app (𝟙 (unit : B))
    let t : Φ.inverse.obj (𝟙 unit ≫ L) ≅ d.transpose L :=
      Φ.inverse.mapIso (Bicategory.leftUnitor L ≪≫ iL) ≪≫ (Φ.unitIso.app (d.transpose L)).symm
    exact ⟨(Bicategory.whiskerLeftIso _ t).symm ≪≫ u ≪≫ one⟩
  · let adj₁ := (precompAdjunction a d.dual).comp
      (Φ.toAdjunction.comp (postcompAdjunction adjR unit))
    let adj₂ := (Ψ.toAdjunction.comp (precompAdjunction adjR unit)).ofNatIsoLeft
      (cyclic _ R iR)
    let u := (CategoryTheory.Adjunction.rightAdjointUniq adj₁ adj₂).app (𝟙 (unit : B))
    let t : Φ.inverse.obj (𝟙 unit ≫ R) ≅ d.transpose R :=
      Φ.inverse.mapIso (Bicategory.leftUnitor R ≪≫ iR) ≪≫ (Φ.unitIso.app (d.transpose R)).symm
    exact ⟨(Bicategory.whiskerLeftIso _ t).symm ≪≫ u ≪≫ one⟩

end DualData

/-- The Serre automorphism is inverse to the same composite built from a left adjoint of the
evaluation. -/
theorem SerreData.nonempty_inverse (d : SerreData X)
    {L : (unit : B) ⟶ SymmetricMonoidalBicategoryData.tensorObj X d.dual}
    (adjL : Bicategory.Adjunction L d.ev) :
    let S' := (SymmetricMonoidalBicategoryData.rightUnitor X).hom ≫ tensorHom (𝟙 X) L ≫
      (SymmetricMonoidalBicategoryData.associator X X d.dual).inv ≫
      tensorHom (SymmetricMonoidalBicategoryData.braiding X X) (𝟙 d.dual) ≫
      (SymmetricMonoidalBicategoryData.associator X X d.dual).hom ≫ tensorHom (𝟙 X) d.ev ≫
      (SymmetricMonoidalBicategoryData.rightUnitor X).inv
    Nonempty (serreAutomorphism d ≫ S' ≅ 𝟙 X) ∧ Nonempty (S' ≫ serreAutomorphism d ≅ 𝟙 X) := by
  intro S'
  let b := SymmetricMonoidalBicategoryData.braiding X d.dual
  obtain ⟨⟨p⟩, ⟨q⟩⟩ := d.toDualData.turn.nonempty_inverse_transpose
    (L := L ≫ b) (R := d.evRight ≫ b)
    (adjL.comp (BicatAdjunction.braiding X d.dual))
    ((BicatAdjunction.braiding d.dual X).comp d.adj)
  have key : ∀ F : (unit : B) ⟶ tensorObj X d.dual,
      cls (d.toDualData.turn.transpose (F ≫ b)) =
        cls ((SymmetricMonoidalBicategoryData.rightUnitor X).hom ≫ tensorHom (𝟙 X) F ≫
          (SymmetricMonoidalBicategoryData.associator X X d.dual).inv ≫
          tensorHom (SymmetricMonoidalBicategoryData.braiding X X) (𝟙 d.dual) ≫
          (SymmetricMonoidalBicategoryData.associator X X d.dual).hom ≫ tensorHom (𝟙 X) d.ev ≫
          (SymmetricMonoidalBicategoryData.rightUnitor X).inv) := fun F => by
    let x : ClassCategory B := ⟨X⟩
    let y : ClassCategory B := ⟨d.dual⟩
    change (λ_ x).inv ≫ ((cls F ≫ (β_ x y).hom) ≫ (β_ y x).hom) ▷ x ≫ (α_ x y x).hom ≫
        x ◁ ((β_ y x).hom ≫ cls d.ev) ≫ (ρ_ x).hom =
      (ρ_ x).inv ≫ x ◁ cls F ≫ (α_ x x y).inv ≫ (β_ x x).hom ▷ y ≫ (α_ x x y).hom ≫
        x ◁ cls d.ev ≫ (ρ_ x).hom
    refine Eq.trans ?_ (serre_eq_turnedEv (X := x) (D := y) (cls d.ev) (cls F)).symm
    rw [Category.assoc (cls F), SymmetricCategory.symmetry]
    exact congrArg (fun k : (𝟙_ (ClassCategory B)) ⟶ x ⊗ y => (λ_ x).inv ≫ k ▷ x ≫ (α_ x y x).hom ≫
      x ◁ ((β_ y x).hom ≫ cls d.ev) ≫ (ρ_ x).hom) (Category.comp_id (cls F))
  obtain ⟨iR⟩ := nonempty_iso (key d.evRight)
  obtain ⟨iL⟩ := nonempty_iso (key L)
  exact ⟨⟨(Bicategory.whiskerRightIso iR _ ≪≫ Bicategory.whiskerLeftIso _ iL).symm ≪≫ p⟩,
    ⟨(Bicategory.whiskerRightIso iL _ ≪≫ Bicategory.whiskerLeftIso _ iR).symm ≪≫ q⟩⟩

section Closure

open CategoryTheory.Bicategory

/-- An equivalence read backwards. -/
noncomputable abbrev reverseEquivalence {a b : B} (e : Bicategory.Equivalence a b) :
    Bicategory.Equivalence b a :=
  Bicategory.Equivalence.mkOfAdjointifyCounit e.counit.symm e.unit.symm

/-- The composite of two equivalences. -/
noncomputable abbrev composeEquivalence {a b c : B} (e : Bicategory.Equivalence a b)
    (e' : Bicategory.Equivalence b c) : Bicategory.Equivalence a c :=
  let w := (WeakInverse.ofEquivalence e).comp (WeakInverse.ofEquivalence e')
  Bicategory.Equivalence.mkOfAdjointifyCounit w.unit w.counit

/-- If the evaluation has both adjoints, the evaluation and the coevaluation belong to a class of
1-morphisms each of which has a left and a right adjoint in the class. -/
theorem DualData.exists_adjointable_class (d : DualData X) (hr : IsRightAdjoint d.ev)
    (hl : IsLeftAdjoint d.ev) :
    ∃ W : ∀ ⦃a b : B⦄, (a ⟶ b) → Prop, W d.ev ∧ W d.coev ∧ ∀ ⦃a b : B⦄ (f : a ⟶ b), W f →
      (∃ g, Nonempty (Bicategory.Adjunction f g) ∧ W g) ∧
        ∃ g, Nonempty (Bicategory.Adjunction g f) ∧ W g := by
  obtain ⟨L, adjL⟩ := hr.nonempty
  obtain ⟨R, adjR⟩ := hl.nonempty
  obtain ⟨⟨p⟩, ⟨q⟩⟩ := d.nonempty_inverse_transpose adjL adjR
  obtain ⟨iL⟩ := d.nonempty_iso_turnedCoev L
  obtain ⟨iR⟩ := d.nonempty_iso_turnedCoev R
  let t := Bicategory.Equivalence.mkOfAdjointifyCounit
    (f := SymmetricMonoidalBicategoryData.tensorHom (𝟙 X) (d.transpose L))
    (g := SymmetricMonoidalBicategoryData.tensorHom (𝟙 X) (d.transpose R))
    ((tensorId X d.dual).symm ≪≫ tensorIso (Iso.refl _) q.symm ≪≫ (compTensorLeft X _ _).symm)
    (compTensorLeft X _ _ ≪≫ tensorIso (Iso.refl _) p ≪≫ tensorId X d.dual)
  let turned : d.turnedCoev ≅ R ≫ t.hom :=
    (Bicategory.rightUnitor _).symm ≪≫ Bicategory.whiskerLeftIso _ t.counit.symm ≪≫
      (Bicategory.associator _ _ _).symm ≪≫ Bicategory.whiskerRightIso iR.symm _
  let E := composeEquivalence t t
  let iE : L ≅ R ≫ E.hom :=
    iL ≪≫ Bicategory.whiskerRightIso turned t.hom ≪≫ Bicategory.associator _ _ _
  let iE' : R ≅ L ≫ E.inv :=
    (Bicategory.rightUnitor _).symm ≪≫ Bicategory.whiskerLeftIso _ E.unit ≪≫
      (Bicategory.associator _ _ _).symm ≪≫ Bicategory.whiskerRightIso iE.symm _
  let W : ∀ ⦃a b : B⦄, (a ⟶ b) → Prop := fun a b f =>
    (∃ (u : Bicategory.Equivalence a (SymmetricMonoidalBicategoryData.tensorObj X d.dual))
        (v : Bicategory.Equivalence unit b), Nonempty (f ≅ u.hom ≫ d.ev ≫ v.hom)) ∨
      ∃ (u : Bicategory.Equivalence a unit)
        (v : Bicategory.Equivalence (SymmetricMonoidalBicategoryData.tensorObj X d.dual) b),
        Nonempty (f ≅ u.hom ≫ R ≫ v.hom)
  let β := Bicategory.Equivalence.mkOfAdjointifyCounit (syllepsis X d.dual)
    (syllepsis d.dual X).symm
  refine ⟨W, .inl ⟨.id _, .id _, ⟨(Bicategory.leftUnitor _ ≪≫ Bicategory.rightUnitor _).symm⟩⟩,
    .inr ⟨.id _, composeEquivalence t β, ⟨(Bicategory.rightUnitor _).symm ≪≫
      Bicategory.whiskerLeftIso _ (syllepsis d.dual X) ≪≫
      (Bicategory.associator _ _ _).symm ≪≫ Bicategory.whiskerRightIso turned _ ≪≫
      Bicategory.associator _ _ _ ≪≫ (Bicategory.leftUnitor _).symm⟩⟩, ?_⟩
  rintro a b f (⟨u, v, ⟨i⟩⟩ | ⟨u, v, ⟨i⟩⟩)
  · refine ⟨⟨_, ⟨BicatAdjunction.ofIsoLeft ((Equivalence.homAdjunction u).comp
        (adjR.comp (Equivalence.homAdjunction v))) i.symm⟩, .inr
            ⟨(reverseEquivalence v), (reverseEquivalence u), ⟨?_⟩⟩⟩,
      ⟨_, ⟨BicatAdjunction.ofIsoRight ((Equivalence.invAdjunction v).comp
        ((BicatAdjunction.ofIsoLeft adjL iE).comp (Equivalence.invAdjunction u)))
          (Bicategory.associator _ _ _ ≪≫ i.symm)⟩,
        .inr ⟨(reverseEquivalence v), composeEquivalence E (reverseEquivalence u), ⟨?_⟩⟩⟩⟩
    · exact Bicategory.associator _ _ _
    · exact Bicategory.whiskerLeftIso _ (Bicategory.associator _ _ _)
  · refine ⟨⟨_, ⟨BicatAdjunction.ofIsoLeft ((Equivalence.homAdjunction u).comp
        (((adjL.comp (Equivalence.invAdjunction E)).comp (Equivalence.homAdjunction v))))
          (Bicategory.whiskerLeftIso _ (Bicategory.whiskerRightIso iE'.symm _) ≪≫ i.symm)⟩,
        .inl ⟨composeEquivalence (reverseEquivalence v) E, (reverseEquivalence u), ⟨?_⟩⟩⟩,
      ⟨_, ⟨BicatAdjunction.ofIsoRight ((Equivalence.invAdjunction v).comp
        (adjR.comp (Equivalence.invAdjunction u)))
          (Bicategory.associator _ _ _ ≪≫ i.symm)⟩, .inl
              ⟨(reverseEquivalence v), (reverseEquivalence u), ⟨?_⟩⟩⟩⟩
    · exact Bicategory.whiskerRightIso (Bicategory.associator _ _ _).symm _ ≪≫
        Bicategory.associator _ _ _
    · exact Iso.refl _

/-- Two adjoints of the evaluation of a dual make an object fully dualizable. -/
theorem DualData.isFullyDualizableObject_of_adjoints (d : DualData X) (hr : IsRightAdjoint d.ev)
    (hl : IsLeftAdjoint d.ev) : IsFullyDualizableObject X :=
  ⟨d, d.exists_adjointable_class hr hl⟩

/-- An object with a dual whose turned coevaluation is both left and right adjoint to the
evaluation is fully dualizable. -/
theorem DualData.isFullyDualizableObject (d : DualData X)
    (adj : d.ev ⊣ d.coev ≫ braiding d.dual X) (adj' : d.coev ≫ braiding d.dual X ⊣ d.ev) :
    IsFullyDualizableObject X :=
  d.isFullyDualizableObject_of_adjoints (Bicategory.IsRightAdjoint.mk adj')
    (Bicategory.IsLeftAdjoint.mk adj)

end Closure

end Canon
