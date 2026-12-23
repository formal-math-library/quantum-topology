/-
Functors on the category of the annulus that extend tensor functors with a loop.
-/
import Canon.Lemmas.Supplements.AnnulusCategory.Discs
import Canon.Lemmas.Supplements.AnnulusCategory.Loops

/-!
# Extensions of tensor functors to the category of the annulus

Let `F : A → B` be a tensor functor with a loop, and let `Φ` be a functor from the category of the
annulus to `B` that extends them.  Then `Φ` is a tensor functor on the discs, with all morphisms
between them.

* `Supplements.IsNaturalOnDiscs ν G H`: morphisms at the discs are natural for all morphisms if
  they are so for those of `A` and for the loops.
* `Supplements.LoopExtension ν ν' Φ`: the functor `Φ` extends a tensor functor with its loop.
* `Supplements.LoopExtension.discFunctor`, `Supplements.LoopExtension.discFunctorMonoidal`: the
  tensor functor on the discs.
-/

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal (μ)
open Functor.OplaxMonoidal (δ)

noncomputable section

namespace Supplements

variable {A D B : Type*} [Category* A] [MonoidalCategory A] [Category* D] [MonoidalCategory D]
  [Category* B] {I : A ⥤ D} [I.Monoidal]

/-- Morphisms from `G` to `H` at the discs are natural for all morphisms between the discs if they
are natural for the morphisms of `A` and for the loops of a disc beside another one. -/
def IsNaturalOnDiscs (ν : I ≅ I) (G H : D ⥤ B) : Prop :=
  ∀ θ : ∀ X, G.obj (I.obj X) ⟶ H.obj (I.obj X),
    (∀ {X Y : A} (f : X ⟶ Y), G.map (I.map f) ≫ θ Y = θ X ≫ H.map (I.map f)) →
    (∀ X Y, G.map (besideLoop I ν X Y) ≫ θ (X ⊗ Y) = θ (X ⊗ Y) ≫ H.map (besideLoop I ν X Y)) →
    ∀ {X Y : A} (f : I.obj X ⟶ I.obj Y), G.map f ≫ θ Y = θ X ≫ H.map f

variable [MonoidalCategory B]

/-- The functor `Φ : D → B` extends the tensor functor `F : A → B` with its loop `ν'`. -/
structure LoopExtension (ν : I ≅ I) {F : A ⥤ B} [F.Monoidal] (ν' : F ≅ F) (Φ : D ⥤ B) where
  /-- The functors agree at the discs. -/
  iso (X : A) : Φ.obj (I.obj X) ≅ F.obj X
  naturality {X Y : A} (f : X ⟶ Y) : Φ.map (I.map f) ≫ (iso Y).hom = (iso X).hom ≫ F.map f
  loop (X Y : A) : Φ.map (besideLoop I ν X Y) ≫ (iso (X ⊗ Y)).hom =
    (iso (X ⊗ Y)).hom ≫ besideLoop F ν' X Y

namespace LoopExtension

variable {ν : I ≅ I} {F : A ⥤ B} [F.Monoidal] {ν' : F ≅ F} {Φ : D ⥤ B}

/-- An extension of the turns is one of the loops. -/
def ofTurn [BraidedCategory A] (ψ : ∀ X, Φ.obj (I.obj X) ≅ F.obj X)
    (h : ∀ {X Y : A} (f : X ⟶ Y), Φ.map (I.map f) ≫ (ψ Y).hom = (ψ X).hom ≫ F.map f)
    (h' : ∀ X Y, Φ.map (goRound I ν X Y).hom ≫ (ψ (Y ⊗ X)).hom =
      (ψ (X ⊗ Y)).hom ≫ (goRound F ν' X Y).hom) : LoopExtension ν ν' Φ where
  iso := ψ
  naturality := h
  loop X Y := by
    rw [besideLoop_eq, besideLoop_eq, Φ.map_comp, Category.assoc, h, reassoc_of% h']

variable (e : LoopExtension ν ν' Φ)

include e

theorem inv_comp_map_comp_hom {X Y : A} (f : X ⟶ Y) :
    (e.iso X).inv ≫ Φ.map (I.map f) ≫ (e.iso Y).hom = F.map f := by
  rw [e.naturality, Iso.inv_hom_id_assoc]

@[reassoc]
theorem naturality_inv {X Y : A} (f : X ⟶ Y) :
    F.map f ≫ (e.iso Y).inv = (e.iso X).inv ≫ Φ.map (I.map f) := by
  rw [Iso.comp_inv_eq, Category.assoc, e.naturality, Iso.inv_hom_id_assoc]

@[reassoc]
theorem loop_inv (X Y : A) : besideLoop F ν' X Y ≫ (e.iso (X ⊗ Y)).inv =
    (e.iso (X ⊗ Y)).inv ≫ Φ.map (besideLoop I ν X Y) := by
  rw [Iso.comp_inv_eq, Category.assoc, e.loop, Iso.inv_hom_id_assoc]

/-- The extension takes the loop of a disc to its loop. -/
theorem inv_comp_map_loop_comp_hom (X : A) :
    (e.iso X).inv ≫ Φ.map (ν.hom.app X) ≫ (e.iso X).hom = ν'.hom.app X := by
  rw [← cancel_epi (F.map (λ_ X).hom), ← besideLoop_tensorUnit, e.naturality_inv_assoc,
    ← Φ.map_comp_assoc, ← besideLoop_tensorUnit, Φ.map_comp, Category.assoc, e.naturality,
    reassoc_of% e.loop, Iso.inv_hom_id_assoc]

/-- The extension on the discs, with all morphisms between them. -/
@[simps]
def discFunctor : InducedCategory D I.obj ⥤ B where
  obj (X : A) := F.obj X
  map {X Y} f := (e.iso X).inv ≫ Φ.map f.hom ≫ (e.iso Y).hom

theorem whiskerLeft_disc (Z : A)
    (h : IsNaturalOnDiscs ν (Φ ⋙ tensorLeft (F.obj Z)) (tensorLeft (I.obj Z) ⋙ Φ))
    {X Y : A} (f : I.obj X ⟶ I.obj Y) :
    F.obj Z ◁ ((e.iso X).inv ≫ Φ.map f ≫ (e.iso Y).hom) ≫ μ F Z Y =
      μ F Z X ≫ (e.iso (Z ⊗ X)).inv ≫ Φ.map (δ I Z X ≫ I.obj Z ◁ f ≫ μ I Z Y) ≫
        (e.iso (Z ⊗ Y)).hom := by
  have h₀ : F.obj Z ◁ Φ.map f ≫ F.obj Z ◁ (e.iso Y).hom ≫ μ F Z Y ≫ (e.iso (Z ⊗ Y)).inv ≫
      Φ.map (δ I Z Y) = (F.obj Z ◁ (e.iso X).hom ≫ μ F Z X ≫ (e.iso (Z ⊗ X)).inv ≫
        Φ.map (δ I Z X)) ≫ Φ.map (I.obj Z ◁ f) :=
    h (fun X => F.obj Z ◁ (e.iso X).hom ≫ μ F Z X ≫ (e.iso (Z ⊗ X)).inv ≫ Φ.map (δ I Z X))
      (fun {X Y} f => by
        change F.obj Z ◁ Φ.map (I.map f) ≫ _ = _ ≫ Φ.map (I.obj Z ◁ I.map f)
        rw [← MonoidalCategory.whiskerLeft_comp_assoc, e.naturality,
          MonoidalCategory.whiskerLeft_comp_assoc,
          Functor.LaxMonoidal.μ_natural_right_assoc, e.naturality_inv_assoc]
        simp only [Category.assoc, ← Φ.map_comp, Functor.OplaxMonoidal.δ_natural_right])
      (fun X Y => by
        change F.obj Z ◁ Φ.map (besideLoop I ν X Y) ≫ _ =
          _ ≫ Φ.map (I.obj Z ◁ besideLoop I ν X Y)
        have h₀ : δ I Z (X ⊗ Y) ≫ I.obj Z ◁ besideLoop I ν X Y = I.map (α_ Z X Y).inv ≫
            besideLoop I ν (Z ⊗ X) Y ≫ I.map (α_ Z X Y).hom ≫ δ I Z (X ⊗ Y) := by
          simp [← cancel_mono (μ I Z (X ⊗ Y)), whiskerLeft_besideLoop_comp_μ]
        rw [← MonoidalCategory.whiskerLeft_comp_assoc, e.loop,
          MonoidalCategory.whiskerLeft_comp_assoc, reassoc_of% whiskerLeft_besideLoop_comp_μ,
          e.naturality_inv_assoc, e.loop_inv_assoc, e.naturality_inv_assoc]
        simp only [Category.assoc, ← Φ.map_comp, h₀]) f
  have h₁ : μ F Z Y = (μ F Z Y ≫ (e.iso (Z ⊗ Y)).inv ≫ Φ.map (δ I Z Y)) ≫ Φ.map (μ I Z Y) ≫
      (e.iso (Z ⊗ Y)).hom := by
    simp [← Φ.map_comp_assoc]
  rw [h₁, MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    Category.assoc]
  simp only [Category.assoc] at h₀ ⊢
  rw [reassoc_of% h₀]
  simp

variable [BraidedCategory A] (hν : AnnulusTensor.IsAnnulusAutomorphism I ν)
  (hν' : AnnulusTensor.IsAnnulusAutomorphism F ν')

include hν hν'

theorem whiskerRight_disc (Z : A)
    (h : IsNaturalOnDiscs ν (Φ ⋙ tensorRight (F.obj Z)) (tensorRight (I.obj Z) ⋙ Φ))
    {X Y : A} (f : I.obj X ⟶ I.obj Y) :
    ((e.iso X).inv ≫ Φ.map f ≫ (e.iso Y).hom) ▷ F.obj Z ≫ μ F Y Z =
      μ F X Z ≫ (e.iso (X ⊗ Z)).inv ≫ Φ.map (δ I X Z ≫ f ▷ I.obj Z ≫ μ I Y Z) ≫
        (e.iso (Y ⊗ Z)).hom := by
  have h₀ : Φ.map f ▷ F.obj Z ≫ (e.iso Y).hom ▷ F.obj Z ≫ μ F Y Z ≫ (e.iso (Y ⊗ Z)).inv ≫
      Φ.map (δ I Y Z) = ((e.iso X).hom ▷ F.obj Z ≫ μ F X Z ≫ (e.iso (X ⊗ Z)).inv ≫
        Φ.map (δ I X Z)) ≫ Φ.map (f ▷ I.obj Z) :=
    h (fun X => (e.iso X).hom ▷ F.obj Z ≫ μ F X Z ≫ (e.iso (X ⊗ Z)).inv ≫ Φ.map (δ I X Z))
      (fun {X Y} f => by
        change Φ.map (I.map f) ▷ F.obj Z ≫ _ = _ ≫ Φ.map (I.map f ▷ I.obj Z)
        rw [← comp_whiskerRight_assoc, e.naturality, comp_whiskerRight_assoc,
          Functor.LaxMonoidal.μ_natural_left_assoc, e.naturality_inv_assoc]
        simp only [Category.assoc, ← Φ.map_comp, Functor.OplaxMonoidal.δ_natural_left])
      (fun X Y => by
        change Φ.map (besideLoop I ν X Y) ▷ F.obj Z ≫ _ = _ ≫ Φ.map (besideLoop I ν X Y ▷ I.obj Z)
        have h₀ := besideImage_besideLoop hν X Y Z
        have h₁ := besideImage_besideLoop hν' X Y Z
        rw [besideImage, ← cancel_mono (δ I (X ⊗ Y) Z)] at h₀
        rw [besideImage, ← cancel_epi (μ F (X ⊗ Y) Z), Functor.Monoidal.μ_δ_assoc] at h₁
        simp only [Category.assoc, Functor.Monoidal.μ_δ, Category.comp_id] at h₀
        rw [← comp_whiskerRight_assoc, e.loop, comp_whiskerRight_assoc, reassoc_of% h₁,
          e.naturality_inv_assoc, e.loop_inv_assoc, e.naturality_inv_assoc]
        simp only [Category.assoc, ← Φ.map_comp, h₀]) f
  have h₁ : μ F Y Z = (μ F Y Z ≫ (e.iso (Y ⊗ Z)).inv ≫ Φ.map (δ I Y Z)) ≫ Φ.map (μ I Y Z) ≫
      (e.iso (Y ⊗ Z)).hom := by
    simp [← Φ.map_comp_assoc]
  rw [h₁, comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc]
  simp only [Category.assoc] at h₀ ⊢
  rw [reassoc_of% h₀]
  simp

/-- The extension is a tensor functor on the discs, with all morphisms between them. -/
@[instance_reducible]
def discFunctorMonoidal
    (hl : ∀ Z, IsNaturalOnDiscs ν (Φ ⋙ tensorLeft (F.obj Z)) (tensorLeft (I.obj Z) ⋙ Φ))
    (hr : ∀ Z, IsNaturalOnDiscs ν (Φ ⋙ tensorRight (F.obj Z)) (tensorRight (I.obj Z) ⋙ Φ)) :
    letI := discMonoidal I
    e.discFunctor.Monoidal :=
  letI := discMonoidal I
  Functor.CoreMonoidal.toMonoidal
    { εIso := Functor.Monoidal.εIso F
      μIso := fun (X Y : A) => Functor.Monoidal.μIso F X Y
      μIso_hom_natural_left := fun f Z => e.whiskerRight_disc hν hν' Z (hr Z) f.hom
      μIso_hom_natural_right := fun Z f => e.whiskerLeft_disc Z (hl Z) f.hom
      associativity := fun (X Y Z : A) => by
        have h := Functor.LaxMonoidal.associativity F X Y Z
        rw [← e.inv_comp_map_comp_hom (α_ X Y Z).hom] at h
        exact h
      left_unitality := fun (X : A) => by
        have h := Functor.LaxMonoidal.left_unitality F X
        rw [← e.inv_comp_map_comp_hom (λ_ X).hom] at h
        exact h
      right_unitality := fun (X : A) => by
        have h := Functor.LaxMonoidal.right_unitality F X
        rw [← e.inv_comp_map_comp_hom (ρ_ X).hom] at h
        exact h }

end LoopExtension

end Supplements

end
