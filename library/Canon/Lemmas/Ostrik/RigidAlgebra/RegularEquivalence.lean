/-
An equivalence of module categories that matches the regular modules matches the algebras.
-/
import Canon.Lemmas.Ostrik.RigidAlgebra.RightModules
import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.Mon

/-!
# Algebras from their regular modules

* `TensorCat.RightMod.nonempty_iso_of_regular`: if a module equivalence of the categories of
  right modules of `A` and `B` takes the regular module to the regular module, then `A ≅ B`.

The equivalence takes the multiplication `A ⊙ₗ A ⟶ A`, an action of `A` on the regular module, to
an action of `A` on the regular module of `B`, which is the multiplication by a morphism `A ⟶ B`.
-/

universe v u

open CategoryTheory MonoidalCategory MonoidalLeftAction MonObj

namespace TensorCat.RightMod

open Functor.LaxLeftLinear (μₗ μₗ_associativity μₗ_naturality_left μₗ_naturality_right μₗ_unitality)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A B : C} [MonObj A] [MonObj B]

/-- The multiplication, as a morphism of right modules. -/
def regularMul (A : C) [MonObj A] : A ⊙ₗ regular A ⟶ regular A :=
  ⟨μ, by
    change ((α_ A A A).hom ≫ A ◁ μ[A]) ≫ μ[A] = μ[A] ▷ A ≫ μ[A]
    rw [MonObj.mul_assoc, Category.assoc]⟩

/-- The restriction to `X` of a morphism `X ⊙ₗ B ⟶ B` of right modules. -/
def restrictUnit {X : C} (G : X ⊙ₗ regular B ⟶ regular B) : X ⟶ B :=
  (ρ_ X).inv ≫ X ◁ η[B] ≫ G.1

/-- A morphism out of `X ⊙ₗ B` is multiplication by its restriction. -/
theorem restrictUnit_whiskerRight_mul {X : C} (G : X ⊙ₗ regular B ⟶ regular B) :
    G.1 = restrictUnit G ▷ B ≫ μ[B] := by
  have h : ((α_ X B B).hom ≫ X ◁ μ[B]) ≫ G.1 = G.1 ▷ B ≫ μ[B] := G.2
  symm
  calc restrictUnit G ▷ B ≫ μ[B]
      = (ρ_ X).inv ▷ B ≫ (X ◁ η[B]) ▷ B ≫ G.1 ▷ B ≫ μ[B] := by
        simp only [restrictUnit, comp_whiskerRight, Category.assoc]
    _ = 𝟙 _ ⊗≫ X ◁ (η[B] ▷ B ≫ μ[B]) ≫ G.1 := by rw [← h]; monoidal
    _ = G.1 := by rw [MonObj.one_mul]; monoidal

/-- Precomposing before restricting. -/
theorem restrictUnit_comp {X' X : C} (g : X' ⟶ X) (G : X ⊙ₗ regular B ⟶ regular B) :
    restrictUnit (g ⊵ₗ regular B ≫ G) = g ≫ restrictUnit G := by
  change (ρ_ X').inv ≫ X' ◁ η[B] ≫ g ▷ B ≫ G.1 = g ≫ (ρ_ X).inv ≫ X ◁ η[B] ≫ G.1
  rw [whisker_exchange_assoc, ← rightUnitor_inv_naturality_assoc]

/-- Morphisms out of `X ⊙ₗ B` with the same restriction are equal. -/
theorem restrictUnit_injective {X : C} {G G' : X ⊙ₗ regular B ⟶ regular B}
    (h : restrictUnit G = restrictUnit G') : G = G' :=
  hom_ext (by rw [restrictUnit_whiskerRight_mul G, restrictUnit_whiskerRight_mul G', h])

/-- A morphism out of `X ⊙ₗ A` is a morphism into `A` followed by the multiplication. -/
theorem eq_comp_regularMul {X : C} (G : X ⊙ₗ regular A ⟶ regular A) :
    G = restrictUnit G ⊵ₗ regular A ≫ regularMul A :=
  hom_ext (restrictUnit_whiskerRight_mul G)

variable (Φ : RightMod A ⥤ RightMod B) [Φ.LeftLinear C] (φ : Φ.obj (regular A) ≅ regular B)

/-- A morphism of the regular module of `A` carried to that of `B`. -/
def regularTransport {X : C} (G : X ⊙ₗ regular A ⟶ regular A) : X ⊙ₗ regular B ⟶ regular B :=
  X ⊴ₗ φ.inv ≫ μₗ Φ X (regular A) ≫ Φ.map G ≫ φ.hom

/-- The transport is natural. -/
theorem regularTransport_comp {X' X : C} (g : X' ⟶ X) (G : X ⊙ₗ regular A ⟶ regular A) :
    regularTransport Φ φ (g ⊵ₗ regular A ≫ G) = g ⊵ₗ regular B ≫ regularTransport Φ φ G := by
  simp only [regularTransport, Functor.map_comp, Category.assoc]
  rw [← action_exchange_assoc, reassoc_of% (μₗ_naturality_left Φ g (regular A))]

/-- The transport of two successive actions. -/
theorem regularTransport_action {X Y : C} (G : X ⊙ₗ regular A ⟶ regular A)
    (G' : Y ⊙ₗ regular A ⟶ regular A) :
    regularTransport Φ φ ((αₗ X Y (regular A)).hom ≫ X ⊴ₗ G' ≫ G) =
      (αₗ X Y (regular B)).hom ≫ X ⊴ₗ regularTransport Φ φ G' ≫ regularTransport Φ φ G := by
  simp only [regularTransport, Functor.map_comp, Category.assoc, actionHomRight_comp]
  rw [← actionHomRight_comp_assoc X φ.hom φ.inv, φ.hom_inv_id, actionHomRight_id,
    Category.id_comp, reassoc_of% (μₗ_naturality_right Φ X G'),
    reassoc_of% (μₗ_associativity Φ X Y (regular A)), tensor_actionHomRight, Category.assoc,
    Category.assoc, Iso.inv_hom_id_assoc]

/-- The transport of the unit constraint. -/
theorem regularTransport_unit :
    regularTransport Φ φ (λₗ (regular A)).hom = (λₗ (regular B)).hom := by
  rw [regularTransport, ← reassoc_of% (μₗ_unitality Φ (regular A)),
    ← actionUnitIso_hom_naturality_assoc, φ.inv_hom_id, Category.comp_id]

variable [Φ.IsEquivalence]

/-- The transport is bijective. -/
theorem regularTransport_bijective (X : C) :
    Function.Bijective (regularTransport Φ φ (X := X)) := by
  refine ⟨fun G G' h => Φ.map_injective ?_, fun G => ?_⟩
  · simp only [regularTransport] at h
    rwa [cancel_epi, cancel_epi, cancel_mono] at h
  · refine ⟨Φ.preimage (CategoryTheory.inv (μₗ Φ X (regular A)) ≫ X ⊴ₗ φ.hom ≫ G ≫ φ.inv), ?_⟩
    simp only [regularTransport, Φ.map_preimage, IsIso.hom_inv_id_assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
    rw [← actionHomRight_comp_assoc, φ.inv_hom_id, actionHomRight_id, Category.id_comp]

/-- **A module equivalence matching the regular modules matches the algebras.** -/
theorem nonempty_iso_of_regular {A B : Mon C} (Φ : RightMod A.X ⥤ RightMod B.X) [Φ.LeftLinear C]
    [Φ.IsEquivalence] (φ : Φ.obj (regular A.X) ≅ regular B.X) : Nonempty (A ≅ B) := by
  let a := regularTransport Φ φ (regularMul A.X)
  let f : A.X ⟶ B.X := restrictUnit a
  have key : ∀ {X : C} (g : X ⟶ A.X),
      restrictUnit (regularTransport Φ φ (g ⊵ₗ regular A.X ≫ regularMul A.X)) = g ≫ f :=
    fun g => by rw [regularTransport_comp, restrictUnit_comp]
  have hres : ∀ {X : C} (g : X ⟶ A.X),
      restrictUnit (g ⊵ₗ regular A.X ≫ regularMul A.X) = g := fun g => by
    rw [restrictUnit_comp]
    change g ≫ (ρ_ A.X).inv ≫ A.X ◁ η[A.X] ≫ μ[A.X] = g
    rw [MonObj.mul_one, Iso.inv_hom_id, Category.comp_id]
  have hbij : ∀ X : C, Function.Bijective (fun g : X ⟶ A.X => g ≫ f) := fun X => by
    refine ⟨fun g g' h => ?_, fun h => ?_⟩
    · rw [← hres g, ← hres g']
      exact congrArg restrictUnit ((regularTransport_bijective Φ φ X).1
        (restrictUnit_injective ((key g).trans (h.trans (key g').symm))))
    · obtain ⟨G, hG⟩ := (regularTransport_bijective Φ φ X).2
        ⟨h ▷ B.X ≫ μ[B.X], by
          change ((α_ X B.X B.X).hom ≫ X ◁ μ[B.X]) ≫ h ▷ B.X ≫ μ[B.X] =
            (h ▷ B.X ≫ μ[B.X]) ▷ B.X ≫ μ[B.X]
          rw [Category.assoc, whisker_exchange_assoc, comp_whiskerRight, Category.assoc,
            MonObj.mul_assoc, associator_naturality_left_assoc]⟩
      refine ⟨restrictUnit G, ?_⟩
      change restrictUnit G ≫ f = h
      rw [← key, ← eq_comp_regularMul G, hG]
      change (ρ_ X).inv ≫ X ◁ η[B.X] ≫ h ▷ B.X ≫ μ[B.X] = h
      rw [whisker_exchange_assoc, MonObj.mul_one, rightUnitor_naturality, Iso.inv_hom_id_assoc]
  have : IsIso f := by
    obtain ⟨h, hh⟩ := (hbij B.X).2 (𝟙 B.X)
    refine ⟨h, (hbij A.X).1 ?_, hh⟩
    change (f ≫ h) ≫ f = 𝟙 A.X ≫ f
    rw [Category.assoc, show h ≫ f = 𝟙 B.X from hh, Category.comp_id, Category.id_comp]
  have hone : η[A.X] ≫ f = η[B.X] := by
    rw [← key, show η[A.X] ⊵ₗ regular A.X ≫ regularMul A.X = (λₗ (regular A.X)).hom from
      hom_ext (MonObj.one_mul A.X), regularTransport_unit]
    change (ρ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ η[B.X] ≫ (λ_ B.X).hom = η[B.X]
    rw [leftUnitor_naturality, unitors_inv_equal.symm, Iso.inv_hom_id_assoc]
  have hmul : μ[A.X] ≫ f = (f ⊗ₘ f) ≫ μ[B.X] := by
    rw [← key, show μ[A.X] ⊵ₗ regular A.X ≫ regularMul A.X =
      (αₗ A.X A.X (regular A.X)).hom ≫ A.X ⊴ₗ regularMul A.X ≫ regularMul A.X from
      hom_ext (MonObj.mul_assoc A.X), regularTransport_action]
    change (ρ_ (A.X ⊗ A.X)).inv ≫ (A.X ⊗ A.X) ◁ η[B.X] ≫
      (α_ A.X A.X B.X).hom ≫ A.X ◁ a.1 ≫ a.1 = _
    rw [restrictUnit_whiskerRight_mul a]
    calc (ρ_ (A.X ⊗ A.X)).inv ≫ (A.X ⊗ A.X) ◁ η[B.X] ≫ (α_ A.X A.X B.X).hom ≫
          A.X ◁ (f ▷ B.X ≫ μ[B.X]) ≫ f ▷ B.X ≫ μ[B.X]
        = 𝟙 _ ⊗≫ A.X ◁ (A.X ◁ η[B.X] ≫ f ▷ B.X ≫ μ[B.X]) ≫ f ▷ B.X ≫ μ[B.X] := by monoidal
      _ = 𝟙 _ ⊗≫ A.X ◁ (f ▷ 𝟙_ C ≫ (ρ_ B.X).hom) ≫ f ▷ B.X ≫ μ[B.X] := by
          rw [show A.X ◁ η[B.X] ≫ f ▷ B.X ≫ μ[B.X] = f ▷ 𝟙_ C ≫ (ρ_ B.X).hom by
            rw [whisker_exchange_assoc, MonObj.mul_one]]
      _ = A.X ◁ f ≫ f ▷ B.X ≫ μ[B.X] := by monoidal
      _ = (f ⊗ₘ f) ≫ μ[B.X] := by rw [tensorHom_def', Category.assoc]
  exact ⟨Mon.mkIso (asIso f) hone hmul⟩

end TensorCat.RightMod
