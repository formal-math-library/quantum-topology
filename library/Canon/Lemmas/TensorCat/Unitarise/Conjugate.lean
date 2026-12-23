/-
Conjugating a functor by a family of automorphisms of its values, and when the result is a
unitary monoidal functor.
-/
import Canon.Lemmas.TensorCat.SimpleUnit
import Canon.Lemmas.TensorCat.Unitary
import Canon.TensorCat.UnitaryModule
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Conjugating a functor by automorphisms of its values

Let `F : C ⥤ D` be a functor and `w X : F X ≅ F X` a family of automorphisms of its values,
not necessarily natural.  The conjugated functor `TensorCat.conjFunctor F w` is `F` on objects
and `f ↦ (w X)⁻¹ ≫ F f ≫ w Y` on morphisms; the family `w` is a natural isomorphism from `F`
to it (`TensorCat.conjFunctorIso`), along which a monoidal structure of `F`, braided when that
of `F` is, is transported.

For categories with daggers, whether the conjugated functor commutes with the daggers and has
unitary structure isomorphisms depends only on the endomorphisms `R X = w X ≫ (w X)†`:

* `TensorCat.isDaggerFunctor_conjFunctor`: it commutes with the daggers when
  `F (f†) ≫ R X = R Y ≫ (F f)†` for every `f : X ⟶ Y`;
* `TensorCat.dagger_μ_conjFunctor`: its tensor isomorphisms are unitary when
  `μ ≫ R (X ⊗ Y) ≫ μ† = R X ⊗ R Y`;
* `TensorCat.dagger_ε_of_dagger_μ`: a monoidal functor between unitary fusion categories that
  commutes with the daggers and has unitary tensor isomorphisms has a unitary unit isomorphism.
-/

universe v₁ u₁ v₂ u₂

namespace TensorCat

open CategoryTheory MonoidalCategory DaggerCategory

section Conj

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- The functor `F` conjugated by a family of automorphisms `w X` of its values: `F` on objects
and `f ↦ (w X)⁻¹ ≫ F f ≫ w Y` on morphisms.  The family `w` need not be natural. -/
@[simps]
def conjFunctor (F : C ⥤ D) (w : ∀ X, F.obj X ≅ F.obj X) : C ⥤ D where
  obj := F.obj
  map {X Y} f := (w X).inv ≫ F.map f ≫ (w Y).hom

/-- The family `w` is a natural isomorphism from `F` to the functor conjugated by `w`. -/
@[simps!]
def conjFunctorIso (F : C ⥤ D) (w : ∀ X, F.obj X ≅ F.obj X) : F ≅ conjFunctor F w :=
  NatIso.ofComponents w fun {X Y} f => by
    change F.map f ≫ (w Y).hom = (w X).hom ≫ (w X).inv ≫ F.map f ≫ (w Y).hom
    rw [Iso.hom_inv_id_assoc]

variable [MonoidalCategory C] [MonoidalCategory D]

/-- The monoidal structure of `F` transported to the conjugated functor along `w`. -/
instance conjFunctorMonoidal (F : C ⥤ D) [F.Monoidal] (w : ∀ X, F.obj X ≅ F.obj X) :
    (conjFunctor F w).Monoidal :=
  Functor.Monoidal.transport (conjFunctorIso F w)

/-- The family `w` is a monoidal natural isomorphism from `F` to the conjugated functor. -/
instance isMonoidal_conjFunctorIso (F : C ⥤ D) [F.Monoidal] (w : ∀ X, F.obj X ≅ F.obj X) :
    NatTrans.IsMonoidal (conjFunctorIso F w).hom :=
  Functor.Monoidal.natTransIsMonoidal_of_transport (conjFunctorIso F w)

/-- The conjugate of a braided functor is braided. -/
instance conjFunctorBraided [BraidedCategory C] [BraidedCategory D] (F : C ⥤ D) [F.Braided]
    (w : ∀ X, F.obj X ≅ F.obj X) : (conjFunctor F w).Braided :=
  { conjFunctorMonoidal F w with
    braided := fun X Y => by
      change (((w X).inv ⊗ₘ (w Y).inv) ≫ Functor.LaxMonoidal.μ F X Y ≫ (w (X ⊗ Y)).hom) ≫
          (w (X ⊗ Y)).inv ≫ F.map (β_ X Y).hom ≫ (w (Y ⊗ X)).hom =
        (β_ (F.obj X) (F.obj Y)).hom ≫
          ((w Y).inv ⊗ₘ (w X).inv) ≫ Functor.LaxMonoidal.μ F Y X ≫ (w (Y ⊗ X)).hom
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
      rw [Functor.LaxBraided.braided_assoc, BraidedCategory.braiding_naturality_assoc] }

end Conj

section Dagger

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear ℂ C] [DaggerCategory C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear ℂ D] [DaggerCategory D]

/-- The conjugated functor commutes with the daggers as soon as the endomorphisms
`R X = w X ≫ (w X)†` satisfy `F (f†) ≫ R X = R Y ≫ (F f)†` for every `f : X ⟶ Y`. -/
theorem isDaggerFunctor_conjFunctor (F : C ⥤ D) (w : ∀ X, F.obj X ≅ F.obj X)
    (h : ∀ {X Y : C} (f : X ⟶ Y), F.map (dagger f) ≫ (w X).hom ≫ dagger (w X).hom =
      (w Y).hom ≫ dagger (w Y).hom ≫ dagger (F.map f)) :
    IsDaggerFunctor (conjFunctor F w) := by
  intro X Y f
  change (w Y).inv ≫ F.map (dagger f) ≫ (w X).hom = dagger ((w X).inv ≫ F.map f ≫ (w Y).hom)
  rw [dagger_comp, dagger_comp, Category.assoc]
  calc (w Y).inv ≫ F.map (dagger f) ≫ (w X).hom
      = (w Y).inv ≫ (F.map (dagger f) ≫ (w X).hom ≫ dagger (w X).hom) ≫ dagger (w X).inv := by
        simp only [Category.assoc]
        rw [dagger_hom_comp_dagger_inv, Category.comp_id]
    _ = dagger (w Y).hom ≫ dagger (F.map f) ≫ dagger (w X).inv := by
        rw [h f]
        simp only [Category.assoc, Iso.inv_hom_id_assoc]

variable [MonoidalCategory C] [MonoidalCategory D] [IsFusion ℂ D] [IsUnitaryFusion D]

omit [Preadditive C] [Linear ℂ C] [DaggerCategory C] in
/-- The tensor isomorphisms of the conjugated functor are unitary as soon as the endomorphisms
`R X = w X ≫ (w X)†` satisfy `μ ≫ R (X ⊗ Y) ≫ μ† = R X ⊗ R Y`. -/
theorem dagger_μ_conjFunctor (F : C ⥤ D) [F.Monoidal] (w : ∀ X, F.obj X ≅ F.obj X)
    (h : ∀ X Y : C, Functor.LaxMonoidal.μ F X Y ≫ ((w (X ⊗ Y)).hom ≫ dagger (w (X ⊗ Y)).hom) ≫
      dagger (Functor.LaxMonoidal.μ F X Y) =
        ((w X).hom ≫ dagger (w X).hom) ⊗ₘ ((w Y).hom ≫ dagger (w Y).hom)) (X Y : C) :
    dagger (Functor.LaxMonoidal.μ (conjFunctor F w) X Y) =
      Functor.OplaxMonoidal.δ (conjFunctor F w) X Y := by
  have key : Functor.LaxMonoidal.μ (conjFunctor F w) X Y ≫
      dagger (Functor.LaxMonoidal.μ (conjFunctor F w) X Y) = 𝟙 _ := by
    change (((w X).inv ⊗ₘ (w Y).inv) ≫ Functor.LaxMonoidal.μ F X Y ≫ (w (X ⊗ Y)).hom) ≫
      dagger (((w X).inv ⊗ₘ (w Y).inv) ≫ Functor.LaxMonoidal.μ F X Y ≫ (w (X ⊗ Y)).hom) =
        𝟙 (F.obj X ⊗ F.obj Y)
    rw [dagger_comp, dagger_comp, IsUnitaryFusion.dagger_tensorHom]
    calc (((w X).inv ⊗ₘ (w Y).inv) ≫ Functor.LaxMonoidal.μ F X Y ≫ (w (X ⊗ Y)).hom) ≫
          (dagger (w (X ⊗ Y)).hom ≫ dagger (Functor.LaxMonoidal.μ F X Y)) ≫
            (dagger (w X).inv ⊗ₘ dagger (w Y).inv)
        = ((w X).inv ⊗ₘ (w Y).inv) ≫ (Functor.LaxMonoidal.μ F X Y ≫
            ((w (X ⊗ Y)).hom ≫ dagger (w (X ⊗ Y)).hom) ≫ dagger (Functor.LaxMonoidal.μ F X Y)) ≫
              (dagger (w X).inv ⊗ₘ dagger (w Y).inv) := by
          simp only [Category.assoc]
      _ = 𝟙 _ := by
          rw [h X Y, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
          simp only [Category.assoc, Iso.inv_hom_id_assoc, dagger_hom_comp_dagger_inv,
            tensorHom_id, id_whiskerRight]
  calc dagger (Functor.LaxMonoidal.μ (conjFunctor F w) X Y)
      = Functor.OplaxMonoidal.δ (conjFunctor F w) X Y ≫
          Functor.LaxMonoidal.μ (conjFunctor F w) X Y ≫
            dagger (Functor.LaxMonoidal.μ (conjFunctor F w) X Y) := by
        rw [Functor.Monoidal.δ_μ_assoc]
    _ = Functor.OplaxMonoidal.δ (conjFunctor F w) X Y := by rw [key, Category.comp_id]

variable [IsFusion ℂ C] [IsUnitaryFusion C]

/-- A monoidal functor between unitary fusion categories that commutes with the daggers and has
unitary tensor isomorphisms has a unitary unit isomorphism: by the unit axiom `ε ⊗ 𝟙` is a
composite of unitary isomorphisms, and the endomorphisms of the unit object are scalars. -/
theorem dagger_ε_of_dagger_μ (G : C ⥤ D) [G.Monoidal] (hG : IsDaggerFunctor G)
    (hμ : ∀ X Y : C, dagger (Functor.LaxMonoidal.μ G X Y) = Functor.OplaxMonoidal.δ G X Y) :
    dagger (Functor.LaxMonoidal.ε G) = Functor.OplaxMonoidal.η G := by
  have : MonoidalPreadditive D := IsMultitensor.monoidalPreadditiveB ℂ
  have : MonoidalLinear ℂ D := IsMultitensor.monoidalLinear
  have hU : Function.Bijective (algebraMap ℂ (End (𝟙_ D))) := IsTensor.unit_end
  -- the unit axiom at the unit object
  have hunit := Functor.LaxMonoidal.left_unitality G (𝟙_ C)
  -- `ε ▷ G 𝟙` is unitary
  have h1 : Functor.LaxMonoidal.ε G ▷ G.obj (𝟙_ C) =
      (λ_ (G.obj (𝟙_ C))).hom ≫ G.map (λ_ (𝟙_ C)).inv ≫ Functor.OplaxMonoidal.δ G (𝟙_ C) (𝟙_ C) := by
    rw [hunit]
    simp only [Category.assoc]
    rw [← G.map_comp_assoc, Iso.hom_inv_id, G.map_id, Category.id_comp,
      Functor.Monoidal.μ_δ, Category.comp_id]
  have h2 : (Functor.LaxMonoidal.ε G ≫ dagger (Functor.LaxMonoidal.ε G)) ▷ G.obj (𝟙_ C) =
      𝟙 _ := by
    have h3 : dagger (Functor.OplaxMonoidal.δ G (𝟙_ C) (𝟙_ C)) =
        Functor.LaxMonoidal.μ G (𝟙_ C) (𝟙_ C) := by rw [← hμ, dagger_dagger]
    rw [comp_whiskerRight, ← IsUnitaryFusion.dagger_whiskerRight, h1, dagger_comp, dagger_comp,
      IsUnitaryFusion.dagger_leftUnitor, h3, ← hG, IsUnitaryFusion.dagger_leftUnitor_inv]
    simp only [Category.assoc]
    rw [Functor.Monoidal.δ_μ_assoc, ← G.map_comp_assoc, Iso.inv_hom_id, G.map_id,
      Category.id_comp, Iso.hom_inv_id]
  obtain ⟨z, hz⟩ := hU.2 (Functor.LaxMonoidal.ε G ≫ dagger (Functor.LaxMonoidal.ε G))
  have hz' : z • 𝟙 (𝟙_ D) = Functor.LaxMonoidal.ε G ≫ dagger (Functor.LaxMonoidal.ε G) := by
    rw [← hz]
    rfl
  have hne : 𝟙 (𝟙_ D ⊗ G.obj (𝟙_ C)) ≠ 0 := by
    intro h0
    have h3 : 𝟙 (G.obj (𝟙_ C)) = 0 := by
      rw [← cancel_epi (λ_ (G.obj (𝟙_ C))).hom, ← cancel_mono (λ_ (G.obj (𝟙_ C))).inv]
      simp only [Category.comp_id, Iso.hom_inv_id, Limits.comp_zero, Limits.zero_comp]
      exact h0
    have h4 : 𝟙 (𝟙_ D) = 0 := by
      rw [← Functor.Monoidal.ε_η G, ← Category.comp_id (Functor.LaxMonoidal.ε G), h3,
        Limits.comp_zero, Limits.zero_comp]
    have := IsFusion.simple_unit ℂ D
    exact (id_nonzero (𝟙_ D)) h4
  have hz1 : z = 1 := by
    rw [← hz', MonoidalLinear.smul_whiskerRight, id_whiskerRight] at h2
    have h5 : (z - 1) • 𝟙 (𝟙_ D ⊗ G.obj (𝟙_ C)) = 0 := by rw [sub_smul, h2, one_smul, sub_self]
    rcases smul_eq_zero.1 h5 with h6 | h6
    · exact sub_eq_zero.1 h6
    · exact absurd h6 hne
  have key : Functor.LaxMonoidal.ε G ≫ dagger (Functor.LaxMonoidal.ε G) = 𝟙 _ := by
    rw [← hz', hz1, one_smul]
  calc dagger (Functor.LaxMonoidal.ε G)
      = Functor.OplaxMonoidal.η G ≫ Functor.LaxMonoidal.ε G ≫
          dagger (Functor.LaxMonoidal.ε G) := by rw [Functor.Monoidal.η_ε_assoc]
    _ = Functor.OplaxMonoidal.η G := by rw [key, Category.comp_id]

end Dagger

end TensorCat
