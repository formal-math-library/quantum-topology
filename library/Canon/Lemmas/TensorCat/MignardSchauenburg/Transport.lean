import Canon.Lemmas.TensorCat.CentralizerFunctor
import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Endomorphisms of tensor products under a braided functor

A linear monoidal functor `F` gives an algebra homomorphism from the endomorphisms of `X ⊗ Y`
to those of `F X ⊗ F Y`. For a braided functor it carries the double braiding and, for `X = Y`,
the braiding to those of the images.

For an object `η` and a morphism `φ : η ⊗ X ⟶ X`, an endomorphism `R` of `X ⊗ X` is a shift of
`φ` when it carries the action of `η` on the second factor, reached by the braiding, to the action
on the first factor. Shifts are preserved by braided functors, so every polynomial relation
between a shift and a double braiding is preserved by linear braided functors.
-/

universe w v₁ v₂ u₁ u₂

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace TensorCat

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

section Linear

variable (k : Type w) [CommRing k] [Preadditive C] [Linear k C] [Preadditive D] [Linear k D]
  (F : C ⥤ D) [F.Monoidal] [F.Additive] [F.Linear k]

/-- The algebra homomorphism from the endomorphisms of `X ⊗ Y` to those of `F X ⊗ F Y` given by
a linear monoidal functor `F` and its tensorator. -/
def tensorEndMap (X Y : C) : End (X ⊗ Y) →ₐ[k] End (F.obj X ⊗ F.obj Y) :=
  AlgHom.ofLinearMap
    { toFun := fun f => μ F X Y ≫ F.map f ≫ δ F X Y
      map_add' := fun f g => by simp [F.map_add]
      map_smul' := fun c f => by simp [F.map_smul] }
    (by simp [End.one_def])
    (fun f g => by simp [End.mul_def])

/-- The defining formula of `TensorCat.tensorEndMap`. -/
theorem tensorEndMap_apply (X Y : C) (f : End (X ⊗ Y)) :
    tensorEndMap k F X Y f = μ F X Y ≫ F.map f ≫ δ F X Y :=
  rfl

end Linear

variable [BraidedCategory C] [BraidedCategory D]

/-- `R` is a shift of `φ : η ⊗ X ⟶ X` when `φ` on the first factor of `X ⊗ X` is `φ` on the
second factor, reached by the braiding of `η` past the first, followed by `R`. -/
def IsShift {η X : C} (φ : η ⊗ X ⟶ X) (R : X ⊗ X ⟶ X ⊗ X) : Prop :=
  φ ▷ X = (β_ η X).hom ▷ X ≫ (α_ X η X).hom ≫ X ◁ φ ≫ R

/-- A braided functor carries a shift of `φ` to a shift of the transported morphism. -/
theorem IsShift.map (F : C ⥤ D) [F.Braided] {η X : C} {φ : η ⊗ X ⟶ X} {R : X ⊗ X ⟶ X ⊗ X}
    (h : IsShift φ R) :
    IsShift (μ F η X ≫ F.map φ) (μ F X X ≫ F.map R ≫ δ F X X) := by
  have e := congrArg F.map h
  simp only [F.map_comp, Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_whiskerLeft,
    Functor.Monoidal.map_associator, Category.assoc, Functor.Monoidal.μ_δ_assoc,
    Functor.map_braiding] at e
  have e' := congrArg
    (fun f => μ F η X ▷ F.obj X ≫ μ F (η ⊗ X) X ≫ f ≫ δ F X X) e
  simp only [Category.assoc, Functor.Monoidal.μ_δ, Functor.Monoidal.μ_δ_assoc,
    Category.comp_id] at e'
  unfold IsShift
  simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [e']
  simp

section Linear

variable (k : Type w) [CommRing k] [Preadditive C] [Linear k C] [Preadditive D] [Linear k D]
  (F : C ⥤ D) [F.Braided] [F.Additive] [F.Linear k]

/-- A linear braided functor carries the double braiding to the double braiding. -/
theorem tensorEndMap_doubleBraiding (X Y : C) :
    tensorEndMap k F X Y ((β_ X Y).hom ≫ (β_ Y X).hom) =
      (β_ (F.obj X) (F.obj Y)).hom ≫ (β_ (F.obj Y) (F.obj X)).hom := by
  rw [tensorEndMap_apply, map_doubleBraiding]
  simp

/-- A linear braided functor carries the braiding of an object with itself to the braiding of
its image with itself. -/
theorem tensorEndMap_braiding (X : C) :
    tensorEndMap k F X X (β_ X X).hom = (β_ (F.obj X) (F.obj X)).hom := by
  rw [tensorEndMap_apply, Functor.map_braiding]
  simp

/-- A power of a self-braiding that is a scalar stays the same scalar under a linear braided
functor. -/
theorem braiding_pow_map_eq_smul {X : C} {n : ℕ} {c : k}
    (h : End.of (β_ X X).hom ^ n = c • (1 : End (X ⊗ X))) :
    End.of (β_ (F.obj X) (F.obj X)).hom ^ n = c • (1 : End (F.obj X ⊗ F.obj X)) := by
  rw [← tensorEndMap_braiding k F X, ← map_pow, h, map_smul, map_one]

/-- If a double braiding is a polynomial in a shift, then the double braiding of the image is
the same polynomial in a shift of the transported morphism. -/
theorem exists_isShift_map_aeval {η X : C} {φ : η ⊗ X ⟶ X} {R : End (X ⊗ X)}
    (h : IsShift φ R) {P : Polynomial k}
    (hP : Polynomial.aeval R P = (β_ X X).hom ≫ (β_ X X).hom) :
    ∃ R' : End (F.obj X ⊗ F.obj X), IsShift (μ F η X ≫ F.map φ) R' ∧
      Polynomial.aeval R' P = (β_ (F.obj X) (F.obj X)).hom ≫ (β_ (F.obj X) (F.obj X)).hom := by
  refine ⟨tensorEndMap k F X X R, h.map F, ?_⟩
  rw [Polynomial.aeval_algHom_apply, hP, tensorEndMap_doubleBraiding]

end Linear

section Iso

/-- A shift is carried to a shift by isomorphisms of the two objects. -/
theorem IsShift.congr_iso {η η' X X' : C} (a : η ≅ η') (b : X ≅ X') {φ : η ⊗ X ⟶ X}
    {R : X ⊗ X ⟶ X ⊗ X} (h : IsShift φ R) :
    IsShift ((a.inv ⊗ₘ b.inv) ≫ φ ≫ b.hom) ((b.inv ⊗ₘ b.inv) ≫ R ≫ (b.hom ⊗ₘ b.hom)) := by
  unfold IsShift at h ⊢
  have e := congrArg (fun f => ((a.inv ⊗ₘ b.inv) ⊗ₘ b.inv) ≫ f ≫ (b.hom ⊗ₘ b.hom)) h
  have e1 : ((a.inv ⊗ₘ b.inv) ⊗ₘ b.inv) ≫ φ ▷ X ≫ (b.hom ⊗ₘ b.hom) =
      ((a.inv ⊗ₘ b.inv) ≫ φ ≫ b.hom) ▷ X' := by
    rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
    simp
  rw [← e1, e, ← tensorHom_id (β_ η' X').hom, ← id_tensorHom X']
  have e2 : ((a.inv ⊗ₘ b.inv) ⊗ₘ b.inv) ≫ (β_ η X).hom ▷ X =
      (β_ η' X').hom ▷ X' ≫ ((b.inv ⊗ₘ a.inv) ⊗ₘ b.inv) := by
    rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      BraidedCategory.braiding_naturality]
    simp
  simp only [Category.assoc]
  rw [reassoc_of% e2, associator_naturality_assoc, ← id_tensorHom X φ,
    tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, tensorHom_id]
  simp

variable (k : Type w) [CommRing k] [Preadditive C] [Linear k C]

/-- A polynomial relation between a shift and a double braiding is carried to isomorphic
objects. -/
theorem exists_isShift_congr_iso_aeval {η η' X X' : C} (a : η ≅ η') (b : X ≅ X')
    {φ : η ⊗ X ⟶ X} {R : End (X ⊗ X)} (h : IsShift φ R) {P : Polynomial k}
    (hP : Polynomial.aeval R P = (β_ X X).hom ≫ (β_ X X).hom) :
    ∃ R' : End (X' ⊗ X'), IsShift ((a.inv ⊗ₘ b.inv) ≫ φ ≫ b.hom) R' ∧
      Polynomial.aeval R' P = (β_ X' X').hom ≫ (β_ X' X').hom := by
  let Φ : End (X ⊗ X) →ₐ[k] End (X' ⊗ X') := AlgHom.ofLinearMap
    { toFun := fun f => (b ⊗ᵢ b).inv ≫ f ≫ (b ⊗ᵢ b).hom
      map_add' := fun f g =>
        (congrArg (_ ≫ ·) (Preadditive.add_comp _ _ _ f g _)).trans
          (Preadditive.comp_add _ _ _ _ _ _)
      map_smul' := fun c f =>
        (congrArg (_ ≫ ·) (Linear.smul_comp _ _ _ c f _)).trans (Linear.comp_smul _ _ _ _ c _) }
    (by
      change (b ⊗ᵢ b).inv ≫ 𝟙 (X ⊗ X) ≫ (b ⊗ᵢ b).hom = 𝟙 (X' ⊗ X')
      rw [Category.id_comp, Iso.inv_hom_id])
    (fun f g => by
      change (b ⊗ᵢ b).inv ≫ (g ≫ f) ≫ (b ⊗ᵢ b).hom =
        ((b ⊗ᵢ b).inv ≫ g ≫ (b ⊗ᵢ b).hom) ≫ (b ⊗ᵢ b).inv ≫ f ≫ (b ⊗ᵢ b).hom
      simp only [Category.assoc, Iso.hom_inv_id_assoc])
  refine ⟨Φ R, ?_, ?_⟩
  · exact h.congr_iso a b
  · rw [Polynomial.aeval_algHom_apply, hP]
    change (b.inv ⊗ₘ b.inv) ≫ ((β_ X X).hom ≫ (β_ X X).hom) ≫ (b.hom ⊗ₘ b.hom) = _
    simp only [Category.assoc]
    rw [BraidedCategory.braiding_naturality_assoc, BraidedCategory.braiding_naturality_assoc,
      tensorHom_comp_tensorHom]
    simp

end Iso

end TensorCat
