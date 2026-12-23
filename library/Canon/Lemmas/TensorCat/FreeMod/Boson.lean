/-
Free modules over the algebra of a boson of order two.
-/
import Canon.Lemmas.TensorCat.FreeMod.Central
import Canon.Lemmas.TensorCat.FreeMod.Dagger
import Canon.Lemmas.TensorCat.Unitary.BosonAlgebra

/-!
# Free modules over the algebra `𝟙 ⊕ X` of a boson of order two

Let `A` be an algebra on the direct sum of the unit object and of an object `X`, with
multiplication given on `X ⊗ X` by an isomorphism `ε : X ⊗ X ≅ 𝟙` (`TensorCat.IsBosonSum`).
Over `A` the free module on `X` is the free module on the unit object: the inclusion of `X` in
`A` generates `A` as a module.  A morphism of free modules from `V` to `W` has a component
`V ⟶ W` and a component `V ⟶ W ⊗ X`, so the free module functor is full where the second
components vanish.

## Main definitions and results

* `TensorCat.IsBosonSum.freeIso`: the isomorphism of free modules from `X` to `𝟙`.
* `TensorCat.IsBosonSum.freeTensorIso`: for a commutative `A` in a braided category, the
  isomorphism of free modules from `Y ⊗ X` to `Y`.
* `TensorCat.IsBosonSum.eq_inc_of_hom_tensor_eq_zero`: a morphism of free modules from `V` to
  `W` is a morphism of `C` when there is no non-zero morphism `V ⟶ W ⊗ X`.
* `TensorCat.IsBosonSum.faithful_comp_free`, `TensorCat.IsBosonSum.full_comp_free`: the free
  module functor on the values of a functor `G`.
* `TensorCat.IsBosonSum.isDaggerFrobenius`: in a unitary fusion category, the algebra on an
  orthogonal sum with a unitary `ε` is a dagger Frobenius algebra.
-/

open CategoryTheory MonoidalCategory MonObj

universe v u

namespace TensorCat

namespace IsBosonSum

section Kleisli

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  {A : C} [MonObj A] {X : C} {r : X ⟶ A} {p : A ⟶ 𝟙_ C} {q : A ⟶ X} {ε : X ⊗ X ≅ 𝟙_ C}

/-- The snake identity of the isomorphism `ε : X ⊗ X ≅ 𝟙` of the algebra `𝟙 ⊕ X`. -/
theorem inv_whiskerRight_comp_whiskerLeft_hom (h : IsBosonSum A r p q ε) :
    ε.inv ▷ X ≫ (α_ X X X).hom ≫ X ◁ ε.hom = (λ_ X).hom ≫ (ρ_ X).inv := by
  have h1 : (α_ X X X).hom ≫ X ◁ ε.hom = ε.hom ▷ X ≫ (λ_ X).hom ≫ (ρ_ X).inv := by
    rw [← Category.assoc (ε.hom ▷ X), h.assoc]
    simp
  rw [h1, ← comp_whiskerRight_assoc, ε.inv_hom_id, id_whiskerRight, Category.id_comp]

/-- The free module on the summand `X` of the algebra `A = 𝟙 ⊕ X` is isomorphic to the free
module on the unit object, that is to `A` itself: the isomorphism is the inclusion `r` of `X`
in `A`, and its inverse is `ε⁻¹ : 𝟙 ⟶ X ⊗ X` followed by `r` on the second factor. -/
def freeIso (h : IsBosonSum A r p q ε) : (FreeMod.of X : FreeMod A) ≅ FreeMod.of (𝟙_ C) where
  hom := ⟨r ≫ (λ_ A).inv⟩
  inv := ⟨ε.inv ≫ X ◁ r⟩
  hom_inv_id := by
    ext
    have hm : X ◁ r ≫ r ▷ A ≫ μ[A] = ε.hom ≫ η[A] := by
      rw [← h.mul, tensorHom_def', Category.assoc]
    have h1 : (r ≫ (λ_ A).inv) ≫ (ε.inv ≫ X ◁ r) ▷ A ≫ FreeMod.act A X =
        (λ_ X).inv ≫ (𝟙_ C ◁ r ≫ ε.inv ▷ A) ≫ (α_ X X A).hom ≫ X ◁ (r ▷ A ≫ μ[A]) := by
      simp only [FreeMod.act]
      monoidal
    have h2 : (X ⊗ X) ◁ r ≫ (α_ X X A).hom ≫ X ◁ (r ▷ A ≫ μ[A]) =
        (α_ X X X).hom ≫ X ◁ (X ◁ r ≫ r ▷ A ≫ μ[A]) := by
      monoidal
    rw [FreeMod.comp_hom, FreeMod.id_hom, h1, whisker_exchange, Category.assoc, h2, hm,
      MonoidalCategory.whiskerLeft_comp,
      reassoc_of% h.inv_whiskerRight_comp_whiskerLeft_hom, Iso.inv_hom_id_assoc, FreeMod.unit]
  inv_hom_id := by
    ext
    have hm : X ◁ r ≫ r ▷ A ≫ μ[A] = ε.hom ≫ η[A] := by
      rw [← h.mul, tensorHom_def', Category.assoc]
    have h1 : (ε.inv ≫ X ◁ r) ≫ (r ≫ (λ_ A).inv) ▷ A ≫ FreeMod.act A (𝟙_ C) =
        ε.inv ≫ (X ◁ r ≫ r ▷ A ≫ μ[A]) ≫ (λ_ A).inv := by
      simp only [FreeMod.act]
      monoidal
    rw [FreeMod.comp_hom, FreeMod.id_hom, h1, hm, Category.assoc, Iso.inv_hom_id_assoc,
      FreeMod.unit]
    monoidal

variable [MonoidalPreadditive C]

/-- A morphism of free modules over the algebra `A = 𝟙 ⊕ X`, from the free module on `V` to
that on `W`, comes from a morphism `V ⟶ W` of `C` when there is no non-zero morphism
`V ⟶ W ⊗ X`. -/
theorem eq_inc_of_hom_tensor_eq_zero (h : IsBosonSum A r p q ε) {V W : FreeMod A}
    (h0 : ∀ g : V.obj ⟶ W.obj ⊗ X, g = 0) (f : V ⟶ W) :
    f = FreeMod.inc (f.hom ≫ W.obj ◁ p ≫ (ρ_ W.obj).hom) := by
  ext
  have h1 : f.hom = f.hom ≫ W.obj ◁ (p ≫ η[A]) + (f.hom ≫ W.obj ◁ q) ≫ W.obj ◁ r := by
    rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, ← Preadditive.comp_add,
      ← MonoidalPreadditive.whiskerLeft_add, h.total, MonoidalCategory.whiskerLeft_id,
      Category.comp_id]
  rw [h0 (f.hom ≫ W.obj ◁ q), Limits.zero_comp, add_zero] at h1
  rw [FreeMod.inc_hom, FreeMod.unit, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc,
    ← MonoidalCategory.whiskerLeft_comp, ← h1]

end Kleisli

section Functor

open CategoryTheory.Idempotents

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [BraidedCategory C]
  {A : C} [MonObj A] [IsCommMonObj A] {X : C} {r : X ⟶ A} {p : A ⟶ 𝟙_ C} {q : A ⟶ X}
  {ε : X ⊗ X ≅ 𝟙_ C}

/-- The free module on `Y ⊗ X` over the algebra `A = 𝟙 ⊕ X` is isomorphic to the free module
on `Y`. -/
def freeTensorIso (h : IsBosonSum A r p q ε) (Y : FreeMod A) : Y ⊗ FreeMod.of X ≅ Y :=
  whiskerLeftIso Y (show FreeMod.of X ≅ 𝟙_ (FreeMod A) from h.freeIso) ≪≫ ρ_ Y

omit [BraidedCategory C] [IsCommMonObj A] in
/-- The free module functor is faithful on the values of a faithful functor, for the algebra
`A = 𝟙 ⊕ X`. -/
theorem faithful_comp_free (h : IsBosonSum A r p q ε) {D : Type*} [Category D] (G : D ⥤ C)
    [G.Faithful] : (G ⋙ ProjMod.free A).Faithful :=
  haveI := ProjMod.free_faithful h.one_comp_p
  Functor.Faithful.comp G (ProjMod.free A)

omit [BraidedCategory C] [IsCommMonObj A] in
/-- The free module functor is full on the values of a full functor `G`, for the algebra
`A = 𝟙 ⊕ X`, when there is no non-zero morphism `G d ⟶ G d' ⊗ X`. -/
theorem full_comp_free [MonoidalPreadditive C] (h : IsBosonSum A r p q ε) {D : Type*}
    [Category D] (G : D ⥤ C) [G.Full]
    (h0 : ∀ (d d' : D) (g : G.obj d ⟶ G.obj d' ⊗ X), g = 0) : (G ⋙ ProjMod.free A).Full where
  map_surjective {d d'} φ := by
    obtain ⟨a, ha⟩ := G.map_surjective (φ.f.hom ≫ G.obj d' ◁ p ≫ (ρ_ (G.obj d')).hom)
    refine ⟨a, Karoubi.Hom.ext ?_⟩
    change FreeMod.inc (G.map a) = φ.f
    rw [ha]
    exact (h.eq_inc_of_hom_tensor_eq_zero (V := FreeMod.of (G.obj d))
      (W := FreeMod.of (G.obj d')) (h0 d d') φ.f).symm

end Functor

section Dagger

open DaggerCategory

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsUnitaryFusion C]
  {A : C} [MonObj A] {X : C} {r : X ⟶ A} {ε : X ⊗ X ≅ 𝟙_ C}

/-- The algebra on an orthogonal sum `𝟙 ⊕ X` with a unitary isomorphism `ε : X ⊗ X ≅ 𝟙` is a
dagger Frobenius algebra. -/
theorem isDaggerFrobenius (h : IsBosonSum A r (dagger η[A]) (dagger r) ε)
    (hε : dagger ε.hom = ε.inv) : IsDaggerFrobenius A :=
  ⟨h.dagger_mul_frobenius hε⟩

end Dagger

end IsBosonSum

end TensorCat
