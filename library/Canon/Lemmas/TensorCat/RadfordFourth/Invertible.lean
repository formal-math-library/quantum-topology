/-
The value at the unit of the Serre functor is invertible.
-/
import Canon.Lemmas.TensorCat.RadfordFourth.Theta
import Mathlib.CategoryTheory.Preadditive.Schur

/-!
# The value at the unit is invertible

In a finite tensor category with simple unit and a Serre trace on every projective object, the
induced maps of Serre objects are bijective, so tensoring with the value at the unit `D` is fully
faithful on projective objects and `1 ⟶ ᘁD ⊗ D`, `D ⊗ ᘁD ⟶ 1` are isomorphisms.

* `TensorCat.eq_zero_of_whiskerRight_eq_zero`: tensoring with a nonzero object is faithful.
* `TensorCat.Presentation.whiskerLeft_bijective`: full faithfulness on projective objects.
* `TensorCat.Presentation.isIso_coevaluation`, `TensorCat.Presentation.isIso_evaluation`.
-/

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory ExactPairing Limits

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [RigidCategory C]

/-- If the unit is simple and `D` is not zero, only the zero morphism becomes zero after
tensoring on the right with `D`. -/
theorem eq_zero_of_whiskerRight_eq_zero [Simple (𝟙_ C)] {D : C} (hD : ¬ IsZero D) {X Y : C}
    (h : X ⟶ Y) (h0 : h ▷ D = 0) : h = 0 := by
  have hη : η_ D (Dᘁ : C) ≠ 0 := fun e => hD <| by
    rw [IsZero.iff_id_eq_zero]
    have h1 := ExactPairing.evaluation_coevaluation D (Dᘁ : C)
    rw [e, MonoidalPreadditive.zero_whiskerRight, zero_comp] at h1
    have h2 := congrArg (fun t => (λ_ D).inv ≫ t ≫ (ρ_ D).hom) h1
    simpa using h2.symm
  have : Mono (η_ D (Dᘁ : C)) := mono_of_nonzero_from_simple hη
  have := (tensorLeftAdjunction Y Yᘁ).isRightAdjoint
  have : Mono (Y ◁ η_ D (Dᘁ : C)) := (tensorLeft Y).map_mono _
  have e : h ▷ 𝟙_ C ≫ Y ◁ η_ D (Dᘁ : C) = 0 := by
    rw [← whisker_exchange]
    calc X ◁ η_ D (Dᘁ : C) ≫ h ▷ (D ⊗ (Dᘁ : C))
        = X ◁ η_ D (Dᘁ : C) ≫ (α_ X D (Dᘁ : C)).inv ≫ (h ▷ D) ▷ (Dᘁ : C) ≫
            (α_ Y D (Dᘁ : C)).hom := by simp
      _ = 0 := by simp [h0]
  have e' : h ▷ 𝟙_ C = 0 := (cancel_mono (Y ◁ η_ D (Dᘁ : C))).1 (by rw [e, zero_comp])
  rw [← cancel_epi (ρ_ X).hom, ← rightUnitor_naturality, e', zero_comp, comp_zero]

/-- A morphism that becomes an isomorphism after tensoring on the right with a nonzero object is
one, when the unit is simple. -/
theorem isIso_of_isIso_whiskerRight [Simple (𝟙_ C)] {D : C} (hD : ¬ IsZero D) {X Y : C}
    (h : X ⟶ Y) [IsIso (h ▷ D)] : IsIso h := by
  have : Mono h := Preadditive.mono_of_cancel_zero _ fun g hg =>
    eq_zero_of_whiskerRight_eq_zero hD g <| (cancel_mono (h ▷ D)).1 <| by
      rw [← comp_whiskerRight, hg, MonoidalPreadditive.zero_whiskerRight, zero_comp]
  have : Epi h := Preadditive.epi_of_cancel_zero _ fun g hg =>
    eq_zero_of_whiskerRight_eq_zero hD g <| (cancel_epi (h ▷ D)).1 <| by
      rw [← comp_whiskerRight, hg, MonoidalPreadditive.zero_whiskerRight, comp_zero]
  exact isIso_of_mono_of_epi h

omit [MonoidalCategory C] [MonoidalPreadditive C] [RigidCategory C] in
/-- A morphism out of which every morphism from a projective object lifts uniquely is an
isomorphism. -/
theorem isIso_of_bijective_comp [EnoughProjectives C] {X Y : C} (η : X ⟶ Y)
    (h : ∀ R : C, Projective R → Function.Bijective fun g : R ⟶ X => g ≫ η) : IsIso η := by
  have : Mono η := Preadditive.mono_of_cancel_zero _ fun {T} g hg => by
    rw [← cancel_epi (Projective.π T), comp_zero]
    refine (h _ inferInstance).injective ?_
    simp [hg]
  have : Epi η := Preadditive.epi_of_cancel_zero _ fun {T} g hg => by
    obtain ⟨s, hs⟩ := (h _ inferInstance).surjective (Projective.π Y)
    rw [← cancel_epi (Projective.π Y), comp_zero, ← hs, Category.assoc, hg, comp_zero]
  exact isIso_of_mono_of_epi η

variable {k : Type w} [Field k] [Linear k C] [MonoidalLinear k C]

namespace Presentation

variable (A : Presentation k C)

/-- Tensoring with the value at the unit is fully faithful on projective objects. -/
theorem whiskerLeft_bijective
    (hS : ∀ P : C, Projective P → ∃ (Z : C) (t : (P ⟶ Z) →ₗ[k] k), IsSerreTrace t)
    (hfin : ∀ X Y : C, FiniteDimensional k (X ⟶ Y)) (R S : C) [Projective R] [Projective S] :
    Function.Bijective fun g : R ⟶ S => A.obj ◁ g := by
  -- first for double duals
  have key : ∀ P Q : C, Projective P → Projective Q →
      Function.Bijective fun f : P ⟶ Q => A.obj ◁ (fᘁ)ᘁ := by
    intro P Q hP hQ
    obtain ⟨Z, t, ht⟩ := hS P hP
    obtain ⟨Z', t', ht'⟩ := hS Q hQ
    have := A.isIso_right P Pᘁ ((Pᘁ : C)ᘁ : C) ht
    have := A.isIso_right Q Qᘁ ((Qᘁ : C)ᘁ : C) ht'
    have := hfin P Q
    have hnat : ∀ f : P ⟶ Q, A.obj ◁ (fᘁ)ᘁ =
        A.right P Pᘁ ((Pᘁ : C)ᘁ : C) ht ≫ ht.map ht' f ≫
          inv (A.right Q Qᘁ ((Qᘁ : C)ᘁ : C) ht') := fun f => by
      rw [← Category.assoc, IsIso.eq_comp_inv]
      exact A.right_naturality (areMates_rightAdjointMate f) (areMates_rightAdjointMate _) ht ht'
    refine ⟨fun f f' e => ?_, fun g => ?_⟩
    · have e' : A.obj ◁ (fᘁ)ᘁ = A.obj ◁ (f'ᘁ)ᘁ := e
      rw [hnat, hnat, cancel_epi, cancel_mono] at e'
      exact (ht.map_bijective ht').injective e'
    · obtain ⟨f, hf⟩ := (ht.map_bijective ht').surjective
        (inv (A.right P Pᘁ ((Pᘁ : C)ᘁ : C) ht) ≫ g ≫ A.right Q Qᘁ ((Qᘁ : C)ᘁ : C) ht')
      refine ⟨f, ?_⟩
      change A.obj ◁ (fᘁ)ᘁ = g
      have hf' : ht.map ht' f = _ := hf
      rw [hnat, hf']
      simp
  have hT := doubleDualFunctor_isEquivalence (C := C) fun X => ⟨inferInstance⟩
  let T := (doubleDualFunctor C).asEquivalence
  let P := T.inverse.obj R
  let Q := T.inverse.obj S
  have hP : Projective P := (T.symm.map_projective_iff R).2 inferInstance
  have hQ : Projective Q := (T.symm.map_projective_iff S).2 inferInstance
  let a : ((Pᘁ : C)ᘁ : C) ≅ R := T.counitIso.app R
  let b : ((Qᘁ : C)ᘁ : C) ≅ S := T.counitIso.app S
  refine ⟨fun g g' e => ?_, fun u => ?_⟩
  · obtain ⟨f, hf⟩ := (doubleDualFunctor C).map_surjective (a.hom ≫ g ≫ b.inv)
    obtain ⟨f', hf'⟩ := (doubleDualFunctor C).map_surjective (a.hom ≫ g' ≫ b.inv)
    have hf₂ : (fᘁ)ᘁ = a.hom ≫ g ≫ b.inv := hf
    have hf'₂ : (f'ᘁ)ᘁ = a.hom ≫ g' ≫ b.inv := hf'
    have e' : A.obj ◁ g = A.obj ◁ g' := e
    have hff : f = f' := (key P Q hP hQ).injective <| by
      rw [hf₂, hf'₂]
      simp only [MonoidalCategory.whiskerLeft_comp, e']
    rw [hff, hf'₂, cancel_epi, cancel_mono] at hf₂
    exact hf₂.symm
  · obtain ⟨f, hf⟩ := (key P Q hP hQ).surjective (A.obj ◁ a.hom ≫ u ≫ A.obj ◁ b.inv)
    have hf' : A.obj ◁ (fᘁ)ᘁ = A.obj ◁ a.hom ≫ u ≫ A.obj ◁ b.inv := hf
    refine ⟨a.inv ≫ (fᘁ)ᘁ ≫ b.hom, ?_⟩
    change A.obj ◁ (a.inv ≫ (fᘁ)ᘁ ≫ b.hom) = u
    simp [MonoidalCategory.whiskerLeft_comp, hf']

variable [Simple (𝟙_ C)] [EnoughProjectives C]
  (hS : ∀ P : C, Projective P → ∃ (Z : C) (t : (P ⟶ Z) →ₗ[k] k), IsSerreTrace t)
  (hfin : ∀ X Y : C, FiniteDimensional k (X ⟶ Y))

include hS hfin in
/-- The coevaluation `1 ⟶ ᘁD ⊗ D` of the value at the unit is an isomorphism. -/
theorem isIso_coevaluation : IsIso (η_ (ᘁA.obj : C) A.obj) := by
  have := A.epi
  have := A.projective
  have hP0 : ¬ IsZero A.P₀ := fun h => Simple.not_isZero (𝟙_ C) (IsZero.of_epi A.p h)
  have : IsIso (η_ (ᘁA.obj : C) A.obj ▷ A.P₀) := by
    refine isIso_of_bijective_comp _ fun R hR => ?_
    have hfun : (fun g : R ⟶ 𝟙_ C ⊗ A.P₀ => g ≫ η_ (ᘁA.obj : C) A.obj ▷ A.P₀) =
        (fun x => x ≫ (α_ (ᘁA.obj : C) A.obj A.P₀).inv) ∘
          (tensorLeftHomEquiv R (ᘁA.obj : C) A.obj (A.obj ⊗ A.P₀)) ∘
            (fun g => A.obj ◁ g) ∘ fun x => x ≫ (λ_ A.P₀).hom := by
      funext g
      simp only [Function.comp_apply, tensorLeftHomEquiv, Equiv.coe_fn_mk]
      calc g ≫ η_ (ᘁA.obj : C) A.obj ▷ A.P₀
          = 𝟙 _ ⊗≫ (𝟙_ C ◁ (g ≫ (λ_ A.P₀).hom) ≫
              η_ (ᘁA.obj : C) A.obj ▷ A.P₀) ⊗≫ 𝟙 _ := by monoidal
        _ = _ := by rw [whisker_exchange]; monoidal
    rw [hfun]
    exact ((Iso.homToEquiv (α_ (ᘁA.obj : C) A.obj A.P₀).symm).bijective.comp
      (Equiv.bijective _)).comp ((A.whiskerLeft_bijective hS hfin R A.P₀).comp
        (Iso.homToEquiv (λ_ A.P₀)).bijective)
  exact isIso_of_isIso_whiskerRight hP0 _

include hS hfin in
/-- The value at the unit is not zero. -/
theorem not_isZero_obj : ¬ IsZero A.obj := fun h => by
  have := A.isIso_coevaluation hS hfin
  have h' : IsZero ((ᘁA.obj : C) ⊗ A.obj) := (tensorLeft (ᘁA.obj : C)).map_isZero h
  exact Simple.not_isZero (𝟙_ C) (h'.of_iso (asIso (η_ (ᘁA.obj : C) A.obj)))

include hS hfin in
/-- The evaluation `D ⊗ ᘁD ⟶ 1` of the value at the unit is an isomorphism. -/
theorem isIso_evaluation : IsIso (ε_ (ᘁA.obj : C) A.obj) := by
  have := A.isIso_coevaluation hS hfin
  have : IsIso (ε_ (ᘁA.obj : C) A.obj ▷ A.obj) := by
    have h : IsIso (A.obj ◁ η_ (ᘁA.obj : C) A.obj ≫ (α_ _ _ _).inv ≫
        ε_ (ᘁA.obj : C) A.obj ▷ A.obj) := by
      rw [ExactPairing.coevaluation_evaluation]; infer_instance
    have h2 := IsIso.of_isIso_comp_left (A.obj ◁ η_ (ᘁA.obj : C) A.obj)
      ((α_ _ _ _).inv ≫ ε_ (ᘁA.obj : C) A.obj ▷ A.obj)
    exact IsIso.of_isIso_comp_left (α_ A.obj (ᘁA.obj : C) A.obj).inv _
  exact isIso_of_isIso_whiskerRight (A.not_isZero_obj hS hfin) _

end Presentation

end TensorCat
