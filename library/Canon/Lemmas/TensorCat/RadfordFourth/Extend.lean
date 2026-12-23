/-
Natural transformations of right exact functors are determined by, and extend from, their
components at projective objects.
-/
import Canon.Lemmas.CategoryTheory.DualityFunctor
import Canon.TensorCat.PivotalStructure
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.CategoryTheory.Abelian.Projective.Resolution
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Extension from projective objects

Let `C` be an abelian category with enough projectives.

* `CategoryTheory.natTrans_ext_of_projective`: two natural transformations out of a functor that
  preserves epimorphisms are equal if they agree at projective objects.
* `CategoryTheory.exists_natTrans_of_projective`, `CategoryTheory.exists_natIso_of_projective`: a
  family of morphisms, or of isomorphisms, between the values of right exact functors at
  projective objects that is natural in the morphisms between projective objects extends to all
  of `C`.
* `CategoryTheory.unit_comp_app_eq_of_tensor`: for a natural isomorphism of monoidal functors
  compatibility with the tensor product of two units gives compatibility with the units.

* `CategoryTheory.preservesFiniteColimits_tensorLeft_of_exactPairing`,
  `CategoryTheory.preservesFiniteColimits_tensorRight_of_exactPairing`,
  `CategoryTheory.doubleDualFunctor_isEquivalence`: in a rigid category tensor products with a
  fixed object are right exact and the double dual is an equivalence, so exact.

This is how an isomorphism between a conjugation and the fourth dual of a finite tensor category,
constructed on projective objects by a trace, is spread to the whole category.
-/

namespace CategoryTheory

open Limits MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

universe v₁ v₂ u₁ u₂

section Extend

variable {C : Type u₁} [Category.{v₁} C] [EnoughProjectives C]
  {D : Type u₂} [Category.{v₂} D] {F G : C ⥤ D}

/-- Two morphisms out of `F X` that agree after composition with `F` of an epimorphism from a
projective object are equal; so natural transformations out of a functor preserving epimorphisms
are determined at projective objects. -/
theorem natTrans_ext_of_projective [F.PreservesEpimorphisms] {a b : F ⟶ G}
    (h : ∀ P : C, Projective P → a.app P = b.app P) : a = b := by
  ext X
  rw [← cancel_epi (F.map (Projective.π X)), a.naturality, b.naturality,
    h _ inferInstance]

end Extend

section Extension

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [EnoughProjectives C]
  {D : Type u₂} [Category.{v₂} D] [HasZeroMorphisms D] {F G : C ⥤ D}

/-- A family of morphisms between the values of two functors at projective objects, natural in
morphisms between projective objects, extends to a natural transformation if the first functor
is right exact. -/
theorem exists_natTrans_of_projective [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
    [PreservesFiniteColimits F] (φ : ∀ P : C, Projective P → (F.obj P ⟶ G.obj P))
    (hφ : ∀ (P Q : C) (hP : Projective P) (hQ : Projective Q) (f : P ⟶ Q),
      F.map f ≫ φ Q hQ = φ P hP ≫ G.map f) :
    ∃ a : F ⟶ G, ∀ (P : C) (hP : Projective P), a.app P = φ P hP := by
  -- the value at `X` is read off a presentation of `X` by projective objects
  have hz : ∀ X : C, Projective.d (Projective.π X) ≫ Projective.π X = 0 := fun X => by
    exact (Category.assoc _ _ _).trans
      ((congrArg _ (kernel.condition (Projective.π X))).trans comp_zero)
  have hd : ∀ X : C, F.map (Projective.d (Projective.π X)) ≫
      φ (Projective.over X) inferInstance ≫ G.map (Projective.π X) = 0 := fun X => by
    rw [← Category.assoc, hφ _ _ inferInstance inferInstance, Category.assoc, ← G.map_comp,
      hz, G.map_zero, comp_zero]
  have hcok : ∀ X : C,
      Nonempty (IsColimit ((CokernelCofork.ofπ (Projective.π X) (hz X)).map F)) := fun X =>
    ⟨CokernelCofork.mapIsColimit _
      ((ShortComplex.exact_and_epi_g_iff_g_is_cokernel (ShortComplex.mk _ _ (hz X))).1
        ⟨exact_d_f (Projective.π X), inferInstanceAs (Epi (Projective.π X))⟩).some F⟩
  choose a ha using fun X : C =>
    (show ∃ a : F.obj X ⟶ G.obj X, F.map (Projective.π X) ≫ a =
        φ (Projective.over X) inferInstance ≫ G.map (Projective.π X) from
      let d := CokernelCofork.IsColimit.desc' (hcok X).some _ (hd X)
      ⟨d.1, d.2⟩)
  have key : ∀ {P X : C} (hP : Projective P) (f : P ⟶ X),
      F.map f ≫ a X = φ P hP ≫ G.map f := fun {P X} hP f => by
    rw [← Projective.factorThru_comp f (Projective.π X), F.map_comp, G.map_comp, Category.assoc,
      ha, ← Category.assoc, hφ _ _ hP, Category.assoc]
  refine ⟨{ app := a, naturality := fun X Y f => ?_ }, fun P hP => ?_⟩
  · rw [← cancel_epi (F.map (Projective.π X)), ← Category.assoc, ← F.map_comp,
      key inferInstance (Projective.π X ≫ f), ← Category.assoc, ha, Category.assoc, G.map_comp]
  · simpa using key hP (𝟙 P)

/-- A natural family of isomorphisms between the values of two right exact functors at projective
objects extends to a natural isomorphism. -/
theorem exists_natIso_of_projective [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
    [PreservesFiniteColimits F] [PreservesFiniteColimits G]
    (φ : ∀ P : C, Projective P → (F.obj P ≅ G.obj P))
    (hφ : ∀ (P Q : C) (hP : Projective P) (hQ : Projective Q) (f : P ⟶ Q),
      F.map f ≫ (φ Q hQ).hom = (φ P hP).hom ≫ G.map f) :
    ∃ e : F ≅ G, ∀ (P : C) (hP : Projective P), e.app P = φ P hP := by
  obtain ⟨a, ha⟩ := exists_natTrans_of_projective (fun P hP => (φ P hP).hom) hφ
  obtain ⟨b, hb⟩ := exists_natTrans_of_projective (F := G) (G := F)
    (fun P hP => (φ P hP).inv) fun P Q hP hQ f => by
      rw [Iso.eq_inv_comp, ← Category.assoc, ← hφ P Q hP hQ f, Category.assoc, Iso.hom_inv_id,
        Category.comp_id]
  refine ⟨⟨a, b, natTrans_ext_of_projective fun P hP => ?_,
    natTrans_ext_of_projective fun P hP => ?_⟩, fun P hP => Iso.ext (ha P hP)⟩
  · simp [ha P hP, hb P hP]
  · simp [ha P hP, hb P hP]

end Extension

section Monoidal

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] {F G : C ⥤ D} [F.Monoidal] [G.Monoidal]

/-- A natural isomorphism of monoidal functors that is compatible with the tensor product of two
copies of the unit object is compatible with the unit morphisms. -/
theorem unit_comp_app_eq_of_tensor (e : F ≅ G)
    (h : μ F (𝟙_ C) (𝟙_ C) ≫ e.hom.app (𝟙_ C ⊗ 𝟙_ C) =
      (e.hom.app (𝟙_ C) ⊗ₘ e.hom.app (𝟙_ C)) ≫ μ G (𝟙_ C) (𝟙_ C)) :
    ε F ≫ e.hom.app (𝟙_ C) = ε G := by
  set u : 𝟙_ D ≅ 𝟙_ D :=
    (Functor.Monoidal.εIso F) ≪≫ e.app (𝟙_ C) ≪≫ (Functor.Monoidal.εIso G).symm with hu
  have he : e.hom.app (𝟙_ C) = η F ≫ u.hom ≫ ε G := by simp [hu]
  have h' := h
  rw [he] at h'
  have hnat := e.hom.naturality (λ_ (𝟙_ C)).hom
  rw [he] at hnat
  -- transport the equation at `𝟙 ⊗ 𝟙` to the unit object of `D`
  have key : (u.hom ⊗ₘ u.hom) ≫ (λ_ (𝟙_ D)).hom = (λ_ (𝟙_ D)).hom ≫ u.hom := by
    have hF : (ε F ⊗ₘ ε F) ≫ μ F (𝟙_ C) (𝟙_ C) ≫ F.map (λ_ (𝟙_ C)).hom =
        (λ_ (𝟙_ D)).hom ≫ ε F := by
      rw [tensorHom_def', Category.assoc, ← leftUnitor_naturality,
        Functor.LaxMonoidal.left_unitality F]
    have hG : (ε G ⊗ₘ ε G) ≫ μ G (𝟙_ C) (𝟙_ C) ≫ G.map (λ_ (𝟙_ C)).hom =
        (λ_ (𝟙_ D)).hom ≫ ε G := by
      rw [tensorHom_def', Category.assoc, ← leftUnitor_naturality,
        Functor.LaxMonoidal.left_unitality G]
    rw [← cancel_mono (ε G), Category.assoc, Category.assoc, ← hG]
    have h2 : μ F (𝟙_ C) (𝟙_ C) ≫ F.map (λ_ (𝟙_ C)).hom ≫ η F ≫ u.hom ≫ ε G =
        ((η F ≫ u.hom ≫ ε G) ⊗ₘ (η F ≫ u.hom ≫ ε G)) ≫
          μ G (𝟙_ C) (𝟙_ C) ≫ G.map (λ_ (𝟙_ C)).hom := by
      rw [hnat, reassoc_of% h']
    have h3 := congrArg ((ε F ⊗ₘ ε F) ≫ ·) h2
    rw [reassoc_of% hF, Functor.Monoidal.ε_η_assoc] at h3
    rw [h3, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc]
    simp
  have hid : u.hom = 𝟙 _ := by
    rw [tensorHom_def, Category.assoc, leftUnitor_naturality, ← Category.assoc] at key
    have k2 := (cancel_mono u.hom).1 key
    rw [unitors_equal, rightUnitor_naturality] at k2
    exact (cancel_epi (ρ_ (𝟙_ D)).hom).1 (by simpa using k2)
  rw [he, hid]
  simp

end Monoidal

section Rigid

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]

/-- Tensoring on the left with an object that has a dual on the left is right exact. -/
theorem preservesFiniteColimits_tensorLeft_of_exactPairing (Z X : C) [ExactPairing Z X] :
    PreservesFiniteColimits (tensorLeft X) :=
  have := (tensorLeftAdjunction Z X).leftAdjoint_preservesColimits
  inferInstance

/-- Tensoring on the right with an object that has a dual on the right is right exact. -/
theorem preservesFiniteColimits_tensorRight_of_exactPairing (Y Y' : C) [ExactPairing Y Y'] :
    PreservesFiniteColimits (tensorRight Y) :=
  have := (tensorRightAdjunction Y Y').leftAdjoint_preservesColimits
  inferInstance

variable [RightRigidCategory C]

/-- An object that is a right dual of a right dual of `Z` is isomorphic to the double dual of
`Z`. -/
theorem nonempty_iso_doubleDual_of_exactPairing (Z Z' Y : C) (hZ : ExactPairing Z Z')
    (hY : ExactPairing Z' Y) : Nonempty ((doubleDualFunctor C).obj Z ≅ Y) :=
  let e : (Zᘁ : C) ≅ Z' := rightDualIso HasRightDual.exact hZ
  ⟨rightDualIso (exactPairingCongrLeft (Y := ((Zᘁ : C)ᘁ : C)) e.symm) hY⟩

/-- If every object has a left dual, the double dual functor of a right rigid category is an
equivalence: every object is the double dual of the left dual of its left dual. -/
theorem doubleDualFunctor_isEquivalence (h : ∀ X : C, Nonempty (HasLeftDual X)) :
    (doubleDualFunctor C).IsEquivalence where
  faithful := ⟨fun {_ _} _ _ e => rightAdjointMate_injective (rightAdjointMate_injective e)⟩
  full := ⟨fun {_ _} g => by
    obtain ⟨f', hf'⟩ := rightAdjointMate_surjective g
    obtain ⟨f, hf⟩ := rightAdjointMate_surjective f'
    exact ⟨f, (congrArg rightAdjointMate hf).trans hf'⟩⟩
  essSurj := ⟨fun Y =>
    let hY := (h Y).some
    let hZ := (h (hY.leftDual : C)).some
    ⟨hZ.leftDual, nonempty_iso_doubleDual_of_exactPairing _ _ Y hZ.exact hY.exact⟩⟩

end Rigid

end CategoryTheory
