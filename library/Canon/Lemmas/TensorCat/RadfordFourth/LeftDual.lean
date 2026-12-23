/-
The double left dual is inverse to the double right dual, monoidally, and what this turns the
quadruple dual formula into.
-/
import Canon.Lemmas.CategoryTheory.DoubleDualIso
import Canon.Lemmas.TensorCat.RadfordFourth.Conjugation
import Canon.Lemmas.TensorCat.RadfordFourth.TensorCategory
import Canon.TensorCat.QuadrupleDual

/-!
# The double left dual

* `TensorCat.exists_doubleLeftDual_comp_doubleRightDual_iso`: `(ᘁᘁX)ᘁᘁ ≅ X`, monoidally.
* `CategoryTheory.exists_conjugation_comp_iso_id`: conjugations by mutually inverse objects
  compose to the identity, monoidally.
* `TensorCat.nonempty_doubleLeftDual_iso`: if conjugation by `D` is monoidally the quadruple dual,
  then `ᘁᘁX ≅ D⁻¹ ⊗ Xᘁᘁ ⊗ D` monoidally.
-/

universe v u

namespace CategoryTheory

open MonoidalCategory Functor.LaxMonoidal ExactPairing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Conjugation by `D` followed by conjugation by an inverse `E` of `D` is monoidally the
identity, when the coevaluation of `(D, E)` is inverse to the evaluation of `(E, D)`. -/
theorem exists_conjugation_comp_iso_id (E D : C) [ExactPairing E D] [IsIso (η_ E D)]
    [IsIso (ε_ E D)] [ExactPairing D E] [IsIso (η_ D E)] [IsIso (ε_ D E)]
    (h : ε_ D E ≫ η_ E D = 𝟙 (E ⊗ D)) :
    ∃ g : conjugation D E ⋙ conjugation E D ≅ 𝟭 C, NatTrans.IsMonoidal g.hom := by
  have hε : ε_ D E = inv (η_ E D) := IsIso.eq_inv_of_inv_hom_id h
  let u : E ⊗ D ≅ 𝟙_ C := (asIso (η_ E D)).symm
  let g : ∀ X : C, (E ⊗ ((D ⊗ X) ⊗ E)) ⊗ D ≅ X := fun X =>
    whiskerRightIso ((whiskerLeftIso E (α_ D X E)) ≪≫ (α_ E D (X ⊗ E)).symm) D ≪≫
      α_ (E ⊗ D) (X ⊗ E) D ≪≫ tensorIso u (α_ X E D ≪≫ whiskerLeftIso X u ≪≫ ρ_ X) ≪≫ λ_ X
  have hg : ∀ X, (g X).hom = 𝟙 _ ⊗≫ inv (η_ E D) ▷ X ▷ (E ⊗ D) ⊗≫ X ◁ inv (η_ E D) ⊗≫ 𝟙 X :=
    fun X => by
      simp only [g, u, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom,
        tensorIso_hom, asIso_inv, MonoidalCategory.tensorHom_def]
      monoidal
  have hnat : ∀ {X Y : C} (f : X ⟶ Y),
      (E ◁ ((D ◁ f) ▷ E)) ▷ D ≫ (g Y).hom = (g X).hom ≫ f := fun {X Y} f => by
    rw [hg, hg]
    calc _ = 𝟙 _ ⊗≫ (((E ⊗ D) ◁ f ≫ inv (η_ E D) ▷ Y) ▷ (E ⊗ D)) ⊗≫ Y ◁ inv (η_ E D) ⊗≫
          𝟙 Y := by monoidal
      _ = 𝟙 _ ⊗≫ ((inv (η_ E D) ▷ X ≫ 𝟙_ C ◁ f) ▷ (E ⊗ D)) ⊗≫ Y ◁ inv (η_ E D) ⊗≫ 𝟙 Y := by
        rw [whisker_exchange]
      _ = 𝟙 _ ⊗≫ inv (η_ E D) ▷ X ▷ (E ⊗ D) ⊗≫ (f ▷ (E ⊗ D) ≫ Y ◁ inv (η_ E D)) ⊗≫ 𝟙 Y := by
        monoidal
      _ = 𝟙 _ ⊗≫ inv (η_ E D) ▷ X ▷ (E ⊗ D) ⊗≫ (X ◁ inv (η_ E D) ≫ f ▷ 𝟙_ C) ⊗≫ 𝟙 Y := by
        rw [← whisker_exchange]
      _ = _ := by monoidal
  have htensor : ∀ X Y : C, (conjugationμ E D ((D ⊗ X) ⊗ E) ((D ⊗ Y) ⊗ E) ≫
      (E ◁ conjugationμ D E X Y) ▷ D) ≫ (g (X ⊗ Y)).hom = (g X).hom ⊗ₘ (g Y).hom :=
    fun X Y => by
    simp only [hg, conjugationμ, hε]
    symm
    calc _ = 𝟙 _ ⊗≫ inv (η_ E D) ▷ (X ⊗ (E ⊗ D) ⊗ (E ⊗ D) ⊗ Y ⊗ (E ⊗ D)) ⊗≫
          X ◁ inv (η_ E D) ▷ ((E ⊗ D) ⊗ Y ⊗ (E ⊗ D)) ⊗≫
          X ◁ inv (η_ E D) ▷ (Y ⊗ (E ⊗ D)) ⊗≫ (X ⊗ Y) ◁ inv (η_ E D) ⊗≫ 𝟙 _ := by
          rw [MonoidalCategory.tensorHom_def]; monoidal
      _ = 𝟙 _ ⊗≫ inv (η_ E D) ▷ (X ⊗ (E ⊗ D) ⊗ (E ⊗ D) ⊗ Y ⊗ (E ⊗ D)) ⊗≫
          X ◁ ((inv (η_ E D) ▷ (E ⊗ D) ≫ 𝟙_ C ◁ inv (η_ E D)) ▷ (Y ⊗ (E ⊗ D))) ⊗≫
          (X ⊗ Y) ◁ inv (η_ E D) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ inv (η_ E D) ▷ (X ⊗ (E ⊗ D) ⊗ (E ⊗ D) ⊗ Y ⊗ (E ⊗ D)) ⊗≫
          X ◁ (((E ⊗ D) ◁ inv (η_ E D) ≫ inv (η_ E D) ▷ 𝟙_ C) ▷ (Y ⊗ (E ⊗ D))) ⊗≫
          (X ⊗ Y) ◁ inv (η_ E D) ⊗≫ 𝟙 _ := by rw [whisker_exchange]
      _ = 𝟙 _ ⊗≫ inv (η_ E D) ▷ (X ⊗ (E ⊗ D) ⊗ (E ⊗ D) ⊗ Y ⊗ (E ⊗ D)) ⊗≫
          X ◁ ((E ◁ (𝟙 ((D ⊗ E) ⊗ D) ⊗≫ D ◁ inv (η_ E D) ⊗≫ 𝟙 D)) ▷ (Y ⊗ (E ⊗ D))) ⊗≫
          X ◁ (inv (η_ E D) ▷ (Y ⊗ (E ⊗ D))) ⊗≫
          (X ⊗ Y) ◁ inv (η_ E D) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ (inv (η_ E D) ▷ (X ⊗ (E ⊗ (D ⊗ E) ⊗ D) ⊗ Y ⊗ (E ⊗ D)) ≫
          𝟙_ C ◁ X ◁ (E ◁ (𝟙 ((D ⊗ E) ⊗ D) ⊗≫ ε_ E D ▷ D ⊗≫ 𝟙 D)) ▷ (Y ⊗ (E ⊗ D))) ⊗≫
          X ◁ (inv (η_ E D) ▷ (Y ⊗ (E ⊗ D))) ⊗≫
          (X ⊗ Y) ◁ inv (η_ E D) ⊗≫ 𝟙 _ := by
          rw [← evaluation_whiskerRight_eq_whiskerLeft_inv]; monoidal
      _ = 𝟙 _ ⊗≫ ((E ⊗ D) ◁ X ◁ (E ◁ (𝟙 ((D ⊗ E) ⊗ D) ⊗≫ ε_ E D ▷ D ⊗≫ 𝟙 D)) ▷ (Y ⊗ (E ⊗ D)) ≫
          inv (η_ E D) ▷ (X ⊗ (E ⊗ D) ⊗ Y ⊗ (E ⊗ D))) ⊗≫
          X ◁ (inv (η_ E D) ▷ (Y ⊗ (E ⊗ D))) ⊗≫
          (X ⊗ Y) ◁ inv (η_ E D) ⊗≫ 𝟙 _ := by rw [whisker_exchange]
      _ = 𝟙 _ ⊗≫ (E ⊗ D) ◁ X ◁ E ◁ ε_ E D ▷ (D ⊗ Y ⊗ E ⊗ D) ⊗≫
          (inv (η_ E D) ▷ (X ⊗ (E ⊗ D) ⊗ Y ⊗ (E ⊗ D)) ≫
          𝟙_ C ◁ (X ◁ (inv (η_ E D) ▷ (Y ⊗ (E ⊗ D))))) ⊗≫
          (X ⊗ Y) ◁ inv (η_ E D) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ (E ⊗ D) ◁ X ◁ E ◁ ε_ E D ▷ (D ⊗ Y ⊗ E ⊗ D) ⊗≫
          ((E ⊗ D) ◁ (X ◁ (inv (η_ E D) ▷ (Y ⊗ (E ⊗ D)))) ≫
          inv (η_ E D) ▷ (X ⊗ 𝟙_ C ⊗ Y ⊗ (E ⊗ D))) ⊗≫
          (X ⊗ Y) ◁ inv (η_ E D) ⊗≫ 𝟙 _ := by rw [whisker_exchange]
      _ = _ := by monoidal
  let f : conjugation D E ⋙ conjugation E D ≅ 𝟭 C := NatIso.ofComponents g fun f => hnat f
  refine ⟨f, ⟨unit_comp_app_eq_of_tensor f ?_, fun X Y => ?_⟩⟩
  · exact (htensor _ _).trans (Category.comp_id _).symm
  · exact (htensor X Y).trans (Category.comp_id _).symm

end CategoryTheory

namespace TensorCat

open CategoryTheory MonoidalCategory Functor.LaxMonoidal ExactPairing

noncomputable section

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]

attribute [local instance 2000] RightRigidCategory.rightDual LeftRigidCategory.leftDual

/-- The double left dual followed by the double right dual is monoidally the identity. -/
theorem exists_doubleLeftDual_comp_doubleRightDual_iso :
    letI := (doubleRightDualCore C).toMonoidal
    letI := (doubleLeftDualCore C).toMonoidal
    ∃ c : doubleLeftDualFunctor C ⋙ doubleDualFunctor C ≅ 𝟭 C,
      NatTrans.IsMonoidal c.hom := by
  let := (doubleRightDualCore C).toMonoidal
  let := (doubleLeftDualCore C).toMonoidal
  let a : ∀ X : C, ((ᘁ(ᘁX : C) : C)ᘁ : C) ≅ (ᘁX : C) := fun X => doubleDualIso (ᘁX : C)
  let c : ∀ X : C, (((ᘁ(ᘁX : C) : C)ᘁ : C)ᘁ : C) ≅ X := fun X =>
    { hom := (a X).invᘁ, inv := (a X).homᘁ,
      hom_inv_id := by rw [← comp_rightAdjointMate, Iso.hom_inv_id, rightAdjointMate_id]
      inv_hom_id := by rw [← comp_rightAdjointMate, Iso.inv_hom_id, rightAdjointMate_id] } ≪≫
      doubleDualIso X
  have mc : ∀ X : C, AreMates (a X).inv (c X).hom := fun X => by
    have h := (areMates_doubleDualIso_hom X).comp (areMates_rightAdjointMate (a X).inv)
    rwa [Category.id_comp] at h
  have ma : ∀ X : C, AreMates (𝟙 (ᘁ(ᘁX : C) : C)) (a X).inv := fun X =>
    AreMates.inv (f := Iso.refl _) (areMates_doubleDualIso_hom (ᘁX : C))
  have hnat : ∀ {X Y : C} (f : X ⟶ Y),
      ((ᘁ(ᘁf))ᘁ)ᘁ ≫ (c Y).hom = (c X).hom ≫ f := fun {X Y} f =>
    ((mc Y).comp (areMates_rightAdjointMate ((ᘁ(ᘁf))ᘁ))).ext_right
      ((areMates_leftAdjointMate f).comp (mc X))
      (by rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
          exact doubleDualIso_hom_naturality (ᘁf))
  have htensor : ∀ X Y : C,
      (((doubleLeftDualTensorIso X Y).hom)ᘁ)ᘁ ≫ (c (X ⊗ Y)).hom =
        doubleDualTensorHom (ᘁ(ᘁX : C) : C) (ᘁ(ᘁY : C) : C) ≫ ((c X).hom ⊗ₘ (c Y).hom) :=
    fun X Y => by
    have hr : AreMates (rightDualTensorIso (ᘁ(ᘁX : C) : C) (ᘁ(ᘁY : C) : C)).inv
        (doubleDualTensorHom (ᘁ(ᘁX : C) : C) (ᘁ(ᘁY : C) : C)) := by
      have h := (areMates_rightDualIso_hom
        (HasRightDual.exact (X := ((ᘁ(ᘁY : C) : C)ᘁ : C) ⊗ ((ᘁ(ᘁX : C) : C)ᘁ : C)))
        (ExactPairing.tensor (X₁ := ((ᘁ(ᘁY : C) : C)ᘁ : C)) (X₂ := ((ᘁ(ᘁX : C) : C)ᘁ : C))
          (Y₁ := (((ᘁ(ᘁY : C) : C)ᘁ : C)ᘁ : C)) (Y₂ := (((ᘁ(ᘁX : C) : C)ᘁ : C)ᘁ : C)))).comp
        (areMates_rightAdjointMate (rightDualTensorIso (ᘁ(ᘁX : C) : C) (ᘁ(ᘁY : C) : C)).inv)
      rwa [Category.id_comp] at h
    have hr' : AreMates (𝟙 ((ᘁ(ᘁX : C) : C) ⊗ (ᘁ(ᘁY : C) : C)))
        (rightDualTensorIso (ᘁ(ᘁX : C) : C) (ᘁ(ᘁY : C) : C)).inv :=
      AreMates.inv (f := Iso.refl _) (areMates_rightDualIso_hom _ _)
    have hcc : AreMates ((a Y).inv ▷ (ᘁX : C) ≫ ((ᘁ(ᘁY : C) : C)ᘁ : C) ◁ (a X).inv)
        ((c X).hom ▷ (((ᘁ(ᘁY : C) : C)ᘁ : C)ᘁ : C) ≫ X ◁ (c Y).hom) :=
      (mc Y).whiskerRight.comp (mc X).whiskerLeft
    have hxy : AreMates (X₁ := (ᘁ(X ⊗ Y) : C)) (Y₁ := X ⊗ Y) (X₂ := (ᘁY : C) ⊗ (ᘁX : C))
        (Y₂ := X ⊗ Y) (leftDualTensorIso X Y).hom (𝟙 (X ⊗ Y)) :=
      areMates_leftDualIso_hom _ _
    have hR := (hxy.comp hcc).comp hr
    have hL := (mc (X ⊗ Y)).comp
      (areMates_rightAdjointMate (rightAdjointMate (doubleLeftDualTensorIso X Y).hom))
    have hf : (a (X ⊗ Y)).inv ≫ ((doubleLeftDualTensorIso X Y).hom)ᘁ =
        (leftDualTensorIso X Y).hom ≫
          ((a Y).inv ▷ (ᘁX : C) ≫ ((ᘁ(ᘁY : C) : C)ᘁ : C) ◁ (a X).inv) ≫
          (rightDualTensorIso (ᘁ(ᘁX : C) : C) (ᘁ(ᘁY : C) : C)).inv := by
      have h₁ := (areMates_rightAdjointMate (doubleLeftDualTensorIso X Y).hom).comp (ma (X ⊗ Y))
      have h₂ := hr'.comp (((ma X).whiskerRight.comp (ma Y).whiskerLeft).comp
        (areMates_doubleLeftDualTensorIso_hom X Y))
      have h₃ := h₁.ext_right h₂ (by simp)
      rw [h₃, Category.assoc]
    have h := hL.ext_right hR (hf.trans (Category.assoc _ _ _).symm)
    rw [h, MonoidalCategory.tensorHom_def, Category.comp_id]
  let f : doubleLeftDualFunctor C ⋙ doubleDualFunctor C ≅ 𝟭 C :=
    NatIso.ofComponents c fun f => hnat f
  have hμ : ∀ X Y : C, μ (doubleLeftDualFunctor C ⋙ doubleDualFunctor C) X Y ≫
      f.hom.app (X ⊗ Y) = (f.hom.app X ⊗ₘ f.hom.app Y) ≫ μ (𝟭 C) X Y := fun X Y => by
    change (inv (doubleDualTensorHom (ᘁ(ᘁX : C) : C) (ᘁ(ᘁY : C) : C)) ≫
      (((doubleLeftDualTensorIso X Y).hom)ᘁ)ᘁ) ≫ (c (X ⊗ Y)).hom =
        ((c X).hom ⊗ₘ (c Y).hom) ≫ 𝟙 _
    rw [Category.assoc, htensor, IsIso.inv_hom_id_assoc, Category.comp_id]
  exact ⟨f, ⟨unit_comp_app_eq_of_tensor f (hμ _ _), hμ⟩⟩

/-- If for the inverse pairing conjugation by `D` is monoidally the quadruple dual, the double
left dual is monoidally the double right dual followed by conjugation by `D⁻¹ = E`. -/
theorem nonempty_doubleLeftDual_iso (E D : C) [ExactPairing E D] [IsIso (η_ E D)]
    [IsIso (ε_ E D)]
    (h : ∀ [ExactPairing D E] [IsIso (η_ D E)] [IsIso (ε_ D E)],
      Nonempty (conjugationFunctor D E ≅ quadrupleDual C)) :
    Nonempty (doubleLeftDual C ≅
      .of ((doubleRightDual C).toFunctor ⋙ (conjugationFunctor E D).toFunctor)) := by
  let : ExactPairing D E := exactPairingInverse E D
  have : IsIso (η_ D E) := inferInstanceAs (IsIso (inv (ε_ E D)))
  have : IsIso (ε_ D E) := inferInstanceAs (IsIso (inv (η_ E D)))
  obtain ⟨φ⟩ := h
  obtain ⟨g, hg⟩ := exists_conjugation_comp_iso_id E D (IsIso.inv_hom_id (η_ E D))
  let := (doubleRightDualCore C).toMonoidal
  let := (doubleLeftDualCore C).toMonoidal
  obtain ⟨c, hc⟩ := exists_doubleLeftDual_comp_doubleRightDual_iso (C := C)
  let T := doubleDualFunctor C
  let L := doubleLeftDualFunctor C
  let G := conjugation E D
  let f : conjugation D E ≅ T ⋙ T :=
    { hom := φ.hom.hom, inv := φ.inv.hom
      hom_inv_id := congrArg LaxMonoidalFunctor.Hom.hom φ.hom_inv_id
      inv_hom_id := congrArg LaxMonoidalFunctor.Hom.hom φ.inv_hom_id }
  have : NatTrans.IsMonoidal f.hom := φ.hom.isMonoidal
  let e : L ≅ T ⋙ G :=
    L.rightUnitor.symm ≪≫ Functor.isoWhiskerLeft L g.symm ≪≫
      Functor.isoWhiskerLeft L (Functor.isoWhiskerRight f G) ≪≫
      Functor.isoWhiskerLeft L (Functor.associator T T G) ≪≫
      (Functor.associator L T (T ⋙ G)).symm ≪≫
      Functor.isoWhiskerRight c (T ⋙ G) ≪≫ (T ⋙ G).leftUnitor
  have he : NatTrans.IsMonoidal e.hom := inferInstanceAs (NatTrans.IsMonoidal
    (L.rightUnitor.inv ≫ Functor.whiskerLeft L g.inv ≫
      Functor.whiskerLeft L (Functor.whiskerRight f.hom G) ≫
      Functor.whiskerLeft L (Functor.associator T T G).hom ≫
      (Functor.associator L T (T ⋙ G)).inv ≫
      Functor.whiskerRight c.hom (T ⋙ G) ≫ (T ⋙ G).leftUnitor.hom))
  exact ⟨@LaxMonoidalFunctor.isoMk _ _ _ _ _ _ (doubleLeftDual C)
    (.of ((doubleRightDual C).toFunctor ⋙ (conjugationFunctor E D).toFunctor)) e he⟩

end

end TensorCat
