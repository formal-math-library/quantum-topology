/-
From an isomorphism `W ⊗ D ≅ D ⊗ F W` to a monoidal isomorphism from a conjugation to `F`.
-/
import Canon.CategoryTheory.Monoidal.DavydovYetter
import Canon.Lemmas.Pivotal.RigidDuals
import Canon.Lemmas.TensorCat.RadfordFourth.Extend

/-!
# Conjugations and half-braidings twisted by a monoidal functor

* `CategoryTheory.exists_conjugation_iso_of_twisted`: for an exact pairing `(E, D)` with
  invertible unit and counit, an isomorphism `W ⊗ D ≅ D ⊗ F W`, natural in `W` and compatible
  with the tensor product, gives a monoidal natural isomorphism from the conjugation
  `W ↦ (E ⊗ W) ⊗ D` to the monoidal functor `F`.
* `CategoryTheory.twisted_mul_of_projective`: the compatibility with the tensor product may be
  checked on projective objects.
* `CategoryTheory.exists_conjugation_iso_of_iso`: conjugations along isomorphic invertible
  objects are monoidally isomorphic.
-/

namespace CategoryTheory

open MonoidalCategory Functor.LaxMonoidal ExactPairing

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- For an exact pairing with invertible unit, the counit on one side is the inverse of the unit
on the other. -/
theorem evaluation_whiskerRight_eq_whiskerLeft_inv (E D : C) [ExactPairing E D]
    [IsIso (η_ E D)] :
    𝟙 ((D ⊗ E) ⊗ D) ⊗≫ ε_ E D ▷ D ⊗≫ 𝟙 D = 𝟙 ((D ⊗ E) ⊗ D) ⊗≫ D ◁ inv (η_ E D) ⊗≫ 𝟙 D := by
  calc 𝟙 ((D ⊗ E) ⊗ D) ⊗≫ ε_ E D ▷ D ⊗≫ 𝟙 D
      = 𝟙 _ ⊗≫ D ◁ (inv (η_ E D) ≫ η_ E D) ⊗≫ ε_ E D ▷ D ⊗≫ 𝟙 D := by
        rw [IsIso.inv_hom_id]; monoidal
    _ = 𝟙 _ ⊗≫ D ◁ inv (η_ E D) ⊗≫ (D ◁ η_ E D ⊗≫ ε_ E D ▷ D) ⊗≫ 𝟙 D := by monoidal
    _ = _ := by rw [coevaluation_evaluation'']; monoidal

/-- A natural `W ⊗ D ≅ D ⊗ F W` is compatible with the tensor product of all objects if it is
compatible with the tensor product of projective objects. -/
theorem twisted_mul_of_projective [EnoughProjectives C]
    [∀ X : C, (tensorLeft X).PreservesEpimorphisms]
    [∀ X : C, (tensorRight X).PreservesEpimorphisms] (D : C) (F : C ⥤ C) [F.LaxMonoidal]
    (a : ∀ W : C, W ⊗ D ≅ D ⊗ F.obj W)
    (hn : ∀ {W W' : C} (g : W ⟶ W'), g ▷ D ≫ (a W').hom = (a W).hom ≫ D ◁ F.map g)
    (h : ∀ X Y : C, Projective X → Projective Y → (α_ X Y D).inv ≫ (a (X ⊗ Y)).hom =
      X ◁ (a Y).hom ≫ (α_ X D (F.obj Y)).inv ≫ (a X).hom ▷ F.obj Y ≫
        (α_ D (F.obj X) (F.obj Y)).hom ≫ D ◁ μ F X Y) (X Y : C) :
    (α_ X Y D).inv ≫ (a (X ⊗ Y)).hom =
      X ◁ (a Y).hom ≫ (α_ X D (F.obj Y)).inv ≫ (a X).hom ▷ F.obj Y ≫
        (α_ D (F.obj X) (F.obj Y)).hom ≫ D ◁ μ F X Y := by
  set p := Projective.π X
  set q := Projective.π Y
  have e₁ : Epi (p ▷ (Projective.over Y ⊗ D)) := (tensorRight _).map_epi _
  have e₂ : Epi (X ◁ (q ▷ D)) :=
    have : Epi (q ▷ D) := (tensorRight D).map_epi _
    (tensorLeft X).map_epi _
  rw [← cancel_epi (p ▷ (Projective.over Y ⊗ D) ≫ X ◁ (q ▷ D))]
  calc _ = (α_ _ _ D).inv ≫ (p ▷ Projective.over Y ≫ X ◁ q) ▷ D ≫ (a (X ⊗ Y)).hom := by
        monoidal
    _ = ((α_ _ _ D).inv ≫ (a (Projective.over X ⊗ Projective.over Y)).hom) ≫
          D ◁ F.map (p ▷ Projective.over Y ≫ X ◁ q) := by rw [hn, Category.assoc]
    _ = Projective.over X ◁ (a (Projective.over Y)).hom ≫ (α_ _ D _).inv ≫
          (a (Projective.over X)).hom ▷ F.obj (Projective.over Y) ≫ (α_ D _ _).hom ≫
          D ◁ (μ F _ _ ≫ F.map (p ▷ Projective.over Y ≫ X ◁ q)) := by
        rw [h _ _ inferInstance inferInstance]; monoidal
    _ = Projective.over X ◁ (a (Projective.over Y)).hom ≫ (α_ _ D _).inv ≫
          (a (Projective.over X)).hom ▷ F.obj (Projective.over Y) ≫ (α_ D _ _).hom ≫
          D ◁ (F.map p ▷ F.obj (Projective.over Y) ≫ F.obj X ◁ F.map q ≫ μ F X Y) := by
        rw [F.map_comp, ← μ_natural_left_assoc, ← μ_natural_right]
    _ = 𝟙 _ ⊗≫ Projective.over X ◁ (a (Projective.over Y)).hom ⊗≫
          ((a (Projective.over X)).hom ≫ D ◁ F.map p) ▷ F.obj (Projective.over Y) ⊗≫
          D ◁ F.obj X ◁ F.map q ⊗≫ D ◁ μ F X Y := by monoidal
    _ = 𝟙 _ ⊗≫ (Projective.over X ◁ (a (Projective.over Y)).hom ≫
          p ▷ (D ⊗ F.obj (Projective.over Y))) ⊗≫
          ((a X).hom ▷ F.obj (Projective.over Y) ≫ (D ⊗ F.obj X) ◁ F.map q) ⊗≫
          D ◁ μ F X Y := by rw [← hn]; monoidal
    _ = 𝟙 _ ⊗≫ p ▷ (Projective.over Y ⊗ D) ⊗≫
          X ◁ ((a (Projective.over Y)).hom ≫ D ◁ F.map q) ⊗≫ (a X).hom ▷ F.obj Y ⊗≫
          D ◁ μ F X Y := by rw [← whisker_exchange (a X).hom, whisker_exchange p]; monoidal
    _ = _ := by rw [← hn]; monoidal

variable (E D : C) [ExactPairing E D] [IsIso (η_ E D)] [IsIso (ε_ E D)]
  (F : C ⥤ C) [F.Monoidal]

/-- An isomorphism `W ⊗ D ≅ D ⊗ F W`, natural in `W` and compatible with the tensor product,
gives a monoidal natural isomorphism from conjugation along the inverse of `D` to `F`. -/
theorem exists_conjugation_iso_of_twisted (a : ∀ W : C, W ⊗ D ≅ D ⊗ F.obj W)
    (hn : ∀ {W W' : C} (g : W ⟶ W'), g ▷ D ≫ (a W').hom = (a W).hom ≫ D ◁ F.map g)
    (he : ∀ X Y : C, (α_ X Y D).inv ≫ (a (X ⊗ Y)).hom =
      X ◁ (a Y).hom ≫ (α_ X D (F.obj Y)).inv ≫ (a X).hom ▷ F.obj Y ≫
        (α_ D (F.obj X) (F.obj Y)).hom ≫ D ◁ μ F X Y) :
    ∃ f : conjugation E D ≅ F, NatTrans.IsMonoidal f.hom := by
  let g : ∀ W : C, (E ⊗ W) ⊗ D ≅ F.obj W := fun W =>
    α_ E W D ≪≫ whiskerLeftIso E (a W) ≪≫ (α_ E D (F.obj W)).symm ≪≫
      whiskerRightIso (asIso (η_ E D)).symm (F.obj W) ≪≫ λ_ (F.obj W)
  have hg : ∀ W, (g W).hom = (α_ E W D).hom ≫ E ◁ (a W).hom ≫ (α_ E D (F.obj W)).inv ≫
      inv (η_ E D) ▷ F.obj W ≫ (λ_ (F.obj W)).hom := fun W => rfl
  have hnat : ∀ {W W' : C} (h : W ⟶ W'),
      (E ◁ h) ▷ D ≫ (g W').hom = (g W).hom ≫ F.map h := fun {W W'} h => by
    rw [hg, hg]
    calc _ = 𝟙 _ ⊗≫ E ◁ (h ▷ D ≫ (a W').hom) ⊗≫ inv (η_ E D) ▷ F.obj W' ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ E ◁ (a W).hom ⊗≫ ((E ⊗ D) ◁ F.map h ≫ inv (η_ E D) ▷ F.obj W') ⊗≫ 𝟙 _ := by
          rw [hn]; monoidal
      _ = 𝟙 _ ⊗≫ E ◁ (a W).hom ⊗≫ (inv (η_ E D) ▷ F.obj W ≫ 𝟙_ C ◁ F.map h) ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]
      _ = _ := by monoidal
  have htensor : ∀ X Y : C, conjugationμ E D X Y ≫ (g (X ⊗ Y)).hom =
      ((g X).hom ⊗ₘ (g Y).hom) ≫ μ F X Y := fun X Y => by
    have hxy : (a (X ⊗ Y)).hom = (α_ X Y D).hom ≫ X ◁ (a Y).hom ≫
        (α_ X D (F.obj Y)).inv ≫ (a X).hom ▷ F.obj Y ≫
        (α_ D (F.obj X) (F.obj Y)).hom ≫ D ◁ μ F X Y := by
      rw [← he, Iso.hom_inv_id_assoc]
    rw [hg, hg, hg, tensorHom_def', hxy, conjugationμ]
    calc _ = 𝟙 _ ⊗≫ E ◁ X ◁ (ε_ E D ▷ (Y ⊗ D) ≫ 𝟙_ C ◁ (a Y).hom) ⊗≫
          E ◁ (a X).hom ▷ F.obj Y ⊗≫ ((E ⊗ D) ◁ μ F X Y ≫
          inv (η_ E D) ▷ F.obj (X ⊗ Y)) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ E ◁ X ◁ ((D ⊗ E) ◁ (a Y).hom ≫ ε_ E D ▷ (D ⊗ F.obj Y)) ⊗≫
          E ◁ (a X).hom ▷ F.obj Y ⊗≫ (inv (η_ E D) ▷ (F.obj X ⊗ F.obj Y) ≫
          𝟙_ C ◁ μ F X Y) ⊗≫ 𝟙 _ := by rw [whisker_exchange, whisker_exchange]
      _ = 𝟙 _ ⊗≫ E ◁ X ◁ (D ⊗ E) ◁ (a Y).hom ⊗≫
          E ◁ X ◁ ((𝟙 ((D ⊗ E) ⊗ D) ⊗≫ ε_ E D ▷ D ⊗≫ 𝟙 D) ▷ F.obj Y) ⊗≫
          E ◁ (a X).hom ▷ F.obj Y ⊗≫ inv (η_ E D) ▷ (F.obj X ⊗ F.obj Y) ⊗≫ μ F X Y := by
        monoidal
      _ = 𝟙 _ ⊗≫ E ◁ X ◁ (D ⊗ E) ◁ (a Y).hom ⊗≫
          E ◁ X ◁ ((𝟙 ((D ⊗ E) ⊗ D) ⊗≫ D ◁ inv (η_ E D) ⊗≫ 𝟙 D) ▷ F.obj Y) ⊗≫
          E ◁ (a X).hom ▷ F.obj Y ⊗≫ inv (η_ E D) ▷ (F.obj X ⊗ F.obj Y) ⊗≫ μ F X Y := by
        rw [evaluation_whiskerRight_eq_whiskerLeft_inv]
      _ = _ := by monoidal
  let f : conjugation E D ≅ F := NatIso.ofComponents g fun h => hnat h
  exact ⟨f, ⟨unit_comp_app_eq_of_tensor f (htensor _ _), htensor⟩⟩

omit [IsIso (η_ E D)] [IsIso (ε_ E D)] in
/-- An isomorphism of the first members of two exact pairings induces one of the second members
that takes one evaluation to the other. -/
theorem exists_iso_evaluation (E' D' : C) [ExactPairing E' D'] (i : E ≅ E') :
    ∃ j : D ≅ D', j.hom ▷ E ≫ D' ◁ i.hom ≫ ε_ E' D' = ε_ E D :=
  ⟨rightDualIso inferInstance (exactPairingCongrLeft i),
    Pivotal.RigidDuals.rightDualIso_hom_whiskerRight_evaluation _ (exactPairingCongrLeft i)⟩

/-- Conjugations along isomorphic invertible objects are monoidally isomorphic. -/
theorem exists_conjugation_iso_of_iso (E' D' : C) [ExactPairing E' D'] [IsIso (η_ E' D')]
    [IsIso (ε_ E' D')] (i : E ≅ E') :
    ∃ f : conjugation E D ≅ conjugation E' D', NatTrans.IsMonoidal f.hom := by
  obtain ⟨j, hj⟩ := exists_iso_evaluation E D E' D' i
  let g : ∀ W : C, (E ⊗ W) ⊗ D ≅ (E' ⊗ W) ⊗ D' := fun W =>
    tensorIso (whiskerRightIso i W) j
  have hg : ∀ W, (g W).hom = (i.hom ▷ W ⊗ₘ j.hom) := fun W => rfl
  have hnat : ∀ {W W' : C} (h : W ⟶ W'),
      (E ◁ h) ▷ D ≫ (g W').hom = (g W).hom ≫ (E' ◁ h) ▷ D' := fun {W W'} h => by
    rw [hg, hg, MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def,
      ← comp_whiskerRight_assoc, whisker_exchange, comp_whiskerRight_assoc, Category.assoc,
      ← whisker_exchange]
  have htensor : ∀ X Y : C, conjugationμ E D X Y ≫ (g (X ⊗ Y)).hom =
      ((g X).hom ⊗ₘ (g Y).hom) ≫ conjugationμ E' D' X Y := fun X Y => by
    rw [hg, hg, hg, conjugationμ, conjugationμ]
    symm
    calc _ = 𝟙 _ ⊗≫ (i.hom ▷ X) ▷ ((D ⊗ E) ⊗ (Y ⊗ D)) ⊗≫ E' ◁ X ◁ ((j.hom ▷ E ≫ D' ◁ i.hom) ▷ Y ▷ D) ⊗≫
          E' ◁ X ◁ (((D' ⊗ E') ⊗ Y) ◁ j.hom ≫ ε_ E' D' ▷ Y ▷ D') ⊗≫ 𝟙 _ := by
          simp only [MonoidalCategory.tensorHom_def]
          monoidal
      _ = 𝟙 _ ⊗≫ (i.hom ▷ X) ▷ ((D ⊗ E) ⊗ (Y ⊗ D)) ⊗≫ E' ◁ X ◁ ((j.hom ▷ E ≫ D' ◁ i.hom) ▷ Y ▷ D) ⊗≫
          E' ◁ X ◁ (ε_ E' D' ▷ Y ▷ D ≫ (𝟙_ C ⊗ Y) ◁ j.hom) ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]
      _ = 𝟙 _ ⊗≫ ((i.hom ▷ X) ▷ (((D ⊗ E) ⊗ Y) ⊗ D) ≫ (E' ⊗ X) ◁
          ((j.hom ▷ E ≫ D' ◁ i.hom ≫ ε_ E' D') ▷ Y ▷ D)) ⊗≫
          E' ◁ X ◁ Y ◁ j.hom ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ ((E ⊗ X) ◁ (ε_ E D ▷ Y ▷ D) ≫ (i.hom ▷ X) ▷ ((𝟙_ C ⊗ Y) ⊗ D)) ⊗≫
          E' ◁ X ◁ Y ◁ j.hom ⊗≫ 𝟙 _ := by rw [hj, whisker_exchange]
      _ = _ := by rw [MonoidalCategory.tensorHom_def]; monoidal
  let f : conjugation E D ≅ conjugation E' D' := NatIso.ofComponents g fun h => hnat h
  exact ⟨f, ⟨unit_comp_app_eq_of_tensor f (htensor _ _), htensor⟩⟩

end CategoryTheory
