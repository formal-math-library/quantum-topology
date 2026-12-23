/-
The unit laws of tensorators between graded extensions.
-/
import Canon.Lemmas.TensorCat.GradedExtension.Tensorator
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.CrossedTensorator

/-!
# The unit laws of a tensorator

* `TensorCat.GradedExtension.Tensorator.exists_unit_laws`: an isomorphism `F ∘ ι ≅ ι'` through
  which a tensorator with normalised twist respects the tensor products gives an isomorphism
  `𝟙 ≅ F 𝟙` satisfying both unit laws, so the functor is a twisted monoidal functor.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

/-- Functors with tensorators coherent at two units and an object satisfy the left unit law at
it. -/
theorem left_unit_law_of_coherent {A : Type*} [Category A] [MonoidalCategory A] {B : Type*}
    [Category B] [MonoidalCategory B] (F : A ⥤ B) [F.IsEquivalence]
    (J : ∀ x y : A, F.obj x ⊗ F.obj y ≅ F.obj (x ⊗ y))
    (hJ : ∀ {x x' y y' : A} (f : x ⟶ x') (f' : y ⟶ y'),
      (F.map f ⊗ₘ F.map f') ≫ (J x' y').hom = (J x y).hom ≫ F.map (f ⊗ₘ f'))
    (u : 𝟙_ B ≅ F.obj (𝟙_ A))
    (hu : (u.hom ⊗ₘ u.hom) ≫ (J (𝟙_ A) (𝟙_ A)).hom =
      (λ_ (𝟙_ B)).hom ≫ u.hom ≫ F.map (λ_ (𝟙_ A)).inv) (x : A)
    (H : (J (𝟙_ A) (𝟙_ A)).hom ▷ F.obj x ≫ (J (𝟙_ A ⊗ 𝟙_ A) x).hom ≫
        F.map (α_ (𝟙_ A) (𝟙_ A) x).hom =
      (α_ _ _ _).hom ≫ F.obj (𝟙_ A) ◁ (J (𝟙_ A) x).hom ≫ (J (𝟙_ A) (𝟙_ A ⊗ x)).hom) :
    u.hom ▷ F.obj x ≫ (J (𝟙_ A) x).hom ≫ F.map (λ_ x).hom = (λ_ (F.obj x)).hom := by
  have nl : ∀ {x x' : A} (f : x ⟶ x') (y : A),
      F.map f ▷ F.obj y ≫ (J x' y).hom = (J x y).hom ≫ F.map (f ▷ y) := fun f y => by
    rw [← tensorHom_id, ← tensorHom_id, ← F.map_id, hJ]
  have nr : ∀ (y : A) {x x' : A} (f : x ⟶ x'),
      F.obj y ◁ F.map f ≫ (J y x').hom = (J y x).hom ≫ F.map (y ◁ f) := fun y _ _ f => by
    rw [← id_tensorHom, ← id_tensorHom, ← F.map_id, hJ]
  rw [← whiskerLeft_iff, ← cancel_mono (u.hom ▷ F.obj x ≫ (J (𝟙_ A) x).hom)]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [whisker_exchange_assoc, whisker_exchange_assoc, whisker_exchange_assoc, nr]
  have H' : F.obj (𝟙_ A) ◁ (J (𝟙_ A) x).hom ≫ (J (𝟙_ A) (𝟙_ A ⊗ x)).hom = (α_ _ _ _).inv ≫
      (J (𝟙_ A) (𝟙_ A)).hom ▷ F.obj x ≫ (J (𝟙_ A ⊗ 𝟙_ A) x).hom ≫
        F.map (α_ (𝟙_ A) (𝟙_ A) x).hom := by
    rw [H, Iso.inv_hom_id_assoc]
  rw [reassoc_of% H', associator_inv_naturality_middle_assoc,
    associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc,
    Category.assoc, ← tensorHom_def_assoc, hu]
  simp only [comp_whiskerRight, Category.assoc]
  rw [reassoc_of% nl, ← Functor.map_comp, ← Functor.map_comp]
  have : (λ_ (𝟙_ A)).inv ▷ x ≫ (α_ (𝟙_ A) (𝟙_ A) x).hom ≫ 𝟙_ A ◁ (λ_ x).hom = 𝟙 _ := by
    monoidal
  rw [this, CategoryTheory.Functor.map_id, Category.comp_id, ← Category.assoc]
  congr 1
  monoidal

/-- Functors with tensorators coherent at an object and two units satisfy the right unit law at
it. -/
theorem right_unit_law_of_coherent {A : Type*} [Category A] [MonoidalCategory A] {B : Type*}
    [Category B] [MonoidalCategory B] (F : A ⥤ B) [F.IsEquivalence]
    (J : ∀ x y : A, F.obj x ⊗ F.obj y ≅ F.obj (x ⊗ y))
    (hJ : ∀ {x x' y y' : A} (f : x ⟶ x') (f' : y ⟶ y'),
      (F.map f ⊗ₘ F.map f') ≫ (J x' y').hom = (J x y).hom ≫ F.map (f ⊗ₘ f'))
    (u : 𝟙_ B ≅ F.obj (𝟙_ A))
    (hu : (u.hom ⊗ₘ u.hom) ≫ (J (𝟙_ A) (𝟙_ A)).hom =
      (λ_ (𝟙_ B)).hom ≫ u.hom ≫ F.map (λ_ (𝟙_ A)).inv) (x : A)
    (H : (J x (𝟙_ A)).hom ▷ F.obj (𝟙_ A) ≫ (J (x ⊗ 𝟙_ A) (𝟙_ A)).hom ≫
        F.map (α_ x (𝟙_ A) (𝟙_ A)).hom =
      (α_ _ _ _).hom ≫ F.obj x ◁ (J (𝟙_ A) (𝟙_ A)).hom ≫ (J x (𝟙_ A ⊗ 𝟙_ A)).hom) :
    F.obj x ◁ u.hom ≫ (J x (𝟙_ A)).hom ≫ F.map (ρ_ x).hom = (ρ_ (F.obj x)).hom := by
  have nl : ∀ {x x' : A} (f : x ⟶ x') (y : A),
      F.map f ▷ F.obj y ≫ (J x' y).hom = (J x y).hom ≫ F.map (f ▷ y) := fun f y => by
    rw [← tensorHom_id, ← tensorHom_id, ← F.map_id, hJ]
  have nr : ∀ (y : A) {x x' : A} (f : x ⟶ x'),
      F.obj y ◁ F.map f ≫ (J y x').hom = (J y x).hom ≫ F.map (y ◁ f) := fun y _ _ f => by
    rw [← id_tensorHom, ← id_tensorHom, ← F.map_id, hJ]
  rw [← whiskerRight_iff, ← cancel_mono (F.obj x ◁ u.hom ≫ (J x (𝟙_ A)).hom)]
  simp only [comp_whiskerRight, Category.assoc]
  rw [← whisker_exchange_assoc, ← whisker_exchange_assoc, nl]
  have : (ρ_ x).hom ▷ 𝟙_ A = (α_ x (𝟙_ A) (𝟙_ A)).hom ≫ x ◁ (λ_ (𝟙_ A)).hom := by monoidal
  rw [this, Functor.map_comp, reassoc_of% H, associator_naturality_right_assoc,
    associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc, ← tensorHom_def_assoc, hu]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [reassoc_of% nr, ← Functor.map_comp, ← MonoidalCategory.whiskerLeft_comp,
    Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id, CategoryTheory.Functor.map_id,
    Category.comp_id, ← Category.assoc]
  congr 1
  monoidal

/-- The unit isomorphism through two monoidal functors and an isomorphism compatible with the
tensorator is coherent with it at the units. -/
theorem unit_coherence_of_inclusion {A : Type*} [Category A] [MonoidalCategory A] {B : Type*}
    [Category B] [MonoidalCategory B] {C₀ : Type*} [Category C₀] [MonoidalCategory C₀]
    (F : A ⥤ B) (J : ∀ x y : A, F.obj x ⊗ F.obj y ≅ F.obj (x ⊗ y))
    (hJ : ∀ {x x' y y' : A} (f : x ⟶ x') (f' : y ⟶ y'),
      (F.map f ⊗ₘ F.map f') ≫ (J x' y').hom = (J x y).hom ≫ F.map (f ⊗ₘ f'))
    {i : C₀ ⥤ A} [i.Monoidal] {i' : C₀ ⥤ B} [i'.Monoidal] (θ : i ⋙ F ≅ i')
    (hθ : ∀ b b' : C₀, (J (i.obj b) (i.obj b')).hom ≫ F.map (μ i b b') ≫ θ.hom.app (b ⊗ b') =
      (θ.hom.app b ⊗ₘ θ.hom.app b') ≫ μ i' b b') :
    let u := Functor.Monoidal.εIso i' ≪≫ (θ.app (𝟙_ C₀)).symm ≪≫
      F.mapIso (Functor.Monoidal.εIso i).symm
    (u.hom ⊗ₘ u.hom) ≫ (J (𝟙_ A) (𝟙_ A)).hom =
      (λ_ (𝟙_ B)).hom ≫ u.hom ≫ F.map (λ_ (𝟙_ A)).inv := by
  intro u
  have h₁ : (θ.inv.app (𝟙_ C₀) ⊗ₘ θ.inv.app (𝟙_ C₀)) ≫
      (J (i.obj (𝟙_ C₀)) (i.obj (𝟙_ C₀))).hom =
      μ i' (𝟙_ C₀) (𝟙_ C₀) ≫ θ.inv.app (𝟙_ C₀ ⊗ 𝟙_ C₀) ≫ F.map (δ i (𝟙_ C₀) (𝟙_ C₀)) := by
    have h := congrArg (fun f => (θ.inv.app (𝟙_ C₀) ⊗ₘ θ.inv.app (𝟙_ C₀)) ≫ f ≫
      θ.inv.app (𝟙_ C₀ ⊗ 𝟙_ C₀) ≫ F.map (δ i (𝟙_ C₀) (𝟙_ C₀))) (hθ (𝟙_ C₀) (𝟙_ C₀))
    simpa [← Functor.map_comp] using h
  have h₂ : (ε i' ⊗ₘ ε i') ≫ μ i' (𝟙_ C₀) (𝟙_ C₀) =
      (λ_ (𝟙_ B)).hom ≫ ε i' ≫ i'.map (λ_ (𝟙_ C₀)).inv := by
    rw [← leftUnitor_naturality_assoc, ← Functor.LaxMonoidal.left_unitality_inv,
      Iso.hom_inv_id_assoc, MonoidalCategory.tensorHom_def, Category.assoc,
      ← whisker_exchange_assoc]
  have h₃ := θ.inv.naturality (λ_ (𝟙_ C₀)).inv
  have h₄ : i.map (λ_ (𝟙_ C₀)).inv ≫ δ i (𝟙_ C₀) (𝟙_ C₀) ≫
      (Functor.OplaxMonoidal.η i ⊗ₘ Functor.OplaxMonoidal.η i) =
        Functor.OplaxMonoidal.η i ≫ (λ_ (𝟙_ A)).inv := by
    rw [MonoidalCategory.tensorHom_def,
        ← reassoc_of% Functor.OplaxMonoidal.left_unitality i (𝟙_ C₀),
      leftUnitor_inv_naturality]
  dsimp only [Functor.comp_obj, Functor.comp_map] at h₃
  simp only [u, Iso.trans_hom, Iso.symm_hom, Iso.app_inv, Functor.mapIso_hom,
    Functor.Monoidal.εIso_hom, Functor.Monoidal.εIso_inv, Category.assoc,
    ← tensorHom_comp_tensorHom]
  rw [hJ, reassoc_of% h₁, reassoc_of% h₂, reassoc_of% h₃,
    ← Functor.map_comp, ← Functor.map_comp, h₄, Functor.map_comp]

universe w

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {G : Type w} [Group G]
  {ω : G → G → G → kˣ}

/-- **A tensorator with normalised twist that fixes `C` satisfies both unit laws**, for the
isomorphism `𝟙 ≅ F 𝟙` that the identifications with `C` give. -/
theorem GradedExtension.Tensorator.exists_unit_laws {E E' : GradedExtension C G}
    (e : GradedExtension.Tensorator ω E E') [e.functor.IsEquivalence]
    (θ : E.incl ⋙ e.functor ≅ E'.incl)
    (hθ : ∀ c c' : C.carrier, (e.tensorIso (E.incl.obj c) (E.incl.obj c')).hom ≫
        e.functor.map (μ E.incl c c') ≫ θ.hom.app (c ⊗ c') =
      (θ.hom.app c ⊗ₘ θ.hom.app c') ≫ μ E'.incl c c')
    (hω : ∀ g, ω 1 1 g = 1 ∧ ω g 1 1 = 1) :
    ∃ u : 𝟙_ E'.total.carrier ≅ e.functor.obj (𝟙_ E.total.carrier),
      ∀ x, (u.hom ▷ e.functor.obj x ≫ (e.tensorIso (𝟙_ _) x).hom ≫ e.functor.map (λ_ x).hom =
          (λ_ (e.functor.obj x)).hom) ∧
        (e.functor.obj x ◁ u.hom ≫ (e.tensorIso x (𝟙_ _)).hom ≫ e.functor.map (ρ_ x).hom =
          (ρ_ (e.functor.obj x)).hom) := by
  have := e.isRightExactLinear.1
  have := e.isRightExactLinear.2.1
  have := E'.isFusion
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := E'.total.carrier)
  let u := Functor.Monoidal.εIso E'.incl ≪≫ (θ.app (𝟙_ C.carrier)).symm ≪≫
    e.functor.mapIso (Functor.Monoidal.εIso E.incl).symm
  have hu := unit_coherence_of_inclusion e.functor e.tensorIso e.tensorIso_naturality θ hθ
  have h1 := E.grading.unit_mem
  refine ⟨u, fun x => ⟨?_, ?_⟩⟩
  · refine E.grading.eq_of_forall_component (e.functor ⋙ tensorLeft (𝟙_ _))
      fun g W i hW => ?_
    have hW' := left_unit_law_of_coherent e.functor e.tensorIso e.tensorIso_naturality u hu W (by
      have h := e.tensorIso_assoc h1 h1 hW
      rwa [(hω g).1, Units.val_one, one_smul] at h)
    change _ ◁ e.functor.map i ≫ _ = _ ◁ e.functor.map i ≫ _
    rw [whisker_exchange_assoc, leftUnitor_naturality, ← hW', ← id_tensorHom,
      ← e.functor.map_id, reassoc_of% e.tensorIso_naturality (𝟙 _) i, ← Functor.map_comp,
      id_tensorHom, leftUnitor_naturality]
    simp
  · refine E.grading.eq_of_forall_component (e.functor ⋙ tensorRight (𝟙_ _))
      fun g W i hW => ?_
    have hW' := right_unit_law_of_coherent e.functor e.tensorIso e.tensorIso_naturality u hu W (by
      have h := e.tensorIso_assoc hW h1 h1
      rwa [(hω g).2, Units.val_one, one_smul] at h)
    change e.functor.map i ▷ _ ≫ _ = e.functor.map i ▷ _ ≫ _
    rw [← whisker_exchange_assoc, rightUnitor_naturality, ← hW', ← tensorHom_id,
      ← e.functor.map_id, reassoc_of% e.tensorIso_naturality i (𝟙 _), ← Functor.map_comp,
      tensorHom_id, rightUnitor_naturality]
    simp

end TensorCat

end
