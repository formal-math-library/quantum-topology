/-
Equivalences of crossed extensions from coherent tensorators.
-/
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.CrossedTensorator
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.CentralLift
import Canon.TensorCat.Picard.CrossedExtension

/-!
# Functors of crossed categories from coherent tensorators

A functor of crossed categories with a tensorator coherent on all objects, fixing a category `B`
mapped to both, is monoidal: its unit isomorphism comes from that of `B`.  The isomorphisms with
the translations that carry the crossed braiding to the crossed braiding are then monoidal and
compatible with the composition isomorphisms, so the functor is one of braided crossed categories.

* `TensorCat.BraidedGCrossed.Tensorator.monoidal`: the monoidal structure.
* `TensorCat.BraidedGCrossed.Tensorator.toHom`: the functor of crossed categories, with
  `Tensorator.isMonoidal_of_inclusion`.
* `TensorCat.BraidedGCrossed.Hom.toTensorator`: the tensorator of an equivalence.
* `TensorCat.BraidedGCrossedExtension.isEquivalent_of_tensorator`: an equivalence of extensions
  from a coherent tensorator carrying the braidings of the trivial component to the same.
-/

noncomputable section

universe w w' v v' v'' u u' u''

namespace TensorCat

open CategoryTheory MonoidalCategory

open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace BraidedGCrossed

variable {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [MonoidalPreadditive D]
  {ω : G → G → G → kˣ} {S : BraidedGCrossed k G C} {S' : BraidedGCrossed k G D}

namespace Tensorator

variable (t : Tensorator ω S S') (hω : ∀ g h l, ω g h l = 1) (u : 𝟙_ D ≅ t.functor.obj (𝟙_ C))
  (hu : (u.hom ⊗ₘ u.hom) ≫ (t.tensorIso (𝟙_ C) (𝟙_ C)).hom =
    (λ_ (𝟙_ D)).hom ≫ u.hom ≫ t.functor.map (λ_ (𝟙_ C)).inv)

include hω hu in
/-- The left unit law of a coherent tensorator follows from that at the unit object. -/
theorem left_unitality (X : C) :
    (λ_ (t.functor.obj X)).hom =
      u.hom ▷ t.functor.obj X ≫ (t.tensorIso (𝟙_ C) X).hom ≫ t.functor.map (λ_ X).hom := by
  rw [← whiskerLeft_iff, ← cancel_mono (u.hom ▷ t.functor.obj X ≫ (t.tensorIso (𝟙_ C) X).hom)]
  symm
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [whisker_exchange_assoc, whisker_exchange_assoc, whisker_exchange_assoc,
    t.tensorIso_naturality_right]
  have H : t.functor.obj (𝟙_ C) ◁ (t.tensorIso (𝟙_ C) X).hom ≫
      (t.tensorIso (𝟙_ C) (𝟙_ C ⊗ X)).hom = (α_ _ _ _).inv ≫
        (t.tensorIso (𝟙_ C) (𝟙_ C)).hom ▷ t.functor.obj X ≫
          (t.tensorIso (𝟙_ C ⊗ 𝟙_ C) X).hom ≫ t.functor.map (α_ (𝟙_ C) (𝟙_ C) X).hom := by
    rw [coherent_of_eq_one hω (𝟙_ C) (𝟙_ C) X, Iso.inv_hom_id_assoc]
  rw [reassoc_of% H, associator_inv_naturality_middle_assoc,
    associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc,
    Category.assoc, ← tensorHom_def_assoc, hu]
  simp only [comp_whiskerRight, Category.assoc]
  rw [t.tensorIso_naturality_left_assoc, ← Functor.map_comp, ← Functor.map_comp]
  have : (λ_ (𝟙_ C)).inv ▷ X ≫ (α_ (𝟙_ C) (𝟙_ C) X).hom ≫ 𝟙_ C ◁ (λ_ X).hom = 𝟙 _ := by
    monoidal
  rw [this, CategoryTheory.Functor.map_id, Category.comp_id, ← Category.assoc]
  congr 1
  monoidal

include hω hu in
/-- The right unit law of a coherent tensorator follows from that at the unit object. -/
theorem right_unitality (X : C) :
    (ρ_ (t.functor.obj X)).hom =
      t.functor.obj X ◁ u.hom ≫ (t.tensorIso X (𝟙_ C)).hom ≫ t.functor.map (ρ_ X).hom := by
  rw [← whiskerRight_iff, ← cancel_mono (t.functor.obj X ◁ u.hom ≫ (t.tensorIso X (𝟙_ C)).hom)]
  symm
  simp only [comp_whiskerRight, Category.assoc]
  rw [← whisker_exchange_assoc, ← whisker_exchange_assoc, t.tensorIso_naturality_left]
  have : (ρ_ X).hom ▷ 𝟙_ C = (α_ X (𝟙_ C) (𝟙_ C)).hom ≫ X ◁ (λ_ (𝟙_ C)).hom := by monoidal
  rw [this, Functor.map_comp, reassoc_of% (coherent_of_eq_one (t := t) hω X (𝟙_ C) (𝟙_ C)),
    associator_naturality_right_assoc, associator_naturality_middle_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    Category.assoc, ← tensorHom_def_assoc, hu]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [t.tensorIso_naturality_right_assoc, ← Functor.map_comp, ← MonoidalCategory.whiskerLeft_comp,
    Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id, CategoryTheory.Functor.map_id,
    Category.comp_id, ← Category.assoc]
  congr 1
  monoidal

/-- The monoidal structure of a coherent tensorator with a unit. -/
@[implicit_reducible]
def monoidal : t.functor.Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := u
      μIso := t.tensorIso
      μIso_hom_natural_left := fun f Y => t.tensorIso_naturality_left f Y
      μIso_hom_natural_right := fun X f => t.tensorIso_naturality_right X f
      associativity := fun X Y Z => coherent_of_eq_one hω X Y Z
      left_unitality := t.left_unitality hω u hu
      right_unitality := t.right_unitality hω u hu }

/-- **The functor of braided crossed categories** of a coherent tensorator with a unit and
isomorphisms with the translations carrying the crossed braiding to the crossed braiding. -/
def toHom [MonoidalLinear k D] (a' : ∀ g, Grading.Anchor k S'.grading g)
    {e : ∀ g : G, S.action.F g ⋙ t.functor ≅ t.functor ⋙ S'.action.F g} (he : t.MapsBraiding e) :
    Hom S S' :=
  letI := t.monoidal hω u hu
  { functor := t.functor
    isTensorFunctor :=
      ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩
    map_component := t.map_component
    η := e
    η_monoidal := fun g => isMonoidal_of_tensor (e g) fun X Y => by
      have h := t.tensor_of_mapsBraiding (a' := a') hω he g X Y
      simp only [comp_μ, Category.assoc]
      exact h
    η_γ := fun g h X => t.compatible_γ_of_mapsBraiding (a' := a') g h
      (fun _ => ⟨hω _ _ _, hω _ _ _, hω _ _ _⟩) he X
    map_braiding := he }

section Inclusion

variable {B : Type u''} [Category.{v''} B] [MonoidalCategory B] {i : B ⥤ C} [i.Monoidal]
  {i' : B ⥤ D} [i'.Monoidal] (θ : i ⋙ t.functor ≅ i')

/-- The unit of a functor fixing a monoidal category mapped to its source and target. -/
def unitIso : 𝟙_ D ≅ t.functor.obj (𝟙_ C) :=
  Functor.Monoidal.εIso i' ≪≫ (θ.app (𝟙_ B)).symm ≪≫
    t.functor.mapIso (Functor.Monoidal.εIso i).symm

variable {θ}
  (hθ : ∀ b b' : B, (t.tensorIso (i.obj b) (i.obj b')).hom ≫ t.functor.map (μ i b b') ≫
      θ.hom.app (b ⊗ b') = (θ.hom.app b ⊗ₘ θ.hom.app b') ≫ μ i' b b')

include hθ in
omit [MonoidalPreadditive D] in
/-- The unit is compatible with the tensorator. -/
theorem unitIso_tensor :
    ((t.unitIso θ).hom ⊗ₘ (t.unitIso θ).hom) ≫ (t.tensorIso (𝟙_ C) (𝟙_ C)).hom =
      (λ_ (𝟙_ D)).hom ≫ (t.unitIso θ).hom ≫ t.functor.map (λ_ (𝟙_ C)).inv := by
  have h₁ : (θ.inv.app (𝟙_ B) ⊗ₘ θ.inv.app (𝟙_ B)) ≫
      (t.tensorIso (i.obj (𝟙_ B)) (i.obj (𝟙_ B))).hom =
      μ i' (𝟙_ B) (𝟙_ B) ≫ θ.inv.app (𝟙_ B ⊗ 𝟙_ B) ≫ t.functor.map (δ i (𝟙_ B) (𝟙_ B)) := by
    have h := congrArg (fun f => (θ.inv.app (𝟙_ B) ⊗ₘ θ.inv.app (𝟙_ B)) ≫ f ≫
      θ.inv.app (𝟙_ B ⊗ 𝟙_ B) ≫ t.functor.map (δ i (𝟙_ B) (𝟙_ B))) (hθ (𝟙_ B) (𝟙_ B))
    simpa [← Functor.map_comp] using h
  have h₂ : (ε i' ⊗ₘ ε i') ≫ μ i' (𝟙_ B) (𝟙_ B) =
      (λ_ (𝟙_ D)).hom ≫ ε i' ≫ i'.map (λ_ (𝟙_ B)).inv := by
    rw [← leftUnitor_naturality_assoc, ← Functor.LaxMonoidal.left_unitality_inv,
      MonoidalCategory.tensorHom_def']
    simp
  have h₃ := θ.inv.naturality (λ_ (𝟙_ B)).inv
  have h₄ : i.map (λ_ (𝟙_ B)).inv ≫ δ i (𝟙_ B) (𝟙_ B) ≫
      (Functor.OplaxMonoidal.η i ⊗ₘ Functor.OplaxMonoidal.η i) =
        Functor.OplaxMonoidal.η i ≫ (λ_ (𝟙_ C)).inv := by
    rw [MonoidalCategory.tensorHom_def, ← Category.assoc (δ i _ _), ← Category.assoc (i.map _),
      ← Functor.OplaxMonoidal.left_unitality, ← leftUnitor_inv_naturality]
  simp only [Functor.comp_map] at h₃
  simp only [unitIso, Iso.trans_hom, Iso.symm_hom, Iso.app_inv, Functor.mapIso_hom,
    Functor.Monoidal.εIso_hom, Functor.Monoidal.εIso_inv, Category.assoc,
    ← tensorHom_comp_tensorHom]
  rw [t.tensorIso_naturality, reassoc_of% h₁, reassoc_of% h₂, reassoc_of% h₃,
    ← Functor.map_comp, ← Functor.map_comp, h₄, Functor.map_comp]

include hθ in
/-- The isomorphism with the inclusions is monoidal for the structure with this unit. -/
theorem isMonoidal_of_inclusion :
    letI := t.monoidal hω (t.unitIso θ) (t.unitIso_tensor hθ)
    NatTrans.IsMonoidal θ.hom :=
  letI := t.monoidal hω (t.unitIso θ) (t.unitIso_tensor hθ)
  isMonoidal_of_tensor θ fun b b' => by
    simp only [comp_μ, Category.assoc]
    exact hθ b b'

end Inclusion

end Tensorator

omit [MonoidalPreadditive D] in
/-- The tensorator of an equivalence of braided crossed categories. -/
@[reducible]
def Hom.toTensorator (F : Hom S S') [F.functor.IsEquivalence] :
    Tensorator (fun _ _ _ => (1 : kˣ)) S S' :=
  haveI := F.isTensorFunctor.1
  haveI := F.isTensorFunctor.2.1
  { functor := F.functor
    map_component := F.map_component
    tensorIso := Functor.Monoidal.μIso F.functor
    tensorIso_naturality := fun f f' => μ_natural F.functor f f'
    tensorIso_assoc := fun {_ _ _ X Y Z} _ _ _ => by
      rw [Units.val_one, one_smul]
      exact associativity F.functor X Y Z }

omit [MonoidalPreadditive D] in
/-- It carries the crossed braiding to the crossed braiding. -/
theorem Hom.mapsBraiding (F : Hom S S') [F.functor.IsEquivalence] :
    F.toTensorator.MapsBraiding F.η :=
  F.map_braiding

end BraidedGCrossed

namespace BraidedGCrossedExtension

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C]
  {X Y : BraidedGCrossedExtension k G C}

/-- A coherent tensorator that carries the braidings of the objects of degree `1` to the same
and fixes `C` is an equivalence of extensions. -/
theorem isEquivalent_of_tensorator {ω : G → G → G → kˣ}
    (t : BraidedGCrossed.Tensorator ω X.total.crossed Y.total.crossed)
    (hω : ∀ g h l, ω g h l = 1) (hc : t.CarriesTrivialBraiding)
    (a' : ∀ g, Grading.Anchor k Y.total.crossed.grading g)
    (θ : (X.emb ⋙ (X.total.crossed.grading.component 1).ι) ⋙ t.functor ≅
      Y.emb ⋙ (Y.total.crossed.grading.component 1).ι)
    (hθ : ∀ b b' : C,
      (t.tensorIso ((X.emb ⋙ (X.total.crossed.grading.component 1).ι).obj b)
          ((X.emb ⋙ (X.total.crossed.grading.component 1).ι).obj b')).hom ≫
        t.functor.map (μ (X.emb ⋙ (X.total.crossed.grading.component 1).ι) b b') ≫
          θ.hom.app (b ⊗ b') =
        (θ.hom.app b ⊗ₘ θ.hom.app b') ≫
          μ (Y.emb ⋙ (Y.total.crossed.grading.component 1).ι) b b') :
    X.IsEquivalent Y :=
  haveI := IsMultitensor.monoidalPreadditiveB (k := k) (C := Y.total.carrier)
  haveI := IsMultitensor.monoidalLinear (k := k) (C := Y.total.carrier)
  ⟨t.toHom hω (t.unitIso θ) (t.unitIso_tensor hθ) a'
      (t.mapsBraiding_η a' (fun g h => ⟨hω g 1 h, hω g h 1⟩) hc),
    inferInstanceAs t.functor.IsEquivalence, θ, t.isMonoidal_of_inclusion hω hθ⟩

end BraidedGCrossedExtension

end TensorCat

end
