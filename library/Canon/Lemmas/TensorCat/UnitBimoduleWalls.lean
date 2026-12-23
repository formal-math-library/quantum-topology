import Canon.Lemmas.CategoryTheory.BraidedLoop
import Canon.Lemmas.TensorCat.BimoduleModelModels
import Canon.Lemmas.TensorCat.TensorFunctorModels
import Canon.TensorCat.PivotalFunctor
import Canon.TensorCat.SurfaceDefects.AlgebraOver
import Canon.TensorCat.SurfaceDefects.BimoduleModel
import Canon.TensorCat.SymmetricFrobenius

/-!
# Walls between two copies of the transparent phase

A braided category is its category of bimodules over the unit from both sides, and its Frobenius
algebras are the Frobenius algebras over that pair.

* `TensorCat.UnitBimoduleWalls.model`, `TensorCat.UnitBimoduleWalls.over`: these identifications.
* `TensorCat.UnitBimoduleWalls.pivotal_eq`: a pivotal left adjoint of the identity compares equal
  pivotal structures.
-/

universe v u

namespace TensorCat.UnitBimoduleWalls

open CategoryTheory MonoidalCategory MonObj ComonObj BimoduleModelModels

variable (E : Type u) [Category.{v} E] [MonoidalCategory E] [BraidedCategory E]

/-- A braided category is the category of bimodules over two copies of its unit. -/
@[simps bimod]
def model : BimoduleTensorModel (𝟙_ E) (𝟙_ E) E where
  bimod := unitBimod E
  isEquivalence := unitBimod_isEquivalence E
  balanced X Y := balanced_units _ _ _
  universal X Y Z h _ := ⟨h, Category.id_comp h, fun g hg =>
    (Category.id_comp g).symm.trans hg⟩
  actLeft_tensor X Y := by
    change 𝟙_ E ◁ 𝟙 (X ⊗ Y) ≫ (λ_ (X ⊗ Y)).hom =
      (α_ (𝟙_ E) X Y).inv ≫ (λ_ X).hom ▷ Y ≫ 𝟙 (X ⊗ Y)
    simp
  actRight_tensor X Y := actRight_tensor_unit (𝟙 (X ⊗ Y))
  unit := by
    refine ⟨λ_ (𝟙_ E), ?_, ?_, ?_⟩
    · change 𝟙_ E ◁ (λ_ (𝟙_ E)).hom ≫ (λ_ (𝟙_ E)).hom =
        (α_ (𝟙_ E) (𝟙_ E) (𝟙_ E)).inv ≫ (λ_ (𝟙_ E)).hom ▷ 𝟙_ E ≫ (λ_ (𝟙_ E)).hom
      monoidal
    · change (λ_ (𝟙_ E)).hom ▷ 𝟙_ E ≫ (ρ_ (𝟙_ E)).hom =
        (α_ (𝟙_ E) (𝟙_ E) (𝟙_ E)).hom ≫ 𝟙_ E ◁ (λ_ (𝟙_ E)).hom ≫ (λ_ (𝟙_ E)).hom
      monoidal
    · change (λ_ (𝟙_ E)).inv ≫ (𝟙 (𝟙_ E) ⊗ₘ 𝟙 (𝟙_ E)) ≫ (λ_ (𝟙_ E)).hom = 𝟙 (𝟙_ E)
      simp

variable {E}

/-- A Frobenius algebra lies over two copies of the unit. -/
def over (F : E) [FrobeniusObj F] : FrobeniusAlgebraOver (𝟙_ E) (𝟙_ E) where
  obj := F
  frobenius := inferInstance
  bimodule := TensorFunctorModels.unitBimodule F
  actLeft_mul := by simp [TensorFunctorModels.unitBimodule]
  actLeft_mul_braiding := by simp [TensorFunctorModels.unitBimodule]
  actRight_mul := by simp [TensorFunctorModels.unitBimodule]
  actRight_mul_braiding := by
    simp [TensorFunctorModels.unitBimodule, braiding_inv_tensorUnit_right]

omit [BraidedCategory E] in
theorem bimodule_actLeft {B X : E} [MonObj B] (P : BimoduleStructure (𝟙_ E) B X) :
    P.actLeft = (λ_ X).hom := by
  have h : 𝟙 (𝟙_ E) ▷ X ≫ P.actLeft = (λ_ X).hom := P.one_actLeft
  rwa [id_whiskerRight, Category.id_comp] at h

omit [BraidedCategory E] in
theorem bimodule_actRight {A X : E} [MonObj A] (P : BimoduleStructure A (𝟙_ E) X) :
    P.actRight = (ρ_ X).hom := by
  have h : X ◁ 𝟙 (𝟙_ E) ≫ P.actRight = (ρ_ X).hom := P.actRight_one
  rwa [MonoidalCategory.whiskerLeft_id, Category.id_comp] at h

/-- Every bimodule is one over two copies of the unit. -/
theorem isBimoduleOver (F G : FrobeniusAlgebraOver (𝟙_ E) (𝟙_ E)) {X : E}
    (P : BimoduleStructure F.obj G.obj X) : FrobeniusAlgebraOver.IsBimoduleOver F G P := by
  constructor
  · rw [bimodule_actLeft F.bimodule, bimodule_actLeft G.bimodule]
    simp [P.one_actLeft, P.actRight_one]
  · rw [bimodule_actRight F.bimodule, bimodule_actRight G.bimodule]
    simp [P.one_actLeft, P.actRight_one]

section Transport

open Limits

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A A' B B' M N : C} [MonObj A]
  [MonObj A'] [MonObj B] [MonObj B'] (e : A ≅ A') [IsMonHom e.hom] (f : B ≅ B') [IsMonHom f.hom]

/-- A bimodule carried along isomorphisms of the algebras. -/
@[simps]
def transport (P : BimoduleStructure A B M) : BimoduleStructure A' B' M where
  actLeft := e.inv ▷ M ≫ P.actLeft
  actRight := M ◁ f.inv ≫ P.actRight
  one_actLeft := by
    rw [← comp_whiskerRight_assoc, IsMonHom.one_hom, P.one_actLeft]
  mul_actLeft := by
    rw [← comp_whiskerRight_assoc, IsMonHom.mul_hom, comp_whiskerRight_assoc, P.mul_actLeft]
    simp only [tensorHom_def', comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      associator_naturality_left_assoc, whisker_exchange_assoc, associator_naturality_middle_assoc]
  actRight_one := by
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, IsMonHom.one_hom, P.actRight_one]
  actRight_mul := by
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, IsMonHom.mul_hom,
      MonoidalCategory.whiskerLeft_comp_assoc, P.actRight_mul]
    simp only [tensorHom_def, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      ← whisker_exchange_assoc, associator_inv_naturality_middle_assoc,
      associator_inv_naturality_right_assoc]
  actLeft_actRight := by
    simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
    rw [← whisker_exchange_assoc P.actLeft f.inv, P.actLeft_actRight]
    simp only [whisker_exchange_assoc, associator_naturality_left_assoc,
      associator_naturality_right_assoc]

theorem isTensorOver_transport {P : BimoduleStructure A B M} {Q : BimoduleStructure B A N}
    {π : M ⊗ N ⟶ A} (h : P.IsTensorOver Q (BimoduleStructure.self A) π) :
    (transport e f P).IsTensorOver (transport f e Q) (BimoduleStructure.self A')
      (π ≫ e.hom) where
  condition := by
    simp only [transport_actRight, transport_actLeft, comp_whiskerRight,
      MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [reassoc_of% h.condition]
    simp
  isCoequalizer := by
    obtain ⟨hc⟩ := h.isCoequalizer
    have key : ∀ {Z : C} (g : M ⊗ N ⟶ Z),
        (transport e f P).actRight ▷ N ≫ g =
          ((α_ M B' N).hom ≫ M ◁ (transport f e Q).actLeft) ≫ g →
        P.actRight ▷ N ≫ g = ((α_ M B N).hom ≫ M ◁ Q.actLeft) ≫ g := fun g hg => by
      simp only [transport_actRight, transport_actLeft, comp_whiskerRight,
        MonoidalCategory.whiskerLeft_comp, Category.assoc] at hg
      rw [← associator_naturality_middle_assoc] at hg
      simpa using (cancel_epi ((M ◁ f.inv) ▷ N)).1 hg
    refine ⟨Cofork.IsColimit.mk _
      (fun s => e.inv ≫ Cofork.IsColimit.desc hc s.π (key _ s.condition))
      (fun s => ?_) (fun s m hm => ?_)⟩
    · simp only [Cofork.π_ofπ, Category.assoc, Iso.hom_inv_id_assoc]
      exact Cofork.IsColimit.π_desc' hc _ _
    · rw [← cancel_epi e.hom, Iso.hom_inv_id_assoc]
      refine Cofork.IsColimit.hom_ext hc ?_
      rw [Cofork.IsColimit.π_desc']
      simpa using hm
  left_compat := by
    change A' ◁ (π ≫ e.hom) ≫ μ[A'] = _
    rw [← cancel_epi (e.hom ▷ (M ⊗ N))]
    have h1 := h.left_compat
    change A ◁ π ≫ μ[A] = _ at h1
    have h2 : e.hom ▷ (M ⊗ N) ≫ A' ◁ (π ≫ e.hom) ≫ μ[A'] = A ◁ π ≫ μ[A] ≫ e.hom := by
      rw [IsMonHom.mul_hom, tensorHom_def', ← whisker_exchange_assoc]
      simp
    rw [h2, reassoc_of% h1]
    simp
  right_compat := by
    change (π ≫ e.hom) ▷ A' ≫ μ[A'] = _
    rw [← cancel_epi ((M ⊗ N) ◁ e.hom)]
    have h1 := h.right_compat
    change π ▷ A ≫ μ[A] = _ at h1
    have h2 : (M ⊗ N) ◁ e.hom ≫ (π ≫ e.hom) ▷ A' ≫ μ[A'] = π ▷ A ≫ μ[A] ≫ e.hom := by
      rw [IsMonHom.mul_hom, tensorHom_def, whisker_exchange_assoc]
      simp
    rw [h2, reassoc_of% h1]
    simp

include e f in
theorem isBimoduleMoritaEquivalent_transport (h : IsBimoduleMoritaEquivalent A B) :
    IsBimoduleMoritaEquivalent A' B' := by
  obtain ⟨M, N, P, Q, ⟨π, hπ⟩, ⟨π', hπ'⟩⟩ := h
  exact ⟨M, N, transport e f P, transport f e Q,
    ⟨π ≫ e.hom, isTensorOver_transport e f hπ⟩, ⟨π' ≫ f.hom, isTensorOver_transport f e hπ'⟩⟩

end Transport

section Pivotal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A monoidal left adjoint of the identity that is pivotal compares equal pivotal structures. -/
theorem pivotal_eq (F : C ⥤ C) [F.Monoidal] (adj : F ⊣ 𝟭 C) [adj.IsMonoidal]
    (P Q : PivotalCategoryB C)
    (h : @IsPivotalFunctor C _ _ _ P C _ _ _ Q F _) (X : C) :
    (@PivotalCategoryB.pivotalIso C _ _ _ P X).hom =
      (@PivotalCategoryB.pivotalIso C _ _ _ Q X).hom := by
  let u : ∀ Y : C, Y ⟶ F.obj Y := adj.unit.app
  let c : ∀ Y : C, F.obj Y ⟶ Y := adj.counit.app
  have uc : ∀ Y : C, u Y ≫ c Y = 𝟙 Y := adj.right_triangle_components
  have cu : ∀ Y : C, c Y ≫ u Y = 𝟙 (F.obj Y) := fun Y => by
    have h1 := adj.counit.naturality (u Y)
    exact h1.symm.trans (adj.left_triangle_components Y)
  have hη : Functor.OplaxMonoidal.η F = c (𝟙_ C) := by
    have h1 : 𝟙 (𝟙_ C) = u (𝟙_ C) ≫ Functor.OplaxMonoidal.η F := Adjunction.IsMonoidal.leftAdjoint_ε (adj := adj)
    calc Functor.OplaxMonoidal.η F = (c _ ≫ u _) ≫ Functor.OplaxMonoidal.η F := by rw [cu, Category.id_comp]
      _ = c (𝟙_ C) := by rw [Category.assoc, ← h1, Category.comp_id]
  have hμ : ∀ Y Z : C, Functor.LaxMonoidal.μ F Y Z ≫ c (Y ⊗ Z) = c Y ⊗ₘ c Z := fun Y Z => by
    have h1 : 𝟙 (Y ⊗ Z) = u (Y ⊗ Z) ≫ Functor.OplaxMonoidal.δ F Y Z ≫ (c Y ⊗ₘ c Z) :=
      Adjunction.IsMonoidal.leftAdjoint_μ (adj := adj) Y Z
    calc Functor.LaxMonoidal.μ F Y Z ≫ c (Y ⊗ Z) = Functor.LaxMonoidal.μ F Y Z ≫ c (Y ⊗ Z) ≫ (u (Y ⊗ Z) ≫ Functor.OplaxMonoidal.δ F Y Z ≫ (c Y ⊗ₘ c Z)) := by
          rw [← h1, Category.comp_id]
      _ = c Y ⊗ₘ c Z := by rw [reassoc_of% (cu (Y ⊗ Z)), Functor.Monoidal.μ_δ_assoc]
  have tr : ∀ (Y Z : C) (f : Y ⊗ Z ⟶ 𝟙_ C),
      (u Y ⊗ₘ u Z) ≫ Functor.LaxMonoidal.μ F Y Z ≫ F.map f ≫ Functor.OplaxMonoidal.η F = f := fun Y Z f => by
    have h1 : F.map f ≫ c (𝟙_ C) = c (Y ⊗ Z) ≫ f := adj.counit.naturality f
    rw [hη, h1, reassoc_of% (hμ Y Z), tensorHom_comp_tensorHom_assoc, uc, uc]
    simp
  obtain ⟨φ, h₁, h₂⟩ := h X
  let ψ : (Xᘁ : C) ⟶ (Xᘁ : C) := u (Xᘁ : C) ≫ φ ≫ (u X)ᘁ
  have hψ : ψ = 𝟙 _ := by
    refine RibbonCategory.whiskerRight_evaluation_injective (Y := X) ?_
    rw [id_whiskerRight, Category.id_comp]
    conv_rhs => rw [← tr _ _ (ε_ X (Xᘁ : C)), ← h₁]
    simp only [ψ, comp_whiskerRight, Category.assoc, tensorHom_def]
    rw [rightAdjointMate_comp_evaluation, whisker_exchange_assoc]
  refine RibbonCategory.whiskerRight_evaluation_injective (Y := (Xᘁ : C)) ?_
  conv_lhs => rw [← tr _ _ ((@PivotalCategoryB.pivotalIso C _ _ _ P X).hom ▷ (Xᘁ : C) ≫
    ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C)), ← h₂]
  have hn := @PivotalCategoryB.pivotalIso_naturality C _ _ _ Q _ _ (u X)
  calc (u X ⊗ₘ u (Xᘁ : C)) ≫ F.obj X ◁ φ ≫
        (@PivotalCategoryB.pivotalIso C _ _ _ Q (F.obj X)).hom ▷ ((F.obj X)ᘁ : C) ≫
          ε_ ((F.obj X)ᘁ : C) (((F.obj X)ᘁ : C)ᘁ : C)
      = X ◁ (u (Xᘁ : C) ≫ φ) ≫ (u X ≫
          (@PivotalCategoryB.pivotalIso C _ _ _ Q (F.obj X)).hom) ▷ ((F.obj X)ᘁ : C) ≫
          ε_ ((F.obj X)ᘁ : C) (((F.obj X)ᘁ : C)ᘁ : C) := by
        rw [tensorHom_def, Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
          ← whisker_exchange_assoc, comp_whiskerRight, Category.assoc]
    _ = X ◁ ψ ≫ (@PivotalCategoryB.pivotalIso C _ _ _ Q X).hom ▷ (Xᘁ : C) ≫
          ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) := by
        rw [hn, comp_whiskerRight, Category.assoc, rightAdjointMate_comp_evaluation,
          ← whisker_exchange_assoc]
        simp only [ψ, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = _ := by rw [hψ, MonoidalCategory.whiskerLeft_id, Category.id_comp]

end Pivotal

end TensorCat.UnitBimoduleWalls
