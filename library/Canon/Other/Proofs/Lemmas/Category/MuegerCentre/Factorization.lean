import Canon.Other.Proofs.Category.MuegerCentre.Subcategory
import Canon.Other.Proofs.Lemmas.Category.DeligneProduct.Semisimple
import Canon.Other.Proofs.Lemmas.Category.Modular.SplitFamily
import Canon.Other.Proofs.Lemmas.Category.MuegerCentre
import Canon.Other.Proofs.Lemmas.Category.Semisimple
import Canon.Other.Proofs.Lemmas.Category.TensorBraiding
import Mathlib.CategoryTheory.Monoidal.Braided.Multifunctor

/-!
# A tensor subcategory times its centralizer

For a tensor subcategory `K` with trivial Müger centre, morphisms between products of an object of
`K` with one of its centralizer are spanned by products of morphisms. If in addition these
products reach every simple object, the tensor product is a Deligne product, it respects the
braidings, and the ambient Müger centre is trivial exactly when that of the centralizer is.
-/

open CategoryTheory MonoidalCategory Limits Functor.LaxMonoidal ExactPairing

namespace Canon

universe w v u

section Braided

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

variable [RigidCategory C] [Abelian C] [MonoidalPreadditive C]

/-- The tensor product restricted to a tensor subcategory and its centralizer respects the
braidings. -/
theorem μ_comp_map_braiding (K : TensorSubcategory C)
    (a b : K.prop.FullSubcategory × K.centralizer.prop.FullSubcategory) :
    μ (K.prop.ι.prod K.centralizer.prop.ι ⋙ tensor C) a b ≫
        (K.prop.ι.prod K.centralizer.prop.ι ⋙ tensor C).map
          (Prod.mkHom (β_ a.1 b.1).hom (β_ a.2 b.2).hom) =
      (β_ _ _).hom ≫ μ (K.prop.ι.prod K.centralizer.prop.ι ⋙ tensor C) b a := by
  have h : Centralizes a.1.obj b.2.obj := (b.2.property a.1.obj a.1.property).symm
  change (tensorμ _ _ _ _ ≫ (𝟙 _ ⊗ₘ 𝟙 _)) ≫ ((β_ _ _).hom ⊗ₘ (β_ _ _).hom) =
    (β_ (a.1.obj ⊗ a.2.obj) (b.1.obj ⊗ b.2.obj)).hom ≫ tensorμ _ _ _ _ ≫ (𝟙 _ ⊗ₘ 𝟙 _)
  simp only [id_tensorHom_id, Category.comp_id]
  exact tensorμ_comp_braiding _ _ _ _ h

end Braided

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [IsSemisimpleCategory C]

omit [Linear k C] [MonoidalLinear k C] [BraidedCategory C] [IsSemisimpleCategory C] in
/-- Tensoring non-zero objects gives a non-zero object when the unit is simple. -/
theorem id_tensor_ne_zero [Simple (𝟙_ C)] {X Y : C} (hX : 𝟙 X ≠ 0) (hY : 𝟙 Y ≠ 0) :
    𝟙 (X ⊗ Y) ≠ 0 := by
  intro h
  have hε : ε_ X (Xᘁ : C) ≠ 0 := fun e => hX (by
    apply (cancel_epi (λ_ X).hom).1
    apply (cancel_mono (ρ_ X).inv).1
    rw [Category.comp_id, ← evaluation_coevaluation (X := X) (Y := (Xᘁ : C)), e]
    simp)
  have := epi_of_nonzero_to_simple hε
  have : (tensorRight Y).IsLeftAdjoint := (tensorRightAdjunction Y (Yᘁ : C)).isLeftAdjoint
  have : Epi (ε_ X (Xᘁ : C) ▷ Y) := inferInstanceAs (Epi ((tensorRight Y).map (ε_ X (Xᘁ : C))))
  refine hY ?_
  rw [← cancel_epi (λ_ Y).hom, ← cancel_epi (ε_ X (Xᘁ : C) ▷ Y),
    ← Category.id_comp (ε_ X (Xᘁ : C) ▷ Y),
    show 𝟙 ((Xᘁ ⊗ X) ⊗ Y) = (α_ _ _ _).hom ≫ (Xᘁ : C) ◁ 𝟙 (X ⊗ Y) ≫ (α_ _ _ _).inv by simp, h]
  simp

variable {k} (K : TensorSubcategory C)

omit [Linear k C] [MonoidalLinear k C] in
/-- A morphism from an object of `K` to an object of its centralizer is a sum of composites
through the unit. -/
theorem exists_sum_comp_eq [Simple (𝟙_ C)] (hK : HasTrivialMuegerCentre K.prop.FullSubcategory)
    {A B : C} (hA : K.prop A) (hB : K.centralizer.prop B) (g : A ⟶ B) :
    ∃ (n : ℕ) (a : Fin n → (A ⟶ 𝟙_ C)) (b : Fin n → (𝟙_ C ⟶ B)), ∑ i, a i ≫ b i = g := by
  classical
  obtain ⟨n, f, hf, b, ⟨hb⟩, ⟨e⟩⟩ := IsSemisimpleCategory.isSemisimpleObject A
  have hu : ∀ i, ∃ (a : A ⟶ 𝟙_ C) (c : 𝟙_ C ⟶ B),
      a ≫ c = e.hom ≫ b.π i ≫ b.ι i ≫ e.inv ≫ g := by
    intro i
    by_cases h : b.ι i ≫ e.inv ≫ g = 0
    · exact ⟨0, 0, by simp [h]⟩
    · have := hf i
      have hiK : K.prop (f i) := K.prop.prop_of_retract
        ⟨b.ι i ≫ e.inv, e.hom ≫ b.π i, by simp⟩ hA
      have := mono_of_nonzero_from_simple h
      have hiC : K.centralizer.prop (f i) := K.centralizer.prop.prop_of_mono
        (b.ι i ≫ e.inv ≫ g) hB
      let X : K.prop.FullSubcategory := ⟨f i, hiK⟩
      have : Simple X := K.simple_iff.2 (hf i)
      have : Simple (𝟙_ K.prop.FullSubcategory) :=
        K.simple_iff.2 (inferInstanceAs (Simple (𝟙_ C)))
      obtain ⟨e'⟩ := hasTrivialMuegerCentre_iff_simple.1 hK X inferInstance
        ((muegerCentre_fullSubcategory_iff X).2 hiC)
      let u : f i ≅ 𝟙_ C := K.prop.ι.mapIso e'
      exact ⟨e.hom ≫ b.π i ≫ u.hom, u.inv ≫ b.ι i ≫ e.inv ≫ g, by simp⟩
  choose a c h using hu
  refine ⟨n, a, c, ?_⟩
  simp only [h, ← Preadditive.comp_sum, ← Category.assoc (b.π _), ← Preadditive.sum_comp,
    IsBilimit.total hb]
  simp

variable [Simple (𝟙_ C)] (hK : HasTrivialMuegerCentre K.prop.FullSubcategory)
include hK

/-- A morphism between products of objects of `K` and of its centralizer is a sum of products of
morphisms. -/
theorem exists_sum_tensorHom_eq {X X' Y Y' : C} (hX : K.prop X) (hX' : K.prop X')
    (hY : K.centralizer.prop Y) (hY' : K.centralizer.prop Y') (f : X ⊗ Y ⟶ X' ⊗ Y') :
    ∃ (n : ℕ) (a : Fin n → (X ⟶ X')) (b : Fin n → (Y ⟶ Y')), ∑ i, a i ⊗ₘ b i = f := by
  let e₁ : ((X'ᘁ : C) ⊗ X ⟶ Y' ⊗ (Yᘁ : C)) ≃ (((X'ᘁ : C) ⊗ X) ⊗ Y ⟶ Y') :=
    (tensorRightHomEquiv _ Y (Yᘁ : C) Y').symm
  obtain ⟨g, hg⟩ : ∃ g : (X'ᘁ : C) ⊗ X ⟶ Y' ⊗ (Yᘁ : C),
      tensorLeftHomEquiv (X ⊗ Y) X' (X'ᘁ : C) Y' ((α_ _ _ _).inv ≫ e₁ g) = f := by
    refine ⟨e₁.symm ((α_ _ _ _).hom ≫ (tensorLeftHomEquiv (X ⊗ Y) X' (X'ᘁ : C) Y').symm f), ?_⟩
    simp [e₁]
  obtain ⟨n, a, b, hab⟩ := exists_sum_comp_eq K hK
    (K.prop_tensor _ _ (K.prop_rightDual _ hX') hX)
    (K.centralizer.prop_tensor _ _ hY' (K.centralizer.prop_rightDual _ hY)) g
  refine ⟨n, fun i => tensorLeftHomEquiv X X' (X'ᘁ : C) (𝟙_ C) (a i) ≫ (ρ_ X').hom,
    fun i => (λ_ Y).inv ≫ (tensorRightHomEquiv (𝟙_ C) Y (Yᘁ : C) Y').symm (b i), ?_⟩
  rw [← hg, ← hab]
  simp only [e₁, tensorLeftHomEquiv, tensorRightHomEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
    sum_whiskerRight, Preadditive.sum_comp, Preadditive.comp_sum, whiskerLeft_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [tensorHom_def]
  monoidal

variable {ι ι' : Type*} {s : ι → K.prop.FullSubcategory}
  {t : ι' → K.centralizer.prop.FullSubcategory}

/-- Products of members of splitting families of `K` and of its centralizer split the category
as soon as every simple object receives a non-zero map from a product of an object of each. -/
theorem isSplittingFamily_tensor (hs : IsSplittingFamily k s) (ht : IsSplittingFamily k t)
    (hcover : ∀ Z : C, Simple Z →
      ∃ X V : C, K.prop X ∧ K.centralizer.prop V ∧ ∃ g : X ⊗ V ⟶ Z, g ≠ 0) :
    IsSplittingFamily k fun p : ι × ι' => (s p.1).obj ⊗ (t p.2).obj := by
  have hne : ∀ p : ι × ι', 𝟙 ((s p.1).obj ⊗ (t p.2).obj) ≠ 0 := fun p =>
    id_tensor_ne_zero (fun h => hs.id_ne_zero p.1 (ObjectProperty.hom_ext _ h))
      fun h => ht.id_ne_zero p.2 (ObjectProperty.hom_ext _ h)
  have hend : ∀ (p : ι × ι') (f : (s p.1).obj ⊗ (t p.2).obj ⟶ (s p.1).obj ⊗ (t p.2).obj),
      ∃ c : k, f = c • 𝟙 _ := by
    intro p f
    obtain ⟨n, a, b, rfl⟩ := exists_sum_tensorHom_eq K hK (s p.1).property (s p.1).property
      (t p.2).property (t p.2).property f
    choose c hc using fun i => hs.exists_smul p.1 (ObjectProperty.homMk (a i))
    choose d hd using fun i => ht.exists_smul p.2 (ObjectProperty.homMk (b i))
    refine ⟨∑ i, c i * d i, (Finset.sum_congr rfl fun i _ => ?_).trans Finset.sum_smul.symm⟩
    have h1 : a i = c i • 𝟙 _ := congrArg (fun g => g.hom) (hc i)
    have h2 : b i = d i • 𝟙 _ := congrArg (fun g => g.hom) (hd i)
    rw [h1, h2, tensorHom_def]
    simp [smul_smul, mul_comm]
  refine ⟨fun p q hpq f => ?_, hend, hne, fun Z => ?_⟩
  · obtain ⟨n, a, b, rfl⟩ := exists_sum_tensorHom_eq K hK (s p.1).property (s q.1).property
      (t p.2).property (t q.2).property f
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases h : p.1 = q.1
    · rw [show b i = 0 from congrArg (fun g => g.hom) (ht.eq_zero _ _
        (fun h' => hpq (Prod.ext h h')) (ObjectProperty.homMk (b i))), tensorHom_def]
      simp
    · rw [show a i = 0 from congrArg (fun g => g.hom)
        (hs.eq_zero _ _ h (ObjectProperty.homMk (a i))), tensorHom_def]
      simp
  · have hsimple : ∀ p : ι × ι', Simple ((s p.1).obj ⊗ (t p.2).obj) := fun p =>
      haveI : HasScalarEnd_o k ((s p.1).obj ⊗ (t p.2).obj) :=
        ⟨smul_left_injective k (hne p), fun f => ⟨_, (hend p f).choose_spec.symm⟩⟩
      simple_of_hasScalarEnd k _
    obtain ⟨n, f, p, q, hf, -, htot⟩ :=
      (IsSemisimpleCategory.isSemisimpleObject Z).exists_total
    rw [← htot]
    refine Submodule.sum_mem _ fun i _ => ?_
    obtain ⟨X, V, hX, hV, g, hg⟩ := hcover (f i) (hf i)
    obtain ⟨m, x, p', q', hX'⟩ := hs.exists_sum_eq_id ⟨X, hX⟩
    obtain ⟨m', y, p'', q'', hV'⟩ := ht.exists_sum_eq_id ⟨V, hV⟩
    obtain ⟨a, b, hab⟩ : ∃ a b, ((q' a).hom ⊗ₘ (q'' b).hom) ≫ g ≠ 0 := by
      by_contra! h
      refine hg ?_
      have hX'' : ∑ a, (p' a).hom ≫ (q' a).hom = 𝟙 X :=
        ((K.prop.ι.map_sum _ _).symm).trans (congrArg (fun g => g.hom) hX')
      have hV'' : ∑ b, (p'' b).hom ≫ (q'' b).hom = 𝟙 V :=
        ((K.centralizer.prop.ι.map_sum _ _).symm).trans (congrArg (fun g => g.hom) hV')
      rw [← Category.id_comp g, ← id_tensorHom_id, ← hX'', ← hV'']
      simp [sum_tensor, tensor_sum, Preadditive.sum_comp, ← tensorHom_comp_tensorHom, h]
    have := hsimple (x a, y b)
    have := hf i
    have := isIso_of_hom_simple hab
    exact Submodule.subset_span ⟨(x a, y b), p i ≫ inv (((q' a).hom ⊗ₘ (q'' b).hom) ≫ g),
      (((q' a).hom ⊗ₘ (q'' b).hom) ≫ g) ≫ q i,
      by rw [Category.assoc, IsIso.inv_hom_id_assoc]⟩

/-- The tensor product of a non-degenerate subcategory and its centralizer is their Deligne
product, provided that the products reach every simple object. -/
theorem isDeligneProduct_tensor (hs : IsSplittingFamily k s) (ht : IsSplittingFamily k t)
    (hcover : ∀ Z : C, Simple Z →
      ∃ X V : C, K.prop X ∧ K.centralizer.prop V ∧ ∃ g : X ⊗ V ⟶ Z, g ≠ 0) :
    IsDeligneProduct k (Functor.curry.obj (K.prop.ι.prod K.centralizer.prop.ι ⋙ tensor C)) := by
  refine isDeligneProduct_of_isSplittingFamily _ ⟨fun X => ?_, fun Y => ?_⟩ hs ht
    (isSplittingFamily_tensor K hK hs ht hcover)
  · let G := (Functor.curry.obj (K.prop.ι.prod K.centralizer.prop.ι ⋙ tensor C)).obj X
    have : G.Additive := ⟨fun {_ _ f g} => by
      change (𝟙 X.obj ⊗ₘ (f.hom + g.hom)) = (𝟙 X.obj ⊗ₘ f.hom) + (𝟙 X.obj ⊗ₘ g.hom)
      exact MonoidalPreadditive.tensor_add _ _ _⟩
    exact ⟨this, ⟨fun {_ _} f r => by
      change (𝟙 X.obj ⊗ₘ (r • f.hom)) = r • (𝟙 X.obj ⊗ₘ f.hom)
      simp⟩, preservesFiniteColimits_of_isSemisimpleCategory G⟩
  · let G := (Functor.curry.obj (K.prop.ι.prod K.centralizer.prop.ι ⋙ tensor C)).flip.obj Y
    have : G.Additive := ⟨fun {_ _ f g} => by
      change ((f.hom + g.hom) ⊗ₘ 𝟙 Y.obj) = (f.hom ⊗ₘ 𝟙 Y.obj) + (g.hom ⊗ₘ 𝟙 Y.obj)
      exact MonoidalPreadditive.add_tensor _ _ _⟩
    exact ⟨this, ⟨fun {_ _} f r => by
      change ((r • f.hom) ⊗ₘ 𝟙 Y.obj) = r • (f.hom ⊗ₘ 𝟙 Y.obj)
      simp⟩, preservesFiniteColimits_of_isSemisimpleCategory G⟩

omit hK in
/-- If the products with the centralizer reach every simple object, the Müger centre is trivial
exactly when that of the centralizer is. -/
theorem hasTrivialMuegerCentre_iff_centralizer
    (hcover : ∀ Z : C, Simple Z →
      ∃ X V : C, K.prop X ∧ K.centralizer.prop V ∧ ∃ g : X ⊗ V ⟶ Z, g ≠ 0) :
    HasTrivialMuegerCentre C ↔ HasTrivialMuegerCentre K.centralizer.prop.FullSubcategory := by
  let L := K.centralizer
  have : Simple (𝟙_ L.prop.FullSubcategory) := L.simple_iff.2 (inferInstanceAs (Simple (𝟙_ C)))
  refine ⟨fun h => hasTrivialMuegerCentre_of_simple fun X hX hc => ?_,
    fun h => hasTrivialMuegerCentre_of_simple fun X hX hc => ?_⟩
  · have := L.simple_iff.1 hX
    rw [muegerCentre_fullSubcategory_iff] at hc
    have hX' : muegerCentre C X.obj := muegerCentre_iff_simple.2 fun Z hZ => by
      obtain ⟨A, V, hA, hV, g, hg⟩ := hcover Z hZ
      have := epi_of_nonzero_to_simple hg
      let P : ObjectProperty C := fun U => U = X.obj
      have h₁ : Canon.centralizer P A := by
        rintro _ rfl
        exact (X.property A hA).symm
      have h₂ : Canon.centralizer P V := by
        rintro _ rfl
        exact (hc V hV).symm
      have hAV : Canon.centralizer P (A ⊗ V) := (Canon.centralizer P).prop_tensor h₁ h₂
      exact ((Canon.centralizer P).prop_of_epi g hAV X.obj rfl).symm
    obtain ⟨e⟩ := hasTrivialMuegerCentre_iff_simple.1 h X.obj inferInstance hX'
    exact ⟨L.prop.isoMk e⟩
  · let X' : L.prop.FullSubcategory := ⟨X, fun U _ => muegerCentre_iff.1 hc U⟩
    have : Simple X' := L.simple_iff.2 hX
    obtain ⟨e⟩ := hasTrivialMuegerCentre_iff_simple.1 h X' inferInstance
      ((muegerCentre_fullSubcategory_iff X').2 fun U _ => muegerCentre_iff.1 hc U)
    exact ⟨L.prop.ι.mapIso e⟩

end Canon
