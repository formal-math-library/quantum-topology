import Canon.Lemmas.TensorCat.FreeMod.Central
import Canon.Lemmas.TensorCat.SplitSimple
import Canon.Lemmas.TensorCat.UnitPairing
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# The central functor of a condensable algebra of a non-degenerate category is full

Let `A` be a condensable algebra of a braided fusion category `C` with trivial Müger centre.
A morphism of free `A`-modules from `X` to `Z`, that is a morphism `g : X ⟶ Z ⊗ A` of `C`, is a
morphism between the images of `X` and `Z` under the central functor exactly when its leg `A`
is transparent: the double braiding of `A` with any object is trivial after `g`.  The image of
the corresponding morphism `Zᘁ ⊗ X ⟶ A` is then a transparent subobject of `A`, so a multiple
of the unit object, and `A` is connected: `g` is a morphism `X ⟶ Z` followed by the unit of
`A`.  Hence the central functor `ProjMod.central A` is full; it is faithful because the unit of
`A` has a retraction.

## Main results

* `TensorCat.exists_eq_comp_one_of_braiding_eq`: a morphism to a connected algebra whose image
  is transparent factors through the unit.
* `TensorCat.ProjMod.central_full`, `TensorCat.ProjMod.central_faithful_of_finrank_eq_one`.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Idempotents MonoidalCategory MonObj

universe w v u

namespace TensorCat

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C]

omit [BraidedCategory C] in
/-- If the morphisms from the unit object to `A` form a line, the unit of `A` is not zero. -/
theorem one_ne_zero_of_finrank_eq_one [MonoidalPreadditive C] {A : C} [MonObj A]
    (hA : Module.finrank k (𝟙_ C ⟶ A) = 1) : η[A] ≠ 0 := by
  intro h0
  have h1 : 𝟙 A = 0 := by
    rw [← cancel_epi (λ_ A).hom, ← MonObj.one_mul, h0]
    simp
  have hz : ∀ f : 𝟙_ C ⟶ A, f = 0 := fun f => by rw [← Category.comp_id f, h1, comp_zero]
  have : Subsingleton (𝟙_ C ⟶ A) := ⟨fun f g => (hz f).trans (hz g).symm⟩
  rw [Module.finrank_zero_of_subsingleton] at hA
  exact zero_ne_one hA

omit [BraidedCategory C] in
/-- If the morphisms from the unit object to `A` form a line, each of them is a multiple of
the unit of `A`. -/
theorem exists_eq_smul_one_of_finrank_eq_one [MonoidalPreadditive C] {A : C} [MonObj A]
    (hA : Module.finrank k (𝟙_ C ⟶ A) = 1) (v : 𝟙_ C ⟶ A) : ∃ c : k, v = c • η[A] := by
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ (one_ne_zero_of_finrank_eq_one k hA)).1 hA v
  exact ⟨c, hc.symm⟩

/-- **Transparent morphisms to a connected algebra.**  Let `A` be an algebra of a braided
fusion category with trivial Müger centre such that the morphisms from the unit object to `A`
form a line.  A morphism `u : V ⟶ A` after which the two braidings of `A` with every object
agree is a morphism `V ⟶ 𝟙` followed by the unit of `A`. -/
theorem exists_eq_comp_one_of_braiding_eq [IsFusion k C] (hM : HasTrivialMugerCenter C) {A : C}
    [MonObj A] (hA : Module.finrank k (𝟙_ C ⟶ A) = 1) {V : C} (u : V ⟶ A)
    (hu : ∀ W : C, u ▷ W ≫ (β_ W A).inv = u ▷ W ≫ (β_ A W).hom) :
    ∃ t : V ⟶ 𝟙_ C, u = t ≫ η[A] := by
  have hker := IsLocallyFinite.hasKernels k C
  have hpre := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  -- the case of a simple source
  have hS : ∀ (S : C) [Simple S] (v : S ⟶ A),
      (∀ W : C, v ▷ W ≫ (β_ W A).inv = v ▷ W ≫ (β_ A W).hom) →
        ∃ t : S ⟶ 𝟙_ C, v = t ≫ η[A] := by
    intro S _ v hv
    by_cases h0 : v = 0
    · exact ⟨0, by rw [h0, zero_comp]⟩
    obtain ⟨r, hr⟩ := IsSemisimpleObject.exists_comp_eq_id (exists_bicone_simple k A) h0
    have hT : mugerCenter C S := fun W _ => by
      have h1 : (β_ W S).inv ≫ W ◁ v = (β_ S W).hom ≫ W ◁ v := by
        rw [← BraidedCategory.braiding_inv_naturality_left,
          ← BraidedCategory.braiding_naturality_left, hv W]
      have h2 : (β_ W S).inv = (β_ S W).hom := by
        have h3 := congrArg (· ≫ W ◁ r) h1
        simpa only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, hr,
          MonoidalCategory.whiskerLeft_id, Category.comp_id] using h3
      change (β_ S W).hom ≫ (β_ W S).hom = 𝟙 _
      rw [← h2, Iso.inv_hom_id]
    obtain ⟨n, b, ⟨hb⟩, ⟨e⟩⟩ := hM S hT
    choose c hc using fun m => exists_eq_smul_one_of_finrank_eq_one k hA (b.ι m ≫ e.inv ≫ v)
    refine ⟨∑ m, c m • (e.hom ≫ b.π m), ?_⟩
    calc v = e.hom ≫ (∑ m, b.π m ≫ b.ι m) ≫ e.inv ≫ v := by
          rw [IsBilimit.total hb, Category.id_comp, Iso.hom_inv_id_assoc]
      _ = ∑ m, e.hom ≫ b.π m ≫ b.ι m ≫ e.inv ≫ v := by
          simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
      _ = ∑ m, (c m • (e.hom ≫ b.π m)) ≫ η[A] := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [hc m, Linear.comp_smul, Linear.comp_smul, Linear.smul_comp, Category.assoc]
      _ = (∑ m, c m • (e.hom ≫ b.π m)) ≫ η[A] := by rw [Preadditive.sum_comp]
  -- the general case, summand by summand
  obtain ⟨n, S, b, hSimple, ⟨hb⟩, ⟨e⟩⟩ := exists_bicone_simple k V
  have ht : ∀ j, ∃ t : S j ⟶ 𝟙_ C, b.ι j ≫ e.inv ≫ u = t ≫ η[A] := fun j =>
    haveI := hSimple j
    hS (S j) (b.ι j ≫ e.inv ≫ u) fun W => by
      simp only [comp_whiskerRight, Category.assoc, hu W]
  choose t ht using ht
  refine ⟨∑ j, e.hom ≫ b.π j ≫ t j, ?_⟩
  calc u = e.hom ≫ (∑ j, b.π j ≫ b.ι j) ≫ e.inv ≫ u := by
        rw [IsBilimit.total hb, Category.id_comp, Iso.hom_inv_id_assoc]
    _ = ∑ j, e.hom ≫ b.π j ≫ b.ι j ≫ e.inv ≫ u := by
        simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
    _ = ∑ j, (e.hom ≫ b.π j ≫ t j) ≫ η[A] := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [ht j, Category.assoc, Category.assoc]
    _ = (∑ j, e.hom ≫ b.π j ≫ t j) ≫ η[A] := by rw [Preadditive.sum_comp]

namespace FreeMod

variable {k} {A : C} [MonObj A] [IsCommMonObj A]

omit [Preadditive C] in
/-- A morphism `g : X ⟶ Z ⊗ A` of free modules that commutes with the half-braidings given by
the braidings of `C` has a transparent leg `A`: after `g`, the two braidings of `A` with any
object `W` agree. -/
theorem whiskerRight_comp_braiding_eq_of_comm {X Z : C} (g : (of X : FreeMod A) ⟶ of Z)
    (hg : ∀ U : FreeMod A,
      g ▷ U ≫ ((halfBraiding Z).β U).hom = ((halfBraiding X).β U).hom ≫ U ◁ g) (W : C) :
    g.hom ▷ W ≫ (α_ Z A W).hom ≫ Z ◁ (β_ W A).inv =
      g.hom ▷ W ≫ (α_ Z A W).hom ≫ Z ◁ (β_ A W).hom := by
  have h := congrArg Hom.hom (hg (of W))
  simp only [halfBraiding_β_hom, comp_inc_hom, inc_comp_hom, whiskerRight_hom, whiskerLeft_hom,
    slide, tensorObj_obj, Category.assoc] at h
  rw [← BraidedCategory.braiding_naturality_left_assoc,
    BraidedCategory.braiding_tensor_left_hom] at h
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id] at h
  have h' : (g.hom ▷ W ≫ (α_ Z A W).hom ≫ Z ◁ (β_ W A).inv) ≫
      ((α_ Z W A).inv ≫ (β_ Z W).hom ▷ A) =
      (g.hom ▷ W ≫ (α_ Z A W).hom ≫ Z ◁ (β_ A W).hom) ≫
        ((α_ Z W A).inv ≫ (β_ Z W).hom ▷ A) := by
    simpa only [Category.assoc] using h
  exact (cancel_mono _).1 h'

/-- **Morphisms of the centre between free modules come from `C`.**  Let `A` be a commutative
algebra of a braided fusion category `C` with trivial Müger centre such that the morphisms from
the unit object to `A` form a line.  A morphism of free modules from `X` to `Z` that commutes
with the half-braidings given by the braidings of `C` is the image of a morphism `X ⟶ Z`. -/
theorem exists_inc_eq_of_comm [IsFusion k C] (hM : HasTrivialMugerCenter C)
    (hA : Module.finrank k (𝟙_ C ⟶ A) = 1) {X Z : C} (g : (of X : FreeMod A) ⟶ of Z)
    (hg : ∀ U : FreeMod A,
      g ▷ U ≫ ((halfBraiding Z).β U).hom = ((halfBraiding X).β U).hom ≫ U ◁ g) :
    ∃ f : X ⟶ Z, (inc f : (of X : FreeMod A) ⟶ of Z) = g := by
  obtain ⟨r⟩ := IsMultitensor.rigid (k := k) (C := C)
  have h1 : ∀ W : C, (tensorLeftHomEquiv X Z Zᘁ A).symm g.hom ▷ W ≫ (β_ W A).inv =
      (tensorLeftHomEquiv X Z Zᘁ A).symm g.hom ▷ W ≫ (β_ A W).hom := by
    intro W
    have e1 : ∀ (V : C) (φ : A ⊗ W ⟶ V),
        (tensorLeftHomEquiv X Z Zᘁ A).symm g.hom ▷ W ≫ φ =
          (α_ Zᘁ X W).hom ≫ (tensorLeftHomEquiv (X ⊗ W) Z Zᘁ V).symm
            (g.hom ▷ W ≫ (α_ Z A W).hom ≫ Z ◁ φ) := by
      intro V φ
      have e2 := tensorLeftHomEquiv_tensor (Y := Z) (Y' := Zᘁ) g.hom (𝟙 W)
      rw [tensorHom_id, tensorHom_id] at e2
      have e3 : (tensorLeftHomEquiv (X ⊗ W) Z Zᘁ V).symm
            (g.hom ▷ W ≫ (α_ Z A W).hom ≫ Z ◁ φ) =
          (tensorLeftHomEquiv (X ⊗ W) Z Zᘁ (A ⊗ W)).symm (g.hom ▷ W ≫ (α_ Z A W).hom) ≫ φ := by
        rw [Equiv.symm_apply_eq, tensorLeftHomEquiv_naturality, Equiv.apply_symm_apply,
          Category.assoc]
      rw [e3, e2]
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [e1, e1, whiskerRight_comp_braiding_eq_of_comm g hg W]
  obtain ⟨t, ht⟩ := exists_eq_comp_one_of_braiding_eq k hM hA _ h1
  refine ⟨tensorLeftHomEquiv X Z Zᘁ (𝟙_ C) t ≫ (ρ_ Z).hom, ?_⟩
  ext
  have h2 : g.hom = tensorLeftHomEquiv X Z Zᘁ A ((tensorLeftHomEquiv X Z Zᘁ A).symm g.hom) :=
    (Equiv.apply_symm_apply _ _).symm
  rw [inc_hom, h2, ht, tensorLeftHomEquiv_naturality, unit, Category.assoc,
    Iso.hom_inv_id_assoc]

/-- The lift of the free module functor to the centre of the free modules is full, for a
commutative connected algebra of a braided fusion category with trivial Müger centre. -/
theorem centerFunctor_full [IsFusion k C] (hM : HasTrivialMugerCenter C)
    (hA : Module.finrank k (𝟙_ C ⟶ A) = 1) : (centerFunctor A).Full :=
  Center.liftFunctor_full (free A) (fun X => halfBraiding X) _
    (fun g hg => exists_inc_eq_of_comm hM hA g hg)

end FreeMod

namespace ProjMod

variable {k} {A : C} [MonObj A] [IsCommMonObj A]

/-- **The central functor is full.**  Let `A` be a commutative algebra of a braided fusion
category `C` with trivial Müger centre such that the morphisms from the unit object to `A` form
a line (for instance a condensable algebra).  Then every morphism between the images of two
objects of `C` in the Drinfeld centre of the category of `A`-modules is the image of a morphism
of `C`. -/
theorem central_full [IsFusion k C] (hM : HasTrivialMugerCenter C)
    (hA : Module.finrank k (𝟙_ C ⟶ A) = 1) : (central A).Full :=
  haveI := FreeMod.centerFunctor_full hM hA
  inferInstanceAs (FreeMod.centerFunctor A ⋙ Karoubi.centerFunctor (FreeMod A)).Full

/-- The central functor is faithful, for a connected algebra of a fusion category. -/
theorem central_faithful_of_finrank_eq_one [IsFusion k C]
    (hA : Module.finrank k (𝟙_ C ⟶ A) = 1) : (central A).Faithful := by
  have hker := IsLocallyFinite.hasKernels k C
  have hpre := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := simple_unit_of_isSemisimple k (C := C)
  obtain ⟨e, he⟩ := IsSemisimpleObject.exists_comp_eq_id (exists_bicone_simple k A)
    (one_ne_zero_of_finrank_eq_one k hA)
  exact central_faithful he

end ProjMod

end TensorCat
