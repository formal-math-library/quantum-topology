import Canon.Lemmas.FSymbol.OfSimples
import Canon.Lemmas.ModularExtension.Mext.EquivalenceDegree
import Canon.Lemmas.ModularExtension.Sixteen.Structure
import Canon.Lemmas.StringNet.ExtendedCylinderColour
import Canon.Lemmas.TensorCat.CentralizerCharge
import Mathlib.CategoryTheory.Idempotents.Basic

/-!
# Equivalent extensions from a boson of a Drinfeld centre

The criterion `TensorCat.isEquivalentExtension_of_fermion` is restated for functors to the
Drinfeld centre of a linear monoidal category `F`.  Let `A₁ : N ⥤ Z(F)` and `A₂ : N' ⥤ Z(F)`
be monoidal functors from braided categories, the first compatible with the inverse braiding
of `N` and the second braided, whose composites with the forgetful functor to `F` are full and
faithful, and whose images centralize each other.  Let `e` be a boson of `Z(F)`, an object with
`e ⊗ e ≅ 𝟙` and trivial braiding with itself, that centralizes both images, and let `f₁`, `f₂`
be objects of order two of `N`, `N'`, and `φ₁`, `φ₂` objects of the centre whose underlying
objects are isomorphic to those of `A₁ f₁`, `A₂ f₂`, that centralize both images and have
double braiding `-1` with `e` (one object may serve as both).  Under the decomposition hypotheses of
`TensorCat.isEquivalentExtension_of_fermion`, two braided functors `ι : B ⥤ N` and
`ι' : B ⥤ N'` that become isomorphic in `F` are equivalent extensions of `B`.

## Main results

* `TensorCat.CentralInvolution.ofCenter`: a boson of the Drinfeld centre is a central
  involution.
* `TensorCat.isEquivalentExtension_of_center`: the equivalence of extensions.
* `TensorCat.isEquivalentExtension_of_center_of_isFusion`: the same for braided fusion
  categories `N` and `N'`, where the decomposition hypotheses reduce to a condition on the
  simple objects that centralize `f₁` or `f₂`.
-/

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

open CategoryTheory CategoryTheory.Limits MonoidalCategory Functor.LaxMonoidal
  Functor.OplaxMonoidal

namespace TensorCat

section Braided

variable {C : Type u₃} [Category.{v₃} C] [MonoidalCategory C] [BraidedCategory C]

/-- In a braided monoidal category, a morphism `ι : Z ⊗ Z ⟶ 𝟙` from the square of an object
whose braiding with itself is the identity is associative. -/
theorem whiskerRight_comp_leftUnitor_of_braiding_self {Z : C} (ι : Z ⊗ Z ⟶ 𝟙_ C)
    (h : (β_ Z Z).hom = 𝟙 (Z ⊗ Z)) :
    ι ▷ Z ≫ (λ_ Z).hom = (α_ Z Z Z).hom ≫ Z ◁ ι ≫ (ρ_ Z).hom := by
  have h1 := BraidedCategory.braiding_naturality_left ι Z
  have h2 : (β_ (Z ⊗ Z) Z).hom = (α_ Z Z Z).hom := by
    rw [BraidedCategory.braiding_tensor_left_hom, h]
    simp
  rw [h2, braiding_tensorUnit_left] at h1
  rw [← reassoc_of% h1]
  simp

/-- A double braiding equal to `-𝟙` stays so when the first object is replaced by an
isomorphic one. -/
theorem doubleBraiding_eq_neg_of_iso [Preadditive C] {X X' Y : C} (i : X ≅ X')
    (h : (β_ X Y).hom ≫ (β_ Y X).hom = -𝟙 (X ⊗ Y)) :
    (β_ X' Y).hom ≫ (β_ Y X').hom = -𝟙 (X' ⊗ Y) := by
  have n := doubleBraiding_naturality_left i.hom Y
  rw [← Category.assoc (β_ X Y).hom, h, Preadditive.neg_comp, Category.id_comp] at n
  rw [← cancel_epi (i.hom ▷ Y), n, Preadditive.comp_neg, Category.comp_id]

end Braided

open DrinfeldCenter

section Center

variable {F : Type u₃} [Category.{v₃} F] [MonoidalCategory F]

/-- An object of the Drinfeld centre whose underlying object is isomorphic to `X` is
isomorphic to `X` with a half-braiding. -/
theorem DrinfeldCenter.exists_iso_mk (φ : DrinfeldCenter F) {X : F}
    (u : (forget F).obj φ ≅ X) : ∃ σ : HalfBraiding X, Nonempty (φ ≅ mk X σ) :=
  ⟨(show Center F from φ).2.ofIso u, ⟨Center.isoOfIso (show Center F from φ) u⟩⟩

/-- If two objects of a Drinfeld centre centralize each other, the composite of the
half-braiding of the first at the second and of the half-braiding of the second at the first
is the identity. -/
theorem DrinfeldCenter.halfBraiding_comp_of_centralize {Y W : DrinfeldCenter F}
    (h : Centralize Y W) :
    (halfBraiding Y ((forget F).obj W)).hom ≫ (halfBraiding W ((forget F).obj Y)).hom =
      𝟙 ((forget F).obj Y ⊗ (forget F).obj W) := by
  rw [(centralize_iff_halfBraiding Y W).1 h, Iso.inv_hom_id]

/-- A boson of the Drinfeld centre of `F`, an object `e` with an isomorphism `e ⊗ e ≅ 𝟙` whose
braiding with itself is the identity, is a central involution of `F`. -/
noncomputable def CentralInvolution.ofCenter (e : DrinfeldCenter F)
    (ε : e ⊗ e ≅ 𝟙_ (DrinfeldCenter F)) (h : (β_ e e).hom = 𝟙 (e ⊗ e)) :
    CentralInvolution F where
  Z := e
  ι := (forget F).mapIso ε
  braiding_self := congrArg (forget F).map h
  assoc := congrArg (forget F).map (whiskerRight_comp_leftUnitor_of_braiding_self ε.hom h)
  central W := by
    let i : (forget F).obj e ⊗ (forget F).obj e ⟶ 𝟙_ F := (forget F).map ε.hom
    have h1 : i ▷ W ≫ (λ_ W).hom ≫ (ρ_ W).inv =
        ((α_ _ _ W).hom ≫ (forget F).obj e ◁ (halfBraiding e W).hom ≫ (α_ _ W _).inv ≫
          (halfBraiding e W).hom ▷ (forget F).obj e ≫ (α_ W _ _).hom) ≫ W ◁ i :=
      halfBraiding_comm ε.hom W
    have h2 : i ▷ W ≫ (λ_ W).hom ≫ (ρ_ W).inv =
        (α_ _ _ W).hom ≫ (forget F).obj e ◁ (halfBraiding e W).hom ≫ (α_ _ W _).inv ≫
          (halfBraiding e W).hom ▷ (forget F).obj e ≫ (α_ W _ _).hom ≫ W ◁ i := by
      simpa only [Category.assoc] using h1
    exact h2

/-- For a monoidal functor `A` to a Drinfeld centre that sends a morphism
`b : x ⊗ x' ⟶ x' ⊗ x` to the braiding of the centre, the half-braiding of `A x` at the
underlying object of `A x'` is the image of `b` under the composite of `A` with the forgetful
functor. -/
theorem DrinfeldCenter.halfBraiding_obj_eq_of_μ_comp_map {M : Type u₁} [Category.{v₁} M]
    [MonoidalCategory M] (A : M ⥤ DrinfeldCenter F) [A.Monoidal] {x x' : M}
    (b : x ⊗ x' ⟶ x' ⊗ x)
    (h : μ A x x' ≫ A.map b = (β_ (A.obj x) (A.obj x')).hom ≫ μ A x' x) :
    (halfBraiding (A.obj x) ((forget F).obj (A.obj x'))).hom =
      μ (A ⋙ forget F) x x' ≫ (A ⋙ forget F).map b ≫ δ (A ⋙ forget F) x' x := by
  have h1 : (β_ (A.obj x) (A.obj x')).hom = μ A x x' ≫ A.map b ≫ δ A x' x := by
    rw [← Category.assoc, h, Category.assoc, Functor.Monoidal.μ_δ, Category.comp_id]
  rw [← forget_map_braiding_hom, h1, Functor.LaxMonoidal.comp_μ, Functor.OplaxMonoidal.comp_δ,
    Functor.comp_map]
  change _ = (𝟙 _ ≫ (forget F).map (μ A x x')) ≫ (forget F).map (A.map b) ≫
    (forget F).map (δ A x' x) ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id, Functor.map_comp, Functor.map_comp]

end Center

section Main

variable {B : Type u₄} [Category.{v₄} B] [MonoidalCategory B] [BraidedCategory B]
  {N : Type u₁} [Category.{v₁} N] [Preadditive N] [Linear ℂ N] [MonoidalCategory N]
  [BraidedCategory N] [HasFiniteBiproducts N] [IsIdempotentComplete N]
  {N' : Type u₂} [Category.{v₂} N'] [Preadditive N'] [Linear ℂ N'] [MonoidalCategory N']
  [BraidedCategory N'] [HasFiniteBiproducts N'] [IsIdempotentComplete N']
  {F : Type u₃} [Category.{v₃} F] [Preadditive F] [Linear ℂ F] [MonoidalCategory F]
  [MonoidalPreadditive F] [MonoidalLinear ℂ F]

/-- **Equivalent extensions from a boson of a Drinfeld centre.**  Let `A₁ : N ⥤ Z(F)` and
`A₂ : N' ⥤ Z(F)` be monoidal functors from braided categories to the Drinfeld centre of a
linear monoidal category, the first sending the inverse braiding of `N` and the second the
braiding of `N'` to the braiding of the centre, whose composites with the forgetful functor
are full, faithful and linear, and such that every `A₁ x` centralizes every `A₂ y`.  Let `e` be
an object of the centre with `e ⊗ e ≅ 𝟙` and trivial braiding with itself that centralizes
every `A₁ x` and `A₂ y`.  Let `f₁` and `f₂` be objects of `N` and `N'` with `f₁ ⊗ f₁ ≅ 𝟙` and
`f₂ ⊗ f₂ ≅ 𝟙`, and `φ₁`, `φ₂` objects of the centre whose underlying objects are isomorphic
to those of `A₁ f₁`, `A₂ f₂`, that centralize every `A₁ x` and `A₂ y` and have double braiding
`-1` with `e`.
Suppose that every object of `N` is a finite direct sum of objects `s` such that `A₁ s` is
isomorphic in `F` to some `A₂ y`, or `s` has only scalar endomorphisms and double braiding
`-1` with `f₁`; the same for `N'`; and that every object of `F` with only scalar endomorphisms
is a retract of the underlying object of some `A₁ x ⊗ A₂ y`.  Then braided functors
`ι : B ⥤ N` and `ι' : B ⥤ N'` whose composites to `F` are isomorphic as monoidal functors are
equivalent extensions of `B`. -/
theorem isEquivalentExtension_of_center (ι : B ⥤ N) [ι.Braided] (ι' : B ⥤ N') [ι'.Braided]
    (A₁ : N ⥤ DrinfeldCenter F) [A₁.Monoidal]
    (hA₁ : ∀ x x' : N,
      μ A₁ x x' ≫ A₁.map (β_ x' x).inv = (β_ (A₁.obj x) (A₁.obj x')).hom ≫ μ A₁ x' x)
    [(A₁ ⋙ forget F).Full] [(A₁ ⋙ forget F).Faithful] [(A₁ ⋙ forget F).Additive]
    [(A₁ ⋙ forget F).Linear ℂ]
    (A₂ : N' ⥤ DrinfeldCenter F) [A₂.Braided]
    [(A₂ ⋙ forget F).Full] [(A₂ ⋙ forget F).Faithful] [(A₂ ⋙ forget F).Additive]
    [(A₂ ⋙ forget F).Linear ℂ]
    (hc : ∀ (x : N) (y : N'), Centralize (A₁.obj x) (A₂.obj y))
    (e : DrinfeldCenter F) (ε : e ⊗ e ≅ 𝟙_ (DrinfeldCenter F))
    (he : (β_ e e).hom = 𝟙 (e ⊗ e))
    (he₁ : ∀ x : N, Centralize (A₁.obj x) e) (he₂ : ∀ y : N', Centralize (A₂.obj y) e)
    {f₁ : N} (e₁ : f₁ ⊗ f₁ ≅ 𝟙_ N) (φ₁ : DrinfeldCenter F)
    (u₁ : (forget F).obj φ₁ ≅ (forget F).obj (A₁.obj f₁))
    (h₁₁ : ∀ x : N, Centralize φ₁ (A₁.obj x)) (h₁₂ : ∀ y : N', Centralize φ₁ (A₂.obj y))
    (h₁e : (β_ φ₁ e).hom ≫ (β_ e φ₁).hom = -𝟙 (φ₁ ⊗ e))
    {f₂ : N'} (e₂ : f₂ ⊗ f₂ ≅ 𝟙_ N') (φ₂ : DrinfeldCenter F)
    (u₂ : (forget F).obj φ₂ ≅ (forget F).obj (A₂.obj f₂))
    (h₂₁ : ∀ x : N, Centralize φ₂ (A₁.obj x)) (h₂₂ : ∀ y : N', Centralize φ₂ (A₂.obj y))
    (h₂e : (β_ φ₂ e).hom ≫ (β_ e φ₂).hom = -𝟙 (φ₂ ⊗ e))
    (hP₁ : ∀ x : N, ∃ (n : ℕ) (S : Fin n → N) (b : Bicone S), Nonempty b.IsBilimit ∧
      Nonempty (x ≅ b.pt) ∧ ∀ j,
        (∃ y : N', Nonempty ((forget F).obj (A₁.obj (S j)) ≅ (forget F).obj (A₂.obj y))) ∨
          ((β_ f₁ (S j)).hom ≫ (β_ (S j) f₁).hom = -𝟙 (f₁ ⊗ S j) ∧
            (∀ g : S j ⟶ S j, ∃ c : ℂ, g = c • 𝟙 (S j)) ∧ 𝟙 (S j) ≠ 0))
    (hP₂ : ∀ y : N', ∃ (n : ℕ) (T : Fin n → N') (b : Bicone T), Nonempty b.IsBilimit ∧
      Nonempty (y ≅ b.pt) ∧ ∀ j,
        (∃ x : N, Nonempty ((forget F).obj (A₂.obj (T j)) ≅ (forget F).obj (A₁.obj x))) ∨
          ((β_ f₂ (T j)).hom ≫ (β_ (T j) f₂).hom = -𝟙 (f₂ ⊗ T j) ∧
            (∀ g : T j ⟶ T j, ∃ c : ℂ, g = c • 𝟙 (T j)) ∧ 𝟙 (T j) ≠ 0))
    (hR : ∀ M : F, (∀ g : M ⟶ M, ∃ c : ℂ, g = c • 𝟙 M) → 𝟙 M ≠ 0 →
      ∃ (x : N) (y : N') (r : M ⟶ (forget F).obj (A₁.obj x) ⊗ (forget F).obj (A₂.obj y))
        (s : (forget F).obj (A₁.obj x) ⊗ (forget F).obj (A₂.obj y) ⟶ M), r ≫ s = 𝟙 M)
    (κ : ι ⋙ A₁ ⋙ forget F ≅ ι' ⋙ A₂ ⋙ forget F) (hκ : NatTrans.IsMonoidal κ.hom) :
    IsEquivalentExtension ι ι' := by
  obtain ⟨σ₁, ⟨i₁⟩⟩ := exists_iso_mk φ₁ u₁
  obtain ⟨σ₂, ⟨i₂⟩⟩ := exists_iso_mk φ₂ u₂
  have hneg : ∀ φ : DrinfeldCenter F, (β_ φ e).hom ≫ (β_ e φ).hom = -𝟙 (φ ⊗ e) →
      (halfBraiding φ ((forget F).obj e)).hom ≫ (halfBraiding e ((forget F).obj φ)).hom =
        -𝟙 ((forget F).obj φ ⊗ (forget F).obj e) := fun φ h =>
    (congrArg (forget F).map h).trans (by rw [Functor.map_neg, (forget F).map_id]; rfl)
  exact isEquivalentExtension_of_fermion (CentralInvolution.ofCenter e ε he) ι ι'
    (A₁ ⋙ forget F) (A₂ ⋙ forget F)
    (fun x => (show Center F from A₁.obj x).2) (fun y => (show Center F from A₂.obj y).2)
    (fun x x' => halfBraiding_obj_eq_of_μ_comp_map A₁ _ (hA₁ x x'))
    (fun y y' => halfBraiding_obj_eq_of_μ_comp_map A₂ _ (Functor.LaxBraided.braided y y'))
    (fun x y => halfBraiding_comp_of_centralize (hc x y))
    (fun x => halfBraiding_comp_of_centralize (he₁ x))
    (fun y => halfBraiding_comp_of_centralize (he₂ y)) e₁ σ₁
    (fun x => halfBraiding_comp_of_centralize ((h₁₁ x).of_iso_left i₁))
    (fun y => halfBraiding_comp_of_centralize ((h₁₂ y).of_iso_left i₁))
    (hneg _ (doubleBraiding_eq_neg_of_iso i₁ h₁e)) e₂ σ₂
    (fun x => halfBraiding_comp_of_centralize ((h₂₁ x).of_iso_left i₂))
    (fun y => halfBraiding_comp_of_centralize ((h₂₂ y).of_iso_left i₂))
    (hneg _ (doubleBraiding_eq_neg_of_iso i₂ h₂e)) hP₁ hP₂ hR κ hκ

end Main

section Fusion

variable {B : Type u₄} [Category.{v₄} B] [MonoidalCategory B] [BraidedCategory B]
  {N : Type u₁} [Category.{v₁} N] [Preadditive N] [Linear ℂ N] [MonoidalCategory N]
  [BraidedCategory N] [IsFusion ℂ N]
  {N' : Type u₂} [Category.{v₂} N'] [Preadditive N'] [Linear ℂ N'] [MonoidalCategory N']
  [BraidedCategory N'] [IsFusion ℂ N']
  {F : Type u₃} [Category.{v₃} F] [Preadditive F] [Linear ℂ F] [MonoidalCategory F]
  [MonoidalPreadditive F] [MonoidalLinear ℂ F]

/-- In a braided fusion category with an object `f` of order two, every object is a finite
direct sum of simple objects that centralize `f` and of objects with only scalar endomorphisms
whose double braiding with `f` is `-1`. -/
theorem exists_bicone_centralize_or_neg {f : N} (e : f ⊗ f ≅ 𝟙_ N) (x : N) :
    ∃ (n : ℕ) (S : Fin n → N) (b : Bicone S), Nonempty b.IsBilimit ∧ Nonempty (x ≅ b.pt) ∧
      ∀ j, (Simple (S j) ∧ Centralize f (S j)) ∨
        ((β_ f (S j)).hom ≫ (β_ (S j) f).hom = -𝟙 (f ⊗ S j) ∧
          (∀ g : S j ⟶ S j, ∃ c : ℂ, g = c • 𝟙 (S j)) ∧ 𝟙 (S j) ≠ 0) := by
  obtain ⟨n, S, b, hS, hb, i⟩ := exists_bicone_simple ℂ x
  refine ⟨n, S, b, hb, i, fun j => ?_⟩
  have := hS j
  rcases Sixteen.centralize_or_anticentralize e (S j) with h | h
  · exact Or.inl ⟨hS j, h⟩
  · exact Or.inr ⟨h.trans (neg_one_smul ℂ _), FSymbol.exists_eq_smul_id_of_simple (S j),
      id_nonzero (S j)⟩

/-- **Equivalent extensions from a boson of a Drinfeld centre**, for braided fusion categories
`N` and `N'`: the form of `TensorCat.isEquivalentExtension_of_center` in which the
decomposition hypotheses are replaced by the condition that a simple object of `N` centralizing
`f₁` has its image in `F` isomorphic to the image of an object of `N'`, and conversely. -/
theorem isEquivalentExtension_of_center_of_isFusion (ι : B ⥤ N) [ι.Braided] (ι' : B ⥤ N')
    [ι'.Braided] (A₁ : N ⥤ DrinfeldCenter F) [A₁.Monoidal]
    (hA₁ : ∀ x x' : N,
      μ A₁ x x' ≫ A₁.map (β_ x' x).inv = (β_ (A₁.obj x) (A₁.obj x')).hom ≫ μ A₁ x' x)
    [(A₁ ⋙ forget F).Full] [(A₁ ⋙ forget F).Faithful] [(A₁ ⋙ forget F).Additive]
    [(A₁ ⋙ forget F).Linear ℂ]
    (A₂ : N' ⥤ DrinfeldCenter F) [A₂.Braided]
    [(A₂ ⋙ forget F).Full] [(A₂ ⋙ forget F).Faithful] [(A₂ ⋙ forget F).Additive]
    [(A₂ ⋙ forget F).Linear ℂ]
    (hc : ∀ (x : N) (y : N'), Centralize (A₁.obj x) (A₂.obj y))
    (e : DrinfeldCenter F) (ε : e ⊗ e ≅ 𝟙_ (DrinfeldCenter F))
    (he : (β_ e e).hom = 𝟙 (e ⊗ e))
    (he₁ : ∀ x : N, Centralize (A₁.obj x) e) (he₂ : ∀ y : N', Centralize (A₂.obj y) e)
    {f₁ : N} (e₁ : f₁ ⊗ f₁ ≅ 𝟙_ N) (φ₁ : DrinfeldCenter F)
    (u₁ : (forget F).obj φ₁ ≅ (forget F).obj (A₁.obj f₁))
    (h₁₁ : ∀ x : N, Centralize φ₁ (A₁.obj x)) (h₁₂ : ∀ y : N', Centralize φ₁ (A₂.obj y))
    (h₁e : (β_ φ₁ e).hom ≫ (β_ e φ₁).hom = -𝟙 (φ₁ ⊗ e))
    {f₂ : N'} (e₂ : f₂ ⊗ f₂ ≅ 𝟙_ N') (φ₂ : DrinfeldCenter F)
    (u₂ : (forget F).obj φ₂ ≅ (forget F).obj (A₂.obj f₂))
    (h₂₁ : ∀ x : N, Centralize φ₂ (A₁.obj x)) (h₂₂ : ∀ y : N', Centralize φ₂ (A₂.obj y))
    (h₂e : (β_ φ₂ e).hom ≫ (β_ e φ₂).hom = -𝟙 (φ₂ ⊗ e))
    (hS₁ : ∀ S : N, Simple S → Centralize f₁ S →
      ∃ y : N', Nonempty ((forget F).obj (A₁.obj S) ≅ (forget F).obj (A₂.obj y)))
    (hS₂ : ∀ T : N', Simple T → Centralize f₂ T →
      ∃ x : N, Nonempty ((forget F).obj (A₂.obj T) ≅ (forget F).obj (A₁.obj x)))
    (hR : ∀ M : F, (∀ g : M ⟶ M, ∃ c : ℂ, g = c • 𝟙 M) → 𝟙 M ≠ 0 →
      ∃ (x : N) (y : N') (r : M ⟶ (forget F).obj (A₁.obj x) ⊗ (forget F).obj (A₂.obj y))
        (s : (forget F).obj (A₁.obj x) ⊗ (forget F).obj (A₂.obj y) ⟶ M), r ≫ s = 𝟙 M)
    (κ : ι ⋙ A₁ ⋙ forget F ≅ ι' ⋙ A₂ ⋙ forget F) (hκ : NatTrans.IsMonoidal κ.hom) :
    IsEquivalentExtension ι ι' := by
  have := IsLocallyFinite.hasFiniteBiproducts ℂ N
  have := IsLocallyFinite.hasFiniteBiproducts ℂ N'
  have : IsIdempotentComplete N :=
    letI := IsLocallyFinite.toAbelian ℂ N
    Idempotents.isIdempotentComplete_of_abelian N
  have : IsIdempotentComplete N' :=
    letI := IsLocallyFinite.toAbelian ℂ N'
    Idempotents.isIdempotentComplete_of_abelian N'
  refine isEquivalentExtension_of_center ι ι' A₁ hA₁ A₂ hc e ε he he₁ he₂ e₁ φ₁ u₁ h₁₁ h₁₂ h₁e
    e₂ φ₂ u₂ h₂₁ h₂₂ h₂e (fun x => ?_) (fun y => ?_) hR κ hκ
  · obtain ⟨n, S, b, hb, i, hS⟩ := exists_bicone_centralize_or_neg e₁ x
    exact ⟨n, S, b, hb, i, fun j => (hS j).imp (fun h => hS₁ _ h.1 h.2) id⟩
  · obtain ⟨n, T, b, hb, i, hT⟩ := exists_bicone_centralize_or_neg e₂ y
    exact ⟨n, T, b, hb, i, fun j => (hT j).imp (fun h => hS₂ _ h.1 h.2) id⟩

end Fusion

end TensorCat
