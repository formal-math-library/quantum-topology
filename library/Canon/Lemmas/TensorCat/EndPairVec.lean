/-
The module endofunctors of pairs of vector spaces: a multifusion category whose unit object is
not simple and which does not split as a product.
-/
import Canon.Lemmas.CategoryTheory.Monoidal.TransitiveIndecomposable
import Canon.Lemmas.TensorCat.CommModules.Equivalence
import Canon.Lemmas.TensorCat.Dual.InternalHomExact
import Canon.Lemmas.TensorCat.KongZheng.DualMultifusion
import Canon.Lemmas.TensorCat.VecFusion
import Canon.TensorCat.ModuleEnd
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Endofunctors of pairs of vector spaces

The complex vector spaces act on pairs of them, that is on the modules over `ℂ × ℂ`; the module
endofunctors form the category of 2 × 2 matrices of vector spaces.

* `TensorCat.forall_isZero_or_of_central`: a monoidal category is no product of two nonzero
  ones if the only central idempotent endomorphisms of its unit object are `0` and `1`.
* `TensorCat.EndPair.Cat`: the category of endofunctors, with
  `TensorCat.EndPair.isMultifusion`, `TensorCat.EndPair.not_isFusion` and
  `TensorCat.EndPair.forall_isZero_or`.
-/

noncomputable section

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe v u v₁ u₁

/-- Two morphisms that factor through zero objects are equal. -/
theorem comp_eq_comp_of_isZero {C : Type u} [Category.{v} C] {X Y W W' : C} (hW : IsZero W)
    (hW' : IsZero W') (a : X ⟶ W) (b : W ⟶ Y) (c : X ⟶ W') (d : W' ⟶ Y) : a ≫ b = c ≫ d := by
  rw [hW.eq_of_src b (hW.to_ W' ≫ d), ← Category.assoc, hW'.eq_of_tgt (a ≫ hW.to_ W') c]

/-- If the only central idempotent endomorphisms of the unit object are `0` and `1`, then in
every monoidal equivalence with a product one of the factors is zero. -/
theorem forall_isZero_or_of_central {C : Type u} [Category.{v} C] [Preadditive C]
    [MonoidalCategory C] [MonoidalPreadditive C] {z : C} (hz : IsZero z)
    (h : ∀ t : 𝟙_ C ⟶ 𝟙_ C, t ≫ t = t →
      (∀ X : C, (λ_ X).inv ≫ t ▷ X ≫ (λ_ X).hom = (ρ_ X).inv ≫ X ◁ t ≫ (ρ_ X).hom) →
        t = 0 ∨ t = 𝟙 _)
    {C₁ C₂ : Type u₁} [Category.{v₁} C₁] [Category.{v₁} C₂] [MonoidalCategory C₁]
    [MonoidalCategory C₂] (F : C ⥤ C₁ × C₂) [F.Monoidal] [F.IsEquivalence] :
    (∀ X : C₁, IsZero X) ∨ ∀ X : C₂, IsZero X := by
  have hFz : IsZero (F.obj z) := isZero_map_of_isEquivalence F hz
  have hz₁ := isZero_fst hFz
  have hz₂ := isZero_snd hFz
  have hright : ∀ p : C₁ × C₂, IsZero (F.obj z ⊗ p) := fun p =>
    (IsZero.of_iso (isZero_map_of_isEquivalence F ((tensorRight _).map_isZero hz))
      (Functor.Monoidal.μIso F z (F.objPreimage p))).of_iso
        (whiskerLeftIso _ (F.objObjPreimageIso p).symm)
  have hleft : ∀ p : C₁ × C₂, IsZero (p ⊗ F.obj z) := fun p =>
    (IsZero.of_iso (isZero_map_of_isEquivalence F ((tensorLeft _).map_isZero hz))
      (Functor.Monoidal.μIso F (F.objPreimage p) z)).of_iso
        (whiskerRightIso (F.objObjPreimageIso p).symm _)
  have key₁ : IsZero (𝟙_ C₁) → ∀ X : C₁, IsZero X := fun h1 X =>
    (isZero_fst (hright (X, 𝟙_ C₂))).of_iso ((λ_ X).symm ≪≫ whiskerRightIso (h1.iso hz₁) X)
  have key₂ : IsZero (𝟙_ C₂) → ∀ X : C₂, IsZero X := fun h1 X =>
    (isZero_snd (hright (𝟙_ C₁, X))).of_iso ((λ_ X).symm ≪≫ whiskerRightIso (h1.iso hz₂) X)
  let p : 𝟙_ (C₁ × C₂) ⟶ 𝟙_ (C₁ × C₂) := Prod.mkHom (𝟙 _) (hz₂.from_ _ ≫ hz₂.to_ _)
  obtain ⟨t, ht⟩ := F.map_surjective (η F ≫ p ≫ ε F)
  have hpp : p ≫ p = p := by
    apply Prod.ext
    · exact Category.id_comp _
    · exact (Category.assoc _ _ _).trans (comp_eq_comp_of_isZero hz₂ hz₂ _ _ _ _)
  have htt : t ≫ t = t := by
    apply F.map_injective
    rw [F.map_comp, ht]
    simp only [Category.assoc, Functor.Monoidal.ε_η_assoc, reassoc_of% hpp]
  have hcent : ∀ Y : C₁ × C₂,
      (λ_ Y).inv ≫ p ▷ Y ≫ (λ_ Y).hom = (ρ_ Y).inv ≫ Y ◁ p ≫ (ρ_ Y).hom := by
    intro Y
    apply Prod.ext
    · change (λ_ Y.1).inv ≫ 𝟙 (𝟙_ C₁) ▷ Y.1 ≫ (λ_ Y.1).hom =
        (ρ_ Y.1).inv ≫ Y.1 ◁ 𝟙 (𝟙_ C₁) ≫ (ρ_ Y.1).hom
      simp
    · change (λ_ Y.2).inv ≫ (hz₂.from_ _ ≫ hz₂.to_ _) ▷ Y.2 ≫ (λ_ Y.2).hom =
        (ρ_ Y.2).inv ≫ Y.2 ◁ (hz₂.from_ _ ≫ hz₂.to_ _) ≫ (ρ_ Y.2).hom
      rw [comp_whiskerRight, whiskerLeft_comp, Category.assoc, Category.assoc,
        ← Category.assoc (λ_ Y.2).inv, ← Category.assoc (ρ_ Y.2).inv]
      exact comp_eq_comp_of_isZero (isZero_snd (hright Y)) (isZero_snd (hleft Y)) _ _ _ _
  have htc : ∀ X : C,
      (λ_ X).inv ≫ t ▷ X ≫ (λ_ X).hom = (ρ_ X).inv ≫ X ◁ t ≫ (ρ_ X).hom := fun X => by
    apply F.map_injective
    simp only [Functor.map_comp, Functor.Monoidal.map_whiskerRight,
      Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_leftUnitor,
      Functor.Monoidal.map_leftUnitor_inv, Functor.Monoidal.map_rightUnitor,
      Functor.Monoidal.map_rightUnitor_inv, ht, Category.assoc, Functor.Monoidal.μ_δ_assoc,
      comp_whiskerRight, whiskerLeft_comp, Functor.Monoidal.whiskerRight_ε_η_assoc,
      Functor.Monoidal.whiskerLeft_ε_η_assoc]
    exact hcent (F.obj X)
  rcases h t htt htc with rfl | rfl
  · left
    have h0 : F.map (0 : 𝟙_ C ⟶ 𝟙_ C) = F.map (hz.from_ _) ≫ F.map (hz.to_ _) := by
      rw [← F.map_comp, hz.eq_of_src (hz.to_ (𝟙_ C)) 0, comp_zero]
    refine key₁ (isZero_of_comp_eq_id hz₁ ((ε F).1 ≫ (F.map (hz.from_ _)).1)
      ((F.map (hz.to_ _)).1 ≫ (η F).1) ?_)
    have h1 := congrArg (fun f => (ε F ≫ f ≫ η F).1) (h0.symm.trans ht)
    simp only [Category.assoc, Functor.Monoidal.ε_η, Functor.Monoidal.ε_η_assoc,
      Category.comp_id] at h1
    simpa [p] using h1
  · right
    refine key₂ (isZero_of_comp_eq_id hz₂ (hz₂.from_ _) (hz₂.to_ _) ?_)
    have h1 := congrArg (fun f => (ε F ≫ f ≫ η F).2) ht
    simp only [F.map_id, Category.id_comp, Category.assoc, Functor.Monoidal.ε_η,
      Functor.Monoidal.ε_η_assoc, Category.comp_id] at h1
    simpa [p] using h1.symm

namespace EndPair

open CommModules MonoidalLeftAction

/-- The complex vector spaces. -/
abbrev Base := (commAlg.{0} ℂ ℂ).carrier

/-- The pairs of complex vector spaces, as the modules over `ℂ × ℂ`. -/
abbrev Pairs := (commBimod.{0} ℂ ℂ ℂ (ℂ × ℂ)).carrier

instance : ActionLinear ℂ Base Pairs :=
  actionLinear_of_isRightExactBilinear (commBimod.{0} ℂ ℂ ℂ (ℂ × ℂ)).leftAction_bilinear

/-- The module endofunctors of the pairs of vector spaces. -/
abbrev Cat := ModuleEnd ℂ Base Pairs

/-- The category of endofunctors of pairs of vector spaces is multifusion. -/
theorem isMultifusion : IsMultifusion ℂ Cat := by
  have : IsFiniteAbelian ℂ Pairs := (commBimod.{0} ℂ ℂ ℂ (ℂ × ℂ)).isFiniteAbelian
  have : IsSemisimple Pairs :=
    (FiniteModules.isSemisimple_iff_isSemisimpleRing (R := ℂ × ℂ)).2 inferInstance
  have : IsFusion ℂ (FGModuleCat.{0} ℂ) := fgModuleCat_isFusion
  have : IsMultifusion ℂ Base :=
    inferInstanceAs (IsMultifusion ℂ (FGModuleCat.{0} ℂ))
  exact isMultifusion_moduleEnd ℂ

/-- Multiplication by an element of `ℂ × ℂ` commutes with every linear map. -/
theorem comp_smul_id {m n : FGModuleCat.{0} (ℂ × ℂ)} (a : ℂ × ℂ) (f : m ⟶ n) :
    f ≫ (a • 𝟙 n) = (a • 𝟙 m) ≫ f := by
  rw [Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp]

/-- Multiplication by an element of `ℂ × ℂ`, as an endomorphism of the unit object. -/
def mulEnd (a : ℂ × ℂ) : 𝟙_ Cat ⟶ 𝟙_ Cat :=
  ⟨{ app := fun m : FGModuleCat.{0} (ℂ × ℂ) => a • 𝟙 m
     naturality := fun _ _ f => comp_smul_id a f },
    fun _ _ => actObj_hom_ext ℂ fun _ _ => rfl⟩

/-- Restriction along the exchange of the two entries, as a module endofunctor. -/
def swap : Cat :=
  let σ : (ℂ × ℂ) ≃ₐ[ℂ] (ℂ × ℂ) := AlgEquiv.ofRingEquiv (f := RingEquiv.prodComm) fun _ => rfl
  let F := changeAlg.{0} ℂ ℂ ℂ σ (fun _ => rfl) (fun _ => rfl)
  { toFunctor := F.toFunctor
    additive := F.isRightExactLinear.1
    linear := F.isRightExactLinear.2.1
    preservesFiniteColimits := F.isRightExactLinear.2.2
    leftLinear := F.leftLinear }

/-- The free module of rank one. -/
abbrev free : FGModuleCat.{0} (ℂ × ℂ) := FGModuleCat.of (ℂ × ℂ) (ℂ × ℂ)

/-- The value at one of an endomorphism of the unit object on the free module. -/
def value (t : 𝟙_ Cat ⟶ 𝟙_ Cat) : ℂ × ℂ :=
  ((ModuleEnd.natTrans t).app free : free ⟶ free).hom.hom (1, 1)

/-- An endomorphism of the unit object is multiplication by its value. -/
theorem app_apply (t : 𝟙_ Cat ⟶ 𝟙_ Cat) (m : FGModuleCat.{0} (ℂ × ℂ)) (x : m) :
    ((ModuleEnd.natTrans t).app m : m ⟶ m).hom.hom x = value t • x := by
  let f : free ⟶ m := FGModuleCat.ofHom (LinearMap.toSpanSingleton (ℂ × ℂ) m x)
  have h := congrArg (fun g : free ⟶ m => g.hom.hom ((1, 1) : ℂ × ℂ))
    ((ModuleEnd.natTrans t).naturality (f : (free : Pairs) ⟶ m))
  change ((ModuleEnd.natTrans t).app m : m ⟶ m).hom.hom (((1, 1) : ℂ × ℂ) • x) =
    value t • x at h
  rwa [show ((1, 1) : ℂ × ℂ) • x = x from one_smul _ x] at h

/-- An endomorphism of the unit object is determined by its value. -/
theorem eq_of_value {t t' : 𝟙_ Cat ⟶ 𝟙_ Cat} (h : value t = value t') : t = t' :=
  ModuleEnd.hom_ext fun m => FGModuleCat.hom_ext (LinearMap.ext fun x =>
    (app_apply t m x).trans ((congrArg (· • x) h).trans (app_apply t' m x).symm))

/-- The value of multiplication by `a` is `a`. -/
theorem value_mulEnd (a : ℂ × ℂ) : value (mulEnd a) = a := by
  change a • ((1, 1) : ℂ × ℂ) = a
  exact mul_one a

/-- The category of endofunctors of pairs of vector spaces has a unit object that is not simple,
so it is no fusion category. -/
theorem not_isFusion : ¬ IsFusion ℂ Cat := by
  intro h
  obtain ⟨c, hc⟩ := (IsFusion.unit_end (k := ℂ) (C := Cat)).2 (mulEnd (1, 0))
  rw [Algebra.algebraMap_eq_smul_one] at hc
  have hv := congrArg value hc
  rw [value_mulEnd] at hv
  change (c • ((1, 1) : ℂ × ℂ)) = (1, 0) at hv
  simp [Prod.ext_iff] at hv
  exact one_ne_zero (hv.1.symm.trans hv.2)

/-- An endomorphism of the unit object that acts on the exchange of the entries in the same way from
the left and from the right has a value with equal entries. -/
theorem value_snd_eq_fst {t : 𝟙_ Cat ⟶ 𝟙_ Cat}
    (hc : (λ_ swap).inv ≫ t ▷ swap ≫ (λ_ swap).hom = (ρ_ swap).inv ≫ swap ◁ t ≫ (ρ_ swap).hom) :
    (value t).2 = (value t).1 := by
  have h := congrArg (fun f : swap ⟶ swap =>
    (show (swap.toFunctor.obj (free : Pairs) : FGModuleCat.{0} (ℂ × ℂ)) ⟶
        swap.toFunctor.obj (free : Pairs) from
      (ModuleEnd.natTrans f).app (free : Pairs)).hom.hom ((1, 1) : ℂ × ℂ)) hc
  simp only [ModuleEnd.natTrans_comp] at h
  change ((ModuleEnd.natTrans t).app (swap.toFunctor.obj free) :
    (swap.toFunctor.obj free : FGModuleCat.{0} (ℂ × ℂ)) ⟶ _).hom.hom ((1, 1) : ℂ × ℂ) =
      value t at h
  have h' := (app_apply t _ _).symm.trans h
  change ((value t).2 * 1, (value t).1 * 1) = value t at h'
  rw [mul_one, mul_one] at h'
  exact congrArg Prod.fst h'

/-- The only central idempotent endomorphisms of the unit object are `0` and `1`. -/
theorem eq_zero_or_one (t : 𝟙_ Cat ⟶ 𝟙_ Cat) (htt : t ≫ t = t)
    (hc : ∀ X : Cat, (λ_ X).inv ≫ t ▷ X ≫ (λ_ X).hom = (ρ_ X).inv ≫ X ◁ t ≫ (ρ_ X).hom) :
    t = 0 ∨ t = 𝟙 _ := by
  have hs := value_snd_eq_fst (hc swap)
  have h := congrArg value htt
  change ((ModuleEnd.natTrans t).app free : free ⟶ free).hom.hom (value t) = value t at h
  rw [app_apply] at h
  have h1 : IsIdempotentElem (value t).1 := congrArg Prod.fst h
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp h1 with h0 | h0
  · exact Or.inl (eq_of_value ((Prod.ext h0 (hs.trans h0)).trans rfl))
  · exact Or.inr (eq_of_value ((Prod.ext h0 (hs.trans h0)).trans rfl))

/-- The category of endofunctors of pairs of vector spaces is not zero. -/
theorem exists_not_isZero : ∃ X : Cat, ¬ IsZero X := by
  refine ⟨𝟙_ Cat, fun h => ?_⟩
  have hv := congrArg value (h.eq_of_src (𝟙 (𝟙_ Cat)) 0)
  change ((1, 1) : ℂ × ℂ) = 0 at hv
  simp [Prod.ext_iff] at hv

/-- The category of endofunctors of pairs of vector spaces is no product of two nonzero monoidal
categories. -/
theorem forall_isZero_or {C₁ C₂ : Type u₁} [Category.{v₁} C₁] [Category.{v₁} C₂]
    [MonoidalCategory C₁] [MonoidalCategory C₂] (F : Cat ⥤ C₁ × C₂) [F.Monoidal]
    (hF : F.IsEquivalence) : (∀ X : C₁, IsZero X) ∨ ∀ X : C₂, IsZero X := by
  have := isMultifusion
  have := IsLocallyFinite.hasFiniteBiproducts ℂ Cat
  have : HasZeroObject Cat := hasZeroObject_of_hasFiniteBiproducts _
  obtain ⟨z, hz⟩ : ∃ z : Cat, IsZero z := HasZeroObject.zero
  exact forall_isZero_or_of_central hz eq_zero_or_one F

end EndPair

end TensorCat

end
