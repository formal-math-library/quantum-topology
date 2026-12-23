import Canon.Lemmas.LanglandsSatake.Convolution.GradedComp
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear

/-!
# Transposition of classes of extensions

A duality on an abelian category, seen on classes of extensions between self-dual objects only: a
class from `A` to `B` has a transpose from `B` to `A`.  An exact functor lifts to dualities when it
takes self-dual objects to self-dual ones and transposes to transposes.  Two lifts of isomorphic
functors differ by a constant on the objects with a class to a fixed object that the functors see.

## Main definitions

* `SatakeTheory.Transposition`
* `SatakeTheory.Transposition.Lift`

## Main results

* `SatakeTheory.Transposition.Lift.exists_smul`: two lifts differ by a constant.
* `SatakeTheory.Transposition.smul_eq_of_comp`: transposes of classes multiplied with an object.
-/

noncomputable section

universe t t₁ t₂ t₃ w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Limits Abelian

namespace SatakeTheory

/-- Self-dual objects and the transposes of classes between them. -/
structure Transposition (k : Type t) [Field k] (C : Type u₁) [Category.{v₁} C] [Abelian C]
    [Linear k C] [HasExt.{w₁} C] where
  /-- The self-dualities of an object. -/
  Dual : C → Type t₁
  /-- The transpose of a class. -/
  map {A B : C} (δ : Dual A) (ε : Dual B) {n : ℕ} : Ext.{w₁} A B n →ₗ[k] Ext.{w₁} B A n
  bijective_map {A B : C} (δ : Dual A) (ε : Dual B) (n : ℕ) : Function.Bijective (map δ ε (n := n))
  map_id {A : C} (δ : Dual A) : map δ δ (Ext.mk₀ (𝟙 A)) = Ext.mk₀ (𝟙 A)
  map_comp {A B D : C} (δ : Dual A) (ε : Dual B) (ζ : Dual D) {a b c : ℕ}
    (x : Ext.{w₁} A B a) (y : Ext.{w₁} B D b) (h : a + b = c) :
    map δ ζ (x.comp y h) = (map ε ζ y).comp (map δ ε x) ((add_comm b a).trans h)
  /-- Self-dualities along isomorphisms. -/
  ofIso {A B : C} (δ : Dual A) (e : B ≅ A) (f : A ≅ B) : Dual B
  map_ofIso {A B : C} (δ : Dual A) (e : B ≅ A) (f : A ≅ B) :
    map (ofIso δ e f) δ (Ext.mk₀ e.hom) = Ext.mk₀ f.hom

namespace Transposition

variable {k : Type t} [Field k]
  {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [Linear k C₁] [HasExt.{w₁} C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂] [Linear k C₂] [HasExt.{w₂} C₂]
  {C₃ : Type u₃} [Category.{v₃} C₃] [Abelian C₃] [Linear k C₃] [HasExt.{w₃} C₃]
  {T₁ : Transposition.{t, t₁} k C₁} {T₂ : Transposition.{t, t₂} k C₂}
  {T₃ : Transposition.{t, t₃} k C₃}

section

variable {A B D : C₁} {n : ℕ}

theorem map_ofIso_inv (δ : T₁.Dual A) (e : B ≅ A) (f : A ≅ B) :
    T₁.map δ (T₁.ofIso δ e f) (Ext.mk₀ e.inv) = Ext.mk₀ f.inv := by
  have h := T₁.map_comp (T₁.ofIso δ e f) δ (T₁.ofIso δ e f) (Ext.mk₀ e.hom) (Ext.mk₀ e.inv)
    (zero_add 0)
  rw [Ext.mk₀_comp_mk₀, e.hom_inv_id, map_id, map_ofIso] at h
  have h' := congrArg (fun z => z.comp (Ext.mk₀ f.inv) (zero_add 0)) h
  simpa [Ext.comp_assoc_of_third_deg_zero] using h'.symm

/-- The transposes of inverse isomorphisms are inverse to each other. -/
theorem map_inv_comp (δ : T₁.Dual A) (ε : T₁.Dual B) (e : A ≅ B) :
    (T₁.map ε δ (Ext.mk₀ e.inv)).comp (T₁.map δ ε (Ext.mk₀ e.hom)) (zero_add 0) =
      Ext.mk₀ (𝟙 A) := by
  rw [← T₁.map_comp δ ε δ _ _ (zero_add 0), Ext.mk₀_comp_mk₀, e.hom_inv_id, map_id]

end

/-- An exact functor which takes self-dual objects to self-dual ones and transposes to
transposes. -/
structure Lift (T₁ : Transposition.{t, t₁} k C₁) (T₂ : Transposition.{t, t₂} k C₂) (F : C₁ ⥤ C₂)
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] where
  /-- The self-dualities of the images. -/
  dual {A : C₁} (δ : T₁.Dual A) : T₂.Dual (F.obj A)
  map_dual {A B : C₁} (δ : T₁.Dual A) (ε : T₁.Dual B) {n : ℕ} (x : Ext.{w₁} A B n) :
    T₂.map (dual δ) (dual ε) (x.mapExactFunctor F) = (T₁.map δ ε x).mapExactFunctor F

namespace Lift

/-- The composite of two lifts. -/
def comp [EnoughInjectives C₁] {F : C₁ ⥤ C₂} [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] {G : C₂ ⥤ C₃} [G.Additive] [PreservesFiniteLimits G]
    [PreservesFiniteColimits G] (ℓ : Lift T₁ T₂ F) (m : Lift T₂ T₃ G)
    [PreservesFiniteLimits (F ⋙ G)] [PreservesFiniteColimits (F ⋙ G)] : Lift T₁ T₃ (F ⋙ G) where
  dual δ := m.dual (ℓ.dual δ)
  map_dual δ ε n x := by
    rw [LanglandsSatake.ExtAction.mapExactFunctor_comp_functor F G x,
      LanglandsSatake.ExtAction.mapExactFunctor_comp_functor F G]
    exact (m.map_dual _ _ _).trans (congrArg _ (ℓ.map_dual _ _ _))

variable [EnoughInjectives C₁] {F : C₁ ⥤ C₂} [F.Additive] [PreservesFiniteLimits F]
  [PreservesFiniteColimits F] {G : C₁ ⥤ C₂} [G.Additive] [PreservesFiniteLimits G]
  [PreservesFiniteColimits G]

omit [Linear k C₁] [Linear k C₂] in
/-- The image of a class under an isomorphic functor. -/
theorem mapExactFunctor_eq_of_iso (e : G ≅ F) {A B : C₁} {n : ℕ} (x : Ext.{w₁} A B n) :
    x.mapExactFunctor G = (Ext.mk₀ (e.app A).hom).comp
      ((x.mapExactFunctor F).comp (Ext.mk₀ (e.app B).inv) (add_zero n)) (zero_add n) := by
  have h := ExtExternal.mapExactFunctor_naturality e.hom x
  rw [← Ext.comp_assoc_of_third_deg_zero, Iso.app_hom, ← h, Ext.comp_assoc_of_third_deg_zero,
    Ext.mk₀_comp_mk₀, Iso.app_inv, e.hom_inv_id_app, Ext.comp_mk₀_id]

/-- A lift along an isomorphism of functors. -/
def ofNatIso (ℓ : Lift T₁ T₂ F) (e : G ≅ F) : Lift T₁ T₂ G where
  dual {A} δ := T₂.ofIso (ℓ.dual δ) (e.app A) (e.app A).symm
  map_dual {A B} δ ε n x := by
    rw [mapExactFunctor_eq_of_iso e x, mapExactFunctor_eq_of_iso e (T₁.map δ ε x),
      T₂.map_comp _ (ℓ.dual δ), T₂.map_comp _ (ℓ.dual ε), ℓ.map_dual, map_ofIso, map_ofIso_inv,
      Ext.comp_assoc_of_third_deg_zero]
    rfl

/-- **Two lifts differ by a constant** on the objects with a class to a fixed object which the
functor sees. -/
theorem exists_smul (ℓ : Lift T₁ T₂ F) (m : Lift T₁ T₂ G) (e : F ≅ G) {O : C₁} (ω : T₁.Dual O)
    (hO : ∀ g : F.obj O ⟶ F.obj O, ∃ r : k, r • 𝟙 _ = g) (hO' : ¬ IsZero (F.obj O)) :
    ∃ r : k, r ≠ 0 ∧ ∀ {A : C₁} (δ : T₁.Dual A) {c : ℕ} (t : Ext.{w₁} A O c),
      (∀ g : F.obj A ⟶ F.obj A, (Ext.mk₀ g).comp (t.mapExactFunctor F) (zero_add c) = 0 → g = 0) →
        T₂.map (ℓ.dual δ) (m.dual δ) (Ext.mk₀ (e.hom.app A)) = r • Ext.mk₀ (e.inv.app A) := by
  have key {A : C₁} (δ : T₁.Dual A) : ∃ g : G.obj A ⟶ F.obj A,
      Ext.mk₀ g = T₂.map (ℓ.dual δ) (m.dual δ) (Ext.mk₀ (e.hom.app A)) :=
    (Ext.mk₀_bijective _ _).2 _
  obtain ⟨g₀, hg₀⟩ := key ω
  obtain ⟨r, hr⟩ := hO (e.hom.app O ≫ g₀)
  refine ⟨r, ?_, fun {A} δ {c} t ht => ?_⟩
  · rintro rfl
    have h₀ : g₀ = 0 := by
      rw [← cancel_epi (e.hom.app O), ← hr, zero_smul, comp_zero]
    have h := T₂.map_inv_comp (ℓ.dual ω) (m.dual ω) (e.app O)
    rw [Iso.app_hom, ← hg₀, h₀, Ext.mk₀_zero, Ext.comp_zero] at h
    exact hO' ((IsZero.iff_id_eq_zero _).2 ((Ext.mk₀_eq_zero_iff _).1 h.symm))
  · obtain ⟨g, hg⟩ := key δ
    obtain ⟨h, rfl⟩ := (T₁.bijective_map ω δ c).2 t
    have h₁ := congrArg (T₂.map (ℓ.dual ω) (m.dual δ))
      (ExtExternal.mapExactFunctor_naturality e.hom h)
    rw [T₂.map_comp _ (ℓ.dual δ), T₂.map_comp _ (m.dual ω), ℓ.map_dual, m.map_dual, ← hg,
      ← hg₀] at h₁
    have h₂ : e.hom.app A ≫ g = r • 𝟙 _ := sub_eq_zero.1 (ht _ ?_)
    · have h₃ : g = r • e.inv.app A := by
        rw [← cancel_epi (e.hom.app A), h₂, Linear.comp_smul, e.hom_inv_id_app]
      rw [← hg, h₃, Ext.mk₀_smul]
    · rw [sub_eq_add_neg, Ext.mk₀_add, Ext.mk₀_neg, Ext.mk₀_smul, Ext.add_comp, Ext.neg_comp,
        Ext.smul_comp, Ext.mk₀_id_comp, ← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero, h₁,
        ← Ext.comp_assoc_of_third_deg_zero,
        ← ExtExternal.mapExactFunctor_naturality e.hom (T₁.map ω δ h),
        Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, ← hr, Ext.mk₀_smul, Ext.comp_smul,
        Ext.comp_mk₀_id, add_neg_cancel]

end Lift

/-- **Transposes of classes multiplied with an object.** Let `θ` and `θ'` compare the functors `F`
and `G`, and let `G` lift to dualities.  If the transposes of `θ` are multiples of `θ'`, then `F`
takes transposes to transposes up to these multiples. -/
theorem smul_eq_of_comp {F G : C₁ ⥤ C₂} [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (ℓ : Lift T₁ T₂ G) {A B : C₁} (α : T₁.Dual A) (β : T₁.Dual B) (α' : T₂.Dual (F.obj A))
    (β' : T₂.Dual (F.obj B)) {c n m : ℕ} (h : c + n = m) {a : Ext.{w₂} (G.obj A) (F.obj A) c}
    {b : Ext.{w₂} (G.obj B) (F.obj B) c} {a' : Ext.{w₂} (F.obj A) (G.obj A) c}
    {b' : Ext.{w₂} (F.obj B) (G.obj B) c} {r s : k} (ha : T₂.map (ℓ.dual α) α' a = r • a')
    (hb : T₂.map (ℓ.dual β) β' b = s • b') (x : Ext.{w₁} A B n) {ε : ℤ} (hε : ε * ε = 1)
    (hx : a.comp (x.mapExactFunctor F) h =
      ε • (x.mapExactFunctor G).comp b ((add_comm n c).trans h))
    (hx' : ((T₁.map α β x).mapExactFunctor F).comp a' ((add_comm n c).trans h) =
      ε • b'.comp ((T₁.map α β x).mapExactFunctor G) h)
    {y : Ext.{w₁} B A n} (hy : T₂.map α' β' (x.mapExactFunctor F) = y.mapExactFunctor F)
    (hF : ∀ z : Ext.{w₁} B A n, (z.mapExactFunctor F).comp a' ((add_comm n c).trans h) = 0 →
      z = 0) [F.Linear k] : r • y = s • T₁.map α β x := by
  have h₁ := congrArg (T₂.map (ℓ.dual α) β') hx
  rw [map_zsmul, T₂.map_comp _ α', T₂.map_comp _ (ℓ.dual β), ha, hb, hy, ℓ.map_dual,
    Ext.comp_smul, Ext.smul_comp] at h₁
  refine sub_eq_zero.1 (hF _ ?_)
  have h₂ : b'.comp ((T₁.map α β x).mapExactFunctor G) h =
      ε • ((T₁.map α β x).mapExactFunctor F).comp a' ((add_comm n c).trans h) := by
    rw [hx', smul_smul, hε, one_smul]
  rw [h₂, smul_comm s ε, smul_smul ε ε, hε, one_smul] at h₁
  have h₃ := (F.mapExtLinearMap k B A n).map_sub (r • y) (s • T₁.map α β x)
  rw [map_smul, map_smul] at h₃
  have h₄ := congrArg (fun z => (Ext.bilinearCompOfLinear k _ _ _ n c m
    ((add_comm n c).trans h)).flip a' z) h₃
  refine h₄.trans ?_
  rw [map_sub, map_smul, map_smul]
  exact sub_eq_zero.2 h₁

end Transposition

end SatakeTheory
