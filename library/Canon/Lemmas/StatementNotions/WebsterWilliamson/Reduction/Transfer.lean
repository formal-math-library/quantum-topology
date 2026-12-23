import Canon.Lemmas.StatementNotions.EtaleCohomology.DirectImageExt
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Edge.Maps
import Mathlib.Algebra.Homology.DerivedCategory.TStructure

/-!
# Maps in the derived category and exact functors

An exact functor acts on the maps between the shifts of two objects of an abelian category in the
derived category, with coefficients in a ring. The action is bijective if that on extensions is,
as for an inverse image functor on an object whose inverse image has no higher direct images, and
for a restriction to an open part on an object that is extended by zero.

## Main definitions

* `StatementNotions.WebsterWilliamson.Edge.Maps.functor`: the action of an exact functor.

## Main results

* `StatementNotions.WebsterWilliamson.Edge.Maps.bijective_functor`
* `StatementNotions.WebsterWilliamson.Edge.bijective_mapExactFunctor_comp`
* `StatementNotions.WebsterWilliamson.Edge.bijective_mapExtAddHom_of_isPushAcyclic`
* `StatementNotions.WebsterWilliamson.Edge.bijective_mapExtAddHom_of_isIso_counit`
-/

universe w w' v v' u u'

open CategoryTheory Abelian DerivedCategory Limits TensorProduct StatementNotions.EtaleCohomology

noncomputable section

namespace StatementNotions.WebsterWilliamson.Edge

variable {A : Type u} [Category.{v} A] [Abelian A] {B : Type u'} [Category.{v'} B] [Abelian B]

section Maps

variable [HasDerivedCategory.{w} A] [HasDerivedCategory.{w'} B] {R : Type} [CommRing R] [Linear R A]
  [Linear R B] {K : Type} [CommRing K] [Algebra R K] (U : A ⥤ B) [U.Additive] [U.Linear R]
  [PreservesFiniteLimits U] [PreservesFiniteColimits U]

/-- The map of groups that an exact functor induces. -/
def Maps.functor (X Y : A) (a : ℤ) : Maps R K X ((singleFunctor A 0).obj Y) a →ₗ[K]
    Maps R K (U.obj X) ((singleFunctor B 0).obj (U.obj Y)) a :=
  LinearMap.baseChange K
    { toFun x := (U.mapDerivedCategorySingleFunctor 0).inv.app X ≫ x.map U.mapDerivedCategory ≫
        ((U.mapDerivedCategorySingleFunctor 0).hom.app Y)⟦a⟧'
      map_add' x y := by simp [ShiftedHom.map_add]
      map_smul' c x := by simp [ShiftedHom.map_smul] }

theorem Maps.functor_map {X X' Y Y' : A} (f : X' ⟶ X) (g : Y ⟶ Y') (a : ℤ)
    (x : Maps R K X ((singleFunctor A 0).obj Y) a) :
    functor U X' Y' a (map f ((singleFunctor A 0).map g) a x) =
      map (U.map f) ((singleFunctor B 0).map (U.map g)) a (functor U X Y a x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul c x =>
    have h₁ := (U.mapDerivedCategorySingleFunctor 0).inv.naturality f
    have h₂ := congrArg (shiftFunctor (DerivedCategory B) a).map
      ((U.mapDerivedCategorySingleFunctor 0).hom.naturality g)
    have h₃ := (U.mapDerivedCategory.commShiftIso a).hom.naturality ((singleFunctor A 0).map g)
    simp only [Functor.comp_obj, Functor.comp_map, Functor.map_comp] at h₁ h₂ h₃
    simp [map, functor, ShiftedHom.map, reassoc_of% h₁, reassoc_of% h₃, h₂]

/-- There are no maps of negative degree between objects of the abelian category. -/
theorem subsingleton_shiftedHom (X Y : A) {a : ℤ} (ha : a < 0) :
    Subsingleton (ShiftedHom ((singleFunctor A 0).obj X) ((singleFunctor A 0).obj Y) a) :=
  subsingleton_of_forall_eq 0 fun f => TStructure.t.zero_of_isLE_of_isGE f 0 (-a) (by lia)
    inferInstance (TStructure.t.isGE_shift _ 0 a (-a))

/-- Maps of the groups of maps in the derived categories are bijective if they are given by
bijections of the groups of extensions. -/
theorem bijective_of_ext [HasExt.{w} A] [HasExt.{w'} B] {X Y : A} {X' Y' : B}
    {f : ∀ a : ℤ, ShiftedHom ((singleFunctor A 0).obj X) ((singleFunctor A 0).obj Y) a →
      ShiftedHom ((singleFunctor B 0).obj X') ((singleFunctor B 0).obj Y') a}
    {g : ∀ n, Ext X Y n → Ext X' Y' n} (hg : ∀ n, Function.Bijective (g n))
    (h : ∀ (n : ℕ) x, f n x.hom = (g n x).hom) (a : ℤ) : Function.Bijective (f a) := by
  obtain ha | ha := lt_or_ge a 0
  · have := subsingleton_shiftedHom X Y ha
    have := subsingleton_shiftedHom X' Y' ha
    exact ⟨Function.injective_of_subsingleton _, fun y => ⟨0, Subsingleton.elim _ _⟩⟩
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le ha
    rw [← Function.Bijective.of_comp_iff _ Ext.homEquiv.bijective]
    convert Ext.homEquiv.bijective.comp (hg n)
    exact funext (h n)

variable {U} in
/-- The map is bijective if the maps of the groups of extensions are. -/
theorem Maps.bijective_functor [HasExt.{w} A] [HasExt.{w'} B] {X Y : A}
    (h : ∀ n, Function.Bijective (U.mapExtAddHom X Y n)) (a : ℤ) :
    Function.Bijective (functor (R := R) (K := K) U X Y a) := by
  have key {M N : Type _} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
      (f : M →ₗ[R] N) (hf : Function.Bijective f) : Function.Bijective (f.baseChange K) :=
    ((LinearEquiv.ofBijective f hf).baseChange R K _ _).bijective
  exact key _ (bijective_of_ext (f := fun a x => (U.mapDerivedCategorySingleFunctor 0).inv.app X ≫
    x.map U.mapDerivedCategory ≫
      (shiftFunctor _ a).map ((U.mapDerivedCategorySingleFunctor 0).hom.app Y)) h
        (fun n e => (Ext.mapExactFunctor_hom U e).symm) a)

end Maps

/-- Composition with a map of objects of the abelian category is bijective on the maps in the
derived category if it is on extensions. -/
theorem bijective_comp_singleFunctor_map [HasDerivedCategory.{w} A] [HasExt.{w} A] {X Y Y' : A}
    {g : Y ⟶ Y'} (h : ∀ n, Function.Bijective ((Ext.mk₀ g).postcomp X (add_zero n))) (a : ℤ) :
    Function.Bijective
      fun x : ShiftedHom ((singleFunctor A 0).obj X) ((singleFunctor A 0).obj Y) a =>
        (x ≫ ((singleFunctor A 0).map g)⟦a⟧' :
          ShiftedHom ((singleFunctor A 0).obj X) ((singleFunctor A 0).obj Y') a) :=
  bijective_of_ext (f := fun a x => x ≫ (shiftFunctor _ a).map ((singleFunctor A 0).map g)) h
    (fun n x => Eq.symm <| (Ext.comp_hom _ _ (add_zero n)).trans
      (by rw [Ext.mk₀_hom, ShiftedHom.comp_mk₀])) a

section Ext

variable [HasExt.{w} A] [HasExt.{w'} B]

/-- If an object is the direct image of an object without higher direct images, it has the same
extensions. -/
theorem bijective_mapExactFunctor_comp [EnoughInjectives B] {U : A ⥤ B} {V : B ⥤ A} (adj : U ⊣ V)
    [U.Additive] [PreservesFiniteLimits U] [PreservesFiniteColimits U] {G : ObjectProperty A}
    (hG : G.IsSeparating) {Y : A} {Y' : B} {r : U.obj Y ⟶ Y'} (hr : IsIso (adj.homEquiv _ _ r))
    (h : IsPushAcyclic U G 0 Y') (X : A) (n : ℕ) : Function.Bijective fun x : Ext X Y n =>
      (x.mapExactFunctor U).comp (Ext.mk₀ r) (add_zero n) := by
  let e : Y ≅ V.obj Y' := asIso (adj.homEquiv _ _ r)
  have he : Function.Bijective ((Ext.mk₀ e.hom).postcomp X (add_zero n)) :=
    Function.bijective_iff_has_inverse.2 ⟨(Ext.mk₀ e.inv).postcomp X (add_zero n), fun x => by simp,
      fun x => by simp⟩
  convert (bijective_pullExt (adj := adj) hG h X n).comp he using 2 with x
  have : U.map e.hom ≫ adj.counit.app Y' = r :=
    (adj.homEquiv_counit _ _ _).symm.trans ((adj.homEquiv _ _).symm_apply_apply r)
  simp [pullExt_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, this]

/-- An object without higher direct images that is a direct image has the same extensions. -/
theorem bijective_mapExtAddHom_of_isPushAcyclic [EnoughInjectives B] {U : A ⥤ B} {V : B ⥤ A}
    (adj : U ⊣ V) [U.Additive] [PreservesFiniteLimits U] [PreservesFiniteColimits U]
    {G : ObjectProperty A} (hG : G.IsSeparating) {Y : A} (hY : IsIso (adj.unit.app Y))
    (h : IsPushAcyclic U G 0 (U.obj Y)) (X : A) (n : ℕ) :
    Function.Bijective (U.mapExtAddHom X Y n) := by
  have := bijective_mapExactFunctor_comp adj hG (r := 𝟙 _) (by rwa [adj.homEquiv_id]) h X n
  simpa using! this

/-- An object that is extended by zero has the same extensions on the open part. -/
theorem bijective_mapExtAddHom_of_isIso_counit [EnoughInjectives A] {E : B ⥤ A} {U : A ⥤ B}
    (adj : E ⊣ U) [U.Additive] [PreservesFiniteLimits U] [PreservesFiniteColimits U]
    [E.PreservesMonomorphisms] {X : A} (hX : IsIso (adj.counit.app X)) (Y : A) (n : ℕ) :
    Function.Bijective (U.mapExtAddHom X Y n) := by
  induction n generalizing Y with
  | zero =>
    rw [← Function.Bijective.of_comp_iff _ (Ext.mk₀_bijective X Y)]
    have : U.mapExtAddHom X Y 0 ∘ Ext.mk₀ = Ext.mk₀ ∘ adj.homEquiv _ _ ∘ (adj.counit.app X ≫ ·) :=
      funext fun f => by simp [Ext.mapExactFunctor_mk₀, Adjunction.homEquiv_unit]
    exact this ▸ (Ext.mk₀_bijective _ _).comp ((adj.homEquiv _ _).bijective.comp
      (asIso (adj.counit.app X)).homFromEquiv.symm.bijective)
  | succ n ih =>
    let I : InjectivePresentation Y := Classical.arbitrary _
    let S := ShortComplex.mk _ _ (cokernel.condition I.f)
    have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel I.f }
    have hS' := hS.map_of_exact U
    have : Injective S.X₂ := I.injective
    have : Injective (S.map U).X₂ := Injective.injective_of_adjoint adj _
    refine AddMonoidHom.bijective_of_surjective_of_bijective_of_right_exact
      ((Ext.mk₀ S.g).postcomp X (add_zero n)) (hS.extClass.postcomp X rfl)
      ((Ext.mk₀ (U.map S.g)).postcomp (U.obj X) (add_zero n)) (hS'.extClass.postcomp (U.obj X) rfl)
      (U.mapExtAddHom X S.X₂ n) (U.mapExtAddHom X S.X₃ n) (U.mapExtAddHom X S.X₁ (n + 1))
      (AddMonoidHom.ext fun x => ?_) (AddMonoidHom.ext fun x => ?_)
      ((ShortComplex.ab_exact_iff_function_exact _).1
        (Ext.covariant_sequence_exact₃' X hS n (n + 1) rfl))
      ((ShortComplex.ab_exact_iff_function_exact _).1
        (Ext.covariant_sequence_exact₃' (U.obj X) hS' n (n + 1) rfl))
      (ih _).surjective (ih _)
      (fun x => Ext.covariant_sequence_exact₁ _ hS x (Ext.eq_zero_of_injective _) rfl)
      (fun x => Ext.covariant_sequence_exact₁ _ hS' x (Ext.eq_zero_of_injective _) rfl)
    · exact ((Ext.mapExactFunctor_comp U x _ _).trans (congrArg
        (Ext.comp (x.mapExactFunctor U) · (add_zero n)) (Ext.mapExactFunctor_mk₀ U S.g))).symm
    · exact ((Ext.mapExactFunctor_comp U x _ _).trans (congrArg
        (Ext.comp (x.mapExactFunctor U) · rfl) (Ext.mapExactFunctor_extClass U hS))).symm

end Ext

end StatementNotions.WebsterWilliamson.Edge
