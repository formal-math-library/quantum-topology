/-
A block of a category with a retraction generator.
-/
import Canon.Lemmas.TensorCat.DualNumberModules
import Canon.Lemmas.TensorCat.MoritaCentre.RetractGenerator.Basic
import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
import Mathlib.CategoryTheory.ObjectProperty.Retract
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# A block of a category with a retraction generator

An endomorphism `z` of the identity module endofunctor of a category `M` with an action cuts out
the full subcategory `ModuleEnd.fixedBy z` of the objects on which it is the identity; it is
stable under the action, retracts and finite products.

For a category `M` with a retraction generator over a fusion category over an algebraically
closed field, with finite biproducts and split idempotents, some idempotent `z` cuts out a
nonzero finite semisimple subcategory with a retraction generator, in which the identity module
endofunctor has only scalar endomorphisms (`RetractGenerator.exists_block`).

* `exists_isIdempotentElem_forall_smul`: a commutative regular finite-dimensional algebra over
  an algebraically closed field has an idempotent `z ≠ 0` with `z * a` a multiple of `z`.
-/

universe w v₁ u₁ v₂ u₂ u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear

noncomputable section

namespace TensorCat

section Algebra

variable (k : Type w) [Field k] [IsAlgClosed k] {A : Type u} [Ring A] [Algebra k A]
  [Module.Finite k A]

/-- A nontrivial commutative finite-dimensional algebra over an algebraically closed field in
which every element is von Neumann regular has an idempotent `z ≠ 0` all multiples of which
are scalar multiples of it. -/
theorem exists_isIdempotentElem_forall_smul (hcomm : ∀ a b : A, a * b = b * a)
    (hreg : ∀ a : A, ∃ g : A, a * g * a = a) (hne : (1 : A) ≠ 0) :
    ∃ z : A, z * z = z ∧ z ≠ 0 ∧ ∀ a : A, ∃ c : k, z * a = c • z := by
  classical
  let r : A → ℕ := fun z => Module.finrank k (LinearMap.range (LinearMap.mulLeft k z))
  have hex : ∃ n, ∃ z : A, z * z = z ∧ z ≠ 0 ∧ r z = n := ⟨_, 1, one_mul 1, hne, rfl⟩
  obtain ⟨z, hzz, hz0, hr⟩ := Nat.find_spec hex
  have hmin : ∀ e : A, e * e = e → e ≠ 0 → r z ≤ r e := fun e he he0 => by
    rw [hr]
    exact Nat.find_min' hex ⟨e, he, he0, rfl⟩
  -- an idempotent under `z` is zero or `z`
  have htriv : ∀ e : A, e * e = e → z * e = e → e ≠ 0 → e = z := by
    intro e he hze he0
    have hle : LinearMap.range (LinearMap.mulLeft k e) ≤
        LinearMap.range (LinearMap.mulLeft k z) := by
      rintro _ ⟨x, rfl⟩
      exact ⟨e * x, by simp [← mul_assoc, hze]⟩
    have heq := Submodule.eq_of_le_of_finrank_le hle (hmin e he he0)
    have hz : z ∈ LinearMap.range (LinearMap.mulLeft k e) := heq ▸ ⟨1, by simp⟩
    obtain ⟨x, hx⟩ := hz
    rw [LinearMap.mulLeft_apply] at hx
    have hez : e * z = z := by rw [← hx, ← mul_assoc, he]
    rw [← hze, hcomm, hez]
  -- a nonzero element under `z` is invertible there
  have hinv : ∀ a : A, z * a = a → a ≠ 0 → ∃ g : A, g * a = z := by
    intro a hza ha0
    obtain ⟨g, hg⟩ := hreg a
    refine ⟨g, ?_⟩
    rw [hcomm]
    refine htriv (a * g) ?_ (by rw [← mul_assoc, hza]) fun h => ha0 (by rw [← hg, h, zero_mul])
    rw [← mul_assoc, hg]
  refine ⟨z, hzz, hz0, fun a => ?_⟩
  let V := LinearMap.range (LinearMap.mulLeft k z)
  have hV : ∀ b ∈ V, z * b = b := by
    rintro _ ⟨x, rfl⟩
    simp [← mul_assoc, hzz]
  have hmap : ∀ b ∈ V, LinearMap.mulLeft k (z * a) b ∈ V := fun b _ =>
    ⟨a * b, by simp⟩
  have : Nontrivial V := ⟨⟨⟨z, 1, by simp⟩, 0, fun h => hz0 (congrArg Subtype.val h)⟩⟩
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue ((LinearMap.mulLeft k (z * a)).restrict hmap)
  obtain ⟨⟨b, hb⟩, hb1, hb0⟩ := hc.exists_hasEigenvector
  refine ⟨c, by_contra fun hne' => hb0 ?_⟩
  obtain ⟨g, hg⟩ := hinv (z * a - c • z) (by rw [mul_sub, ← mul_assoc, hzz, mul_smul_comm, hzz])
    (sub_ne_zero.2 hne')
  have h0 : (z * a - c • z) * b = 0 := by
    have h := congrArg Subtype.val (Module.End.mem_eigenspace_iff.1 hb1)
    change z * a * b = c • b at h
    rw [sub_mul, h, smul_mul_assoc, hV b hb, sub_self]
  apply Subtype.ext
  change b = 0
  rw [← hV b hb, ← hg, mul_assoc, h0, mul_zero]

end Algebra

namespace ModuleEnd

variable {k : Type w} [Semiring k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
  (z : 𝟙_ (ModuleEnd k C M) ⟶ 𝟙_ (ModuleEnd k C M))

/-- The component of an endomorphism of the identity module endofunctor, as an endomorphism of
the object. -/
def unitApp (m : M) : m ⟶ m := (natTrans z).app m

/-- The objects on which an endomorphism of the identity module endofunctor is the identity. -/
def fixedBy : ObjectProperty M := fun m => unitApp z m = 𝟙 m

/-- Membership, unfolded. -/
theorem fixedBy_iff (m : M) : fixedBy z m ↔ unitApp z m = 𝟙 m := Iff.rfl

/-- An endomorphism of the identity module endofunctor is natural. -/
@[reassoc]
theorem unitApp_naturality {m n : M} (f : m ⟶ n) : f ≫ unitApp z n = unitApp z m ≫ f :=
  (natTrans z).naturality f

/-- An endomorphism of the identity module endofunctor commutes with the action. -/
theorem unitApp_action (c : C) (m : M) : unitApp z (c ⊙ₗ m) = c ⊴ₗ unitApp z m :=
  ((Category.comp_id _).symm.trans (δₗ_natTrans z c m).symm).trans (Category.id_comp _)

/-- A retract of a fixed object is fixed, with the data unbundled. -/
theorem fixedBy_of_fac {m n : M} (i : m ⟶ n) (p : n ⟶ m) (hip : i ≫ p = 𝟙 m)
    (hn : fixedBy z n) : fixedBy z m := by
  rw [fixedBy_iff] at hn ⊢
  rw [← Category.comp_id (unitApp z m), ← hip, ← Category.assoc, ← unitApp_naturality, hn,
    Category.comp_id]

/-- The fixed objects are stable under the action. -/
theorem fixedBy_actionObj (c : C) (m : M) (h : fixedBy z m) : fixedBy z (c ⊙ₗ m) := by
  rw [fixedBy_iff] at h ⊢
  rw [unitApp_action, h, actionHomRight_id]

instance : (fixedBy z).IsStableUnderRetracts where
  of_retract r hn := fixedBy_of_fac z r.i r.r r.retract hn

instance (J : Type) [SmallCategory J] : (fixedBy z).IsClosedUnderLimitsOfShape J :=
  ⟨fun m ⟨⟨F, π, hlim⟩, hF⟩ => hlim.hom_ext fun j => by
    change unitApp z m ≫ π.app j = 𝟙 m ≫ π.app j
    rw [← unitApp_naturality]
    exact (congrArg (π.app j ≫ ·) (hF j)).trans (by simp)⟩

instance : (fixedBy z).IsClosedUnderFiniteProducts :=
  ObjectProperty.IsClosedUnderFiniteProducts.mk fun _ => inferInstance

/-- The action on the fixed objects. -/
instance fixedByAction : MonoidalLeftAction C (fixedBy z).FullSubcategory :=
  fullSubcategoryLeftAction (fixedBy z) (fixedBy_actionObj z)

/-- Idempotents split on the objects fixed by `z` when they split in `M`. -/
instance isIdempotentComplete_fixedBy [IsIdempotentComplete M] :
    IsIdempotentComplete (fixedBy z).FullSubcategory where
  idempotents_split X e he := by
    obtain ⟨Y, i, q, hiq, hqi⟩ := IsIdempotentComplete.idempotents_split X.obj e.hom
      (congrArg InducedCategory.Hom.hom he)
    exact ⟨⟨Y, (fixedBy z).prop_of_retract ⟨i, q, hiq⟩ X.property⟩, ObjectProperty.homMk i,
      ObjectProperty.homMk q, ObjectProperty.hom_ext _ hiq, ObjectProperty.hom_ext _ hqi⟩

/-- The action on the objects fixed by `z` is bilinear on morphisms. -/
instance actionLinear_fixedBy [Preadditive C] [Linear k C] [ActionLinear k C M] :
    ActionLinear k C (fixedBy z).FullSubcategory where
  add_actionHomLeft f g m := ObjectProperty.hom_ext _
    (ActionLinear.add_actionHomLeft (k := k) f g m.obj)
  actionHomRight_add c _ _ f g := ObjectProperty.hom_ext _
    (ActionLinear.actionHomRight_add (k := k) c f.hom g.hom)
  smul_actionHomLeft r _ _ f m := ObjectProperty.hom_ext _
    (ActionLinear.smul_actionHomLeft r f m.obj)
  actionHomRight_smul r c _ _ f := ObjectProperty.hom_ext _
    (ActionLinear.actionHomRight_smul r c f.hom)

end ModuleEnd

namespace RetractGenerator

open ModuleEnd

section Restrict

variable {k : Type w} [Semiring k] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] (R : RetractGenerator k C M)
  (z : 𝟙_ (ModuleEnd k C M) ⟶ 𝟙_ (ModuleEnd k C M))
  (p₁ : (fixedBy z).FullSubcategory) (i : p₁.obj ⟶ R.p) (q : R.p ⟶ p₁.obj)
  (hqi : q ≫ i = unitApp z R.p)

/-- A retraction generator restricts to the fixed objects of an endomorphism of the identity
module endofunctor, at an image of its component at the generating object. -/
def restrictFixedBy : RetractGenerator k C (fixedBy z).FullSubcategory where
  p := p₁
  coord := (fixedBy z).ι ⋙ R.coord
  coord_additive :=
    haveI := R.coord_additive
    inferInstance
  coord_linear :=
    haveI := R.coord_linear
    inferInstance
  coordIso c m := R.coordIso c m.obj
  incl m := ObjectProperty.homMk (R.incl m.obj ≫ R.coord.obj m.obj ⊴ₗ q)
  proj m := ObjectProperty.homMk (R.coord.obj m.obj ⊴ₗ i ≫ R.proj m.obj)
  incl_proj m := ObjectProperty.hom_ext _ (by
    change (R.incl m.obj ≫ R.coord.obj m.obj ⊴ₗ q) ≫ R.coord.obj m.obj ⊴ₗ i ≫ R.proj m.obj = 𝟙 _
    rw [Category.assoc, ← actionHomRight_comp_assoc, hqi, ← unitApp_action, ← Category.assoc,
      unitApp_naturality, Category.assoc, R.incl_proj, Category.comp_id]
    exact m.property)
  incl_naturality {m n} f := ObjectProperty.hom_ext _ (by
    change f.hom ≫ R.incl n.obj ≫ R.coord.obj n.obj ⊴ₗ q =
      (R.incl m.obj ≫ R.coord.obj m.obj ⊴ₗ q) ≫ R.coord.map f.hom ⊵ₗ p₁.obj
    rw [reassoc_of% R.incl_naturality f.hom, Category.assoc, action_exchange])
  proj_naturality {m n} f := ObjectProperty.hom_ext _ (by
    change R.coord.map f.hom ⊵ₗ p₁.obj ≫ R.coord.obj n.obj ⊴ₗ i ≫ R.proj n.obj =
      (R.coord.obj m.obj ⊴ₗ i ≫ R.proj m.obj) ≫ f.hom
    rw [Category.assoc, ← R.proj_naturality, ← action_exchange_assoc])
  incl_action c m := ObjectProperty.hom_ext _ (by
    change c ⊴ₗ (R.incl m.obj ≫ R.coord.obj m.obj ⊴ₗ q) ≫
        (αₗ c (R.coord.obj m.obj) p₁.obj).inv ≫ (R.coordIso c m.obj).hom ⊵ₗ p₁.obj =
      R.incl (c ⊙ₗ m.obj) ≫ R.coord.obj (c ⊙ₗ m.obj) ⊴ₗ q
    rw [← R.incl_action]
    simp only [actionHomRight_comp, Category.assoc]
    rw [← action_exchange]
    simp)
  proj_action c m := ObjectProperty.hom_ext _ (by
    change (αₗ c (R.coord.obj m.obj) p₁.obj).inv ≫ (R.coordIso c m.obj).hom ⊵ₗ p₁.obj ≫
        R.coord.obj (c ⊙ₗ m.obj) ⊴ₗ i ≫ R.proj (c ⊙ₗ m.obj) =
      c ⊴ₗ (R.coord.obj m.obj ⊴ₗ i ≫ R.proj m.obj)
    rw [actionHomRight_comp, ← R.proj_action, ← action_exchange_assoc]
    simp)

end Restrict

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u₁} [Category.{v₁} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M] [Preadditive M]
  [Linear k M] [MonoidalLeftAction C M] [ActionLinear k C M] (R : RetractGenerator k C M)

include R in
omit [IsAlgClosed k] in
/-- The generating object is nonzero when some object is. -/
theorem id_p_ne_zero {m : M} (hm : ¬ IsZero m) : 𝟙 R.p ≠ 0 := fun h => hm <| by
  rw [IsZero.iff_id_eq_zero, ← R.incl_proj, ← Category.id_comp (R.proj m), ← actionHomRight_id,
    h, ActionLinear.actionHomRight_zero k, zero_comp, comp_zero]

variable [IsFiniteAbelian k C] [IsSemisimple C] [HasFiniteBiproducts M] [IsIdempotentComplete M]

include R in
/-- Some idempotent of the identity module endofunctor cuts out a nonzero finite semisimple
category with a retraction generator, in which the identity module endofunctor has only scalar
endomorphisms. -/
theorem exists_block {m : M} (hm : ¬ IsZero m) :
    ∃ z : 𝟙_ (ModuleEnd k C M) ⟶ 𝟙_ (ModuleEnd k C M),
      Nonempty (RetractGenerator k C (fixedBy z).FullSubcategory) ∧
      IsFiniteAbelian k (fixedBy z).FullSubcategory ∧ IsSemisimple (fixedBy z).FullSubcategory ∧
      Function.Bijective
        (algebraMap k (End (𝟙_ (ModuleEnd k C (fixedBy z).FullSubcategory)))) ∧
      ∃ n : (fixedBy z).FullSubcategory, ¬ IsZero n := by
  have hp := R.id_p_ne_zero hm
  have hfin := R.finite_hom IsLocallyFinite.finite_hom
  have : Module.Finite k (End (𝟙_ (ModuleEnd k C M))) := R.finite_hom_moduleEnd _ _ hfin
  have hreg : ∀ {x y : M} (f : x ⟶ y), ∃ g : y ⟶ x, f ≫ g ≫ f = f :=
    fun f => R.exists_regular (SemisimpleAbelian.exists_regular_of_isSemisimple k) f
  obtain ⟨z, hzz, hz0, hz⟩ := exists_isIdempotentElem_forall_smul k
    (A := End (𝟙_ (ModuleEnd k C M)))
    (fun a b => ModuleEnd.hom_ext fun x =>
      (natTrans a).naturality ((natTrans b).app x))
    (fun a => R.exists_regular_moduleEnd hreg a)
    (fun h => hp (congrArg (fun ν : 𝟙_ (ModuleEnd k C M) ⟶ 𝟙_ (ModuleEnd k C M) =>
      (natTrans ν).app R.p) h))
  have hidem : ∀ x : M, unitApp z x ≫ unitApp z x = unitApp z x := fun x =>
    congrArg (fun ν : 𝟙_ (ModuleEnd k C M) ⟶ 𝟙_ (ModuleEnd k C M) => (natTrans ν).app x) hzz
  obtain ⟨Y, i, q, hiq, hqi⟩ := IsIdempotentComplete.idempotents_split R.p _ (hidem R.p)
  have hY : fixedBy z Y := by
    rw [fixedBy_iff, ← Category.comp_id (unitApp z Y), ← hiq, ← Category.assoc,
      ← unitApp_naturality, ← hqi, Category.assoc, Category.assoc, hiq, Category.comp_id, hiq]
  let R₁ := R.restrictFixedBy z ⟨Y, hY⟩ i q hqi
  have : HasFiniteBiproducts (fixedBy z).FullSubcategory :=
    HasFiniteBiproducts.of_hasFiniteProducts
  have hY0 : 𝟙 Y ≠ 0 := fun h => hz0 <| R.hom_ext_moduleEnd <| by
    change unitApp z R.p = 0
    rw [← hqi, ← Category.id_comp i, h, zero_comp, comp_zero]
  refine ⟨z, ⟨R₁⟩, R₁.isFiniteAbelian, R₁.isSemisimple, ⟨fun a b hab => ?_, fun ν => ?_⟩,
    ⟨Y, hY⟩, fun h => hY0 ?_⟩
  · have h := congrArg (fun ν : 𝟙_ (ModuleEnd k C (fixedBy z).FullSubcategory) ⟶ 𝟙_ _ =>
      ((natTrans ν).app ⟨Y, hY⟩).hom) hab
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one] at h
    exact smul_left_injective k hY0 h
  · let a' : R.p ⟶ R.p := q ≫ ((natTrans ν).app ⟨Y, hY⟩).hom ≫ i
    obtain ⟨c, hc⟩ := hz (R.extend (𝟙_ _) (𝟙_ _) a')
    refine ⟨c, ?_⟩
    rw [Algebra.algebraMap_eq_smul_one]
    refine (ModuleEnd.hom_ext fun x => ObjectProperty.hom_ext _ ?_).symm
    have h2 : ((natTrans ν).app x).hom =
        (natTrans (R.extend (𝟙_ _) (𝟙_ _) a')).app x.obj := by
      refine (congrArg (fun μ : 𝟙_ (ModuleEnd k C (fixedBy z).FullSubcategory) ⟶ 𝟙_ _ =>
        ((natTrans μ).app x).hom) (R₁.extend_natTrans_app ν)).symm.trans ?_
      refine ((congrArg InducedCategory.Hom.hom (R₁.extend_app _ _ _ x))).trans ?_
      refine Eq.trans ?_ (R.extend_app (𝟙_ _) (𝟙_ _) a' x.obj).symm
      change (R.incl x.obj ≫ R.coord.obj x.obj ⊴ₗ q) ≫ 𝟙 _ ≫
          R.coord.obj x.obj ⊴ₗ ((natTrans ν).app ⟨Y, hY⟩).hom ≫ 𝟙 _ ≫
            R.coord.obj x.obj ⊴ₗ i ≫ R.proj x.obj =
        R.incl x.obj ≫ 𝟙 _ ≫ R.coord.obj x.obj ⊴ₗ a' ≫ 𝟙 _ ≫ R.proj x.obj
      simp [a']
    have h3 : (natTrans (R.extend (𝟙_ _) (𝟙_ _) a')).app x.obj ≫ (natTrans z).app x.obj =
        c • (natTrans z).app x.obj :=
      congrArg (fun ν : 𝟙_ (ModuleEnd k C M) ⟶ 𝟙_ (ModuleEnd k C M) =>
        (natTrans ν).app x.obj) hc
    rw [h2]
    change _ ≫ unitApp z x.obj = c • unitApp z x.obj at h3
    rw [show unitApp z x.obj = 𝟙 x.obj from x.property] at h3
    exact (Category.comp_id _).symm.trans h3
  · exact congrArg InducedCategory.Hom.hom ((IsZero.iff_id_eq_zero _).1 h)

end RetractGenerator

end TensorCat
