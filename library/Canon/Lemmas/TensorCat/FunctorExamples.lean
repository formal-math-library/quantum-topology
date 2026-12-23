/-
Concrete monoidal functors over Mathlib alone: restriction of group actions, the sign
character of `ℤˣ`, evaluation of pairs, and the inclusion of flat modules.
-/
import Mathlib.CategoryTheory.Action.Monoidal
import Mathlib.CategoryTheory.Action.Limits
import Mathlib.CategoryTheory.Monoidal.FunctorCategory
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.Algebra.Category.FGModuleCat.Limits
import Mathlib.Algebra.Category.FGModuleCat.Colimits
import Mathlib.RepresentationTheory.FDRep
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
import Mathlib.CategoryTheory.Limits.FullSubcategory
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.RingTheory.DedekindDomain.PID
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Examples of monoidal functors between linear categories

Everything here is stated over Mathlib alone, so that it can serve both as material for
examples and as counter-models.

* Restriction of actions along a monoid homomorphism `f : G →* H` (the pullback functor
  `Rep H ⥤ Rep G`): it is monoidal, braided, exact, and an equivalence when `f` is an
  isomorphism.
* The sign character of `ℤˣ = {1, -1}` as a one-dimensional representation: it receives
  no non-zero morphism from the trivial representation when `2 ≠ 0`. Hence the forgetful
  functor to vector spaces is not full, and no full and faithful unit-preserving functor
  to vector spaces exists.
* Evaluation of functors `J ⥤ V` at an object: monoidal for the pointwise tensor product,
  linear and exact, but not faithful for the two-point discrete `J`, where it is the
  projection of pairs to one component.
* The inclusion of the flat modules over a commutative ring in all modules: monoidal,
  linear and faithful; over a Dedekind domain flat means without torsion, so the inclusion
  preserves finite limits. It is not right exact: multiplication by a non-zero element
  that is not a unit is an epimorphism among flat modules, but not among all modules.
-/

namespace TensorCat.FunctorExamples

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe u v w

section Res

variable (V : Type u) [Category.{v} V]
  {G H : Type w} [Monoid G] [Monoid H] (f : G →* H)

/-- Restriction of actions preserves finite limits. -/
theorem res_preservesFiniteLimits [HasFiniteLimits V] :
    PreservesFiniteLimits (Action.res V f) := by
  constructor
  intro J _ _
  apply Action.preservesLimitsOfShape_of_preserves
  exact inferInstanceAs (PreservesLimitsOfShape J (Action.forget V H))

/-- Restriction of actions preserves finite colimits. -/
theorem res_preservesFiniteColimits [HasFiniteColimits V] :
    PreservesFiniteColimits (Action.res V f) := by
  constructor
  intro J _ _
  apply Action.preservesColimitsOfShape_of_preserves
  exact inferInstanceAs (PreservesColimitsOfShape J (Action.forget V H))

/-- Restriction of actions along an isomorphism of monoids is an equivalence of categories. -/
theorem res_isEquivalence (e : G ≃* H) : (Action.res V (e : G →* H)).IsEquivalence :=
  (Action.resEquiv V e).isEquivalence_functor

variable [MonoidalCategory V]

set_option backward.isDefEq.respectTransparency.types false in
set_option backward.defeqAttrib.useBackward true in
/-- Restriction of actions along a monoid homomorphism is a monoidal functor, with identity
structure morphisms. -/
@[instance_reducible]
def resMonoidal : (Action.res V f).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ ↦ Iso.refl _ }

open Functor.LaxMonoidal Functor.OplaxMonoidal

set_option backward.isDefEq.respectTransparency.types false in
/-- The tensor comparison of the restriction functor is the identity. -/
theorem res_μ (X Y : Action V H) :
    letI := resMonoidal V f
    μ (Action.res V f) X Y = 𝟙 _ := rfl

set_option backward.isDefEq.respectTransparency.types false in
set_option backward.defeqAttrib.useBackward true in
/-- Restriction of actions along a monoid homomorphism is a braided functor. -/
@[instance_reducible]
def resBraided [BraidedCategory V] : (Action.res V f).Braided :=
  letI := resMonoidal V f
  { (inferInstance : (Action.res V f).Monoidal) with
    braided := fun X Y => by
      rw [res_μ, res_μ]
      ext
      simp }

end Res

section Sign

variable (k : Type u) [Field k] {G : Type v} [Monoid G]

/-- A morphism of finite dimensional representations commutes with the action. -/
theorem hom_comm_apply {X Y : FDRep k G} (f : X ⟶ Y) (g : G) (x : X) :
    f.hom.hom.hom (X.ρ g x) = Y.ρ g (f.hom.hom.hom x) := by
  have h := f.comm g
  have h2 := congrArg (fun m => m.hom.hom x) h
  simpa using h2

/-- The representation of a monoid `G` on the one-dimensional space `k` through a
multiplicative character `χ : G →* k`: the element `g` acts as multiplication by `χ g`. -/
def charRepresentation (χ : G →* k) : Representation k G k where
  toFun g := χ g • LinearMap.id
  map_one' := by
    ext
    simp
  map_mul' g h := by
    ext
    simp [mul_comm]

/-- The one-dimensional representation attached to a character, as an object of the
category of finite dimensional representations. -/
noncomputable def charRep (χ : G →* k) : FDRep k G :=
  FDRep.of (charRepresentation k χ)

/-- In the representation of a character `χ`, the element `g` acts as `χ g` times the
identity. -/
theorem charRep_ρ (χ : G →* k) (g : G) :
    (charRep k χ).ρ g = χ g • LinearMap.id := rfl

/-- The sign character of the group `ℤˣ = {1, -1}`, with values in `k`. -/
def signChar : ℤˣ →* k :=
  ((Int.castRingHom k : ℤ →* k)).comp (Units.coeHom ℤ)

/-- The sign character sends `-1` to `-1`. -/
theorem signChar_neg_one : signChar k (-1) = -1 := by
  simp [signChar]

/-- A morphism from the trivial character to the sign character vanishes when `2 ≠ 0`. -/
theorem charRep_one_sign_hom_eq_zero (h2 : (2 : k) ≠ 0)
    (f : charRep k (1 : ℤˣ →* k) ⟶ charRep k (signChar k)) : f = 0 := by
  apply Action.Hom.ext
  apply FGModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have h := hom_comm_apply k f (-1) x
  rw [charRep_ρ, charRep_ρ, signChar_neg_one] at h
  simp only [MonoidHom.one_apply, one_smul, LinearMap.id_coe, id_eq, LinearMap.smul_apply] at h
  have h3 : (2 : k) • f.hom.hom.hom x = 0 := by
    rw [two_smul]
    nth_rewrite 1 [h]
    simp
  have h4 := (smul_eq_zero.1 h3).resolve_left h2
  rw [h4]
  rfl

/-- A morphism from the unit object (the trivial representation) to the sign character
vanishes when `2 ≠ 0`. -/
theorem unit_sign_hom_eq_zero (h2 : (2 : k) ≠ 0)
    (f : 𝟙_ (FDRep k ℤˣ) ⟶ charRep k (signChar k)) : f = 0 := by
  apply Action.Hom.ext
  apply FGModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have h := f.comm (-1)
  have h5 := congrArg (fun m => m.hom.hom x) h
  simp only [FGModuleCat.hom_hom_comp, LinearMap.comp_apply, FDRep.hom_hom_action_ρ,
    charRep_ρ, signChar_neg_one, LinearMap.smul_apply, LinearMap.id_coe, id_eq] at h5
  have h6 : (𝟙_ (FDRep k ℤˣ)).ρ (-1) x = x := rfl
  rw [h6] at h5
  have h3 : (2 : k) • f.hom.hom.hom x = 0 := by
    rw [two_smul]
    nth_rewrite 1 [h5]
    simp
  have h4 := (smul_eq_zero.1 h3).resolve_left h2
  rw [h4]
  rfl

/-- No full and faithful functor that preserves zero morphisms and the unit object goes
from the representations of `ℤˣ` to vector spaces, when `2 ≠ 0`: the sign character admits
no non-zero morphism from the trivial representation, so it would be sent to zero. -/
theorem rep_units_int_no_fullyFaithful (h2 : (2 : k) ≠ 0) (F : FDRep k ℤˣ ⥤ FGModuleCat k)
    [F.Full] [F.Faithful] [F.PreservesZeroMorphisms]
    (e : F.obj (𝟙_ (FDRep k ℤˣ)) ≅ 𝟙_ (FGModuleCat k)) : False := by
  have hb : ∀ g : F.obj (𝟙_ (FDRep k ℤˣ)) ⟶ F.obj (charRep k (signChar k)), g = 0 := by
    intro g
    obtain ⟨f, rfl⟩ := F.map_surjective g
    rw [unit_sign_hom_eq_zero k h2 f, F.map_zero]
  have hc : ∀ h : 𝟙_ (FGModuleCat k) ⟶ F.obj (charRep k (signChar k)), h = 0 := by
    intro h
    have := hb (e.hom ≫ h)
    rw [← cancel_epi e.hom, this, comp_zero]
  have hd : ∀ v : F.obj (charRep k (signChar k)), v = 0 := by
    intro v
    have h0 := hc (ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.toSpanSingleton k _ v)))
    have h1 := congrArg (fun m => m.hom.hom (1 : k)) h0
    have h3 : LinearMap.toSpanSingleton k (F.obj (charRep k (signChar k))) v 1 = 0 := h1
    simpa [LinearMap.toSpanSingleton_apply] using h3
  have he : F.map (𝟙 (charRep k (signChar k))) = F.map 0 := by
    rw [F.map_zero, F.map_id]
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    rw [hd v]
    simp
  have hf := F.map_injective he
  have hg := congrArg (fun m => m.hom.hom.hom (1 : k)) hf
  exact one_ne_zero (α := k) hg

/-- The forgetful functor from the representations of `ℤˣ` to vector spaces is not full
when `2 ≠ 0`: the identity of `k` is no morphism from the trivial to the sign character. -/
theorem forget_units_int_not_full (h2 : (2 : k) ≠ 0) :
    ¬ (Action.forget (FGModuleCat.{u} k) ℤˣ).Full := by
  intro hF
  obtain ⟨f, hf⟩ := (Action.forget (FGModuleCat.{u} k) ℤˣ).map_surjective
    (X := charRep k 1) (Y := charRep k (signChar k)) (𝟙 (FGModuleCat.of k k))
  rw [charRep_one_sign_hom_eq_zero k h2 f] at hf
  have h1 := congrArg (fun m => m.hom.hom (1 : k)) hf
  exact zero_ne_one (α := k) h1

end Sign

section Evaluation

variable (J : Type w) [Category.{w} J] (V : Type u) [Category.{v} V]

/-- Evaluation of functors at an object is linear for the pointwise linear structure. -/
theorem evaluation_linear (k : Type*) [Semiring k] [Preadditive V] [Linear k V] (j : J) :
    ((evaluation J V).obj j).Linear k :=
  ⟨fun _ _ => rfl⟩

/-- Evaluation of functors at an object preserves finite limits. -/
theorem evaluation_preservesFiniteLimits [HasFiniteLimits V] (j : J) :
    PreservesFiniteLimits ((evaluation J V).obj j) :=
  ⟨fun _ _ _ => inferInstance⟩

/-- Evaluation of functors at an object preserves finite colimits. -/
theorem evaluation_preservesFiniteColimits [HasFiniteColimits V] (j : J) :
    PreservesFiniteColimits ((evaluation J V).obj j) :=
  ⟨fun _ _ _ => inferInstance⟩

/-- Evaluation of functors at an object is monoidal for the pointwise tensor product, with
identity structure morphisms. -/
@[instance_reducible]
def evaluationMonoidal [MonoidalCategory V] (j : J) : ((evaluation J V).obj j).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ ↦ Iso.refl _ }

/-- Evaluation at one of the two points of a discrete two-point category is not faithful,
as soon as the target has an object with non-zero identity: the transformation of the
constant functor that is the identity at the other point and zero here is sent to zero. -/
theorem evaluation_not_faithful [HasZeroMorphisms V] (X : V) (hX : 𝟙 X ≠ 0) :
    ¬ ((evaluation (Discrete Bool) V).obj ⟨true⟩).Faithful := by
  intro hF
  let α : (Functor.const (Discrete Bool)).obj X ⟶ (Functor.const (Discrete Bool)).obj X :=
    Discrete.natTrans (fun b => if b.as = true then 0 else 𝟙 X)
  have h : ((evaluation (Discrete Bool) V).obj ⟨true⟩).map α =
      ((evaluation (Discrete Bool) V).obj ⟨true⟩).map 0 := by
    simp [α]
  have h2 := ((evaluation (Discrete Bool) V).obj ⟨true⟩).map_injective h
  have h3 := congrArg (fun t => t.app ⟨false⟩) h2
  simp [α] at h3
  exact hX h3

end Evaluation

section Flat

variable (R : Type) [CommRing R]

/-- The flat modules over a commutative ring, as a property of objects of the category of
modules. -/
def flatModule : ObjectProperty (ModuleCat.{0} R) := fun M => Module.Flat R M

/-- The ring is flat over itself, and a tensor product of flat modules is flat. -/
instance flatModule_isMonoidal : (flatModule R).IsMonoidal where
  prop_unit := (inferInstance : Module.Flat R R)
  prop_tensor X Y hX hY := by
    have : Module.Flat R X := hX
    have : Module.Flat R Y := hY
    exact (inferInstance : Module.Flat R (TensorProduct R X Y))

/-- Over a Dedekind domain, a limit of flat modules is flat: it has no torsion, since it
embeds in the product of the modules. -/
instance flatModule_isClosedUnderLimitsOfShape [IsDedekindDomain R] (J : Type)
    [SmallCategory J] : (flatModule R).IsClosedUnderLimitsOfShape J where
  limitsOfShape_le := by
    rintro X ⟨h⟩
    have hX : Module.IsTorsionFree R X := by
      rw [Module.isTorsionFree_iff_smul_eq_zero]
      intro r m hrm
      by_cases hr : r = 0
      · exact Or.inl hr
      refine Or.inr (Concrete.isLimit_ext h.diag h.isLimit m 0 fun j => ?_)
      have : Module.Flat R (h.diag.obj j) := h.prop_diag_obj j
      have h1 : r • (h.π.app j).hom m = 0 := by
        rw [← map_smul, hrm, map_zero]
      have h2 := (smul_eq_zero.1 h1).resolve_left hr
      rw [map_zero]
      exact h2
    exact (inferInstance : Module.Flat R X)

/-- Over a Dedekind domain, the inclusion of the flat modules in all modules preserves finite
limits. -/
theorem flatModule_ι_preservesFiniteLimits [IsDedekindDomain R] :
    PreservesFiniteLimits (flatModule R).ι :=
  ⟨fun _ _ _ => inferInstance⟩

/-- Multiplication by an element `r` of `R`, as an endomorphism of the unit object of the
category of flat modules. -/
def flatModuleSMul (r : R) :
    𝟙_ (flatModule R).FullSubcategory ⟶ 𝟙_ (flatModule R).FullSubcategory :=
  ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.lsmul R R r))

/-- Among flat modules over a domain, multiplication by a non-zero element on the ring is an
epimorphism: two linear maps to a module without torsion that agree on the multiples of `r`
are equal. -/
theorem flatModuleSMul_epi [IsDomain R] {r : R} (hr : r ≠ 0) : Epi (flatModuleSMul R r) where
  left_cancellation {N} g h hgh := by
    have : Module.Flat R N.obj := N.property
    apply ObjectProperty.hom_ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have h1 := congrArg (fun m => m.hom.hom x) hgh
    have h2 : r • g.hom.hom x = r • h.hom.hom x := by
      rw [← map_smul, ← map_smul]
      exact h1
    exact smul_right_injective _ hr h2

/-- In the category of all modules, multiplication on the ring by an element that is not a
unit is no epimorphism. -/
theorem not_epi_ι_map_flatModuleSMul {r : R} (hr : ¬ IsUnit r) :
    ¬ Epi ((flatModule R).ι.map (flatModuleSMul R r)) := by
  intro h
  rw [ModuleCat.epi_iff_surjective] at h
  obtain ⟨x, hx⟩ := h (1 : R)
  exact hr (IsUnit.of_mul_eq_one x hx)

/-- The inclusion of the flat modules over a domain with a non-zero element that is not a
unit does not preserve finite colimits: it does not preserve epimorphisms. -/
theorem flatModule_ι_not_preservesFiniteColimits [IsDomain R] {r : R} (hr : r ≠ 0)
    (hr' : ¬ IsUnit r) : ¬ PreservesFiniteColimits (flatModule R).ι := by
  intro h
  have := flatModuleSMul_epi R hr
  exact not_epi_ι_map_flatModuleSMul R hr' inferInstance

end Flat

end TensorCat.FunctorExamples
