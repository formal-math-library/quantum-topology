/-
Abstract partial-trace systems on a linear monoidal category, and the extension of the
bracket of a simple object `J` to a trace on the objects that are retracts of some `J ⊗ Z`.
-/
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Retract
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Partial-trace systems and the extension of a trace from one object

This file holds the part of the construction of a modified trace from an ambidextrous object
(Geer–Patureau-Mirand–Virelizier, *Traces on ideals in pivotal categories*, Theorem 10 and §4.4)
that needs neither duals nor a braiding.

A `RightPartialTraceSystem` on a `k`-linear monoidal category is a family of `k`-linear maps
`ptr V W : End (V ⊗ W) → End V` that is natural in `V`, compatible with the associator and with
the right unitor.  If `J` is an object such that `ptr J Z (f ≫ g) = ptr J Z' (g ≫ f)` for all
`f : J ⊗ Z ⟶ J ⊗ Z'` and `g : J ⊗ Z' ⟶ J ⊗ Z`, then for a retract `U` of `J ⊗ Z` the endomorphism
`ptr J Z (r ≫ a ≫ i)` of `J` does not depend on the retraction, is cyclic in `a`, and is
compatible with `ptr`.

A `PartialTraceSystem` has left partial traces as well; there the cyclicity hypothesis follows
from the equality of the left and right partial traces on `End (J ⊗ J)` as soon as `End J = k`
and some endomorphism of `J ⊗ J` has an invertible right partial trace.
-/

universe w v u

open CategoryTheory MonoidalCategory

namespace ModifiedTrace

section Bracket

variable {k : Type w} [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- The `k`-linear bijection `k ≃ End J`, `c ↦ c • 𝟙 J`, of an object `J` all of whose
endomorphisms are scalar. -/
noncomputable def scalarEquiv {J : C} (hJ : Function.Bijective fun c : k => c • 𝟙 J) :
    k ≃ₗ[k] (J ⟶ J) :=
  LinearEquiv.ofBijective (LinearMap.toSpanSingleton k (J ⟶ J) (𝟙 J)) hJ

/-- The scalar `⟨f⟩` of an endomorphism `f = ⟨f⟩ • 𝟙 J` of an object with `End J = k`. -/
noncomputable def bracket {J : C} (hJ : Function.Bijective fun c : k => c • 𝟙 J) :
    (J ⟶ J) →ₗ[k] k :=
  (scalarEquiv hJ).symm.toLinearMap

/-- Every endomorphism of `J` is its bracket times the identity. -/
theorem bracket_smul_id {J : C} (hJ : Function.Bijective fun c : k => c • 𝟙 J) (f : J ⟶ J) :
    bracket hJ f • 𝟙 J = f :=
  (scalarEquiv hJ).apply_symm_apply f

/-- The bracket of a scalar multiple of the identity is the scalar. -/
theorem bracket_smul {J : C} (hJ : Function.Bijective fun c : k => c • 𝟙 J) (c : k) :
    bracket hJ (c • 𝟙 J) = c :=
  (scalarEquiv hJ).symm_apply_apply c

/-- The bracket of the identity is `1`. -/
theorem bracket_id {J : C} (hJ : Function.Bijective fun c : k => c • 𝟙 J) :
    bracket hJ (𝟙 J) = 1 := by
  simpa using bracket_smul hJ (1 : k)

end Bracket

variable (k : Type w) [CommRing k] (C : Type u) [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C]

/-- A family of `k`-linear maps `End (V ⊗ W) → End V` with the formal properties of the right
partial trace of a pivotal category: naturality in `V`, compatibility with the associator, and
normalisation on the unit object. -/
structure RightPartialTraceSystem where
  /-- The partial trace over the right factor `W`. -/
  ptr (V W : C) : (V ⊗ W ⟶ V ⊗ W) →ₗ[k] (V ⟶ V)
  /-- Naturality in the left factor. -/
  ptr_natural {V V' : C} (W : C) (a : V' ⟶ V) (f : V ⊗ W ⟶ V ⊗ W) (b : V ⟶ V') :
    ptr V' W (a ▷ W ≫ f ≫ b ▷ W) = a ≫ ptr V W f ≫ b
  /-- Tracing over `Z ⊗ W` is tracing over `W` and then over `Z`. -/
  ptr_tensor (V Z W : C) (h : (V ⊗ Z) ⊗ W ⟶ (V ⊗ Z) ⊗ W) :
    ptr V (Z ⊗ W) ((α_ V Z W).inv ≫ h ≫ (α_ V Z W).hom) = ptr V Z (ptr (V ⊗ Z) W h)
  /-- Tracing over the unit object does nothing. -/
  ptr_unit (V : C) (a : V ⟶ V) : ptr V (𝟙_ C) ((ρ_ V).hom ≫ a ≫ (ρ_ V).inv) = a

/-- A right partial-trace system together with left partial traces `End (A ⊗ V) → End V`,
with the formal properties that hold in a pivotal category. -/
structure PartialTraceSystem extends RightPartialTraceSystem k C where
  /-- The partial trace over the left factor `A`. -/
  ptrL (A V : C) : (A ⊗ V ⟶ A ⊗ V) →ₗ[k] (V ⟶ V)
  /-- A morphism of the traced factor may be moved around the loop. -/
  ptr_dinatural (V : C) {W W' : C} (u : W' ⟶ W) (h : V ⊗ W ⟶ V ⊗ W') :
    ptr V W' (V ◁ u ≫ h) = ptr V W (h ≫ V ◁ u)
  /-- The right partial trace commutes with left whiskering. -/
  ptr_whiskerLeft (A V W : C) (m : V ⊗ W ⟶ V ⊗ W) :
    ptr (A ⊗ V) W ((α_ A V W).hom ≫ A ◁ m ≫ (α_ A V W).inv) = A ◁ ptr V W m
  /-- Naturality of the left partial trace in the right factor. -/
  ptrL_natural (A : C) {V V' : C} (a : V' ⟶ V) (x : A ⊗ V ⟶ A ⊗ V) (b : V ⟶ V') :
    ptrL A V' (A ◁ a ≫ x ≫ A ◁ b) = a ≫ ptrL A V x ≫ b
  /-- The left partial trace commutes with right whiskering. -/
  ptrL_whiskerRight (A V W : C) (s : A ⊗ V ⟶ A ⊗ V) :
    ptrL A (V ⊗ W) ((α_ A V W).inv ≫ s ▷ W ≫ (α_ A V W).hom) = ptrL A V s ▷ W
  /-- Left and right partial traces commute. -/
  ptrL_ptr (A V W : C) (m : A ⊗ (V ⊗ W) ⟶ A ⊗ (V ⊗ W)) :
    ptrL A V (ptr (A ⊗ V) W ((α_ A V W).hom ≫ m ≫ (α_ A V W).inv)) =
      ptr V W (ptrL A (V ⊗ W) m)

variable {k C}

namespace RightPartialTraceSystem

variable (P : RightPartialTraceSystem k C) {J : C}

/-- The `End J`-valued trace on a retract `U` of `J ⊗ Z`: `a ↦ ptr J Z (r ≫ a ≫ i)`. -/
def ofRetract {U Z : C} (ρ : Retract U (J ⊗ Z)) : (U ⟶ U) →ₗ[k] (J ⟶ J) :=
  P.ptr J Z ∘ₗ Linear.leftComp k (J ⊗ Z) ρ.r ∘ₗ Linear.rightComp k U ρ.i

/-- The defining formula of `ofRetract`. -/
theorem ofRetract_apply {U Z : C} (ρ : Retract U (J ⊗ Z)) (a : U ⟶ U) :
    P.ofRetract ρ a = P.ptr J Z (ρ.r ≫ a ≫ ρ.i) :=
  rfl

/-- Cyclicity of `ofRetract` across two retracts, from cyclicity of `ptr` at `J`. -/
theorem ofRetract_cyclic
    (hc : ∀ {Z Z' : C} (f : J ⊗ Z ⟶ J ⊗ Z') (g : J ⊗ Z' ⟶ J ⊗ Z),
      P.ptr J Z (f ≫ g) = P.ptr J Z' (g ≫ f))
    {U V Z Z' : C} (ρ : Retract U (J ⊗ Z)) (ρ' : Retract V (J ⊗ Z'))
    (a : U ⟶ V) (b : V ⟶ U) :
    P.ofRetract ρ (a ≫ b) = P.ofRetract ρ' (b ≫ a) := by
  have h₁ : ρ.r ≫ (a ≫ b) ≫ ρ.i = (ρ.r ≫ a ≫ ρ'.i) ≫ (ρ'.r ≫ b ≫ ρ.i) := by
    simp
  have h₂ : ρ'.r ≫ (b ≫ a) ≫ ρ'.i = (ρ'.r ≫ b ≫ ρ.i) ≫ (ρ.r ≫ a ≫ ρ'.i) := by
    simp
  rw [ofRetract_apply, ofRetract_apply, h₁, h₂, hc]

/-- `ofRetract` does not depend on the retraction. -/
theorem ofRetract_eq
    (hc : ∀ {Z Z' : C} (f : J ⊗ Z ⟶ J ⊗ Z') (g : J ⊗ Z' ⟶ J ⊗ Z),
      P.ptr J Z (f ≫ g) = P.ptr J Z' (g ≫ f))
    {U Z Z' : C} (ρ : Retract U (J ⊗ Z)) (ρ' : Retract U (J ⊗ Z')) (a : U ⟶ U) :
    P.ofRetract ρ a = P.ofRetract ρ' a := by
  simpa using P.ofRetract_cyclic hc ρ ρ' a (𝟙 U)

/-- A retract `U` of `J ⊗ Z` gives the retract `U ⊗ W` of `J ⊗ (Z ⊗ W)`. -/
def retractTensor {U Z : C} (ρ : Retract U (J ⊗ Z)) (W : C) :
    Retract (U ⊗ W) (J ⊗ (Z ⊗ W)) where
  i := ρ.i ▷ W ≫ (α_ J Z W).hom
  r := (α_ J Z W).inv ≫ ρ.r ▷ W
  retract := by
    rw [Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight, ρ.retract, id_whiskerRight]

/-- Compatibility of `ofRetract` with the partial trace over a right factor. -/
theorem ofRetract_retractTensor {U Z : C} (ρ : Retract U (J ⊗ Z)) (W : C)
    (f : U ⊗ W ⟶ U ⊗ W) :
    P.ofRetract (retractTensor ρ W) f = P.ofRetract ρ (P.ptr U W f) := by
  have h : (retractTensor ρ W).r ≫ f ≫ (retractTensor ρ W).i =
      (α_ J Z W).inv ≫ (ρ.r ▷ W ≫ f ≫ ρ.i ▷ W) ≫ (α_ J Z W).hom := by
    simp [retractTensor]
  rw [ofRetract_apply, ofRetract_apply, h, P.ptr_tensor, P.ptr_natural]

/-- The object `J` as a retract of `J ⊗ 𝟙`. -/
def retractUnit (J : C) : Retract J (J ⊗ 𝟙_ C) where
  i := (ρ_ J).inv
  r := (ρ_ J).hom

/-- On `J` itself `ofRetract` is the identity map. -/
theorem ofRetract_retractUnit (a : J ⟶ J) : P.ofRetract (retractUnit J) a = a := by
  rw [ofRetract_apply]
  exact P.ptr_unit J a

/-- A family of maps on endomorphisms that is cyclic between `U` and `J ⊗ Z` and compatible
with `ptr` on `J ⊗ Z` is determined on a retract `U` of `J ⊗ Z` by its value at `𝟙 J`. -/
theorem eq_mul_bracket_ofRetract (hJ : Function.Bijective fun c : k => c • 𝟙 J)
    {U Z : C} (ρ : Retract U (J ⊗ Z))
    (tU : (U ⟶ U) → k) (tJZ : (J ⊗ Z ⟶ J ⊗ Z) → k) (tJ : (J ⟶ J) →ₗ[k] k)
    (h₁ : ∀ (a : U ⟶ J ⊗ Z) (b : J ⊗ Z ⟶ U), tU (a ≫ b) = tJZ (b ≫ a))
    (h₂ : ∀ f : J ⊗ Z ⟶ J ⊗ Z, tJZ f = tJ (P.ptr J Z f)) (a : U ⟶ U) :
    tU a = tJ (𝟙 J) * bracket hJ (P.ofRetract ρ a) := by
  have h : tU a = tU ((a ≫ ρ.i) ≫ ρ.r) := by simp
  rw [h, h₁, h₂, ← ofRetract_apply]
  conv_lhs => rw [← bracket_smul_id hJ (P.ofRetract ρ a), map_smul, smul_eq_mul, mul_comm]

/-- The scalar trace on an object `U` that is a retract of some `J ⊗ Z`, for `J` with
`End J = k`: the bracket of `ptr J Z (r ≫ a ≫ i)` for a chosen retraction. -/
noncomputable def extTrace (hJ : Function.Bijective fun c : k => c • 𝟙 J) {U : C}
    (hU : ∃ Z : C, Nonempty (Retract U (J ⊗ Z))) : (U ⟶ U) →ₗ[k] k :=
  bracket hJ ∘ₗ P.ofRetract hU.choose_spec.some

section

variable (hJ : Function.Bijective fun c : k => c • 𝟙 J)
  (hc : ∀ {Z Z' : C} (f : J ⊗ Z ⟶ J ⊗ Z') (g : J ⊗ Z' ⟶ J ⊗ Z),
    P.ptr J Z (f ≫ g) = P.ptr J Z' (g ≫ f))

include hc

/-- `extTrace` may be computed from any retraction. -/
theorem extTrace_eq {U Z : C} (ρ : Retract U (J ⊗ Z))
    (hU : ∃ Z : C, Nonempty (Retract U (J ⊗ Z))) (a : U ⟶ U) :
    P.extTrace hJ hU a = bracket hJ (P.ofRetract ρ a) :=
  congrArg (bracket hJ) (P.ofRetract_eq hc _ ρ a)

/-- `extTrace` is cyclic: `t_U (a ≫ b) = t_V (b ≫ a)`. -/
theorem extTrace_cyclic {U V : C} (hU : ∃ Z : C, Nonempty (Retract U (J ⊗ Z)))
    (hV : ∃ Z : C, Nonempty (Retract V (J ⊗ Z))) (a : U ⟶ V) (b : V ⟶ U) :
    P.extTrace hJ hU (a ≫ b) = P.extTrace hJ hV (b ≫ a) :=
  congrArg (bracket hJ) (P.ofRetract_cyclic hc _ _ a b)

/-- `extTrace` is compatible with the partial trace: `t_{U ⊗ W} f = t_U (ptr f)`. -/
theorem extTrace_tensor {U : C} (hU : ∃ Z : C, Nonempty (Retract U (J ⊗ Z))) (W : C)
    (hUW : ∃ Z : C, Nonempty (Retract (U ⊗ W) (J ⊗ Z))) (f : U ⊗ W ⟶ U ⊗ W) :
    P.extTrace hJ hUW f = P.extTrace hJ hU (P.ptr U W f) := by
  rw [P.extTrace_eq hJ hc (retractTensor hU.choose_spec.some W) hUW, ofRetract_retractTensor]
  rfl

/-- `extTrace` on `J` itself is the bracket. -/
theorem extTrace_self (hJJ : ∃ Z : C, Nonempty (Retract J (J ⊗ Z))) (a : J ⟶ J) :
    P.extTrace hJ hJJ a = bracket hJ a := by
  rw [P.extTrace_eq hJ hc (retractUnit J) hJJ, ofRetract_retractUnit]

/-- `extTrace` is not zero: its value at `𝟙 J` is `1`. -/
theorem extTrace_self_id (hJJ : ∃ Z : C, Nonempty (Retract J (J ⊗ Z))) :
    P.extTrace hJ hJJ (𝟙 J) = 1 := by
  rw [P.extTrace_self hJ hc, bracket_id]

/-- Uniqueness: maps on endomorphisms that are cyclic between `U` and some `J ⊗ Z` of which `U`
is a retract, and compatible with `ptr` on `J ⊗ Z`, are the multiple of `extTrace` by the value
at `𝟙 J`. -/
theorem eq_mul_extTrace {U Z : C} (ρ : Retract U (J ⊗ Z))
    (hU : ∃ Z : C, Nonempty (Retract U (J ⊗ Z)))
    (tU : (U ⟶ U) → k) (tJZ : (J ⊗ Z ⟶ J ⊗ Z) → k) (tJ : (J ⟶ J) →ₗ[k] k)
    (h₁ : ∀ (a : U ⟶ J ⊗ Z) (b : J ⊗ Z ⟶ U), tU (a ≫ b) = tJZ (b ≫ a))
    (h₂ : ∀ f : J ⊗ Z ⟶ J ⊗ Z, tJZ f = tJ (P.ptr J Z f)) (a : U ⟶ U) :
    tU a = tJ (𝟙 J) * P.extTrace hJ hU a := by
  rw [P.extTrace_eq hJ hc ρ hU]
  exact P.eq_mul_bracket_ofRetract hJ ρ tU tJZ tJ h₁ h₂ a

end

end RightPartialTraceSystem

namespace PartialTraceSystem

variable (P : PartialTraceSystem k C) {J : C}

/-- The endomorphism of `J ⊗ J` obtained from `f : J ⊗ Z ⟶ J ⊗ Z'`, `g : J ⊗ Z' ⟶ J ⊗ Z` and
`s : J ⊗ J ⟶ J ⊗ J` by inserting `s` between `f` and `g` and tracing out `Z`. -/
def sandwich {Z Z' : C} (f : J ⊗ Z ⟶ J ⊗ Z') (g : J ⊗ Z' ⟶ J ⊗ Z) (s : J ⊗ J ⟶ J ⊗ J) :
    J ⊗ J ⟶ J ⊗ J :=
  P.ptr (J ⊗ J) Z ((α_ J J Z).hom ≫ J ◁ f ≫ (α_ J J Z').inv ≫ s ▷ Z' ≫ (α_ J J Z').hom ≫
    J ◁ g ≫ (α_ J J Z).inv)

/-- The left partial trace of `sandwich f g s` is `f ≫ (ptrL s ▷ Z') ≫ g` traced over `Z`. -/
theorem ptrL_sandwich {Z Z' : C} (f : J ⊗ Z ⟶ J ⊗ Z') (g : J ⊗ Z' ⟶ J ⊗ Z)
    (s : J ⊗ J ⟶ J ⊗ J) :
    P.ptrL J J (P.sandwich f g s) = P.ptr J Z (f ≫ P.ptrL J J s ▷ Z' ≫ g) := by
  have h : (α_ J J Z).hom ≫ J ◁ f ≫ (α_ J J Z').inv ≫ s ▷ Z' ≫ (α_ J J Z').hom ≫
      J ◁ g ≫ (α_ J J Z).inv =
      (α_ J J Z).hom ≫ (J ◁ f ≫ ((α_ J J Z').inv ≫ s ▷ Z' ≫ (α_ J J Z').hom) ≫ J ◁ g) ≫
        (α_ J J Z).inv := by
    simp
  rw [sandwich, h, P.ptrL_ptr, P.ptrL_natural, P.ptrL_whiskerRight]

/-- The right partial trace of `sandwich f g s` is that of `s ≫ J ◁ ptr (g ≫ f)`. -/
theorem ptr_sandwich {Z Z' : C} (f : J ⊗ Z ⟶ J ⊗ Z') (g : J ⊗ Z' ⟶ J ⊗ Z)
    (s : J ⊗ J ⟶ J ⊗ J) :
    P.ptr J J (P.sandwich f g s) = P.ptr J J (s ≫ J ◁ P.ptr J Z' (g ≫ f)) := by
  have h₁ : (α_ J J Z).inv ≫ ((α_ J J Z).hom ≫ J ◁ f ≫ (α_ J J Z').inv ≫ s ▷ Z' ≫
      (α_ J J Z').hom ≫ J ◁ g ≫ (α_ J J Z).inv) ≫ (α_ J J Z).hom =
      J ◁ f ≫ ((α_ J J Z').inv ≫ s ▷ Z' ≫ (α_ J J Z').hom) ≫ J ◁ g := by
    simp
  have h₂ : (((α_ J J Z').inv ≫ s ▷ Z' ≫ (α_ J J Z').hom) ≫ J ◁ g) ≫ J ◁ f =
      (α_ J J Z').inv ≫ (s ▷ Z' ≫ ((α_ J J Z').hom ≫ J ◁ (g ≫ f) ≫ (α_ J J Z').inv) ≫
        𝟙 (J ⊗ J) ▷ Z') ≫ (α_ J J Z').hom := by
    simp
  rw [sandwich, ← P.ptr_tensor, h₁, P.ptr_dinatural, h₂, P.ptr_tensor, P.ptr_natural,
    P.ptr_whiskerLeft, Category.comp_id]

variable [MonoidalPreadditive C] [MonoidalLinear k C]

/-- **Cyclicity from ambidexterity.** Let `J` have only scalar endomorphisms and suppose that
the left and right partial traces agree on `End (J ⊗ J)`.  If some endomorphism of `J ⊗ J` has an
invertible right partial trace, then `ptr J Z (f ≫ g) = ptr J Z' (g ≫ f)` for all
`f : J ⊗ Z ⟶ J ⊗ Z'` and `g : J ⊗ Z' ⟶ J ⊗ Z`. -/
theorem ptr_comp_comm (hJ : Function.Bijective fun c : k => c • 𝟙 J)
    (hamb : ∀ s : J ⊗ J ⟶ J ⊗ J, P.ptrL J J s = P.ptr J J s)
    (s₀ : J ⊗ J ⟶ J ⊗ J) (hs₀ : IsIso (P.ptr J J s₀))
    {Z Z' : C} (f : J ⊗ Z ⟶ J ⊗ Z') (g : J ⊗ Z' ⟶ J ⊗ Z) :
    P.ptr J Z (f ≫ g) = P.ptr J Z' (g ≫ f) := by
  obtain ⟨σ, hσ⟩ : ∃ σ : k, σ • 𝟙 J = P.ptr J J s₀ := ⟨_, bracket_smul_id hJ _⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : k, τ • 𝟙 J = inv (P.ptr J J s₀) := ⟨_, bracket_smul_id hJ _⟩
  have hτσ : τ * σ = 1 := by
    apply hJ.1
    show (τ * σ) • 𝟙 J = (1 : k) • 𝟙 J
    rw [mul_smul, hσ, one_smul, ← Category.id_comp (P.ptr J J s₀), ← Linear.smul_comp, hτ,
      IsIso.inv_hom_id]
  obtain ⟨c, hc⟩ : ∃ c : k, c • 𝟙 J = P.ptr J Z' (g ≫ f) := ⟨_, bracket_smul_id hJ _⟩
  have hL : P.ptrL J J (P.sandwich f g s₀) = σ • P.ptr J Z (f ≫ g) := by
    rw [P.ptrL_sandwich, hamb s₀, ← hσ]
    simp
  have hR : P.ptr J J (P.sandwich f g s₀) = σ • P.ptr J Z' (g ≫ f) := by
    rw [P.ptr_sandwich, ← hc]
    simp [← hσ, smul_smul, mul_comm]
  have h := hamb (P.sandwich f g s₀)
  rw [hL, hR] at h
  have h' := congrArg (fun x => τ • x) h
  simpa only [smul_smul, hτσ, one_smul] using h'

end PartialTraceSystem

end ModifiedTrace
