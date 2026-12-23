/-
Finite length in abelian categories with a dimension function.
-/
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Simple
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Finite length from a dimension function

In an abelian category `C` with a function `d : C → ℕ` that is additive on short exact
sequences and vanishes only on zero objects, every nonzero object has a simple quotient,
and every object is reached from a zero object by finitely many extensions by simple
objects. The second fact is stated as an induction principle: a property of objects that
holds for zero objects, and passes from `X` to `Y` along a monomorphism `X ⟶ Y` whose
cokernel is simple, holds for every object.

The main case is `d X = dim F(X)` for a faithful exact functor `F` to finite-dimensional
vector spaces, which covers categories of finite-dimensional representations and of graded
vector spaces. Everything is stated in Mathlib's terms alone.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits

universe w v u

section LengthFunction

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- In an abelian category with a function `d` to the natural numbers that is additive on
short exact sequences and vanishes only on zero objects, every nonzero object has an
epimorphism onto a simple object: a nonzero quotient on which `d` is least is simple. -/
theorem exists_epi_simple_of_lengthFunction (d : C → ℕ) (hd0 : ∀ X : C, d X = 0 → IsZero X)
    (hd : ∀ S : ShortComplex C, S.ShortExact → d S.X₂ = d S.X₁ + d S.X₃)
    (X : C) (hX : ¬ IsZero X) : ∃ (Q : C) (p : X ⟶ Q), Epi p ∧ Simple Q := by
  classical
  have hex : ∃ n : ℕ, ∃ (Q : C) (p : X ⟶ Q), Epi p ∧ ¬ IsZero Q ∧ d Q = n :=
    ⟨d X, X, 𝟙 X, inferInstance, hX, rfl⟩
  obtain ⟨Q, p, hp, hQ, hn⟩ := Nat.find_spec hex
  have hmin : ∀ (Q' : C) (p' : X ⟶ Q'), Epi p' → ¬ IsZero Q' → d Q ≤ d Q' := by
    intro Q' p' hp' hQ'
    rw [hn]
    exact Nat.find_min' hex ⟨Q', p', hp', hQ', rfl⟩
  refine ⟨Q, p, hp, ⟨fun {Y} f hf => ⟨?_, ?_⟩⟩⟩
  · intro hiso h0
    apply hQ
    subst h0
    rw [IsZero.iff_id_eq_zero, ← IsIso.inv_hom_id (0 : Y ⟶ Q), comp_zero]
  · intro hne
    have hY : ¬ IsZero Y := fun h => hne (h.eq_of_src _ _)
    have hSE : (ShortComplex.mk f (cokernel.π f) (cokernel.condition f)).ShortExact :=
      ShortComplex.ShortExact.mk'
        (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel f)) hf inferInstance
    have hadd : d Q = d Y + d (cokernel f) := hd _ hSE
    have hdY : d Y ≠ 0 := fun h => hY (hd0 Y h)
    have hcz : IsZero (cokernel f) := by
      by_contra hc
      have := hmin (cokernel f) (p ≫ cokernel.π f) (epi_comp p (cokernel.π f)) hc
      omega
    have hepi : Epi f := Abelian.epi_of_cokernel_π_eq_zero f (hcz.eq_of_tgt _ _)
    exact isIso_of_mono_of_epi f

/-- Induction along extensions by simple objects. In an abelian category with a function `d`
to the natural numbers that is additive on short exact sequences and vanishes only on zero
objects, a property of objects holds for all objects as soon as it holds for zero objects
and passes from `X` to `Y` whenever `i : X ⟶ Y` is a monomorphism with a cokernel
`p : Y ⟶ Z` onto a simple object `Z`. -/
theorem induction_simple_extension_of_lengthFunction (d : C → ℕ)
    (hd0 : ∀ X : C, d X = 0 → IsZero X)
    (hd : ∀ S : ShortComplex C, S.ShortExact → d S.X₂ = d S.X₁ + d S.X₃)
    {P : C → Prop} (zero : ∀ X : C, IsZero X → P X)
    (step : ∀ {X Y Z : C} (i : X ⟶ Y) (p : Y ⟶ Z) (w : i ≫ p = 0), Mono i →
      Nonempty (IsColimit (CokernelCofork.ofπ p w)) → P X → Simple Z → P Y)
    (X : C) : P X := by
  suffices h : ∀ (n : ℕ) (X : C), d X = n → P X from h _ X rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro X hXn
    by_cases hX : IsZero X
    · exact zero X hX
    · obtain ⟨Q, p, hp, hQ⟩ := exists_epi_simple_of_lengthFunction d hd0 hd X hX
      have hSE : (ShortComplex.mk (kernel.ι p) p (kernel.condition p)).ShortExact :=
        ShortComplex.ShortExact.mk'
          (ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel p)) inferInstance hp
      have hadd : d X = d (kernel p) + d Q := hd _ hSE
      have hQ0 : d Q ≠ 0 := fun h => Simple.not_isZero Q (hd0 Q h)
      refine step (kernel.ι p) p (kernel.condition p) inferInstance
        ⟨Abelian.epiIsCokernelOfKernel (KernelFork.ofι (kernel.ι p) (kernel.condition p))
          (kernelIsKernel p)⟩ (ih (d (kernel p)) ?_ _ rfl) hQ
      omega

end LengthFunction

section FaithfulExact

variable {K : Type w} [Field K] {C : Type u} [Category.{v} C] [Abelian C]

/-- For a short exact sequence of finite-dimensional vector spaces, the dimension of the
middle term is the sum of the dimensions of the outer terms. -/
theorem fgModuleCat_finrank_of_shortExact {S : ShortComplex (FGModuleCat.{w} K)}
    (hS : S.ShortExact) :
    Module.finrank K S.X₂ = Module.finrank K S.X₁ + Module.finrank K S.X₃ := by
  have hS' := hS.map_of_exact (forget₂ (FGModuleCat.{w} K) (ModuleCat.{w} K))
  have hinj : Function.Injective S.f.hom.hom := hS'.moduleCat_injective_f
  have hsurj : Function.Surjective S.g.hom.hom := hS'.moduleCat_surjective_g
  have hex : LinearMap.range S.f.hom.hom = LinearMap.ker S.g.hom.hom :=
    hS'.exact.moduleCat_range_eq_ker
  have h1 := LinearMap.finrank_range_add_finrank_ker S.g.hom.hom
  have h2 := LinearMap.finrank_range_of_inj hinj
  have h3 := LinearMap.range_eq_top.mpr hsurj
  rw [h3, finrank_top, ← hex, h2] at h1
  exact h1.symm.trans (add_comm _ _)

variable (F : C ⥤ FGModuleCat.{w} K) [F.Additive] [F.Faithful] [PreservesFiniteLimits F]
  [PreservesFiniteColimits F]

omit [PreservesFiniteLimits F] [PreservesFiniteColimits F] in
include F in
/-- An object sent to a zero-dimensional space by a faithful additive functor to
finite-dimensional vector spaces is a zero object. -/
theorem isZero_of_finrank_obj_eq_zero (X : C) (h : Module.finrank K (F.obj X) = 0) :
    IsZero X := by
  rw [IsZero.iff_id_eq_zero]
  apply F.map_injective
  rw [F.map_id, F.map_zero]
  have hsub : Subsingleton (F.obj X) := Module.finrank_zero_iff.mp h
  ext x
  exact Subsingleton.elim _ _

omit [F.Faithful] in
include F in
/-- An exact additive functor to finite-dimensional vector spaces makes dimension
additive on short exact sequences of the source category. -/
theorem finrank_obj_of_shortExact {S : ShortComplex C} (hS : S.ShortExact) :
    Module.finrank K (F.obj S.X₂) =
      Module.finrank K (F.obj S.X₁) + Module.finrank K (F.obj S.X₃) :=
  fgModuleCat_finrank_of_shortExact (hS.map_of_exact F)

include F in
/-- Induction along extensions by simple objects, for an abelian category with a faithful
exact additive functor to finite-dimensional vector spaces: a property of objects that holds
for zero objects, and passes from `X` to `Y` whenever `i : X ⟶ Y` is a monomorphism with a
cokernel `p : Y ⟶ Z` onto a simple object, holds for every object. Hence every object has a
finite filtration with simple quotients, of length at most the dimension of its image. -/
theorem induction_simple_extension_of_faithful_exact {P : C → Prop}
    (zero : ∀ X : C, IsZero X → P X)
    (step : ∀ {X Y Z : C} (i : X ⟶ Y) (p : Y ⟶ Z) (w : i ≫ p = 0), Mono i →
      Nonempty (IsColimit (CokernelCofork.ofπ p w)) → P X → Simple Z → P Y)
    (X : C) : P X :=
  induction_simple_extension_of_lengthFunction (fun X => Module.finrank K (F.obj X))
    (isZero_of_finrank_obj_eq_zero F) (fun _ hS => finrank_obj_of_shortExact F hS) zero step X

end FaithfulExact

end TensorCat
