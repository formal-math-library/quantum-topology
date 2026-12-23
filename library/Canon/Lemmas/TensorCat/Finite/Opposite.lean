/-
The opposite of a finite linear abelian category is a finite linear abelian category, and
left exact linear functors out of a finite linear abelian category have left adjoints.
-/
import Canon.Lemmas.TensorCat.Finite.Injectives
import Mathlib.CategoryTheory.Abelian.Opposite
import Mathlib.CategoryTheory.Adjunction.Opposites
import Mathlib.CategoryTheory.Limits.Preserves.Opposites

/-!
# The opposite of a finite linear abelian category

The opposite of a `k`-linear category is `k`-linear (`opLinear`). For a finite linear
abelian category `M` the opposite category is again finite linear abelian
(`IsFiniteAbelian.op`): the morphism spaces are the same, a Jordan–Hölder series of `X`
read backwards is one of `op X` (`HasFiniteLength.op`), the simple objects are the same
(`simple_op_of_simple`, `simple_unop_of_simple`), and `M` has enough injectives.

Hence the adjoint functor theorem has a dual form: an additive linear functor that preserves
finite limits, from a finite linear abelian category to a linear category with finite limits
and finite-dimensional morphism spaces, has a left adjoint
(`IsFiniteAbelian.isRightAdjoint_of_preservesFiniteLimits`).
-/

open CategoryTheory CategoryTheory.Limits Opposite

universe v u₂ u

namespace TensorCat

section Linear

variable (k : Type*) [Semiring k] (M : Type u) [Category.{v} M] [Preadditive M] [Linear k M]

/-- The opposite of a `k`-linear category is `k`-linear: the scalars act on a morphism of
the opposite category through the morphism that it reverses. -/
@[reducible]
def opLinear : Linear k Mᵒᵖ where
  homModule X Y := Equiv.module k (opEquiv X Y)
  smul_comp _ _ _ r f g := Quiver.Hom.unop_inj (Linear.comp_smul _ _ _ g.unop r f.unop)
  comp_smul _ _ _ f r g := Quiver.Hom.unop_inj (Linear.smul_comp _ _ _ r g.unop f.unop)

attribute [local instance] opLinear

variable {k M} in
/-- The morphism reversed by a scalar multiple is the scalar multiple of the reversed
morphism. -/
theorem unop_smul_hom {X Y : Mᵒᵖ} (r : k) (f : X ⟶ Y) : (r • f).unop = r • f.unop :=
  rfl

variable {M} in
/-- The opposite of a linear functor is linear. -/
theorem op_linear {N : Type u₂} [Category.{v} N] [Preadditive N] [Linear k N] (F : M ⥤ N)
    [F.Additive] [F.Linear k] : F.op.Linear k :=
  ⟨fun f r => Quiver.Hom.unop_inj (F.map_smul r f.unop)⟩

end Linear

section Simple

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- In an abelian category a simple object is simple in the opposite category: a nonzero
epimorphism out of a simple object is an isomorphism. -/
theorem simple_op_of_simple (X : C) [Simple X] : Simple (op X) :=
  ⟨fun {Z} f _ => by
    refine ⟨fun hf h0 => id_nonzero X ?_, fun hf => ?_⟩
    · have h1 : 𝟙 (op X) = 0 :=
        calc 𝟙 (op X) = inv f ≫ f := (IsIso.inv_hom_id f).symm
          _ = inv f ≫ 0 := congrArg (inv f ≫ ·) h0
          _ = 0 := comp_zero
      exact Quiver.Hom.op_inj h1
    · have h1 : f.unop ≠ 0 := fun h => hf (Quiver.Hom.unop_inj h)
      have := isIso_of_epi_of_nonzero h1
      exact (isIso_unop_iff f).1 this⟩

/-- In an abelian category the object underlying a simple object of the opposite category
is simple. -/
theorem simple_unop_of_simple (X : Cᵒᵖ) [Simple X] : Simple (unop X) :=
  simple_of_cosimple (unop X) fun {Z} f _ => by
    have h := Simple.mono_isIso_iff_nonzero (X := X) f.op
    rw [isIso_op_iff] at h
    exact h.trans ⟨fun h0 h1 => h0 (by rw [h1]; rfl), fun h0 h1 => h0 (Quiver.Hom.op_inj h1)⟩

/-- In an abelian category an object of finite length has finite length in the opposite
category: a Jordan–Hölder series read backwards. -/
theorem HasFiniteLength.op {X : C} (h : HasFiniteLength X) : HasFiniteLength (op X) := by
  induction h with
  | zero X hX => exact HasFiniteLength.zero _ hX.op
  | @step X Y Z i p w hi hp hX hZ ih =>
    have hpepi : Epi p := epi_of_isColimit_cofork hp.some
    have hS : (ShortComplex.mk i p w).ShortExact :=
      { exact := ShortComplex.exact_of_g_is_cokernel _ hp.some }
    have hZ' : Simple (ShortComplex.mk i p w).op.X₁ := simple_op_of_simple Z
    exact (hasFiniteLength_iff_of_shortExact hS.op).2 ⟨HasFiniteLength.of_simple _, ih⟩

end Simple

section Finite

variable (k : Type v) [Field k] (M : Type u) [Category.{v} M] [Preadditive M] [Linear k M]

attribute [local instance] opLinear

/-- The opposite of a finite linear abelian category is a finite linear abelian
category. -/
theorem IsFiniteAbelian.op [IsFiniteAbelian k M] : IsFiniteAbelian k Mᵒᵖ := by
  have hinj : EnoughInjectives M := IsFiniteAbelian.enoughInjectives k M
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := M)
  subst ha
  obtain ⟨n, S, hS, hall⟩ := IsFiniteAbelian.finite_simples (k := k) (C := M)
  exact
    { abelian := ⟨inferInstance, rfl⟩
      finite_hom := fun X Y =>
        have := IsLocallyFinite.finite_hom (k := k) (unop Y) (unop X)
        Module.Finite.equiv (Equiv.linearEquiv k (opEquiv X Y)).symm
      hasFiniteLength := fun X => (IsLocallyFinite.hasFiniteLength (k := k) (unop X)).op
      enoughProjectives := inferInstance
      finite_simples := ⟨n, fun i => Opposite.op (S i), fun i => simple_op_of_simple (S i),
        fun X hX => by
          have := simple_unop_of_simple X
          obtain ⟨i, ⟨e⟩⟩ := hall (unop X) this
          exact ⟨i, ⟨e.op.symm⟩⟩⟩ }

variable {k M}

/-- The dual adjoint functor theorem for finite linear abelian categories: an additive,
`k`-linear functor that preserves finite limits, from a finite linear abelian category to
a linear category with finite limits and finite-dimensional morphism spaces, has a left
adjoint. -/
theorem IsFiniteAbelian.isRightAdjoint_of_preservesFiniteLimits [IsFiniteAbelian k M]
    {N : Type u₂} [Category.{v} N] [Preadditive N] [Linear k N] [HasFiniteLimits N]
    (F : M ⥤ N) [F.Additive] [F.Linear k] [PreservesFiniteLimits F]
    (hN : ∀ X Y : N, Module.Finite k (X ⟶ Y)) : F.IsRightAdjoint := by
  have := IsFiniteAbelian.op k M
  have := op_linear k F
  have hN' : ∀ X Y : Nᵒᵖ, Module.Finite k (X ⟶ Y) := fun X Y =>
    have := hN (unop Y) (unop X)
    Module.Finite.equiv (Equiv.linearEquiv k (opEquiv X Y)).symm
  have := preservesFiniteColimits_op F
  have h : F.op.IsLeftAdjoint :=
    IsFiniteAbelian.isLeftAdjoint_of_preservesFiniteColimits F.op hN'
  exact ⟨_, ⟨(Adjunction.ofIsLeftAdjoint F.op).unop⟩⟩

end Finite

end TensorCat
