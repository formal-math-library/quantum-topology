import Mathlib.CategoryTheory.Abelian.Injective.Dimension

/-!
# Exact functors and injective dimension

If an exact functor takes injective objects to objects of injective dimension at most `d`, it raises
all injective dimensions by at most `d`.

## Main results

* `CategoryTheory.Functor.hasInjectiveDimensionLT_obj`
-/

open CategoryTheory Limits

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Abelian C] [EnoughInjectives C] [Category* D] [Abelian D]

/-- **Injective dimension under an exact functor** that takes injective objects to objects of
injective dimension at most `d`. -/
theorem hasInjectiveDimensionLT_obj (F : C ⥤ D) [F.PreservesZeroMorphisms] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] {d : ℕ}
    (hF : ∀ I : C, Injective I → HasInjectiveDimensionLT (F.obj I) (d + 1)) (n : ℕ) (X : C)
    [hX : HasInjectiveDimensionLT X (n + 1)] : HasInjectiveDimensionLT (F.obj X) (n + d + 1) := by
  induction n generalizing X with
  | zero =>
    exact (Nat.zero_add d).symm ▸ hF X (injective_iff_hasInjectiveDimensionLT_one.2 hX)
  | succ n ih =>
    have hS : (ShortComplex.mk _ _ (cokernel.condition (Injective.ι X))).ShortExact :=
      { exact := ShortComplex.exact_cokernel _ }
    have := (hS.hasInjectiveDimensionLT_X₃_iff n inferInstance).2 hX
    refine (Nat.succ_add n d).symm ▸ (hS.map F).hasInjectiveDimensionLT_X₁ (n + d + 1) (ih _) ?_
    have := hF (Injective.under X) inferInstance
    exact hasInjectiveDimensionLT_of_ge (F.obj (Injective.under X)) (d + 1) _ (by lia)

end CategoryTheory.Functor
