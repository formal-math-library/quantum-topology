import Canon.Lemmas.StatementNotions.WebsterWilliamson.OpenLocalisation
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.ClosedComplement

/-!
# The restriction of sheaves to a closed complement is exact

Let `L` be the restriction of sheaves to an open part. Then the restriction of a sheaf to the closed
complement is its quotient by the extension by zero from the open part. So this restriction is exact.

## Main results

* `StatementNotions.WebsterWilliamson.preservesFiniteLimits_leftAdjoint_kernel`: it is left exact.
-/

open CategoryTheory Limits WebsterWilliamson

namespace StatementNotions.WebsterWilliamson

/-- The restriction of sheaves to the closed complement of an open part is exact. -/
instance preservesFiniteLimits_leftAdjoint_kernel {A B : Type*} [Category* A] [Category* B]
    [Abelian A] [Abelian B] (L : A ⥤ B) [L.Additive] [L.IsLeftAdjoint] [L.IsRightAdjoint]
    [PreservesFiniteLimits L] [PreservesFiniteColimits L]
    [∀ X, Mono ((Adjunction.ofIsRightAdjoint L).counit.app X)]
    [IsIso (Adjunction.ofIsLeftAdjoint L).counit] :
    PreservesFiniteLimits L.kernel.ι.leftAdjoint := by
  have := (Adjunction.ofIsRightAdjoint L).left_adjoint_additive
  have := (exact_cokernel_counit (.ofIsRightAdjoint L) (.ofIsLeftAdjoint L)).1
  let e : L.kernel.ι.leftAdjoint ⋙ L.kernel.ι ≅ cokernel (Adjunction.ofIsRightAdjoint L).counit :=
    Functor.isoWhiskerRight ((Adjunction.ofIsRightAdjoint L.kernel.ι).leftAdjointUniq
      (complementAdjunction (.ofIsRightAdjoint L))) L.kernel.ι
  have := preservesFiniteLimits_of_natIso e.symm
  exact preservesFiniteLimits_of_reflects_of_preserves _ L.kernel.ι

instance {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B] (L : A ⥤ B)
    [L.Additive] [L.IsRightAdjoint] [PreservesFiniteLimits L] [PreservesFiniteColimits L] :
    PreservesFiniteColimits L.kernel.ι.leftAdjoint :=
  have := (Adjunction.ofIsRightAdjoint L.kernel.ι).leftAdjoint_preservesColimits
  inferInstance

end StatementNotions.WebsterWilliamson
