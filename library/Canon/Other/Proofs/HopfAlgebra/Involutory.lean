import Canon.Other.Proofs.HopfAlgebra.Dual

/-!
# Involutory Hopf algebras

A Hopf algebra is involutory when its antipode squares to the identity. The property passes to the
dual Hopf algebra.
-/

namespace Canon

universe u v

/-- A Hopf algebra is involutory if its antipode squares to the identity.

-/
class IsInvolutoryHopf (k : Type u) (A : Type v) [CommSemiring k] [Semiring A]
    [HopfAlgebra k A] : Prop where
  /-- The antipode is an involution. -/
  antipode_antipode : ∀ a : A, HopfAlgebra.antipode k (HopfAlgebra.antipode k a) = a

instance DualHopf.isInvolutoryHopf {R : Type u} {A : Type v} [CommRing R] [Ring A]
    [HopfAlgebra R A] [Module.Finite R A] [Module.Free R A] [IsInvolutoryHopf R A] :
    IsInvolutoryHopf R (DualHopf R A) where
  antipode_antipode f := DualHopf.toDual_ext fun a => by
    rw [DualHopf.toDual_antipode, DualHopf.toDual_antipode,
      IsInvolutoryHopf.antipode_antipode]

end Canon
