import Canon.Other.Proofs.TQFT.FiniteGauge.PartitionFunction

/-!
# The mass of a class of bundles
-/

universe u v

namespace Canon.FiniteGauge

variable {G : Type u} [Group G] {X : Type v} [TopologicalSpace X]

/-- The mass is read off from any member of the class. -/
theorem mass_isoClass (P : PrincipalBundle G X) : P.isoClass.mass = ((Nat.card P.Aut : ℚ))⁻¹ :=
  rfl

end Canon.FiniteGauge
