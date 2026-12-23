/-
The laws of the twist of spin structures by the classes of the first cohomology group mod 2.
-/
import Canon.Skein.TwistedCharacter

/-!
# The twist of spin structures is an action

`Surface.SpinStructureB.twist α ξ` multiplies the monodromy of the spin structure `ξ` along a
loop of nonzero tangent vectors by the value of the class `α` on the loop of the foot points.
The trivial class twists nothing, and the twist by a product is the iterated twist.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Surface.SpinStructureB

open Manifold Manifold.PuncturedTangentBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I 1 S] [ConnectedSpace S] {v₀ : PuncturedTangentBundle I S}

/-- The monodromy of the twisted spin structure along a loop `g` of nonzero tangent vectors is
that of the spin structure times the value of the class on the loop of the foot points. -/
theorem twist_apply (α : FundamentalGroup S (proj v₀) →* ℤˣ) (ξ : SpinStructureB I S v₀)
    (g : FundamentalGroup (PuncturedTangentBundle I S) v₀) :
    (ξ.twist α).1 g = ξ.1 g * α (FundamentalGroup.map proj v₀ g) :=
  rfl

/-- The trivial class twists nothing. -/
theorem twist_one (ξ : SpinStructureB I S v₀) : ξ.twist 1 = ξ :=
  SpinStructureB.ext (MonoidHom.ext fun g => by
    rw [twist_apply, MonoidHom.one_apply, mul_one])

/-- The twist by a product of classes is the iterated twist. -/
theorem twist_mul (α β : FundamentalGroup S (proj v₀) →* ℤˣ) (ξ : SpinStructureB I S v₀) :
    ξ.twist (α * β) = (ξ.twist β).twist α :=
  SpinStructureB.ext (MonoidHom.ext fun g => by
    rw [twist_apply, twist_apply, twist_apply, MonoidHom.mul_apply, mul_assoc, mul_comm (α _)])

end Surface.SpinStructureB
