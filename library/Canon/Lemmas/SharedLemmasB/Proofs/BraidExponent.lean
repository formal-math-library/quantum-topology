import Canon.Braid.ExponentSum
import Canon.Bridge.Proofs.Braid.Group

/-!
# The exponent sum under the isomorphism of the braid groups

The library has a second presentation of the braid group inside its proofs, isomorphic to the
first one by `Bridge.Braid.groupEquiv`. The exponent sum of the one is that of the other.
-/

open Braid

namespace SharedLemmasB

/-- The isomorphism of the two braid groups keeps the exponent sum. -/
theorem exponentSum_groupEquiv (n : ℕ) (β : BraidGroup n) :
    Canon.BraidGroup.exponentSum (Bridge.Braid.groupEquiv n β) = BraidGroup.exponentSum n β :=
  DFunLike.congr_fun (BraidGroup.hom_ext
    (φ := Canon.BraidGroup.exponentSum.comp (Bridge.Braid.groupEquiv n).toMonoidHom)
    (ψ := BraidGroup.exponentSum n) fun i => by
      rw [MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe,
        Bridge.Braid.groupEquiv_σ, Canon.BraidGroup.exponentSum_σ, BraidGroup.exponentSum,
        BraidGroup.lift_σ]) β

end SharedLemmasB
