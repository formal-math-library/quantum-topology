import Canon.Other.Proofs.Lemmas.Manifold.HakenRigidity.Assembly
import Canon.Other.Proofs.Lemmas.Manifold.HakenRigidity.CutIso
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.OfDiscsRetreat
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.Termination

/-!
# Homeomorphisms of closed Haken manifolds with given action on the fundamental group

Every isomorphism of the fundamental groups of closed Haken manifolds is induced by a homeomorphism,
up to the path that carries the base point: cut sides are peripherally rigid as hierarchies
terminate, and the isomorphism gives corresponding cuts.

## Main results

* `Canon.exists_homeomorph_inducing_of_isHaken_closed`
-/

noncomputable section

open Set

namespace Canon

/-- An isomorphism of fundamental groups of closed Haken manifolds is induced by a homeomorphism. -/
theorem exists_homeomorph_inducing_of_isHaken_closed {M N : Type*} [TopologicalSpace M]
    [TopologicalSpace N] (hM : IsHaken M) (hN : IsHaken N) (hM₀ : manifoldBoundary 3 M = ∅)
    (hN₀ : manifoldBoundary 3 N = ∅) {x : M} {y : N}
    (e : FundamentalGroup M x ≃* FundamentalGroup N y) :
    ∃ h : M ≃ₜ N, InducesOnFundamentalGroup (h : C(M, N)) e.toMonoidHom :=
  exists_homeomorph_inducing_of_cuts
    (fun M N _ _ hB _ hk hne hb hr => Chartwise.isPeripherallyRigid_of_chains M.orientation
      N.orientation (Chartwise.not_forall_isStageChain_univ hB) hk hb (subset_univ _) hr hne)
    (fun M N a b c _ => exists_cutIso M N a b c) hM hN hM₀ hN₀ e

end Canon

end
