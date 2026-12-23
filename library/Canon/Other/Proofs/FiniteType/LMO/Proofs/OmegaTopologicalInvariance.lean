import Canon.Other.Proofs.FiniteType.HomologySphere.Filtration
import Canon.Other.Proofs.FiniteType.LMO.Invariant
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.OmegaTopologicalInvariance

/-!
# `Ω_n` is a topological invariant of the surgered manifold: proof
-/

noncomputable section

open scoped Manifold

namespace Canon

open FiniteType

/-- For positive `n`, `Ω_n` is defined on all oriented framed links and takes one value on those
presenting orientation-preservingly homeomorphic manifolds.

Route: the proof of Le, Murakami and Ohtsuki. Their Lemma 3.6, that the classes of the unknots
with framing `±1` are invertible, is `LMO.IsIotaValue.isUnit`, so every link has a value
(`LMO.exists_isOmega`). Their Proposition 3.5 (1), independence of the orientation, is
`LMO.IsIotaValue.reverseComponents`, with `LMO.IsOmega.of_isIsotopicUnoriented`. Proposition
3.5 (2), invariance under the second Kirby move, is `LMO.IsIotaValue.of_isBandSlide`, whose
algebraic core, their Proposition 3.3, is `LMO.iotaSeries_glue_slide`
(`LMO.sum_blockTerm_sub_mem_pairingNull`). The first move is cancelled by the change of the
indices of inertia (`LMO.isOmega_iff_of_isUnitCircleAdded`). Kirby's theorem, tacit in their
proof, is
`SpatialFramedLink.IsSurgeryPresentation.areOrientedHomeomorphic_iff_isKirbyEquivalent`.
Departures: the slide is read on a closed braid and the
closure of its cable with a letter on top (`SpatialFramedLink.IsBandSlide.exists_closedBraids`)
instead of on the diagram of a tangle; the vanishing that Proposition 3.3 needs is shown for
the pairing with legged graphs instead of in a quotient of the chord diagrams; and the constant
term in Lemma 3.6 is computed from the framing number (`LMO.isUnit_iotaSeries`) instead of by
the comultiplication. -/
theorem lmo_omega_topological_invariant_proved (n : ℕ) (hn : 0 < n) :
    (∀ L : SpatialFramedLink, ∃ x, LMO.IsOmega n L x) ∧
      ∀ (L L' : SpatialFramedLink) (M M' : ClosedOrientedManifold 3),
        L.IsSurgeryPresentation M.orientation → L'.IsSurgeryPresentation M'.orientation →
          AreOrientedHomeomorphic M.orientation M'.orientation →
            ∀ x x', LMO.IsOmega n L x → LMO.IsOmega n L' x' → x = x' :=
  have _ := hn
  LMO.omega_topological_invariant n

end Canon

end
