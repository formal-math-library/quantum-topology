/-
Diagrams of Kirby tangles that present one cobordism have equivalent front boundaries.
-/
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.RelativeKirby.PresentationMoves
import Canon.Lemmas.FiniteTypeFoundations.CobordismClasses
import Canon.Lemmas.StatementNotions.RelativeCobordism.Proofs.Evident
import Canon.Lemmas.StatementNotions.RelativeCobordism.Proofs.ReadMoves
import Canon.Lemmas.StatementNotions.RelativeCobordism.Proofs.Surgery

/-!
# Presented cobordisms determine the diagram

Two diagrams of Kirby tangles that present one class of relative cobordisms are front boundary
equivalent.

Route: after an exchange of meridians and parallels at the top, the tangles that the diagrams draw
are surgery presentations of one cobordism, so the moves of framed tangles join them; the moves keep
the reading as a class of Kirby diagrams.

## Main results

* `StatementNotions.PresentsCobordism.frontBoundaryEquiv`.
-/

open Set FiniteTypeFoundations Kirby Kirby.KirbyTangleCat
open StatementNotions.KirbyReading

namespace StatementNotions

/-- Some exchange of meridians and parallels at the top makes each tangle present what is dug from
it. -/
theorem exists_presents_reparametrise (t : ℕ) :
    ∃ (H : standardSurface t ≃ₜ standardSurface t)
      (hH : ∀ x : standardSurface t, max |(x : Space) 0| |(x : Space) 1| = 1 → H x = x),
      ∀ {s : ℕ} {B : BottomTopTangle t s} {M : Cobordism t s}, IsDugFrom M B →
        B.Presents (M.reparametrise H hH) := by
  obtain ⟨H, hH, hbase, hloops⟩ := exists_handleSwap t
  refine ⟨H, fun x hx => hH x (apply_two_eq_zero_of_rim x.2 hx) hx, fun h => ?_⟩
  obtain ⟨j, hj⟩ := isDugFrom_iff.1 h
  exact hj.presents_reparametrise _ hbase hloops

/-- Reparametrising the tops alike keeps the classes equal. -/
theorem mk_reparametrise_eq {s t : ℕ} {M N : Cobordism t s}
    {H : standardSurface t ≃ₜ standardSurface t}
    (hH : ∀ x : standardSurface t, max |(x : Space) 0| |(x : Space) 1| = 1 → H x = x)
    (h : CobordismClass.mk M = CobordismClass.mk N) :
    CobordismClass.mk (M.reparametrise H hH) = CobordismClass.mk (N.reparametrise H hH) := by
  obtain ⟨F, hF, -⟩ := Cobordism.equivalent_of_mk_eq h
  exact Quot.sound (Cobordism.equivalent_of_homeomorph F fun p => hF _)

/-- **The presented cobordism determines the diagram** up to front boundary equivalence. -/
theorem PresentsCobordism.frontBoundaryEquiv {s t : ℕ} {D E : KirbyDiagram (2 * s) (2 * t)}
    {x : CobordismClass t s} (hD : PresentsCobordism D x) (hE : PresentsCobordism E x) :
    KirbyDiagram.FrontBoundaryEquiv D E := by
  obtain ⟨v, w, F, hF, k, S, B, M, hS, hB, hM, rfl⟩ := presentsCobordism_iff.1 hD
  obtain ⟨v', w', F', hF', k', S', B', M', hS', hB', hM', e⟩ := presentsCobordism_iff.1 hE
  obtain ⟨H, hH, hp⟩ := exists_presents_reparametrise t
  obtain ⟨S₀, hr, hw, hh, hS₀⟩ := RelativeKirby.exists_rescaled hB
  obtain ⟨S₀', hr', hw', hh', hS₀'⟩ := RelativeKirby.exists_rescaled hB'
  have h := RelativeKirby.eqvGen_tangleMove_of_presents
    (Cobordism.equivalent_of_mk_eq (mk_reparametrise_eq hH e.symm)) (hp hM) (hp hM') hS₀ hS₀'
    hw hh hw' hh'
  obtain ⟨a, ha, hra⟩ := exists_isReadAs_of_draws hF hS
  obtain ⟨b, hb, hrb⟩ := exists_isReadAs_of_draws hF' hS'
  exact (frontBoundaryRel_homMk D E).1 (frontBoundaryRel_trans (frontBoundaryRel_symm hra)
    (frontBoundaryRel_trans (frontBoundaryRel_of_eqvGen h
      (ha.of_freeEndIsotopic hr.isotopic.freeEndIsotopic)
      (hb.of_freeEndIsotopic hr'.isotopic.freeEndIsotopic)) hrb))

end StatementNotions
