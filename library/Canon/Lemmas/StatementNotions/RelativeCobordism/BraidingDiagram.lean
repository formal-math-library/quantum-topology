/-
The diagrams of the braiding of 2-handlebodies present the exchange of handles.
-/
import Canon.Lemmas.FurtherTheory.CobordismBraiding.Crossing
import Canon.Lemmas.FurtherTheory.CobordismBraiding.Diagram
import Canon.Lemmas.FurtherTheory.CobordismBraiding.Sweep
import Canon.Lemmas.StatementNotions.RelativeCobordism.IdentityDiagram

/-!
# What the diagrams of the braiding present

The crossing of two bundles of pairs of ends, put under an identity diagram, presents the exchange
of handles: the cobordism got from the identity by sliding a first row of handles in front of a
second one.

Route: the identity diagram presents the identity cobordism.  A crossing put under a diagram
exchanges the handles of what is dug.

## Main results

* `StatementNotions.exists_presentsCobordism_braiding`
-/

open CategoryTheory MonoidalCategory TangleB FiniteTypeFoundations Kirby Kirby.KirbyTangleCat
open FurtherTheory

namespace StatementNotions

/-- **A diagram of the braiding of 2-handlebodies presents the braiding of relative cobordisms**: it
presents what is got from the identity cobordism by sliding the first `s` handles of the bottom
surface in front of the last `t`. -/
theorem exists_presentsCobordism_braiding (s t : ℕ) :
    ∃ (E : KirbyDiagram (2 * (s + t)) (2 * (t + s))) (x : CobordismClass (t + s) (s + t)),
      homMk E = HandlebodyCat.tangle (β_ (HandlebodyCat.mk s) (HandlebodyCat.mk t)).hom ∧
        PresentsCobordism E x ∧ IsCobordismBraiding s t x := by
  obtain ⟨φ, N, H, K, hφ, hb, ht, hs, kt, ks, kb⟩ := exists_crossedProduct s t
  obtain ⟨v, w, F, hDF, hF⟩ := presentsCobordism_iff.1 (presentsCobordism_idDiagram (t + s))
  have hv : v = FT.of (List.replicate t [true, false]).flatten ⊗
      FT.of (List.replicate s [true, false]).flatten := by
    refine hF.signs_eq.1.trans ?_
    rw [List.replicate_add, List.flatten_append]
    rfl
  subst hv
  obtain ⟨E, hE, hEF⟩ :=
    FrontBoundary.exists_drawsClass_braidClass_comp (by simp [mul_comm]) (by simp [mul_comm]) hDF
  exact ⟨E, _, hE.trans (idClass_comp_braidClass s t).symm,
    presentsCobordism_iff.2 ⟨_, _, _, hEF, dugClass_braiding_comp rfl rfl hF hφ kt ks kb⟩,
    N, H, hb, ht, hs, rfl⟩

end StatementNotions
