/-
The rule of every gluing followed by a capping for fillings and gluings with the signs of closings.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Proofs.CappingFilling
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Proofs.GlueRule

/-!
# The rule of a gluing followed by a capping

For fillings and gluings with the signs of closings, fields glued from turned fields have the
parity of the closed manifold times the signs of the gluings of solid tori and that of the first
gluing, and the monopoles on the solid tori of fillings have their signs.  So every gluing
followed by a capping has its rule.

## Main results

* `SeibergWitten.TorsionSide.Comparison.Capping.exists_glue_data_rule_chosenSign`: the rule.
-/

open scoped Manifold ContDiff
open Set Filter Module Manifold MeasureTheory GroupRing AddMonoidAlgebra

noncomputable section

namespace SeibergWitten.TorsionSide.Comparison.Capping

open Cylinder

/-- The comparison with the signs of closings. -/
private abbrev K₀ : Comparison :=
  Comparison.ofDegree (fun {_ _} f σ => TorusFilling.HasSign f σ)
    (fun {_ _ _} f σ => TorusGluing.HasSign f σ)

/-- **The rule of every gluing followed by a capping** for fillings and gluings with the signs of
closings. -/
theorem exists_glue_data_rule_chosenSign
    {E₁ E₂ M : (K₀).Piece} (f : (K₀).Glue E₁ E₂ M) (c : Capping M)
    (β : c.closed.manifold.H →+ ℤ) (dM : c.closed.manifold.Data c.closed.manifold.basisH)
    (h₁ : E₁.manifold.IsAdmissible ((β.comp c.incl).comp f.gluing.inclH₁))
    (h₂ : E₂.manifold.IsAdmissible ((β.comp c.incl).comp f.gluing.inclH₂))
    (hdM : dM.periods = intClass c.closed.manifold.basisH β) :
    ∃ (d₁ : E₁.manifold.Data E₁.manifold.basisH) (d₂ : E₂.manifold.Data E₂.manifold.basisH),
      d₁.periods = intClass E₁.manifold.basisH ((β.comp c.incl).comp f.gluing.inclH₁) ∧
      d₂.periods = intClass E₂.manifold.basisH ((β.comp c.incl).comp f.gluing.inclH₂) ∧
      mapSeries c.incl (seriesAction (single f.shift (f.sign : ℤ))
        (mapSeries (f.gluing.inclH₁.coprod f.gluing.inclH₂)
          (prodSeries (mapSeries (d₁.relClass E₁.base.1) fun z => d₁.chosenSign z)
            (mapSeries (d₂.relClass E₂.base.1) fun z => d₂.chosenSign z)))) =
        seriesAction c.factor
          (mapSeries (dM.relClass c.closed.base.1) fun z => dM.chosenSign z) := by
  have : CompactSpace c.closed.manifold.carrier :=
    c.closed.manifold.compactSpace_of_numEnds_eq_zero c.numEnds_closed
  obtain ⟨g, hg, hcap⟩ := exists_solidTorus_signs
    (glueSign := fun {_ _ _} f σ => TorusGluing.HasSign f σ)
  refine c.exists_glue_data_rule (fun {_ _} _ _ h => h.isLinear) (fun {_ _ _} _ _ h => h.isLinear) f
    (fun P d k => haveI := P.base.2.1; d.finite_relClass_le P.base.1 k)
    g (fun f => g f * f.sign) (fun f => by rw [← mul_assoc, Int.units_mul_self, one_mul]) hcap
    dM h₁ h₂ hdM fun d hm N X hX hX0 hXp => ?_
  exact closedParity_eq_prod_glueCut (linearTorus fun {_ _} _ _ h => h.isLinear) g hg f c
    (fun a => TorusManifold.exists_outwardField_bound_le (d a).isFrame (-1))
    (TorusManifold.exists_outwardField_bound_le dM.isFrame (-1)) N hm hX hX0 hXp

end SeibergWitten.TorsionSide.Comparison.Capping

end
