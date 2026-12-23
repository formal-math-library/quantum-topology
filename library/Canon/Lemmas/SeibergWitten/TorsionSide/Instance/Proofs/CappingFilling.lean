/-
The rule of every capping for fillings with the signs of closings.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Finite
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Proofs.CappingRule
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Proofs.ParityExcision
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Signs.GluingSigns
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Signs.Proofs.CappingParity
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Signs.Proofs.FillingCoreSign

/-!
# The rule of every capping

For fillings with the signs of closings the gluing of a solid torus has a sign `g`, fields glued
from turned fields have the parity of the closed manifold times these signs, and the monopoles on
the solid torus of a filling of sign `s` have, against the chosen field, minus `g * s` times the
sign of the turn about the core.  So every capping has its rule.

## Main results

* `SeibergWitten.TorsionSide.Comparison.exists_solidTorus_signs`: the signs of the gluings of
  solid tori and those of their monopoles.
* `SeibergWitten.TorsionSide.Comparison.Capping.mapSeries_incl_eq_chosenSign`: the rule.
-/

open scoped Manifold ContDiff
open Set Filter Module Manifold MeasureTheory GroupRing AddMonoidAlgebra

noncomputable section

namespace SeibergWitten.TorsionSide.Comparison

open Cylinder

variable {glueSign : ∀ {E₁ E₂ M : TorusManifold}, TorusGluing E₁ E₂ M → ℤˣ → Prop}

/-- **Signs of the gluings of solid tori**: such signs, times those of the fillings, are the signs
of the monopoles on the solid tori. -/
theorem exists_solidTorus_signs :
    ∃ g : ∀ {E M : (ofDegree (fun {_ _} f σ => TorusFilling.HasSign f σ) glueSign).Piece},
        (ofDegree (fun {_ _} f σ => TorusFilling.HasSign f σ) glueSign).Fill E M → ℤˣ,
      (∀ {E M : (ofDegree (fun {_ _} f σ => TorusFilling.HasSign f σ) glueSign).Piece}
        (f : (ofDegree (fun {_ _} f σ => TorusFilling.HasSign f σ) glueSign).Fill E M),
          (Capping.linearTorus (fun {_ _} _ _ h => h.isLinear) f).gluing.HasSign (g f)) ∧
      HasCapSigns (fun _ d z => d.chosenSign z) (fun f => g f * f.sign) := by
  have h : ∀ {E M : (ofDegree (fun {_ _} f σ => TorusFilling.HasSign f σ) glueSign).Piece}
      (f : (ofDegree (fun {_ _} f σ => TorusFilling.HasSign f σ) glueSign).Fill E M),
      ∃ g, (Capping.linearTorus (fun {_ _} _ _ h => h.isLinear) f).gluing.HasSign g := fun f =>
    (Capping.linearTorus (fun {_ _} _ _ h => h.isLinear) f).gluing.exists_hasSign
      TorusManifold.closedParity_mul_closedParity_eq
      (fun _ => f.filling.seamMap_fillingTorus f.isComparison.2.isLinear)
      (TorusManifold.exists_outwardField_le _ _) (TorusManifold.exists_outwardField_le _ _)
  exact ⟨fun f => (h f).choose, fun f => (h f).choose_spec,
    hasCapSigns_chosenSign (fun f => (h f).choose) fun f => (h f).choose_spec⟩

namespace Capping

/-- **The rule of every capping** for fillings with the signs of closings. -/
theorem mapSeries_incl_eq_chosenSign
    {E : (ofDegree (fun {_ _} f σ => TorusFilling.HasSign f σ) glueSign).Piece} (c : Capping E)
    (β : c.closed.manifold.H →+ ℤ) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hβ : E.manifold.IsAdmissible (β.comp c.incl))
    (d₀ : E.manifold.Data E.manifold.basisH)
    (dM : c.closed.manifold.Data c.closed.manifold.basisH)
    (hd₀ : d₀.periods = r₀ • intClass E.manifold.basisH (β.comp c.incl))
    (hdM : dM.periods = r₀ • intClass c.closed.manifold.basisH β) :
    mapSeries c.incl (mapSeries (d₀.relClass E.base.1) fun z => d₀.chosenSign z) =
      seriesAction c.factor
        (mapSeries (dM.relClass c.closed.base.1) fun z => dM.chosenSign z) := by
  have : CompactSpace c.closed.manifold.carrier :=
    c.closed.manifold.compactSpace_of_numEnds_eq_zero c.numEnds_closed
  obtain ⟨g, hg, hcap⟩ := exists_solidTorus_signs (glueSign := glueSign)
  refine c.mapSeries_incl_eq_of_capSigns_of_parity (fun {_ _} _ _ h => h.isLinear)
    (fun P d k => haveI := P.base.2.1; d.finite_relClass_le P.base.1 k)
    g (fun f => g f * f.sign)
    (fun f => by rw [← mul_assoc, Int.units_mul_self, one_mul]) hcap
    hr₀ hβ d₀ dM hd₀ hdM fun d r hm N X hX hX0 hXp _ => ?_
  exact closedParity_eq_prod_cut (linearTorus fun {_ _} _ _ h => h.isLinear) g hg c
    (fun a => TorusManifold.exists_outwardField_bound_le (d a).isFrame (-1))
    (TorusManifold.exists_outwardField_bound_le dM.isFrame (-1)) N hm hX hX0 hXp

end Capping

end SeibergWitten.TorsionSide.Comparison

end
