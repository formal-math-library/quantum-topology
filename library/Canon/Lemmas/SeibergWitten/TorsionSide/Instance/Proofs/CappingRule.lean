/-
The rule of every capping from matched data and parities.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.CappingLeaves
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.CappingRule
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Proofs.PositiveFrame

/-!
# The rule of every capping

A closed piece has the empty capping, and the closed manifold of any capping has a positive frame.
So, with the solid pieces of linear fillings and the signs against the chosen outward fields,
every capping has its rule once matched data with the series of the solid tori exist for the
pieces with ends and the parities of glued fields are those of the capping.  Such data exist
once the signs on the data of solid tori are those of the fillings.

## Main results

* `SeibergWitten.TorsionSide.Comparison.Capping.mapSeries_incl_eq_of_data_of_parity`:
  the rule of every capping.
* `SeibergWitten.TorsionSide.Comparison.Capping.mapSeries_incl_eq_of_capSigns_of_parity`: the same
  from the signs on solid tori and the parity of glued fields.
-/

open scoped Manifold ContDiff
open Set Filter Module Manifold MeasureTheory GroupRing AddMonoidAlgebra

noncomputable section

namespace SeibergWitten.TorsionSide.Comparison.Capping

open Cylinder

variable {fillSign : ∀ {E M : TorusManifold}, TorusFilling E M → ℤˣ → Prop}
  {glueSign : ∀ {E₁ E₂ M : TorusManifold}, TorusGluing E₁ E₂ M → ℤˣ → Prop}
  {E : (ofDegree fillSign glueSign).Piece} (c : Capping E)

/-- **The rule of every capping**, from matched data on the cut and the parities of glued
fields. -/
theorem mapSeries_incl_eq_of_data_of_parity
    (hlin : ∀ {E M : TorusManifold} (f : TorusFilling E M) (σ : ℤˣ), fillSign f σ → f.IsLinear)
    (hfin : ∀ (P : (ofDegree fillSign glueSign).Piece) (d : P.manifold.Data P.manifold.basisH)
      (k : ℝ),
      {z : d.Zero | P.manifold.basisH.constr ℤ d.periods (d.relClass P.base.1 z) ≤ k}.Finite)
    {β : c.closed.manifold.H →+ ℤ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hβ : E.manifold.IsAdmissible (β.comp c.incl))
    (d₀ : E.manifold.Data E.manifold.basisH)
    (dM : c.closed.manifold.Data c.closed.manifold.basisH)
    (hd₀ : d₀.periods = r₀ • intClass E.manifold.basisH (β.comp c.incl))
    (hdM : dM.periods = r₀ • intClass c.closed.manifold.basisH β)
    [CompactSpace c.closed.manifold.carrier]
    (hleaves : E.manifold.numEnds ≠ 0 → c.HasRuleLeaves (linearTorus hlin) β r₀ d₀
      (c.closed.manifold.closedParity
        (TorusManifold.exists_outwardField_bound_le dM.isFrame (-1)).choose.toFun)) :
    mapSeries c.incl (mapSeries (d₀.relClass E.base.1) fun z => d₀.chosenSign z) =
      seriesAction c.factor
        (mapSeries (dM.relClass c.closed.base.1) fun z => dM.chosenSign z) := by
  by_cases hE : E.manifold.numEnds = 0
  · obtain ⟨ε, hε⟩ := TorusManifold.exists_chosenSign_mk_eq hE
    exact c.mapSeries_incl_eq_of_numEnds_eq_zero hE hr₀ hβ.1 (fun _ d z => d.chosenSign z) d₀ dM
      hd₀ hdM fun d p cM hc => hε d p cM hc
  · obtain ⟨f, hf, hpos⟩ := c.closed.manifold.exists_positiveFrame
    refine c.mapSeries_incl_eq_of_hasRuleLeaves (linearTorus hlin) hf hpos
      (c.numSeams_cut_pos (linearTorus hlin) hE) hr₀ hdM
      (fun j => isCentre_torusCore_fillingTorus hlin c j) (fun a d k => ?_)
      (fun p cM hc => dM.chosenSign_mk_eq c.numEnds_closed
        (TorusManifold.exists_outwardField_bound_le dM.isFrame (-1)) p cM hc) (hleaves hE)
    rcases a with _ | j
    · exact hfin E d k
    · exact hfin ⟨c.torus (linearTorus hlin) j, ⟨c.torusCore (linearTorus hlin) j,
        c.connectedSpace_torus (linearTorus hlin) j, isCentre_torusCore_fillingTorus hlin c j⟩⟩
        d k

/-- **The rule of every capping from signs on solid tori and parities**: the signs `τ` of the
monopoles on solid tori and the factors `g` of the parities of glued fields make the signs of the
fillings. -/
theorem mapSeries_incl_eq_of_capSigns_of_parity
    (hlin : ∀ {E M : TorusManifold} (f : TorusFilling E M) (σ : ℤˣ), fillSign f σ → f.IsLinear)
    (hfin : ∀ (P : (ofDegree fillSign glueSign).Piece) (d : P.manifold.Data P.manifold.basisH)
      (k : ℝ),
      {z : d.Zero | P.manifold.basisH.constr ℤ d.periods (d.relClass P.base.1 z) ≤ k}.Finite)
    (g τ : ∀ {E M : (ofDegree fillSign glueSign).Piece},
      (ofDegree fillSign glueSign).Fill E M → ℤˣ)
    (hgτ : ∀ {E M : (ofDegree fillSign glueSign).Piece}
      (f : (ofDegree fillSign glueSign).Fill E M), g f * τ f = f.sign)
    (hcap : HasCapSigns (fun _ d z => d.chosenSign z) τ)
    {β : c.closed.manifold.H →+ ℤ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hβ : E.manifold.IsAdmissible (β.comp c.incl))
    (d₀ : E.manifold.Data E.manifold.basisH)
    (dM : c.closed.manifold.Data c.closed.manifold.basisH)
    (hd₀ : d₀.periods = r₀ • intClass E.manifold.basisH (β.comp c.incl))
    (hdM : dM.periods = r₀ • intClass c.closed.manifold.basisH β)
    [CompactSpace c.closed.manifold.carrier]
    (hparity : ∀ (d : ∀ a, (TorusManifold.headed E.manifold (c.torus (linearTorus hlin)) a).Data
        (TorusManifold.headed E.manifold (c.torus (linearTorus hlin)) a).basisH) (r : ℝ),
      (c.cut (linearTorus hlin)).IsMatched d r →
      ∀ (N : (c.cut (linearTorus hlin)).Neck d) (X : c.closed.manifold.Field),
        (ContMDiff (𝓡 3) (𝓡 3).tangent ∞
          fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) c.closed.manifold.carrier)) →
        (∀ x, X x ≠ 0) →
        (∀ a z, direction N.isFrame X ((c.cut (linearTorus hlin)).pushed d a z) =
          direction (N.isFrame_piece a) ((d a).turnedField
            (TorusManifold.exists_outwardField_bound_le (d a).isFrame (-1)).choose) z) →
        (∀ x ∈ (c.cut (linearTorus hlin)).seamMiddle d,
          direction N.isFrame X x = direction N.isFrame N.field x) →
        c.closed.manifold.closedParity X = c.closed.manifold.closedParity
          (TorusManifold.exists_outwardField_bound_le dM.isFrame (-1)).choose.toFun *
          ∏ j, c.torusSign g j) :
    mapSeries c.incl (mapSeries (d₀.relClass E.base.1) fun z => d₀.chosenSign z) =
      seriesAction c.factor
        (mapSeries (dM.relClass c.closed.base.1) fun z => dM.chosenSign z) := by
  refine c.mapSeries_incl_eq_of_data_of_parity hlin hfin hr₀ hβ d₀ dM hd₀ hdM fun _ => ?_
  choose e he ho using fun a =>
    (TorusManifold.headed E.manifold (c.torus (linearTorus hlin)) a).exists_positiveFrame
  obtain ⟨d, h0, hp, hm, hτ⟩ := c.exists_matched_data_series hlin @hcap d₀ hd₀ he ho
  refine ⟨_, d, fun j => c.torusSign τ j, h0, hp, hm, hτ, fun N X h1 h2 h3 h4 => ?_⟩
  rw [hparity d _ hm N X h1 h2 h3 h4, ← mul_assoc, Int.units_mul_self, one_mul,
    prod_torusSign g τ hgτ c]

end SeibergWitten.TorsionSide.Comparison.Capping

end
