/-
The rule of every gluing followed by a capping from signs on solid tori and parities.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.CappingLeaves
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.GlueData
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.GlueRule
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Proofs.PositiveFrame

/-!
# The rule of every gluing followed by a capping

Pieces are connected, so they have positive frames, and the factors of a linear gluing and the
solid tori of the linear fillings after it have matched regular data of the pull-backs of a class,
in which the series of every solid torus is killed to the sign of its filling once the signs on
solid tori are those.  So such cappings have their rule, with the signs against the chosen fields,
once fields glued from turned fields have the parity of the signs.

## Main results

* `SeibergWitten.TorsionSide.Comparison.Capping.exists_glue_data_rule`: the rule of every gluing
  followed by a capping.
-/

open scoped Manifold ContDiff
open Set Filter Module Manifold MeasureTheory GroupRing AddMonoidAlgebra

noncomputable section

namespace SeibergWitten.TorsionSide.Comparison.Capping

open Cylinder

variable {fillSign : ∀ {E M : TorusManifold}, TorusFilling E M → ℤˣ → Prop}
  {glueSign : ∀ {E₁ E₂ M : TorusManifold}, TorusGluing E₁ E₂ M → ℤˣ → Prop}
  (hlin : ∀ {E M : TorusManifold} (f : TorusFilling E M) (σ : ℤˣ), fillSign f σ → f.IsLinear)
  (hglin : ∀ {E₁ E₂ M : TorusManifold} (f : TorusGluing E₁ E₂ M) (σ : ℤˣ),
    glueSign f σ → f.IsLinear)
  {E₁ E₂ M : (ofDegree fillSign glueSign).Piece} (f : (ofDegree fillSign glueSign).Glue E₁ E₂ M)
  (c : Capping M)

include hglin in
/-- **The rule of every gluing followed by a capping**: some data of the pull-backs on the factors
satisfy it, against the chosen fields, from signs `τ` of the monopoles on solid tori and factors
`g` of the parities of glued fields which make the signs of the fillings. -/
theorem exists_glue_data_rule
    (hfin : ∀ (P : (ofDegree fillSign glueSign).Piece) (d : P.manifold.Data P.manifold.basisH)
      (k : ℝ),
      {z : d.Zero | P.manifold.basisH.constr ℤ d.periods (d.relClass P.base.1 z) ≤ k}.Finite)
    (g τ : ∀ {E M : (ofDegree fillSign glueSign).Piece},
      (ofDegree fillSign glueSign).Fill E M → ℤˣ)
    (hgτ : ∀ {E M : (ofDegree fillSign glueSign).Piece}
      (f : (ofDegree fillSign glueSign).Fill E M), g f * τ f = f.sign)
    (hcap : HasCapSigns (fun _ d z => d.chosenSign z) τ)
    [CompactSpace c.closed.manifold.carrier] {β : c.closed.manifold.H →+ ℤ}
    (dM : c.closed.manifold.Data c.closed.manifold.basisH)
    (h₁ : E₁.manifold.IsAdmissible ((β.comp c.incl).comp f.gluing.inclH₁))
    (h₂ : E₂.manifold.IsAdmissible ((β.comp c.incl).comp f.gluing.inclH₂))
    (hdM : dM.periods = intClass c.closed.manifold.basisH β)
    (hparity : ∀ (d : ∀ a, (c.gluePiece (linearTorus hlin) E₁ E₂ a).Data
        (c.gluePiece (linearTorus hlin) E₁ E₂ a).basisH),
      (c.glueCut (linearTorus hlin) f).IsMatched d 1 →
      ∀ (N : (c.glueCut (linearTorus hlin) f).Neck d) (X : c.closed.manifold.Field),
        (ContMDiff (𝓡 3) (𝓡 3).tangent ∞
          fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) c.closed.manifold.carrier)) →
        (∀ x, X x ≠ 0) →
        (∀ a z, direction N.isFrame X ((c.glueCut (linearTorus hlin) f).pushed d a z) =
          direction (N.isFrame_piece a) ((d a).turnedField
            (TorusManifold.exists_outwardField_bound_le (d a).isFrame (-1)).choose) z) →
        c.closed.manifold.closedParity X = c.closed.manifold.closedParity
          (TorusManifold.exists_outwardField_bound_le dM.isFrame (-1)).choose.toFun *
          (∏ j, c.torusSign g j) * f.sign) :
    ∃ (d₁ : E₁.manifold.Data E₁.manifold.basisH) (d₂ : E₂.manifold.Data E₂.manifold.basisH),
      d₁.periods = intClass E₁.manifold.basisH ((β.comp c.incl).comp f.gluing.inclH₁) ∧
      d₂.periods = intClass E₂.manifold.basisH ((β.comp c.incl).comp f.gluing.inclH₂) ∧
      mapSeries c.incl (seriesAction (single f.shift (f.sign : ℤ))
        (mapSeries (f.gluing.inclH₁.coprod f.gluing.inclH₂)
          (prodSeries (mapSeries (d₁.relClass E₁.base.1) fun z => d₁.chosenSign z)
            (mapSeries (d₂.relClass E₂.base.1) fun z => d₂.chosenSign z)))) =
        seriesAction c.factor
          (mapSeries (dM.relClass c.closed.base.1) fun z => dM.chosenSign z) := by
  have : ConnectedSpace E₁.manifold.carrier := E₁.base.2.1
  have : ConnectedSpace E₂.manifold.carrier := E₂.base.2.1
  have : ConnectedSpace M.manifold.carrier := M.base.2.1
  have : ConnectedSpace c.closed.manifold.carrier := c.closed.base.2.1
  have := fun a => c.connectedSpace_gluePiece (linearTorus hlin) E₁ E₂ a
  choose e he ho using fun a => (c.gluePiece (linearTorus hlin) E₁ E₂ a).exists_positiveFrame
  obtain ⟨w, hw, hwpos⟩ := c.closed.manifold.exists_positiveFrame
  have hf : f.gluing.IsLinear := hglin f.gluing f.sign f.isComparison.2
  obtain ⟨d₁, d₂, hd₁, hd₂, hr₁, hr₂, hflip⟩ := f.gluing.exists_matched_data hf (β.comp c.incl)
    h₁ h₂ (he none) (ho none) (he (some (.inl ()))) (ho (some (.inl ())))
    E₁.manifold.basisH E₂.manifold.basisH one_pos
  obtain ⟨d, hdn, hdl, hd, h, hτ⟩ := exists_matched_glueData_series hlin f c @hcap hf d₁ d₂
    (hd₁.trans (one_smul ℝ _).symm) (hd₂.trans (one_smul ℝ _).symm) hr₁ hr₂ hflip he ho
  subst hdn hdl
  set ε := c.closed.manifold.closedParity
    (TorusManifold.exists_outwardField_bound_le dM.isFrame (-1)).choose.toFun
  refine ⟨_, _, hd₁, hd₂, c.mapSeries_glue_eq_of_signs (linearTorus hlin) f hw hwpos one_pos h hd
    dM (hdM.trans (one_smul ℝ _).symm) (fun j => isCentre_torusCore_fillingTorus hlin c j)
    (fun a z => (d a).chosenSign z) (fun a k => ?_) hτ (ε := ε)
    (σ := ε * (∏ j, c.torusSign g j) * f.sign)
    (fun p cM hc => dM.chosenSign_mk_eq c.numEnds_closed
      (TorusManifold.exists_outwardField_bound_le dM.isFrame (-1)) p cM hc) ?_
    fun N κ p v _ _ _ hp hpdir hplim hv hvU hvdir => ?_⟩
  · rcases a with _ | ⟨⟨⟩⟩ | j
    · exact hfin E₁ _ k
    · exact hfin E₂ _ k
    · exact hfin ⟨c.torus (linearTorus hlin) j, ⟨c.torusCore (linearTorus hlin) j,
        c.connectedSpace_torus (linearTorus hlin) j, isCentre_torusCore_fillingTorus hlin c j⟩⟩
        _ k
  · refine Eq.trans ?_ (prod_torusSign g τ hgτ c)
    rw [show ∀ G T : ℤˣ, ε * (ε * G * f.sign) * f.sign * T = ε * ε * (f.sign * f.sign) * (G * T)
      from fun G T => by ac_rfl, Int.units_mul_self, Int.units_mul_self, one_mul, one_mul]
  · obtain ⟨X, hX, hX0, hXp, hXm⟩ := N.exists_turnedGluedField fun a =>
      (TorusManifold.exists_outwardField_bound_le (d a).isFrame (-1)).choose
    rw [← hparity d h N X hX hX0 hXp]
    exact N.hasGluedSigns_zeroSign h one_pos p hp hpdir hplim hv hvU hvdir _ hX hX0 hXp hXm

end SeibergWitten.TorsionSide.Comparison.Capping

end
