/-
The braid system of the monopole counts on data.
-/
import Canon.Lemmas.SeibergWitten.MengTaubes.Proofs.BraidInputs
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Counts
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Finite
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Proofs.CappingFilling
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Proofs.Closings.Crossing
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Proofs.Closings.MatchingData
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Proofs.Closings.TwistGrid
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Proofs.Complete
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Proofs.DatumExists
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Proofs.GlueFilling
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Proofs.Naturality
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Proofs.ParityExcision
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Proofs.Persists
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Proofs.SolidTorusValue
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Signs.FillingSigns
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Signs.GluingSigns
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Signs.Proofs.ZeroSignChange
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Signs.SignRules

/-!
# The monopole counts on data

The monopole counts of regular data on connected pieces with centres, and their braid system.  The
signs of fillings and gluings are those of closings and that of a zero is read against the field
of the closings; closures carry their meridional closings.

## Main definitions

* `SeibergWitten.MengTaubes.OnData.comparison`: the pieces with the signs of closings, with
  `OnData.centring`, `OnData.closings` and `OnData.decoration`.
* `SeibergWitten.MengTaubes.OnData.counts`: the monopole counts on data.

## Main results

* `SeibergWitten.MengTaubes.exists_braidSystem`: the braid system of the counts.
-/

universe u

open scoped Manifold ContDiff LaurentPolynomial algebraMap Topology
open AlgebraicTopology Set Metric Module GroupRing Knot SingularHomology Filter AddMonoidAlgebra
open Braid Braid.BraidGroup Kirby.CrossingCircle

noncomputable section

namespace SeibergWitten.MengTaubes

open TorsionSide TorusManifold Cylinder

attribute [local instance] TorusSystem.addCommGroupH MonopoleCounts.homologyGroup

namespace OnData

/-- The comparison of decorated pieces with the signs of closings. -/
abbrev comparison : Comparison :=
  Comparison.ofDegree (fun {_ _} f σ => TorusFilling.HasSign f σ)
    (fun {_ _ _} f σ => TorusGluing.HasSign f σ)

/-- Its centring by the decorations. -/
abbrev centring : Centring (geometricSystem comparison) :=
  Comparison.ofDegreeCentring (fun {_ _} f σ => TorusFilling.HasSign f σ)
    (fun {_ _ _} f σ => TorusGluing.HasSign f σ)

/-- Its closings. -/
abbrev closings : ClosingSigns (geometricSystem comparison) :=
  Comparison.closingSigns (fun {_ _ _} f σ => TorusGluing.HasSign f σ)

/-- The meridional decoration of closures. -/
abbrev decoration : BraidClosure.Decoration closings :=
  BraidClosure.meridionalDecoration (fun {_ _ _} f σ => TorusGluing.HasSign f σ)
    fun E _ => TorusManifold.exists_isCentre E

/-- Finitely many zeros lie below each level. -/
theorem finite_zeros : ∀ (P : comparison.Piece) (d : P.manifold.Data P.manifold.basisH) (k : ℝ),
    {z : d.Zero | P.manifold.basisH.constr ℤ d.periods (d.relClass P.base.1 z) ≤ k}.Finite :=
  fun P d k => haveI := P.base.2.1; d.finite_relClass_le P.base.1 k

/-- Data exist for all admissible periods. -/
theorem exists_data : ∀ (P : TorusManifold), ConnectedSpace P.carrier →
    ∀ x : Fin (finrank ℤ P.H) → ℝ,
      (∀ i, ∃ g ∈ testClasses P i, P.basisH.constr ℤ x g ≠ 0) →
        ∃ d : P.Data P.basisH, d.periods = x :=
  fun P _ _ hx => P.exists_data_of_connectedSpace P.basisH hx

/-- Fillings along slopes have signs. -/
theorem exists_fillSign {E M : TorusManifold} (f : TorusFilling E M)
    (hf : f.IsSlopeStandard) : ∃ σ : ℤˣ, f.HasSign σ :=
  f.exists_hasSign closedParity_mul_closedParity_eq hf (exists_outwardField_le _ _)
    (exists_outwardField_le _ _)

/-- Linear gluings have signs. -/
theorem exists_glueSign {E₁ E₂ M : TorusManifold} (f : TorusGluing E₁ E₂ M)
    (hf : f.IsLinear) : ∃ σ : ℤˣ, f.HasSign σ :=
  f.exists_hasSign closedParity_mul_closedParity_eq hf (exists_outwardField_le _ _)
    (exists_outwardField_le _ _)

/-- A change of the outward field multiplies the signs of zeros by those of a closing. -/
theorem zeroSign_change (P : TorusManifold) (κ : P.Closing) (Q₁ Q₂ : P.OutwardField)
    (d : P.Data P.basisH) (z : d.Zero) :
    d.zeroSign Q₁ z = ((κ.fieldSign Q₁ * κ.fieldSign Q₂ : ℤˣ) : ℤ) * d.zeroSign Q₂ z :=
  d.zeroSign_eq_fieldSign_mul_zeroSign Q₁ Q₂ z κ

/-- The rule along cappings. -/
theorem capping_rule
    {E : comparison.Piece} (c : comparison.Capping E) (β : c.closed.manifold.H →+ ℤ) (r : ℝ)
    (d₀ : E.manifold.Data E.manifold.basisH)
    (d : c.closed.manifold.Data c.closed.manifold.basisH)
    (hr : 0 < r) (hβ : E.manifold.IsAdmissible (β.comp c.incl))
    (hd₀ : d₀.periods = r • intClass E.manifold.basisH (β.comp c.incl))
    (hd : d.periods = r • intClass c.closed.manifold.basisH β) :
    mapSeries c.incl (mapSeries (d₀.relClass E.base.1) (fun z => d₀.chosenSign z)) =
      seriesAction c.factor (mapSeries (d.relClass c.closed.base.1) (fun z => d.chosenSign z)) :=
  Comparison.Capping.mapSeries_incl_eq_chosenSign c β hr hβ d₀ d hd₀ hd

/-- Data persist near their periods, with their series below each level. -/
theorem persistence : ∀ (P : comparison.Piece) (d : P.manifold.Data P.manifold.basisH) (k : ℝ),
    ∀ᶠ x in 𝓝 d.periods, ∃ d' : P.manifold.Data P.manifold.basisH, d'.periods = x ∧
      ∀ h, P.manifold.basisH.constr ℤ x h ≤ k →
        mapSeries (d'.relClass P.base.1) (fun z => d'.chosenSign z) h =
          if P.manifold.basisH.constr ℤ d.periods h ≤ k + 1 then
            mapSeries (d.relClass P.base.1) (fun z => d.chosenSign z) h else 0 :=
  fun P d k => haveI := P.base.2.1; d.eventually_exists_chosenSign_series_eq P.base.1 k

/-- The rule of gluings followed by cappings. -/
theorem gluing_rule
    {E₁ E₂ M : comparison.Piece} (f : comparison.Glue E₁ E₂ M) (c : comparison.Capping M)
    (β : c.closed.manifold.H →+ ℤ) (d : c.closed.manifold.Data c.closed.manifold.basisH)
    (h₁ : E₁.manifold.IsAdmissible ((β.comp c.incl).comp f.gluing.inclH₁))
    (h₂ : E₂.manifold.IsAdmissible ((β.comp c.incl).comp f.gluing.inclH₂))
    (_ : M.manifold.IsAdmissible (β.comp c.incl))
    (hd : d.periods = intClass c.closed.manifold.basisH β) :
    ∃ (d₁ : E₁.manifold.Data E₁.manifold.basisH) (d₂ : E₂.manifold.Data E₂.manifold.basisH),
      d₁.periods = intClass E₁.manifold.basisH ((β.comp c.incl).comp f.gluing.inclH₁) ∧
      d₂.periods = intClass E₂.manifold.basisH ((β.comp c.incl).comp f.gluing.inclH₂) ∧
      mapSeries c.incl (seriesAction (AddMonoidAlgebra.single f.shift (f.sign : ℤ))
        (mapSeries (f.gluing.inclH₁.coprod f.gluing.inclH₂)
          (prodSeries (mapSeries (d₁.relClass E₁.base.1) (fun z => d₁.chosenSign z))
            (mapSeries (d₂.relClass E₂.base.1) (fun z => d₂.chosenSign z))))) =
        seriesAction c.factor (mapSeries (d.relClass c.closed.base.1) (fun z => d.chosenSign z)) :=
  Comparison.Capping.exists_glue_data_rule_chosenSign f c β d h₁ h₂ hd

/-- The monopole counts of regular data on connected pieces with centres, with the sign of a
zero read against the field of the closings. -/
def counts : MonopoleCounts comparison :=
  Comparison.monopoleCounts (fun _ d z => d.chosenSign z) finite_zeros exists_data
    persistence capping_rule gluing_rule fun P α hα hends =>
      Comparison.ofDegree_fillable_of_exists_data exists_data exists_fillSign P α hα hends

end OnData

open OnData

/-- **The braid system of the counts on data**: exteriors of closed braids with the value at the
unknot and at every closure, the gluings with pairs of pants and their values, and the naturality
along matchings. -/
theorem exists_braidSystem :
    ∃ B : BraidExteriors counts.valuation,
      (∀ x, B.centre x = centring.centre (B.piece x) (B.cls x)) ∧
      (∃ (b₁ : ℤ) (ε : ℤˣ),
        seriesAction (single 1 1 - 1)
            (counts.valuation.valueAlong (B.piece ⟨1, 1⟩) (B.cls ⟨1, 1⟩)) =
          ⇑(single b₁ (ε : ℤ) : AddMonoidAlgebra ℤ ℤ).coeff ∧
        centring.centre (B.piece ⟨1, 1⟩) (B.cls ⟨1, 1⟩) + 2 * b₁ = 1) ∧
      (∀ (x : Σ n, Braid.BraidGroup n) (C : BraidClosure x),
        ∃ (bC : comparison.Base (BraidClosure.exterior ⟨x, C⟩)) (ν : ℤˣ),
          centring.value counts.valuation (B.piece x) (B.cls x) =
            HahnSeries.single 0 (ν : ℤ) * centring.value counts.valuation
              ⟨BraidClosure.exterior ⟨x, C⟩, bC⟩ (BraidClosure.meridianClass ⟨x, C⟩)) ∧
      (∀ {E P M : TorusManifold} [PathConnectedSpace P.carrier] [PathConnectedSpace M.carrier]
        (f : TorusGluing E P M), f.numSeams = 1 → f.IsLinear →
        ∀ F : EndMatching P Pants.piece, (∃ ε, F.torusMap = TorusTubes.pantsTorusMap ε) →
        ∀ b : comparison.Base E, ∃ (b₂ : comparison.Base P) (bM : comparison.Base M) (s : M.H)
          (σ : ℤˣ),
          comparison.IsGlueComparison b b₂ bM f s σ) ∧
      (∀ (P : TorusManifold) (F : EndMatching P Pants.piece),
        (∃ ε, F.torusMap = TorusTubes.pantsTorusMap ε) →
        ∀ (b : comparison.Base P) (φ : P.H →+ ℤ),
          φ (F.homologyEquiv.symm (Pants.homologyEquiv.symm (0, 0, 1))) ≠ 0 →
          ∃ (e : ℤ) (ε : ℤˣ), counts.valuation.valueAlong ⟨P, b⟩ φ =
            ⇑(single e (ε : ℤ) *
              (single (φ (F.homologyEquiv.symm (Pants.homologyEquiv.symm (0, 0, 1)))) 1 - 1) :
              AddMonoidAlgebra ℤ ℤ).coeff ∧
            centring.centre ⟨P, b⟩ φ +
              (2 * e + φ (F.homologyEquiv.symm (Pants.homologyEquiv.symm (0, 0, 1)))) = 0) ∧
      ∀ E M, IsEndMatchingInvariant counts.valuation centring E M := by
  have heven := TorusManifold.exists_eq_add_two_nsmul_of_exists_data exists_data
  set D := counts
  have hnat := fun E M F L hL s hs α (_ : TorusManifold.IsAdmissible _ α) =>
    Comparison.exists_natural_chosenSign (fillSign := fun {_ _} f σ => TorusFilling.HasSign f σ)
      (glueSign := fun {_ _ _} f σ => TorusGluing.HasSign f σ) zeroSign_change E M F L hL s hs α
  have : ConnectedSpace Unknot.cylinder.carrier := Unknot.connectedSpace_cylinder
  have hU : Unknot.filling.IsSlopeStandard :=
    (Drilling.isStandard_filling (Drilling.drill Unknot.axisTubes)
      (Drilling.refl Unknot.axisTubes.tail)).isSlopeStandard
  have hsolid := fun b c hc => Unknot.exists_solid (fun _ d z => d.chosenSign z)
    (fun d z => d.isUnit_chosenSign z) (TorusManifold.exists_isCentre Unknot.cylinder) heven
    (fun m hm => Comparison.isCentre_inclH_add_core_of_exists_data exists_data Unknot.filling m hU
      Unknot.connectedSpace_cylinder hm)
    (exists_fillSign _ hU) finite_zeros exists_data persistence capping_rule
    gluing_rule (fun P α hα hends =>
      Comparison.ofDegree_fillable_of_exists_data exists_data exists_fillSign P α hα hends) b c hc
  obtain ⟨b₁, e, η, hbase, hcentre⟩ := exists_pantsBase exists_data exists_fillSign
    exists_glueSign D.valuation hsolid
  obtain ⟨closures, ⟨crossing⟩⟩ := BraidClosure.exists_closures_crossings
    (fun E _ => TorusManifold.exists_isCentre E)
    (Comparison.ofDegree_isComplete exists_data exists_fillSign exists_glueSign)
    (fun E M => D.isEndMatchingInvariant E M heven hnat) b₁ hbase hcentre
    closedParity_mul_closedParity_eq
  have hmatched := fun x x' F hF s hs δ hδ =>
    BraidClosure.Decoration.exists_datum_of_isSphereMatching decoration
      (fun _ d z => d.chosenSign z)
      (BraidClosure.meridionalDecoration_isMeridional _ _)
      (fun F L hL κ hQ hQ' δ z => TorusManifold.sgn_zeroEquiv_of_zeroSign
        (fun _ d z => d.chosenSign z) (fun _ _ _ _ => rfl) zeroSign_change F L hL κ hQ hQ' δ z)
      (d := x) (d' := x') F hF (s := s) hs δ hδ
  obtain ⟨B, hB, hunknot, hexterior, hpants⟩ := exists_braidInputs exists_data exists_fillSign
    exists_glueSign D hnat hsolid _ hmatched closures crossing
    (BraidClosure.hasTwistGrid_meridional (fun E _ => TorusManifold.exists_isCentre E)
      (Comparison.ofDegree_isComplete exists_data exists_fillSign exists_glueSign)
      closedParity_mul_closedParity_eq (fun E M => D.isEndMatchingInvariant E M heven hnat)
      b₁ hbase hcentre fun x x' F hF =>
        decoration.value_eq_of_isSphereMatching D heven hmatched F hF)
  exact ⟨B, hB, hunknot, hexterior,
    fun f _ hf _ _ b => Comparison.exists_base_isGlueComparison exists_data exists_glueSign f hf b,
    hpants, fun E M => D.isEndMatchingInvariant E M heven hnat⟩

end SeibergWitten.MengTaubes

end
