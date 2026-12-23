/-
The filling equation of a capping over the Euler structures of its closed manifold.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.CappingLeaves
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.CappingRule
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Proofs.PositiveFrame
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Proofs.ParityExcision
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Proofs.StructureFilling
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Signs.GluingSigns
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Signs.Proofs.CappingParity

/-!
# The structures of the closed manifold of a capping

Let an injection `δ` send the Euler structures of the closed manifold of a capping to a group,
here first homology with its torsion, to which the classes of the piece and of the solid tori go
with the values of a class `β`, and let the structures of glued fields go to the shifted sums of
the classes.  With one sign on every solid torus and one parity of glued turned fields there is
then, for every datum of the piece, a series with the counts of the structures, and the cores less
one carry it to the shifted series of the piece.  This is the filling equation of Turaev's
theorem.

## Main results

* `SeibergWitten.TorsionSide.Comparison.Capping.exists_structureSeries`: the filling equation.
* `SeibergWitten.TorsionSide.Comparison.Capping.exists_structureSeries_of_fillingSigns`: for
  fillings with the signs of closings, with the sign of the capping for all data.
-/

universe v

open scoped Manifold ContDiff
open Set Filter Function Module Manifold MeasureTheory GroupRing AddMonoidAlgebra

noncomputable section

namespace SeibergWitten.TorsionSide.Comparison.Capping

open Cylinder

variable {fillSign : ∀ {E M : TorusManifold}, TorusFilling E M → ℤˣ → Prop}
  {glueSign : ∀ {E₁ E₂ M : TorusManifold}, TorusGluing E₁ E₂ M → ℤˣ → Prop}
  {E : (ofDegree fillSign glueSign).Piece} (c : Capping E)
  (hlin : ∀ {E M : TorusManifold} (f : TorusFilling E M) (σ : ℤˣ), fillSign f σ → f.IsLinear)

/-- **The filling equation over the structures of the closed manifold of a capping.**  The parity
`σ` of glued turned fields and the identity of the classes with the translate `s` are asked for
all matched data on the cut which extend the datum of the piece. -/
theorem exists_structureSeries [CompactSpace c.closed.manifold.carrier]
    (hE : E.manifold.numEnds ≠ 0)
    {τ : ∀ {E M : (ofDegree fillSign glueSign).Piece},
      (ofDegree fillSign glueSign).Fill E M → ℤˣ}
    (hcap : HasCapSigns (fun _ d z => d.chosenSign z) τ)
    {β : c.closed.manifold.H →+ ℤ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (d₀ : E.manifold.Data E.manifold.basisH)
    (dM : c.closed.manifold.Data c.closed.manifold.basisH)
    (hd₀ : d₀.periods = r₀ • intClass E.manifold.basisH (β.comp c.incl))
    (hdM : dM.periods = r₀ • intClass c.closed.manifold.basisH β) {σ : ℤˣ}
    (hparity : ∀ (d : ∀ a, (TorusManifold.headed E.manifold (c.torus (linearTorus hlin)) a).Data
        (TorusManifold.headed E.manifold (c.torus (linearTorus hlin)) a).basisH) (r : ℝ),
      d none = d₀ → (c.cut (linearTorus hlin)).IsMatched d r →
      ∀ (N : (c.cut (linearTorus hlin)).Neck d) (X : c.closed.manifold.Field),
        (ContMDiff (𝓡 3) (𝓡 3).tangent ∞
          fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) c.closed.manifold.carrier)) →
        (∀ x, X x ≠ 0) →
        (∀ a z, direction N.isFrame X ((c.cut (linearTorus hlin)).pushed d a z) =
          direction (N.isFrame_piece a) ((d a).turnedField
            (TorusManifold.exists_outwardField_bound_le (d a).isFrame (-1)).choose) z) →
        (∀ x ∈ (c.cut (linearTorus hlin)).seamMiddle d,
          direction N.isFrame X x = direction N.isFrame N.field x) →
        c.closed.manifold.closedParity X = σ)
    {G : Type v} [AddCommGroup G]
    (δ : SmoothEulerStructure (𝓡 3) c.closed.manifold.carrier → G) (hδ : Injective δ)
    (inclG : ∀ a, (TorusManifold.headed E.manifold (c.torus (linearTorus hlin)) a).H →+ G)
    {φ : G →+ ℤ}
    (hφ : ∀ a g, φ (inclG a g) =
      β (TorusManifold.mapH ((c.cut (linearTorus hlin)).incl a) g)) (s : G)
    (hvcls : ∀ (d : ∀ a, (TorusManifold.headed E.manifold (c.torus (linearTorus hlin)) a).Data
        (TorusManifold.headed E.manifold (c.torus (linearTorus hlin)) a).basisH) (r : ℝ),
      d none = d₀ → (c.cut (linearTorus hlin)).IsMatched d r →
      ∀ (N : (c.cut (linearTorus hlin)).Neck d)
      (p : ∀ a, (d a).Zero →
        EndSolution (d a).isFrame (d a).endField (d a).form (d a).reference)
      (v : (∀ a, (d a).Zero) → c.closed.manifold.Field),
      (∀ a z, Quot.mk _ (p a z) = z) →
      (∀ a z x, 1 < (d a).exhaustion x → direction (d a).isFrame (p a z).1.1 x =
        direction (d a).isFrame (d a).endField x) →
      ∀ hv : ∀ z, (ContMDiff (𝓡 3) (𝓡 3).tangent ∞
        fun x => (⟨x, v z x⟩ : TangentBundle (𝓡 3) c.closed.manifold.carrier)) ∧ ∀ x, v z x ≠ 0,
      (∀ z, ∀ x ∈ (c.cut (linearTorus hlin)).seamRegion d 1,
        direction N.isFrame (v z) x = direction N.isFrame N.field x) →
      (∀ z a x, direction N.isFrame (v z) ((c.cut (linearTorus hlin)).pushed d a x) =
        direction (N.isFrame_piece a) (p a (z a)).1.1 x) →
      ∀ z, δ (SmoothEulerStructure.mk (v z)
        (isRelativeVectorField_of_contMDiff (hv z).1 (hv z).2)) =
          s + ∑ a, inclG a ((d a).relClass (c.cutCentre (linearTorus hlin) a) (z a))) :
    ∃ F : G → ℤ,
      (∀ (u : c.closed.manifold.Field) (hu : IsEndField dM.isFrame dM.endField u),
        IsMonopoleCount dM.isFrame u (dM.form u) (F (δ (SmoothEulerStructure.mk u
          (isRelativeVectorField_of_contMDiff hu.contMDiff hu.ne_zero))))) ∧
      IsFiniteBelow φ F ∧
      seriesAction (∏ j, (single (inclG (some j) (c.torusCore (linearTorus hlin) j)) 1 - 1)) F =
        seriesAction (single s ((σ * ∏ j, c.torusSign τ j : ℤˣ) : ℤ))
          (mapSeries (inclG none)
            (mapSeries (d₀.relClass E.base.1) fun z => d₀.chosenSign z)) := by
  have hconn := fun a => c.connectedSpace_headed (linearTorus hlin) a
  have : ConnectedSpace c.closed.manifold.carrier := c.closed.base.2.1
  obtain ⟨f, hf, hpos⟩ := c.closed.manifold.exists_positiveFrame
  choose e he ho using fun a =>
    (TorusManifold.headed E.manifold (c.torus (linearTorus hlin)) a).exists_positiveFrame
  obtain ⟨d, h0, hp, hm, hτ⟩ := c.exists_matched_data_series_map hlin @hcap d₀ hd₀
    (fun j => inclG (some j)) (φ := φ) (fun j => AddMonoidHom.ext (hφ (some j))) he ho
  subst h0
  refine hm.exists_structureSeries hf hpos c.numEnds_closed
    (c.numSeams_cut_pos (linearTorus hlin) hE) dM hr₀ hdM hp
    (m := c.cutCentre (linearTorus hlin)) (fun a => ?_) c.closed.base.2.2
    (c.two_nsmul_neg_totalShift_add (linearTorus hlin))
    (fun a => (TorusManifold.exists_outwardField_bound_le (d a).isFrame (-1)).choose)
    (hparity d _ rfl hm) δ hδ inclG hφ s (hvcls d _ rfl hm) hτ
  rcases a with _ | j
  exacts [E.base.2.2, isCentre_torusCore_fillingTorus hlin c j]

end SeibergWitten.TorsionSide.Comparison.Capping

namespace SeibergWitten.TorsionSide.Comparison.Capping

open Cylinder

variable {glueSign : ∀ {E₁ E₂ M : TorusManifold}, TorusGluing E₁ E₂ M → ℤˣ → Prop}

/-- **The filling equation over the structures, with the sign of the capping**, for fillings with
the signs of closings: the parity of the closed manifold against its chosen outward field times
the total sign is one sign for all data and classes. -/
theorem exists_structureSeries_of_fillingSigns
    (hfill : ∀ {E M : (ofDegree (fun {_ _} f σ => TorusFilling.HasSign f σ) glueSign).Piece}
      (f : (ofDegree (fun {_ _} f σ => TorusFilling.HasSign f σ) glueSign).Fill E M) (g : ℤˣ),
      (linearTorus (fun {_ _} _ _ h => h.isLinear) f).gluing.HasSign g →
      ∀ (A : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) (hA : IsCapCoordinates A)
        (hpos : f.filling.IsPositiveCoordinates A) (r : ℝ) (hr : 0 < r)
        (b₀ : Basis (Fin 1) ℤ f.filling.solidPiece.H) (hb₀ : b₀ 0 = f.filling.solidPieceCore)
        (δ : ℤˣ), 0 < ((δ : ℤ) : ℝ) * A (Pi.single 0 1) 0 →
        ∀ z, ((f.filling.capData hA hpos hr b₀ hb₀).changeBasis
            f.filling.solidPiece.basisH).chosenSign z = -((δ : ℤ) * ((g * f.sign : ℤˣ) : ℤ)))
    {E : (ofDegree (fun {_ _} f σ => TorusFilling.HasSign f σ) glueSign).Piece} (c : Capping E)
    [CompactSpace c.closed.manifold.carrier] (hE : E.manifold.numEnds ≠ 0)
    {β : c.closed.manifold.H →+ ℤ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (d₀ : E.manifold.Data E.manifold.basisH)
    (dM : c.closed.manifold.Data c.closed.manifold.basisH)
    (hd₀ : d₀.periods = r₀ • intClass E.manifold.basisH (β.comp c.incl))
    (hdM : dM.periods = r₀ • intClass c.closed.manifold.basisH β)
    {G : Type v} [AddCommGroup G]
    (δ : SmoothEulerStructure (𝓡 3) c.closed.manifold.carrier → G) (hδ : Injective δ)
    (inclG : ∀ a, (TorusManifold.headed E.manifold (c.torus (linearTorus fun {_ _} _ _ h => h.isLinear)) a).H →+ G)
    {φ : G →+ ℤ}
    (hφ : ∀ a g, φ (inclG a g) =
      β (TorusManifold.mapH ((c.cut (linearTorus fun {_ _} _ _ h => h.isLinear)).incl a) g)) (s : G)
    (hvcls : ∀ (d : ∀ a, (TorusManifold.headed E.manifold (c.torus (linearTorus fun {_ _} _ _ h => h.isLinear)) a).Data
        (TorusManifold.headed E.manifold (c.torus (linearTorus fun {_ _} _ _ h => h.isLinear)) a).basisH) (r : ℝ),
      d none = d₀ → (c.cut (linearTorus fun {_ _} _ _ h => h.isLinear)).IsMatched d r →
      ∀ (N : (c.cut (linearTorus fun {_ _} _ _ h => h.isLinear)).Neck d)
      (p : ∀ a, (d a).Zero →
        EndSolution (d a).isFrame (d a).endField (d a).form (d a).reference)
      (v : (∀ a, (d a).Zero) → c.closed.manifold.Field),
      (∀ a z, Quot.mk _ (p a z) = z) →
      (∀ a z x, 1 < (d a).exhaustion x → direction (d a).isFrame (p a z).1.1 x =
        direction (d a).isFrame (d a).endField x) →
      ∀ hv : ∀ z, (ContMDiff (𝓡 3) (𝓡 3).tangent ∞
        fun x => (⟨x, v z x⟩ : TangentBundle (𝓡 3) c.closed.manifold.carrier)) ∧ ∀ x, v z x ≠ 0,
      (∀ z, ∀ x ∈ (c.cut (linearTorus fun {_ _} _ _ h => h.isLinear)).seamRegion d 1,
        direction N.isFrame (v z) x = direction N.isFrame N.field x) →
      (∀ z a x, direction N.isFrame (v z) ((c.cut (linearTorus fun {_ _} _ _ h => h.isLinear)).pushed d a x) =
        direction (N.isFrame_piece a) (p a (z a)).1.1 x) →
      ∀ z, δ (SmoothEulerStructure.mk (v z)
        (isRelativeVectorField_of_contMDiff (hv z).1 (hv z).2)) =
          s + ∑ a, inclG a ((d a).relClass (c.cutCentre (linearTorus fun {_ _} _ _ h => h.isLinear) a) (z a))) :
    ∃ F : G → ℤ,
      (∀ (u : c.closed.manifold.Field) (hu : IsEndField dM.isFrame dM.endField u),
        IsMonopoleCount dM.isFrame u (dM.form u) (F (δ (SmoothEulerStructure.mk u
          (isRelativeVectorField_of_contMDiff hu.contMDiff hu.ne_zero))))) ∧
      IsFiniteBelow φ F ∧
      seriesAction (∏ j, (single (inclG (some j) (c.torusCore (linearTorus fun {_ _} _ _ h => h.isLinear) j)) 1 - 1)) F =
        seriesAction (single s ((c.closed.manifold.closedParity
            (TorusManifold.exists_outwardField_le c.closed.manifold (-1)).choose.toFun *
              c.totalSign : ℤˣ) : ℤ))
          (mapSeries (inclG none)
            (mapSeries (d₀.relClass E.base.1) fun z => d₀.chosenSign z)) := by
  have hg : ∀ {E M : (ofDegree (fun {_ _} f σ => TorusFilling.HasSign f σ) glueSign).Piece}
      (f : (ofDegree (fun {_ _} f σ => TorusFilling.HasSign f σ) glueSign).Fill E M),
      ∃ g, (linearTorus (fun {_ _} _ _ h => h.isLinear) f).gluing.HasSign g := fun f =>
    (linearTorus (fun {_ _} _ _ h => h.isLinear) f).gluing.exists_hasSign
      TorusManifold.closedParity_mul_closedParity_eq
      (fun _ => f.filling.seamMap_fillingTorus f.isComparison.2.isLinear)
      (TorusManifold.exists_outwardField_le _ _) (TorusManifold.exists_outwardField_le _ _)
  obtain ⟨F, hF, hfin, heq⟩ := c.exists_structureSeries (fun {_ _} _ _ h => h.isLinear) hE
    (τ := fun f => (hg f).choose * f.sign)
    (fun f A hA hpos r hr b₀ hb₀ δ hδ z =>
      hfill f _ (hg f).choose_spec A hA hpos r hr b₀ hb₀ δ hδ z)
    hr₀ d₀ dM hd₀ hdM
    (σ := c.closed.manifold.closedParity
      (TorusManifold.exists_outwardField_le c.closed.manifold (-1)).choose.toFun *
        ∏ j, c.torusSign (fun f => (hg f).choose) j)
    (fun d r _ hm N X hX hX0 hXp _ =>
      closedParity_eq_prod_cut (linearTorus fun {_ _} _ _ h => h.isLinear)
        (fun f => (hg f).choose) (fun f => (hg f).choose_spec) c
        (fun a => TorusManifold.exists_outwardField_bound_le (d a).isFrame (-1))
        (TorusManifold.exists_outwardField_bound_le dM.isFrame (-1)) N hm hX hX0 hXp)
    δ hδ inclG hφ s hvcls
  refine ⟨F, hF, hfin, ?_⟩
  rwa [mul_assoc, prod_torusSign (fun f => (hg f).choose) (fun f => (hg f).choose * f.sign)
    (fun f => by rw [← mul_assoc, Int.units_mul_self, one_mul]) c] at heq

end SeibergWitten.TorsionSide.Comparison.Capping

end
