/-
The rule of a capping from matched data and the signs at glued configurations.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.CappingInstance
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.Limit
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.List.Leaves
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.List.Signs
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.SeamForm
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.SolidTorusCentre
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Signs.SignRules

/-!
# The rule of a capping from signs

Let the piece of a capping and its solid tori carry matched data with the periods of one class of
the closed manifold.  Monopoles on growing necks approach glued tuples, so if the signs at glued
tuples are one sign times the products of theirs, the lists on long necks exist and the capping
has its rule.  Against the chosen outward fields that sign is the parity of a field glued from
the turned fields.  With the solid pieces of linear fillings the cores are centres.

## Main definitions

* `SeibergWitten.TorsionSide.Comparison.Capping.HasRuleLeaves`: what the rule still needs.
* `SeibergWitten.TorsionSide.Comparison.Capping.linearTorus`: the solid tori of linear fillings.

## Main results

* `SeibergWitten.TorsionSide.Comparison.Capping.mapSeries_incl_eq_of_signs`: the rule.
* `SeibergWitten.TorsionSide.Comparison.Capping.mapSeries_incl_eq_of_hasRuleLeaves`: with the
  signs against the chosen fields.
* `SeibergWitten.TorsionSide.Comparison.Capping.isCentre_torusCore_fillingTorus`: the centres.
-/

open scoped Manifold ContDiff
open Set Filter Module Manifold MeasureTheory GroupRing AddMonoidAlgebra

noncomputable section

namespace SeibergWitten.TorsionSide.Comparison.Capping

open Cylinder

variable {fillSign : ∀ {E M : TorusManifold}, TorusFilling E M → ℤˣ → Prop}
  {glueSign : ∀ {E₁ E₂ M : TorusManifold}, TorusGluing E₁ E₂ M → ℤˣ → Prop}
  (T : ∀ {E M : (ofDegree fillSign glueSign).Piece} (f : (ofDegree fillSign glueSign).Fill E M),
    FillingTorus f.filling)
  {E : (ofDegree fillSign glueSign).Piece} (c : Capping E)

/-- **The rule of a capping from signs**, for matched data on the cut. -/
theorem mapSeries_incl_eq_of_signs [CompactSpace c.closed.manifold.carrier]
    {f : Fin 3 → c.closed.manifold.Field}
    (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ)
    (hpos : ∀ x, ((hf.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation =
        c.closed.manifold.orientation.toFun x)
    (hseam : 0 < (c.cut T).numSeams) {β : c.closed.manifold.H →+ ℤ} {r₀ r : ℝ} (hr₀ : 0 < r₀)
    {d : ∀ a, (TorusManifold.headed E.manifold (c.torus T) a).Data
      (TorusManifold.headed E.manifold (c.torus T) a).basisH}
    (h : (c.cut T).IsMatched d r)
    (hd : ∀ a, (d a).periods = r₀ • intClass (TorusManifold.headed E.manifold (c.torus T) a).basisH
      (β.comp (TorusManifold.mapH ((c.cut T).incl a))))
    (dM : c.closed.manifold.Data c.closed.manifold.basisH)
    (hdM : dM.periods = r₀ • intClass c.closed.manifold.basisH β)
    (hcore : ∀ j, (c.torus T j).IsCentre (c.torusCore T j))
    (sg : ∀ a, (d a).Zero → ℤ)
    (hfin : ∀ a (k : ℝ), {z | (TorusManifold.headed E.manifold (c.torus T) a).basisH.constr ℤ
      (d a).periods ((d a).relClass (c.cutCentre T a) z) ≤ k}.Finite)
    {τ : c.Tori → ℤˣ}
    (hτ : ∀ j, seriesAction (single (c.closedCore T j) 1 - 1)
      (mapSeries (fun z => TorusManifold.mapH ((c.cut T).incl (some j))
        ((d (some j)).relClass (c.cutCentre T (some j)) z)) (sg (some j))) =
      ⇑(single (0 : c.closed.manifold.H) (τ j : ℤ)).coeff)
    {sgnM : dM.Zero → ℤ} {ε σ : ℤˣ}
    (hsgn : ∀ (p : EndSolution dM.isFrame dM.endField dM.form dM.reference)
      (cM : Configuration dM.isFrame),
      (∀ᵐ x ∂frameVolume dM.frame,
        cM.1 x = (p.1.2 x, fun i => frameDeriv dM.frame i p.1.2 x)) →
        sgnM (Quot.mk _ p) = (ε : ℤ) * monopoleSign dM.isFrame p.1.1 cM)
    (hε : ε * σ * ∏ j, τ j = c.totalSign)
    (hsign : ∀ (N : (c.cut T).Neck d) (κ : c.closed.manifold.carrier → Fin 3 → ℝ)
      (p : ∀ a, (d a).Zero →
        EndSolution (d a).isFrame (d a).endField (d a).form (d a).reference)
      (v : (∀ a, (d a).Zero) → c.closed.manifold.Field),
      κ ∈ coclosedForms N.isFrame →
      (∀ z ∈ (c.cut T).seamRegion d 1, κ z = r • direction N.isFrame N.field z) →
      (∀ a z, κ ((c.cut T).pushed d a z) = N.pieceForm a z) →
      (∀ a z, Quot.mk _ (p a z) = z) →
      (∀ a z x, 1 < (d a).exhaustion x → direction (d a).isFrame (p a z).1.1 x =
        direction (d a).isFrame (d a).endField x) →
      (∀ a z, Tendsto (fun x => (p a z).1.2 x - (d a).reference x)
        (comap (d a).exhaustion atTop) (nhds 0)) →
      (∀ z, (ContMDiff (𝓡 3) (𝓡 3).tangent ∞
        fun x => (⟨x, v z x⟩ : TangentBundle (𝓡 3) c.closed.manifold.carrier)) ∧
          ∀ x, v z x ≠ 0) →
      (∀ z, ∀ x ∈ (c.cut T).seamRegion d 1,
        direction N.isFrame (v z) x = direction N.isFrame N.field x) →
      (∀ z a x, direction N.isFrame (v z) ((c.cut T).pushed d a x) =
        direction (N.isFrame_piece a) (p a (z a)).1.1 x) →
      N.HasGluedSigns h p v sg (σ : ℤ)) :
    mapSeries c.incl (mapSeries ((d none).relClass E.base.1) (sg none)) =
      seriesAction c.factor (mapSeries (dM.relClass c.closed.base.1) sgnM) := by
  have := fun a => c.connectedSpace_headed T a
  have : ConnectedSpace c.closed.manifold.carrier := c.closed.base.2.1
  have hfinite : ∀ a k, {z | β (TorusManifold.mapH ((c.cut T).incl a)
      ((d a).relClass (c.cutCentre T a) z)) ≤ k}.Finite := fun a k =>
    (hfin a (r₀ * k)).subset fun z hz => by
      show _ ≤ r₀ * k
      rw [hd a, constr_smul_intClass]
      exact mul_le_mul_of_nonneg_left (Int.cast_le.2 hz) hr₀.le
  refine c.mapSeries_incl_eq_of_lists T hf hpos hseam hr₀ h hd dM hdM hcore sg hfin hτ hsgn hε
    fun N κ p v hκ hκU hκp hp hpdir hplim hv hvU hvdir => ?_
  refine N.hasTupleLists_of_limits_of_signs h c.numEnds_closed hseam dM (m := c.cutCentre T)
    (fun a => ?_) c.closed.base.2.2 (c.two_nsmul_neg_totalShift_add T) hfinite hκ hκU hκp p hp
    hpdir hplim hv hvU hvdir sg σ ?_ (hsign N κ p v hκ hκU hκp hp hpdir hplim hv hvU hvdir)
  · rcases a with _ | j
    exacts [E.base.2.2, hcore j]
  obtain ⟨θ, hθ, hθc, hθU⟩ := N.exists_seamForm h c.closed.manifold.basisH
    (r₀ • intClass c.closed.manifold.basisH β) fun a l => by
      rw [constr_smul_intClass, hd a]
      rfl
  exact N.hasGluedLimits h hseam hκp hp hpdir hv hvU hvdir
    (h.strength_eq none ▸ (d none).strength_pos) hκ hκU hθ hθc hθU

/-- The leaves of the rule of a capping of a piece with ends: matched data on the cut extending
`d₀`, with the series of the solid tori, and the parity of fields glued from the turned fields of
the chosen outward fields, which with the sign `ε` of the closed manifold and those of the series
makes the sign of the capping. -/
def HasRuleLeaves [CompactSpace c.closed.manifold.carrier] (β : c.closed.manifold.H →+ ℤ)
    (r₀ : ℝ) (d₀ : E.manifold.Data E.manifold.basisH) (ε : ℤˣ) : Prop :=
  ∃ (r : ℝ) (d : ∀ a, (TorusManifold.headed E.manifold (c.torus T) a).Data
      (TorusManifold.headed E.manifold (c.torus T) a).basisH) (τ : c.Tori → ℤˣ),
    d none = d₀ ∧
    (∀ a, (d a).periods = r₀ • intClass (TorusManifold.headed E.manifold (c.torus T) a).basisH
      (β.comp (TorusManifold.mapH ((c.cut T).incl a)))) ∧
    (c.cut T).IsMatched d r ∧
    (∀ j, seriesAction (single (c.closedCore T j) 1 - 1)
      (mapSeries (fun z => TorusManifold.mapH ((c.cut T).incl (some j))
        ((d (some j)).relClass (c.cutCentre T (some j)) z)) (fun z => (d (some j)).chosenSign z)) =
      ⇑(single (0 : c.closed.manifold.H) (τ j : ℤ)).coeff) ∧
    ∀ (N : (c.cut T).Neck d) (X : c.closed.manifold.Field),
      (ContMDiff (𝓡 3) (𝓡 3).tangent ∞
        fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) c.closed.manifold.carrier)) →
      (∀ x, X x ≠ 0) →
      (∀ a z, direction N.isFrame X ((c.cut T).pushed d a z) = direction (N.isFrame_piece a)
        ((d a).turnedField
          (TorusManifold.exists_outwardField_bound_le (d a).isFrame (-1)).choose) z) →
      (∀ x ∈ (c.cut T).seamMiddle d, direction N.isFrame X x = direction N.isFrame N.field x) →
      ε * c.closed.manifold.closedParity X * ∏ j, τ j = c.totalSign

/-- **The rule of a capping from the leaves**, with the signs against the chosen fields. -/
theorem mapSeries_incl_eq_of_hasRuleLeaves [CompactSpace c.closed.manifold.carrier]
    {f : Fin 3 → c.closed.manifold.Field}
    (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ)
    (hpos : ∀ x, ((hf.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation =
        c.closed.manifold.orientation.toFun x)
    (hseam : 0 < (c.cut T).numSeams) {β : c.closed.manifold.H →+ ℤ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    {d₀ : E.manifold.Data E.manifold.basisH} {dM : c.closed.manifold.Data c.closed.manifold.basisH}
    (hdM : dM.periods = r₀ • intClass c.closed.manifold.basisH β)
    (hcore : ∀ j, (c.torus T j).IsCentre (c.torusCore T j))
    (hfin : ∀ a (d : (TorusManifold.headed E.manifold (c.torus T) a).Data
      (TorusManifold.headed E.manifold (c.torus T) a).basisH) (k : ℝ),
      {z | (TorusManifold.headed E.manifold (c.torus T) a).basisH.constr ℤ
        d.periods (d.relClass (c.cutCentre T a) z) ≤ k}.Finite)
    {ε : ℤˣ}
    (hε : ∀ (p : EndSolution dM.isFrame dM.endField dM.form dM.reference)
      (cM : Configuration dM.isFrame),
      (∀ᵐ x ∂frameVolume dM.frame,
        cM.1 x = (p.1.2 x, fun i => frameDeriv dM.frame i p.1.2 x)) →
        dM.chosenSign (Quot.mk _ p) = (ε : ℤ) * monopoleSign dM.isFrame p.1.1 cM)
    (hleaves : c.HasRuleLeaves T β r₀ d₀ ε) :
    mapSeries c.incl (mapSeries (d₀.relClass E.base.1) fun z => d₀.chosenSign z) =
      seriesAction c.factor
        (mapSeries (dM.relClass c.closed.base.1) fun z => dM.chosenSign z) := by
  obtain ⟨r, d, τ, hd0, hd, h, hτ, hpar⟩ := hleaves
  subst hd0
  have := fun a => c.connectedSpace_headed T a
  have : ConnectedSpace c.closed.manifold.carrier := c.closed.base.2.1
  refine c.mapSeries_incl_eq_of_signs T hf hpos hseam hr₀ h hd dM hdM hcore
    (fun a z => (d a).chosenSign z) (fun a k => hfin a (d a) k) hτ (ε := ε)
    (σ := ε * c.totalSign * ∏ j, τ j) hε ?_ fun N κ p v _ _ _ hp hpdir hplim hv hvU hvdir => ?_
  · simp only [← mul_assoc, Int.units_mul_self, one_mul]
    rw [mul_assoc, Int.units_mul_self, mul_one]
  · obtain ⟨X, hX, hX0, hXp, hXm⟩ := N.exists_turnedGluedField fun a =>
      (TorusManifold.exists_outwardField_bound_le (d a).isFrame (-1)).choose
    rw [show ε * c.totalSign * ∏ j, τ j = c.closed.manifold.closedParity X by
      rw [← hpar N X hX hX0 hXp hXm, ← mul_assoc, ← mul_assoc, Int.units_mul_self, one_mul,
        mul_assoc, Int.units_mul_self, mul_one]]
    exact N.hasGluedSigns_zeroSign h (h.strength_eq none ▸ (d none).strength_pos) p hp hpdir hplim
      hv hvU hvdir _ hX hX0 hXp hXm

/-- The solid tori of linear fillings, as pieces of the cuts of cappings. -/
def linearTorus
    (hlin : ∀ {E M : TorusManifold} (f : TorusFilling E M) (σ : ℤˣ), fillSign f σ → f.IsLinear)
    {E M : (ofDegree fillSign glueSign).Piece} (f : (ofDegree fillSign glueSign).Fill E M) :
    FillingTorus f.filling :=
  f.filling.fillingTorus (hlin _ f.sign f.isComparison.2)

/-- The cores of the solid tori of linear fillings are centres. -/
theorem isCentre_torusCore_fillingTorus
    (hlin : ∀ {E M : TorusManifold} (f : TorusFilling E M) (σ : ℤˣ), fillSign f σ → f.IsLinear) :
    ∀ {E : (ofDegree fillSign glueSign).Piece} (c : Capping E) (j : c.Tori),
      (c.torus (linearTorus hlin) j).IsCentre (c.torusCore (linearTorus hlin) j)
  | _, nil _ => fun j => j.elim
  | _, cons f c => fun j => match j with
    | .inl _ => by
      have h : (linearTorus hlin f).piece.IsCentre (linearTorus hlin f).core := by
        rw [linearTorus, f.filling.core_fillingTorus]
        exact f.filling.isCentre_solidPieceCore
      exact h
    | .inr j => isCentre_torusCore_fillingTorus hlin c j

end SeibergWitten.TorsionSide.Comparison.Capping

end
