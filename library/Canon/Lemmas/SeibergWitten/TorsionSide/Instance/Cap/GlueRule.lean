/-
The rule of a gluing followed by a capping from signs.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.CappingRule
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.GlueInstance

/-!
# A gluing followed by a capping, from signs

On matched data of the cut of a gluing followed by a capping monopoles on growing necks approach
glued tuples, so if the signs at glued tuples are one sign times the products of theirs, the
lists on long necks exist and the gluing followed by the capping has its rule.

## Main results

* `SeibergWitten.TorsionSide.Comparison.Capping.mapSeries_glue_eq_of_signs`: the rule.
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
  {E₁ E₂ M : (ofDegree fillSign glueSign).Piece} (f : (ofDegree fillSign glueSign).Glue E₁ E₂ M)
  (c : Capping M)

/-- **The rule of a gluing followed by a capping from signs**, for matched data on the cut. -/
theorem mapSeries_glue_eq_of_signs [CompactSpace c.closed.manifold.carrier]
    {g : Fin 3 → c.closed.manifold.Field}
    (hg : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ g univ)
    (hpos : ∀ x, ((hg.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation =
        c.closed.manifold.orientation.toFun x)
    {β : c.closed.manifold.H →+ ℤ} {r₀ r : ℝ} (hr₀ : 0 < r₀)
    {d : ∀ a, (c.gluePiece T E₁ E₂ a).Data (c.gluePiece T E₁ E₂ a).basisH}
    (h : (c.glueCut T f).IsMatched d r)
    (hd : ∀ a, (d a).periods = r₀ • intClass (c.gluePiece T E₁ E₂ a).basisH
      (β.comp (TorusManifold.mapH ((c.glueCut T f).incl a))))
    (dM : c.closed.manifold.Data c.closed.manifold.basisH)
    (hdM : dM.periods = r₀ • intClass c.closed.manifold.basisH β)
    (hcore : ∀ j, (c.torus T j).IsCentre (c.torusCore T j))
    (sg : ∀ a, (d a).Zero → ℤ)
    (hfin : ∀ a (k : ℝ), {z | (c.gluePiece T E₁ E₂ a).basisH.constr ℤ (d a).periods
      ((d a).relClass (c.glueCentre T E₁ E₂ a) z) ≤ k}.Finite)
    {τ : c.Tori → ℤˣ}
    (hτ : ∀ j, seriesAction (single (c.closedCore T j) 1 - 1)
      (mapSeries (fun z => TorusManifold.mapH ((c.glueCut T f).incl (some (.inr j)))
        ((d (some (.inr j))).relClass (c.glueCentre T E₁ E₂ (some (.inr j))) z))
          (sg (some (.inr j)))) =
      ⇑(single (0 : c.closed.manifold.H) (τ j : ℤ)).coeff)
    {sgnM : dM.Zero → ℤ} {ε σ : ℤˣ}
    (hsgn : ∀ (p : EndSolution dM.isFrame dM.endField dM.form dM.reference)
      (cM : Configuration dM.isFrame),
      (∀ᵐ x ∂frameVolume dM.frame,
        cM.1 x = (p.1.2 x, fun i => frameDeriv dM.frame i p.1.2 x)) →
        sgnM (Quot.mk _ p) = (ε : ℤ) * monopoleSign dM.isFrame p.1.1 cM)
    (hε : ε * σ * f.sign * ∏ j, τ j = c.totalSign)
    (hsign : ∀ (N : (c.glueCut T f).Neck d) (κ : c.closed.manifold.carrier → Fin 3 → ℝ)
      (p : ∀ a, (d a).Zero →
        EndSolution (d a).isFrame (d a).endField (d a).form (d a).reference)
      (v : (∀ a, (d a).Zero) → c.closed.manifold.Field),
      κ ∈ coclosedForms N.isFrame →
      (∀ z ∈ (c.glueCut T f).seamRegion d 1, κ z = r • direction N.isFrame N.field z) →
      (∀ a z, κ ((c.glueCut T f).pushed d a z) = N.pieceForm a z) →
      (∀ a z, Quot.mk _ (p a z) = z) →
      (∀ a z x, 1 < (d a).exhaustion x → direction (d a).isFrame (p a z).1.1 x =
        direction (d a).isFrame (d a).endField x) →
      (∀ a z, Tendsto (fun x => (p a z).1.2 x - (d a).reference x)
        (comap (d a).exhaustion atTop) (nhds 0)) →
      (∀ z, (ContMDiff (𝓡 3) (𝓡 3).tangent ∞
        fun x => (⟨x, v z x⟩ : TangentBundle (𝓡 3) c.closed.manifold.carrier)) ∧
          ∀ x, v z x ≠ 0) →
      (∀ z, ∀ x ∈ (c.glueCut T f).seamRegion d 1,
        direction N.isFrame (v z) x = direction N.isFrame N.field x) →
      (∀ z a x, direction N.isFrame (v z) ((c.glueCut T f).pushed d a x) =
        direction (N.isFrame_piece a) (p a (z a)).1.1 x) →
      N.HasGluedSigns h p v sg (σ : ℤ)) :
    mapSeries c.incl (seriesAction (single f.shift (f.sign : ℤ))
        (mapSeries (f.gluing.inclH₁.coprod f.gluing.inclH₂)
          (prodSeries (mapSeries ((d none).relClass E₁.base.1) (sg none))
            (mapSeries ((d (some (.inl ()))).relClass E₂.base.1) (sg (some (.inl ()))))))) =
      seriesAction c.factor (mapSeries (dM.relClass c.closed.base.1) sgnM) := by
  have := fun a => c.connectedSpace_gluePiece T E₁ E₂ a
  have : ConnectedSpace c.closed.manifold.carrier := c.closed.base.2.1
  have hseam := c.numSeams_glueCut_pos T f
  have hfinite : ∀ a k, {z | β (TorusManifold.mapH ((c.glueCut T f).incl a)
      ((d a).relClass (c.glueCentre T E₁ E₂ a) z)) ≤ k}.Finite := fun a k =>
    (hfin a (r₀ * k)).subset fun z hz => by
      show _ ≤ r₀ * k
      rw [hd a, constr_smul_intClass]
      exact mul_le_mul_of_nonneg_left (Int.cast_le.2 hz) hr₀.le
  refine c.mapSeries_glue_eq_of_lists T f hg hpos hr₀ h hd dM hdM hcore sg hfin hτ hsgn hε
    fun N κ p v hκ hκU hκp hp hpdir hplim hv hvU hvdir => ?_
  refine N.hasTupleLists_of_limits_of_signs h c.numEnds_closed hseam dM
    (m := c.glueCentre T E₁ E₂) (fun a => ?_) c.closed.base.2.2 (c.two_nsmul_glueShift_add T f)
    hfinite hκ hκU hκp p hp hpdir hplim hv hvU hvdir sg σ ?_
    (hsign N κ p v hκ hκU hκp hp hpdir hplim hv hvU hvdir)
  · rcases a with _ | ⟨⟨⟩⟩ | j
    exacts [E₁.base.2.2, E₂.base.2.2, hcore j]
  obtain ⟨θ, hθ, hθc, hθU⟩ := N.exists_seamForm h c.closed.manifold.basisH
    (r₀ • intClass c.closed.manifold.basisH β) fun a l => by
      rw [constr_smul_intClass, hd a]
      rfl
  exact N.hasGluedLimits h hseam hκp hp hpdir hv hvU hvdir
    (h.strength_eq none ▸ (d none).strength_pos) hκ hκU hθ hθc hθU

end SeibergWitten.TorsionSide.Comparison.Capping

end
