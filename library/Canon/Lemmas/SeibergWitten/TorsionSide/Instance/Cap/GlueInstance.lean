/-
The rule of a gluing followed by a capping from lists of monopoles on long necks.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.CutSeries
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.GlueSeries

/-!
# The rule of a gluing followed by a capping on long necks

Let the factors of a gluing and the solid tori of a capping of the glued piece carry matched data
with the periods of one class of the closed manifold.  If on every long neck the monopoles are
listed by the tuples of monopoles of the pieces, with one sign times the products of theirs, and
the series of every solid torus is killed to a sign by its core less one, then the shifted product
of the series of the factors, pushed forward, is the factor of the capping times the closed
series.

## Main results

* `SeibergWitten.TorsionSide.Comparison.Capping.mapSeries_glue_eq_of_lists`: the rule.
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

/-- The pieces of the cut are connected. -/
theorem connectedSpace_gluePiece (E₁ E₂ : (ofDegree fillSign glueSign).Piece)
    (a : Option (Unit ⊕ c.Tori)) : ConnectedSpace (c.gluePiece T E₁ E₂ a).carrier :=
  match a with
  | none => E₁.base.2.1
  | some (.inl _) => E₂.base.2.1
  | some (.inr j) => c.connectedSpace_torus T j

/-- A gluing of connected factors into a connected piece has seams. -/
theorem numSeams_glueCut_pos : 0 < (c.glueCut T f).numSeams := by
  have : ConnectedSpace E₁.manifold.carrier := E₁.base.2.1
  have : ConnectedSpace E₂.manifold.carrier := E₂.base.2.1
  have : ConnectedSpace M.manifold.carrier := M.base.2.1
  refine Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero fun h0 => ?_)
    (Nat.le_add_right f.gluing.numSeams (c.split T).numSeams)
  have hdisj : range f.gluing.incl₁ ∩ range f.gluing.incl₂ = ∅ := by
    rw [f.gluing.range_inter, iUnion_eq_empty]
    exact fun k => absurd k.isLt (by omega)
  have hcompl : (range f.gluing.incl₁)ᶜ = range f.gluing.incl₂ :=
    (IsCompl.of_eq hdisj f.gluing.range_union).compl_eq
  have hclopen : IsClopen (range f.gluing.incl₁) :=
    ⟨⟨hcompl ▸ f.gluing.isOpenEmbedding_incl₂.isOpen_range⟩,
      f.gluing.isOpenEmbedding_incl₁.isOpen_range⟩
  refine (range_nonempty f.gluing.incl₂).ne_empty ?_
  rw [← hcompl, hclopen.eq_univ (range_nonempty _), compl_univ]

/-- **The rule of a gluing followed by a capping from lists on long necks**, for matched data on
the cut. -/
theorem mapSeries_glue_eq_of_lists {g : Fin 3 → c.closed.manifold.Field}
    (hg : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ g univ)
    (hpos : ∀ x, ((hg.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation =
        c.closed.manifold.orientation.toFun x)
    {β : c.closed.manifold.H →+ ℤ} {r₀ r : ℝ} (hr₀ : 0 < r₀)
    {d : ∀ a, (c.gluePiece T E₁ E₂ a).Data
      (c.gluePiece T E₁ E₂ a).basisH}
    (h : (c.glueCut T f).IsMatched d r)
    (hd : ∀ a, (d a).periods = r₀ • intClass (c.gluePiece T E₁ E₂ a).basisH
      (β.comp (TorusManifold.mapH ((c.glueCut T f).incl a))))
    (dM : c.closed.manifold.Data c.closed.manifold.basisH)
    (hdM : dM.periods = r₀ • intClass c.closed.manifold.basisH β)
    (hcore : ∀ j, (c.torus T j).IsCentre (c.torusCore T j))
    (sg : ∀ a, (d a).Zero → ℤ)
    (hfin : ∀ a (k : ℝ), {z | (c.gluePiece T E₁ E₂ a).basisH.constr ℤ
      (d a).periods ((d a).relClass (c.glueCentre T E₁ E₂ a) z) ≤ k}.Finite)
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
    (hlist : ∀ (N : (c.glueCut T f).Neck d) (κ : c.closed.manifold.carrier → Fin 3 → ℝ)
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
      N.HasTupleLists h κ v sg (σ : ℤ)) :
    mapSeries c.incl (seriesAction (single f.shift (f.sign : ℤ))
        (mapSeries (f.gluing.inclH₁.coprod f.gluing.inclH₂)
          (prodSeries (mapSeries ((d none).relClass E₁.base.1) (sg none))
            (mapSeries ((d (some (.inl ()))).relClass E₂.base.1) (sg (some (.inl ()))))))) =
      seriesAction c.factor (mapSeries (dM.relClass c.closed.base.1) sgnM) := by
  have := fun a => c.connectedSpace_gluePiece T E₁ E₂ a
  have : ConnectedSpace c.closed.manifold.carrier := c.closed.base.2.1
  have : CompactSpace c.closed.manifold.carrier :=
    c.closed.manifold.compactSpace_of_numEnds_eq_zero c.numEnds_closed
  have hlevel : ∀ a g, (c.gluePiece T E₁ E₂ a).basisH.constr ℤ
      (d a).periods g = r₀ * β (TorusManifold.mapH ((c.glueCut T f).incl a) g) := fun a g => by
    rw [hd a, constr_smul_intClass]
    rfl
  have hfinite : ∀ a k, {z | β (TorusManifold.mapH ((c.glueCut T f).incl a)
      ((d a).relClass (c.glueCentre T E₁ E₂ a) z)) ≤ k}.Finite := fun a k =>
    (hfin a (r₀ * k)).subset fun z hz => by
      show _ ≤ r₀ * k
      rw [hlevel]
      exact mul_le_mul_of_nonneg_left (Int.cast_le.2 hz) hr₀.le
  refine c.mapSeries_glue_eq_seriesAction_factor T f hfinite hτ (ε := ε * σ) hε ?_
  refine h.mapSeries_relClass_eq_tuples hg hpos c.numEnds_closed (c.numSeams_glueCut_pos T f) dM
    (fun a l => ?_) (m := c.glueCentre T E₁ E₂) (fun a => ?_) c.closed.base.2.2
    (c.two_nsmul_glueShift_add T f) hsgn sg hfinite hlist |>.trans ?_
  · rw [hdM, constr_smul_intClass, hd a]
    rfl
  · rcases a with _ | ⟨⟨⟩⟩ | j
    exacts [E₁.base.2.2, E₂.base.2.2, hcore j]
  · rw [Units.val_mul]

end SeibergWitten.TorsionSide.Comparison.Capping

end
