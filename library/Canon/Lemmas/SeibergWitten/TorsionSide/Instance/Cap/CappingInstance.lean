/-
The rule of a capping from lists of monopoles on long necks.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.CappingSeries
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.CutSeries

/-!
# The rule of a capping on long necks

Let the piece of a capping and its solid tori carry matched data with the periods of one class of
the closed manifold.  If on every long neck the monopoles are listed by the tuples of monopoles of
the pieces, with one sign times the products of theirs, and the series of every solid torus is
killed to a sign by its core less one, then the pushed series of the piece is the factor of the
capping times the closed series.  The capping of a closed piece is empty, and two data of one
direction have the same series.

## Main results

* `SeibergWitten.TorsionSide.Comparison.Capping.mapSeries_incl_eq_of_numEnds_eq_zero`: closed
  pieces.
* `SeibergWitten.TorsionSide.Comparison.Capping.mapSeries_incl_eq_of_lists`: the rule.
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

/-- The pieces of the cut are connected. -/
theorem connectedSpace_headed (a : Option c.Tori) :
    ConnectedSpace (TorusManifold.headed E.manifold (c.torus T) a).carrier :=
  match a with
  | none => E.base.2.1
  | some j => c.connectedSpace_torus T j

/-- A capping of a piece with ends has seams. -/
theorem numSeams_cut_pos (hE : E.manifold.numEnds ≠ 0) : 0 < (c.cut T).numSeams := by
  cases c with
  | nil h => exact absurd h hE
  | cons f c => exact Nat.lt_of_lt_of_le one_pos (Nat.le_add_right 1 (c.split T).numSeams)

/-- **The rule of the capping of a closed piece**: one series for data of one direction. -/
theorem mapSeries_incl_eq_of_numEnds_eq_zero (hE : E.manifold.numEnds = 0)
    {β : c.closed.manifold.H →+ ℤ} {r₀ : ℝ} (hr₀ : 0 < r₀) (hβ : β.comp c.incl ≠ 0)
    (sgn : ∀ (P : TorusManifold) (d : P.Data P.basisH), d.Zero → ℤ)
    (d₀ : E.manifold.Data E.manifold.basisH)
    (dM : c.closed.manifold.Data c.closed.manifold.basisH)
    (hd₀ : d₀.periods = r₀ • intClass E.manifold.basisH (β.comp c.incl))
    (hdM : dM.periods = r₀ • intClass c.closed.manifold.basisH β) {ε : ℤ}
    (hsgn : ∀ (d : E.manifold.Data E.manifold.basisH)
      (p : EndSolution d.isFrame d.endField d.form d.reference) (cM : Configuration d.isFrame),
      (∀ᵐ x ∂frameVolume d.frame,
        cM.1 x = (p.1.2 x, fun i => frameDeriv d.frame i p.1.2 x)) →
        sgn _ d (Quot.mk _ p) = ε * monopoleSign d.isFrame p.1.1 cM) :
    mapSeries c.incl (mapSeries (d₀.relClass E.base.1) (sgn _ d₀)) =
      seriesAction c.factor (mapSeries (dM.relClass c.closed.base.1) (sgn _ dM)) := by
  cases c with
  | nil h =>
    have : ConnectedSpace E.manifold.carrier := E.base.2.1
    have : CompactSpace E.manifold.carrier := E.manifold.compactSpace_of_numEnds_eq_zero h
    show mapSeries id _ = seriesAction (1 : AddMonoidAlgebra ℤ E.manifold.H) _
    refine (mapSeries_id _).trans (Eq.trans ?_
      (DFunLike.congr_fun (map_one (seriesAction (R := ℤ) (G := E.manifold.H))) _).symm)
    refine TorusManifold.Data.mapSeries_relClass_eq h _ (fun hn j => ?_) (hsgn d₀) (hsgn dM)
    have h1 : d₀.periods = dM.periods := hd₀.trans hdM.symm
    have h2 : d₀.periods j ≠ 0 := fun h0 => hβ <| by
      have : Subsingleton (Fin (finrank ℤ E.manifold.H)) := by
        rw [hn]
        infer_instance
      refine AddMonoidHom.ext fun g => ?_
      rw [← E.manifold.basisH.sum_repr g, map_sum, Fintype.sum_subsingleton _ j, map_zsmul,
        AddMonoidHom.zero_apply]
      have hj : r₀ * ((β.comp (nil (K := ofDegree fillSign glueSign) h).incl)
          (E.manifold.basisH j) : ℝ) = 0 := by
        rw [← h0, hd₀]
        rfl
      rw [show (β.comp (nil (K := ofDegree fillSign glueSign) h).incl) (E.manifold.basisH j) = 0 by
        exact_mod_cast (mul_eq_zero.1 hj).resolve_left hr₀.ne', smul_zero]
    rw [← h1]
    exact mul_self_pos.2 h2
  | cons f c => exact absurd hE (by have := numEnds_succ_of_fill f.filling; omega)

/-- **The rule of a capping from lists on long necks**, for matched data on the cut. -/
theorem mapSeries_incl_eq_of_lists {f : Fin 3 → c.closed.manifold.Field}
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
    (hlist : ∀ (N : (c.cut T).Neck d) (κ : c.closed.manifold.carrier → Fin 3 → ℝ)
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
      N.HasTupleLists h κ v sg (σ : ℤ)) :
    mapSeries c.incl (mapSeries ((d none).relClass E.base.1) (sg none)) =
      seriesAction c.factor (mapSeries (dM.relClass c.closed.base.1) sgnM) := by
  have := fun a => c.connectedSpace_headed T a
  have : ConnectedSpace c.closed.manifold.carrier := c.closed.base.2.1
  have : CompactSpace c.closed.manifold.carrier :=
    c.closed.manifold.compactSpace_of_numEnds_eq_zero c.numEnds_closed
  have hlevel : ∀ a g, (TorusManifold.headed E.manifold (c.torus T) a).basisH.constr ℤ
      (d a).periods g = r₀ * β (TorusManifold.mapH ((c.cut T).incl a) g) := fun a g => by
    rw [hd a, constr_smul_intClass]
    rfl
  have hfinite : ∀ a k, {z | β (TorusManifold.mapH ((c.cut T).incl a)
      ((d a).relClass (c.cutCentre T a) z)) ≤ k}.Finite := fun a k =>
    (hfin a (r₀ * k)).subset fun z hz => by
      show _ ≤ r₀ * k
      rw [hlevel]
      exact mul_le_mul_of_nonneg_left (Int.cast_le.2 hz) hr₀.le
  refine c.mapSeries_incl_eq_seriesAction_factor T hfinite hτ (ε := ε * σ) hε ?_
  refine h.mapSeries_relClass_eq_tuples hf hpos c.numEnds_closed hseam dM (fun a l => ?_)
    (m := c.cutCentre T) (fun a => ?_) c.closed.base.2.2 (c.two_nsmul_neg_totalShift_add T) hsgn sg
    hfinite hlist |>.trans ?_
  · rw [hdM, constr_smul_intClass, hd a]
    rfl
  · rcases a with _ | j
    exacts [E.base.2.2, hcore j]
  · rw [Units.val_mul]

end SeibergWitten.TorsionSide.Comparison.Capping

end
