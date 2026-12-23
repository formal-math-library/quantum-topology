/-
The rule of a capping from the series of its cut.
-/
import Canon.Lemmas.GroupRing.ConeSeries.Tuples
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.Cut
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Counts

/-!
# The rule of a capping

The closed manifold of a capping is cut into the piece and solid tori.  If its series is the
series of the tuples of the pieces, shifted against the total shift, and the series of every solid
torus is killed to a sign by its core less one, then the series of the piece, pushed forward, is
the factor of the capping times the closed series.

## Main results

* `SeibergWitten.TorsionSide.Comparison.Capping.two_nsmul_neg_totalShift_add`: the centres.
* `SeibergWitten.TorsionSide.Comparison.Capping.mapSeries_incl_eq_seriesAction_factor`: the rule.
-/

open Set Function Module GroupRing AddMonoidAlgebra

noncomputable section

namespace SeibergWitten.TorsionSide.Comparison.Capping

variable {fillSign : ∀ {E M : TorusManifold}, TorusFilling E M → ℤˣ → Prop}
  {glueSign : ∀ {E₁ E₂ M : TorusManifold}, TorusGluing E₁ E₂ M → ℤˣ → Prop}
  (T : ∀ {E M : (ofDegree fillSign glueSign).Piece} (f : (ofDegree fillSign glueSign).Fill E M),
    FillingTorus f.filling)
  {E : (ofDegree fillSign glueSign).Piece} (c : Capping E)

/-- The centres of the pieces of the cut: that of the piece and the cores. -/
def cutCentre : ∀ a, (TorusManifold.headed E.manifold (c.torus T) a).H
  | none => E.base.1
  | some j => c.torusCore T j

/-- **The centres of the cut** add up to that of the closed manifold and twice the total shift
reversed. -/
theorem two_nsmul_neg_totalShift_add :
    2 • -c.totalShift + c.closed.base.1 =
      ∑ a, TorusManifold.mapH ((c.cut T).incl a) (c.cutCentre T a) := by
  rw [Fintype.sum_option, ← c.two_nsmul_totalShift_add T, ← add_assoc, ← smul_add,
    neg_add_cancel, smul_zero, zero_add, c.mapH_cut_none T]
  rfl

variable {d : ∀ a, (TorusManifold.headed E.manifold (c.torus T) a).Data
    (TorusManifold.headed E.manifold (c.torus T) a).basisH}
  {sg : ∀ a, (d a).Zero → ℤ}

/-- **The rule of a capping** from the series of the tuples of its cut. -/
theorem mapSeries_incl_eq_seriesAction_factor {β : c.closed.manifold.H →+ ℤ}
    (hfinite : ∀ a k, {z | β (TorusManifold.mapH ((c.cut T).incl a)
      ((d a).relClass (c.cutCentre T a) z)) ≤ k}.Finite)
    {τ : c.Tori → ℤˣ}
    (hτ : ∀ j, seriesAction (single (c.closedCore T j) 1 - 1)
      (mapSeries (fun z => TorusManifold.mapH ((c.cut T).incl (some j))
        ((d (some j)).relClass (c.cutCentre T (some j)) z)) (sg (some j))) =
      ⇑(single (0 : c.closed.manifold.H) (τ j : ℤ)).coeff)
    {ε : ℤˣ} (hε : ε * ∏ j, τ j = c.totalSign) {J : c.closed.manifold.H → ℤ}
    (hJ : J = seriesAction (single (-c.totalShift) (ε : ℤ))
      (mapSeries (fun z : ∀ a, (d a).Zero => ∑ a, TorusManifold.mapH ((c.cut T).incl a)
        ((d a).relClass (c.cutCentre T a) (z a))) fun z => ∏ a, sg a (z a))) :
    mapSeries c.incl (mapSeries ((d none).relClass E.base.1) (sg none)) =
      seriesAction c.factor J := by
  let cl : ∀ a, (d a).Zero → c.closed.manifold.H := fun a z =>
    TorusManifold.mapH ((c.cut T).incl a) ((d a).relClass (c.cutCentre T a) z)
  have h : ∀ a, IsFiniteBelow (fun z => β (cl a z)) (sg a) := fun a k =>
    (hfinite a k).subset fun z hz => hz.2
  have hmain := mapSeries_eq_seriesAction_of_tuples (W := fun a => (d a).Zero) (cl := cl) (sg := sg)
    h (c := c.closedCore T) (t := fun _ => 0) (σ := τ) hτ (-c.totalShift) ε hJ
  refine (mapSeries_comp fun y => ?_).trans ?_
  · refine (hfinite none (β y)).subset fun z hz => ?_
    exact le_of_eq (congrArg β
      ((DFunLike.congr_fun (c.mapH_cut_none T) _).trans (show c.incl _ = y from hz.2)))
  · have hcl : (fun z => c.incl ((d none).relClass (c.cutCentre T none) z)) = cl none :=
      funext fun z => (DFunLike.congr_fun (c.mapH_cut_none T) _).symm
    refine Eq.trans (congrArg (fun F => mapSeries F (sg none)) hcl) (hmain.trans ?_)
    rw [c.factor_eq T, hε, Finset.sum_const_zero, add_zero, neg_neg, Int.units_inv_eq_self]

end SeibergWitten.TorsionSide.Comparison.Capping

end
