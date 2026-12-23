/-
The dimension of the vacua does not depend on the pointed curve.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.ForgetPoints
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.SlVacua.PointedPropagation
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.BaseCurve
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.ComponentPoints

/-!
# The dimension of the vacua

Propagation replaces the further points of a pointed curve by fresh ones without changing the
dimension of the vacua.  So two pointed curves on one marked surface are compared through curves
with the same points.

## Main results

* `FarTopology.ConformalBlocks.exists_pointedCurve_finrank_vacua_eq`: fresh further points.
* `FarTopology.ConformalBlocks.finrank_vacua_eq_of_point_eq`: the reduction to equal points.
-/

open BordismB CFT Function Module

noncomputable section

namespace FarTopology.ConformalBlocks

variable {N : ℕ} (hN : 2 ≤ N) {K : ℕ} {S : MarkedSurface}

/-- **Fresh further points**: for points off those of a curve which meet every component there is
a curve with these further points and vacua of the same dimension. -/
theorem exists_pointedCurve_finrank_vacua_eq {m : ℕ} (c : PointedCurve S m) {n : ℕ}
    (x : Fin n ↪ S.surface.carrier) (hx : ∀ k, x k ∉ Set.range c.point)
    (hcov : ∀ y, ∃ k, x k ∈ connectedComponent y) (l : S.points → Weight N K) :
    ∃ d : PointedCurve S n, d.complexStructure = c.complexStructure ∧
      (∀ k, d.point (Sum.inr k) = x k) ∧
        finrank ℂ (vacua hN d l) = finrank ℂ (vacua hN c l) := by
  obtain ⟨c', hc', hext, hpt⟩ := c.exists_extension x hx
  have hmeet : ∀ y, ∃ i : PointIndex S n, c'.point (i.map id (Fin.natAddEmb m)) ∈
      connectedComponent (α := S.surface.carrier) y := fun y => by
    obtain ⟨k, hk⟩ := hcov y
    exact ⟨Sum.inr k, (hpt k).symm ▸ hk⟩
  refine ⟨c'.keepPoints (Fin.natAddEmb m) hmeet, hc', hpt, ?_⟩
  exact (exists_vacua_equiv_isPropagation hN (c'.isExtension_keepPoints _ hmeet)
    (l := l)).choose.finrank_eq.symm.trans
      (exists_vacua_equiv_isPropagation hN hext (l := l)).choose.finrank_eq

/-- **One dimension for all pointed curves**, once curves with the same points have vacua of one
dimension. -/
theorem finrank_vacua_eq_of_point_eq
    (hsame : ∀ {n : ℕ} (a b : PointedCurve S n) (l : S.points → Weight N K), a.point = b.point →
      finrank ℂ (vacua hN a l) = finrank ℂ (vacua hN b l))
    {m m' : ℕ} (c : PointedCurve S m) (c' : PointedCurve S m') (l : S.points → Weight N K) :
    finrank ℂ (vacua hN c l) = finrank ℂ (vacua hN c' l) := by
  obtain ⟨n, x, hx, hcov⟩ := exists_embedding_meeting_components S.surface
    ((Set.finite_range c.point).union (Set.finite_range c'.point))
  obtain ⟨d, -, hd, he⟩ := exists_pointedCurve_finrank_vacua_eq hN c x
    (fun k h => hx k (Or.inl h)) hcov l
  obtain ⟨d', -, hd', he'⟩ := exists_pointedCurve_finrank_vacua_eq hN c' x
    (fun k h => hx k (Or.inr h)) hcov l
  rw [← he, ← he']
  refine hsame d d' l (funext fun i => ?_)
  rcases i with p | k
  · exact (d.point_inl p).trans (d'.point_inl p).symm
  · exact (hd k).trans (hd' k).symm

end FarTopology.ConformalBlocks

end
