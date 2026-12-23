/-
Normal coordinates with no more crossings on any edge.
-/
import Canon.Lemmas.NormalSurfaces.Confluence.DualSwitches
import Canon.Lemmas.NormalSurfaces.Haken.LeastCoordinates

/-!
# Normalisation edge by edge

Filling a gap makes no new change of colour along any edge, as every neighbour of a point that
gets coloured is then coloured.  So the steps from a developing state that is no union of spheres
to a closed open one raise the crossing number of no edge, and the coordinates of the last state
avoid every edge that the first one avoids.

## Main results

* `NormalSurfaces.State.switchCount_le_of_step`: a step raises no crossing number.
* `NormalSurfaces.Haken.exists_normal_below`: normal coordinates below a developing state.
-/

open NormalSurface TetrahedralGluing

namespace NormalSurfaces

namespace State

variable {τ : Type} {g : TetrahedralGluing τ} {N : ℕ} {Q R : State g N}

/-- Where a filled gap changes the colour, the state did. -/
theorem IsGap.isSwitch_of_fillGap {t s : τ} {p r : Point N} {a b : Fin 4} {j : ℕ}
    (h : Q.IsGap t p r) (hab : a ≠ b) (hj : (Q.fillGap t p r).IsSwitch s a b j) :
    Q.IsSwitch s a b j := by
  obtain ⟨x, y, hx, hy, hxj, hyj, hne⟩ := hj
  have hadj : x.Adj y := Point.adj_of_weight hab hx hy (by omega)
  refine ⟨x, y, hx, hy, hxj, hyj, ?_⟩
  have key : ∀ {u v : Point N}, u.Adj v → u ∈ (Q.fillGap t p r).pts s →
      v ∉ (Q.fillGap t p r).pts s → u ∈ Q.pts s ∧ v ∉ Q.pts s := fun huv hu hv =>
    ⟨((Q.mem_fill_pts _).1 hu).resolve_right fun e => hv (h.mem_fillGap_of_adj e huv),
      fun e => hv ((Q.mem_fill_pts _).2 (Or.inl e))⟩
  by_cases hxR : x ∈ (Q.fillGap t p r).pts s
  · obtain ⟨hu, hv⟩ := key hadj hxR fun e => hne (iff_of_true hxR e)
    exact fun e => hv (e.1 hu)
  · obtain ⟨hu, hv⟩ := key hadj.symm (by_contra fun e => hne (iff_of_false hxR e)) hxR
    exact fun e => hv (e.2 hu)

/-- A step changes the colour only where it changed before. -/
theorem isSwitch_of_step (h : Q.Step R) {t : τ} {p q : Fin 4} (hpq : p ≠ q) {j : ℕ}
    (hj : R.IsSwitch t p q j) : Q.IsSwitch t p q j := by
  rcases h with ⟨t', a, b, hs, rfl⟩ | ⟨t', a, b, hs, hR⟩
  · exact hs.1.isSwitch_of_fillGap hpq hj
  · rw [← isSwitch_dual_iff, hR] at hj
    exact isSwitch_dual_iff.1 (hs.1.isSwitch_of_fillGap hpq hj)

/-- **A step raises the crossing number of no edge.** -/
theorem switchCount_le_of_step (h : Q.Step R) (t : τ) {p q : Fin 4} (hpq : p ≠ q) :
    R.switchCount t p q ≤ Q.switchCount t p q := by
  classical
  exact Nat.count_mono_left fun _ _ hj => isSwitch_of_step h hpq hj

variable {G : Type} [Group G] {κ : τ × Fin 4 → G}

/-- Normalisation, edge by edge. -/
theorem exists_normal_switchCount_le [Finite τ] (hrev : g.HasNoReversedEdge)
    (hκ : IsEdgePlaced g κ) (Q : State g N) (hD : Q.Develops κ) (hns : ¬ Q.IsSpherical) :
    ∃ R : State g N, R.IsClosed ∧ R.IsOpen ∧ R.Develops κ ∧ ¬ R.IsSpherical ∧
      ∀ t p q, p ≠ q → R.switchCount t p q ≤ Q.switchCount t p q := by
  induction hw : Q.weight using Nat.strong_induction_on generalizing Q with
  | _ n ih =>
    by_cases hQ : Q.IsClosed ∧ Q.IsOpen
    · exact ⟨Q, hQ.1, hQ.2, hD, hns, fun _ _ _ _ => le_rfl⟩
    obtain ⟨Q', hstep⟩ : ∃ Q', Q.Step Q' := by
      by_contra e
      exact hQ (forall_not_step_iff.1 fun R hR => e ⟨R, hR⟩)
    obtain ⟨hD', hns'⟩ := develops_of_step hrev hκ hstep hD hns
    obtain ⟨R, h1, h2, h3, h4, h5⟩ :=
      ih _ ((weight_lt_of_step hstep).trans_eq hw) Q' hD' hns' rfl
    exact ⟨R, h1, h2, h3, h4,
      fun t p q hpq => (h5 t p q hpq).trans (switchCount_le_of_step hstep t hpq)⟩

end State

namespace Haken

variable {n N : ℕ} {G : Type} [Group G] {g : TetrahedralGluing (Fin n)} {κ : Fin n × Fin 4 → G}

/-- **Normal coordinates below a developing state.**  They are those of a closed open state with
no more switches on any edge; they solve the matching equations, are compatible, have no octagon,
develop and are no union of spheres. -/
theorem exists_normal_below (hrev : g.HasNoReversedEdge) (hκ : IsEdgePlaced g κ) (Q : State g N)
    (hD : Q.Develops κ) (hns : ¬ Q.IsSpherical) :
    ∃ (R : State g N) (x : Fin n × Fin 10 → ℕ), R.IsClosed ∧ R.IsOpen ∧ R.HasArcs x ∧
      (∀ t p q, p ≠ q → R.switchCount t p q ≤ Q.switchCount t p q) ∧
      ∃ hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b),
        IsCompatible x ∧ (∀ t k, 7 ≤ k.val → x (t, k) = 0) ∧
        FlagMove.Develops (endPerm x) (sidePerm x) (g.sheetPerm hx)
          (fun φ => κ (φ.tetrahedron, φ.face)) ∧
        ¬ FlagMove.IsSpherical (endPerm x) (sidePerm x) (g.sheetPerm hx) := by
  obtain ⟨R, hc, ho, hRD, hRns, hle⟩ := State.exists_normal_switchCount_le hrev hκ Q hD hns
  obtain ⟨x, hx, hxc, hx7⟩ := State.exists_hasArcs hc ho
  have hn := State.hasNoReturn_of_isClosed_of_isOpen hc ho
  refine ⟨R, x, hc, ho, hx, hle, hx.matching, hxc, hx7, ?_, fun e => hRns ?_⟩
  · exact FlagMove.Develops.congr (State.HasArcs.flagEquiv hx hn)
      (State.HasArcs.flagEquiv_endPerm hx hn) (State.HasArcs.flagEquiv_sidePerm hx hn)
      (State.HasArcs.flagEquiv_sheetPerm hx hn) (fun _ => rfl) hRD
  · unfold State.IsSpherical
    rw [State.HasArcs.chi_eq hx hn, State.HasArcs.numComponents_eq hx hn]
    exact (sub_eq_zero.1 e).symm

end Haken

end NormalSurfaces
