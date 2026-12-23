/-
The terms of order zero of the linearised monopole equations along a path of pairs.
-/
import Canon.Lemmas.MonopoleFloer.Signs.PairTerms
import Canon.Lemmas.MonopoleFloer.TameMultiple

/-!
# Terms of order zero along a path

Along a path of pairs which converges at both ends the terms of order zero in the extended Hessians
are a bounded continuous path with limits.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_limitTerm_of_tendsToField`
-/

open Filter MonopoleFloer Topology
open scoped BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.SliceDatum

/-- **The terms of order zero along a path** of pairs which converges at both ends. -/
theorem exists_limitTerm_of_tendsToField {D : SliceDatum} {z : ℝ → MonopoleFloer.Field D.Slice}
    (hz : IsSmoothFamily z) {x y : MonopoleFloer.Field D.Slice} (hx : IsSmoothField x)
    (hy : IsSmoothField y) (hzx : TendsToField D.frame atBot z x)
    (hzy : TendsToField D.frame atTop z y) : ∃ B : ℝ →ᵇ D.ZeroTerm,
      (∀ t, B t = D.limitTerm (isSmoothField_slice hz t)) ∧
        Tendsto B atBot (𝓝 (D.limitTerm hx)) ∧ Tendsto B atTop (𝓝 (D.limitTerm hy)) := by
  obtain ⟨Q, hQ⟩ := D.isTame.exists_tameFamily
  have h1 {x : MonopoleFloer.Field D.Slice} (hx : IsSmoothField x) :
      D.IsPairTerm (Q.map 1) x (D.limitTerm hx) := by
    rw [hQ, one_smul]
    exact isPairTerm_limitTerm hx
  obtain ⟨B, hB⟩ := exists_forall_isPairTerm Q (continuous_const (y := (1 : ℝ))) tendsto_const_nhds
    tendsto_const_nhds hz hzx hzy
  have h2 {l : Filter ℝ} [l.IsCountablyGenerated] {x : MonopoleFloer.Field D.Slice}
      (hx : IsSmoothField x) (h : TendsToField D.frame l z x) :
      Tendsto B l (𝓝 (D.limitTerm hx)) :=
    tendsto_of_isPairTerm_map Q tendsto_const_nhds
      ((tendsToField_iff D.isLocalFrameOn (isSmoothField_slice hz) hx).1 h 2) hB (h1 hx)
  exact ⟨B, fun t => (hB t).eq (h1 _) fun _ _ => rfl, h2 hx hzx, h2 hy hzy⟩

end FurtherProofs.MonopoleKnot.SliceDatum
