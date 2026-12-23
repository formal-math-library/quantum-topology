/-
Gauge transformations that carry a path of pairs near another one.
-/
import Canon.Lemmas.MonopoleFloer.Push.PhaseTurns
import Canon.Lemmas.MonopoleFloer.Stable.Basic
import Canon.Lemmas.SeibergWitten.VortexSurface.MovingLine
import Canon.Lemmas.SeibergWitten.VortexSurface.NearbyBorders
import Canon.Lemmas.SeibergWitten.VortexSurface.StoppingClock

/-!
# Gauge transformations between paths of pairs

If a path of pairs is near another one up to gauge transformations, and both have limits, then slow
gauge transformations that rest far out carry it near the other.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_phase_of_isNearWithin`
-/

open Filter Manifold MeasureTheory Module MonopoleFloer Set UniformSpace
open SeibergWitten SeibergWitten.VortexSurface
open scoped BoundedContinuousFunction ContDiff Topology Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

variable {D : SliceDatum}

/-- Far out a path with a limit hardly moves. -/
private theorem eventually_norm_sub_le {l : Filter ℝ} {z : ℝ → MonopoleFloer.Field D.Slice}
    {x : MonopoleFloer.Field D.Slice} (h : TendsToField D.frame l z x) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ t in l, ∀ p, ‖(z t - x).1 p‖ ≤ r / 2 ∧ ‖(z t - x).2 p‖ ≤ r / 2 := by
  filter_upwards [h.1 [] (r / 2) (half_pos hr), h.2 [] (r / 2) (half_pos hr)] with t h1 h2 p
  exact ⟨(h1 p).le, (h2 p).le⟩

private theorem norm_sub_le_of_limit {a b x : MonopoleFloer.Field D.Slice} {r : ℝ} {p : D.Slice}
    (ha : ‖(a - x).1 p‖ ≤ r / 2 ∧ ‖(a - x).2 p‖ ≤ r / 2)
    (hb : ‖(b - x).1 p‖ ≤ r / 2 ∧ ‖(b - x).2 p‖ ≤ r / 2) :
    ‖(a - b).1 p‖ ≤ r ∧ ‖(a - b).2 p‖ ≤ r := by
  rw [← sub_sub_sub_cancel_right a b x]
  exact ⟨(norm_sub_le_of_le ha.1 hb.1).trans_eq (add_halves r),
    (norm_sub_le_of_le ha.2 hb.2).trans_eq (add_halves r)⟩

variable (D) in
/-- **Paths near a path** are near it after gauge transformations that do not move far out. -/
theorem exists_phase_of_isNearWithin : ∃ C : ℝ, 0 < C ∧ ∀ {z z' : ℝ → MonopoleFloer.Field D.Slice}
    {x y x' y' : MonopoleFloer.Field D.Slice}, TendsToField D.frame atBot z x →
    TendsToField D.frame atTop z y → TendsToField D.frame atBot z' x' →
    TendsToField D.frame atTop z' y' → ∀ {r : ℝ}, 0 < r →
    IsNearWithin D.isLocalFrameOn D.field (fun _ _ => r) z' z → ∃ (g : D.turns) (η : D.Phase),
      ∀ t p, |deriv (fun s => η.toFun s p) t| ≤ C * r ∧
        let γ (y : D.Slice) : ℂ := (η.turn t * g).1 y
        let v := gaugeField D.isLocalFrameOn D.field γ (z' t) - z t
        ‖v.1 p‖ ≤ C * r ∧ ‖v.2 p‖ ≤ C * r := by
  obtain ⟨K, hK⟩ := exists_clock
  refine ⟨|K| + 3, by positivity, fun {z z' x y x' y'} hx hy hx' hy' {r} hr ⟨γ, hγ, hγn⟩ => ?_⟩
  obtain ⟨θ, hθ, hθγ, hθd⟩ := exists_eq_mul_exp (g := fun t y => γ (t, y)) hγ fun t y => (hγn t y).1
  obtain ⟨R, hR0, hR⟩ : ∃ R : ℝ, 0 ≤ R ∧ ∀ ς : ℝ, ς = 1 ∨ ς = -1 → ∀ s t, R ≤ ς * s → R ≤ ς * t →
      ∀ p, (‖(z s - z t).1 p‖ ≤ r ∧ ‖(z s - z t).2 p‖ ≤ r) ∧
        ‖(z' s - z' t).1 p‖ ≤ r ∧ ‖(z' s - z' t).2 p‖ ≤ r := by
    obtain ⟨A, hA⟩ := eventually_atBot.1
      ((eventually_norm_sub_le hx hr).and (eventually_norm_sub_le hx' hr))
    obtain ⟨B, hB⟩ := eventually_atTop.1
      ((eventually_norm_sub_le hy hr).and (eventually_norm_sub_le hy' hr))
    have hA' := neg_abs_le A
    have hB' := le_abs_self B
    refine ⟨|A| + |B|, by positivity, fun ς hς s t hs ht p => ?_⟩
    rcases hς with rfl | rfl
    · have h1 := hB s (by linarith [abs_nonneg A])
      have h2 := hB t (by linarith [abs_nonneg A])
      exact ⟨norm_sub_le_of_limit (h1.1 p) (h2.1 p), norm_sub_le_of_limit (h1.2 p) (h2.2 p)⟩
    · have h1 := hA s (by linarith [abs_nonneg B])
      have h2 := hA t (by linarith [abs_nonneg B])
      exact ⟨norm_sub_le_of_limit (h1.1 p) (h2.1 p), norm_sub_le_of_limit (h1.2 p) (h2.2 p)⟩
  obtain ⟨ψ, hψ, h1, h2, h3⟩ := hK R hR0
  let g : D.turns := ⟨fun p => ⟨γ (0, p), mem_sphere_zero_iff_norm.2 (hγn 0 p).1⟩,
    hγ.comp (contMDiff_const.prodMk contMDiff_id)⟩
  let η : D.Phase :=
    { toFun := fun t p => -θ (ψ t) p
      early := fun p => -θ (-R) p
      late := fun p => -θ R p
      contMDiff := (hθ.comp ((hψ.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)).neg
      eventually_early := by
        filter_upwards [eventually_le_atBot (-(R + 1))] with t ht
        have h4 := (h2 (-1) (.inr rfl) t (by linarith)).2.2 (by linarith)
        rw [show ψ t = -R by linarith]
      eventually_late := by
        filter_upwards [eventually_ge_atTop (R + 1)] with t ht
        have h4 := (h2 1 (.inl rfl) t (by linarith)).2.2 (by linarith)
        rw [show ψ t = R by linarith] }
  refine ⟨g, η, fun t p => ⟨?_, ?_⟩⟩
  · have h4 : HasDerivAt (fun s => θ s p) (deriv (fun s => θ s p) (ψ t)) (ψ t) :=
      ((hθ.comp (contMDiff_id.prodMk contMDiff_const)).contDiff.differentiable (by simp)
        _).hasDerivAt
    have h5 := (h4.comp t (hψ.differentiable (by simp) t).hasDerivAt).neg
    rw [show deriv (fun s => η.toFun s p) t = _ from h5.deriv, abs_neg, abs_mul, mul_comm]
    have h6 : |deriv ψ t| ≤ |K| + 1 := by
      have h7 := abs_le.1 (h3 t).1
      have h8 := le_abs_self K
      exact abs_le.2 ⟨by linarith [abs_nonneg K], by linarith⟩
    exact mul_le_mul (h6.trans (by linarith)) ((hθd _ p).trans (hγn _ p).2.1) (abs_nonneg _)
      (by positivity)
  · have h4 : (fun y => ((η.turn t * g).1 y : ℂ)) = fun y => γ (ψ t, y) := funext fun y => by
      have h5 : ((η.turn t * g).1 y : ℂ) =
          Complex.exp ((-θ (ψ t) y : ℝ) * Complex.I) * γ (0, y) :=
        (Circle.coe_mul _ _).trans (congrArg (· * γ (0, y)) (Circle.coe_exp _))
      rw [h5, hθγ (ψ t) y, mul_left_comm, ← Complex.exp_add, ← add_mul]
      simp
    have h5 : (fun y => γ (ψ t, y)) ∈ gaugeGroup D.Slice :=
      ⟨hγ.comp (contMDiff_const.prodMk contMDiff_id), fun y => (hγn _ y).1⟩
    have h6 : (‖(z (ψ t) - z t).1 p‖ ≤ r ∧ ‖(z (ψ t) - z t).2 p‖ ≤ r) ∧
        ‖(z' t - z' (ψ t)).1 p‖ ≤ r ∧ ‖(z' t - z' (ψ t)).2 p‖ ≤ r := by
      rcases le_or_gt |t| R with ht | ht
      · rw [h1 t ht, sub_self, sub_self]
        simpa using hr.le
      · obtain ⟨ς, hς, hςt⟩ : ∃ ς : ℝ, (ς = 1 ∨ ς = -1) ∧ R ≤ ς * t := by
          rcases le_total 0 t with h | h
          · exact ⟨1, .inl rfl, by rw [one_mul, ← abs_of_nonneg h]; exact ht.le⟩
          · exact ⟨-1, .inr rfl, by rw [neg_one_mul, ← abs_of_nonpos h]; exact ht.le⟩
        have h7 := (h2 ς hς t hςt).1
        exact ⟨(hR ς hς _ _ h7 hςt p).1, (hR ς hς _ _ hςt h7 p).2⟩
    have h7 := norm_gaugeField_sub (he := D.isLocalFrameOn) D.field_ne_zero h5 (z' t) (z' (ψ t)) p
    have h8 := (hγn (ψ t) p).2.2
    have h9 : r + r + r ≤ (|K| + 3) * r := by nlinarith [abs_nonneg K]
    rw [h4]
    refine ⟨?_, ?_⟩
    · refine le_trans ?_ h9
      rw [← sub_add_sub_cancel _ (z (ψ t)) (z t), ← sub_add_sub_cancel _
        (gaugeField D.isLocalFrameOn D.field (fun y => γ (ψ t, y)) (z' (ψ t))) (z (ψ t))]
      exact norm_add_le_of_le (norm_add_le_of_le (h7.1.trans_le h6.2.1) h8.1) h6.1.1
    · refine le_trans ?_ h9
      rw [← sub_add_sub_cancel _ (z (ψ t)) (z t), ← sub_add_sub_cancel _
        (gaugeField D.isLocalFrameOn D.field (fun y => γ (ψ t, y)) (z' (ψ t))) (z (ψ t))]
      exact norm_add_le_of_le (norm_add_le_of_le (h7.2.trans_le h6.2.2) h8.2) h6.1.2

end FurtherProofs.MonopoleKnot.SliceDatum
