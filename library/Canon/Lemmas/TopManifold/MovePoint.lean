/-
An isotopy moving one point inside a chart.
-/
import Canon.Lemmas.Topology.ChartSupportedHomeomorph
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.UnitInterval

/-!
# Moving a point by an isotopy supported in a chart

## Main results

* `TopManifold.bijective_add_of_lipschitzWith`: the identity plus a contraction is bijective.
* `TopManifold.exists_isotopy_move_point`: a point in the domain of a chart is moved away from
  itself, at all positive times, by an isotopy of the identity supported in a given neighbourhood.
-/

open Set Metric Topology
open scoped unitInterval NNReal

noncomputable section

namespace TopManifold

/-- The identity plus a contraction of a complete normed group is bijective. -/
theorem bijective_add_of_lipschitzWith {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {φ : E → E} {K : ℝ≥0} (hK : K < 1) (hφ : LipschitzWith K φ) :
    Function.Bijective fun z => z + φ z := by
  have hc : ∀ w, ContractingWith K fun z => w - φ z := fun w =>
    ⟨hK, LipschitzWith.of_dist_le_mul fun x y => by
      rw [dist_eq_norm, sub_sub_sub_cancel_left, ← dist_eq_norm, dist_comm x y]
      exact hφ.dist_le_mul y x⟩
  refine ⟨fun x y hxy => (hc (x + φ x)).fixedPoint_unique' (add_sub_cancel_right x _) ?_,
    fun w => ?_⟩
  · show x + φ x - φ y = y
    rw [show x + φ x = y + φ y from hxy, add_sub_cancel_right]
  · obtain ⟨z, hz⟩ : ∃ z, w - φ z = z := ⟨_, (hc w).fixedPoint_isFixedPt⟩
    exact ⟨z, by
      show z + φ z = w
      nth_rw 1 [← hz]
      rw [sub_add_cancel]⟩

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]

/-- A point in the domain of a chart is moved away from itself, at all positive times, by an
isotopy that starts at the identity and rests outside a given neighbourhood. -/
theorem exists_isotopy_move_point [NeZero n]
    (ψ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n))) {U : Set X} (hU : IsOpen U) {p : X}
    (hp : p ∈ ψ.source) (hpU : p ∈ U) :
    ∃ H : C(I × X, X), (∀ s, IsHomeomorph fun x => H (s, x)) ∧ (∀ x, H (0, x) = x) ∧
      (∀ s, ∀ x ∉ U, H (s, x) = x) ∧ ∀ s, s ≠ 0 → H (s, p) ≠ p := by
  classical
  set a := ψ p with ha
  obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.1 (Filter.inter_mem
    (ψ.open_target.mem_nhds (ψ.map_source hp))
    ((ψ.continuousAt_symm (ψ.map_source hp)).preimage_mem_nhds
      (by rw [ψ.left_inv hp]; exact hU.mem_nhds hpU)))
  obtain ⟨v, hv⟩ : ∃ v : EuclideanSpace ℝ (Fin n), ‖v‖ = r / 2 :=
    ⟨EuclideanSpace.single 0 (r / 2), by simp [abs_of_pos hr]⟩
  let φ : I → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun s z =>
    ((s : ℝ) * max 0 (1 - ‖z - a‖ / r)) • v
  have hφ : ∀ s, LipschitzWith (1 / 2 : ℝ≥0) (φ s) := fun s => by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_eq_norm, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, ← mul_sub, abs_mul,
      abs_of_nonneg s.2.1, hv]
    have h1 : |max 0 (1 - ‖x - a‖ / r) - max 0 (1 - ‖y - a‖ / r)| ≤ ‖x - y‖ / r := by
      rw [max_comm 0, max_comm 0]
      refine (abs_max_sub_max_le_abs _ _ _).trans ?_
      rw [show 1 - ‖x - a‖ / r - (1 - ‖y - a‖ / r) = (‖y - a‖ - ‖x - a‖) / r by ring, abs_div,
        abs_of_pos hr]
      refine div_le_div_of_nonneg_right ((abs_norm_sub_norm_le _ _).trans_eq ?_) hr.le
      rw [sub_sub_sub_cancel_right, norm_sub_rev]
    calc (s : ℝ) * |max 0 (1 - ‖x - a‖ / r) - max 0 (1 - ‖y - a‖ / r)| * (r / 2)
        ≤ 1 * (‖x - y‖ / r) * (r / 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul s.2.2 h1 (abs_nonneg _) zero_le_one) (by linarith)
      _ = (1 / 2 : ℝ≥0) * ‖x - y‖ := by
          push_cast
          field_simp
  let G : I → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun s z => z + φ s z
  have hbij : ∀ s, Function.Bijective (G s) := fun s =>
    bijective_add_of_lipschitzWith (K := 1 / 2) (by norm_num) (hφ s)
  have hout : ∀ s, ∀ z ∉ closedBall a r, G s z = z := fun s z hz => by
    rw [mem_closedBall, dist_eq_norm, not_le, ← one_lt_div hr] at hz
    simp [G, φ, max_eq_left (sub_nonpos.2 hz.le)]
  have hin : ∀ s, ∀ z ∈ closedBall a r, G s z ∈ closedBall a r := fun s z hz => by
    by_contra h
    exact h (by rwa [(hbij s).1 (hout s _ h)])
  have hG : Continuous fun z : I × EuclideanSpace ℝ (Fin n) => G z.1 z.2 := by
    show Continuous fun z : I × EuclideanSpace ℝ (Fin n) =>
      z.2 + ((z.1 : ℝ) * max 0 (1 - ‖z.2 - a‖ / r)) • v
    fun_prop
  have hC : closedBall a r ⊆ ψ.target := fun z hz => (hball hz).1
  let act : I → X → X := fun s x => if x ∈ ψ.source then ψ.symm (G s (ψ x)) else x
  let H : C(I × X, X) := ⟨fun z => act z.1 z.2,
    ψ.continuous_extend_id (isCompact_closedBall a r) hC hG hout hin⟩
  have hmaps : ∀ s z, z ∈ ψ.target → G s z ∈ ψ.target := fun s z hz => by
    by_cases h : z ∈ closedBall a r
    exacts [hC (hin s z h), (hout s z h).symm ▸ hz]
  have hstab : ∀ s z, G s z ∈ ψ.target → z ∈ ψ.target := fun s z hz => by
    by_cases h : z ∈ closedBall a r
    exacts [hC h, hout s z h ▸ hz]
  have hsrc : ∀ s x, act s x ∈ ψ.source ↔ x ∈ ψ.source := fun s x => by
    by_cases hx : x ∈ ψ.source
    · simp [act, hx, ψ.map_target (hmaps s _ (ψ.map_source hx))]
    · simp [act, hx]
  have hψact : ∀ s x, x ∈ ψ.source → ψ (act s x) = G s (ψ x) := fun s x hx => by
    simp [act, hx, ψ.right_inv (hmaps s _ (ψ.map_source hx))]
  have hH : ∀ s, IsHomeomorph fun x => H (s, x) := fun s => by
    refine isHomeomorph_iff_continuous_bijective.2
      ⟨H.continuous.comp (Continuous.prodMk_right s), fun x y hxy => ?_, fun y => ?_⟩
    · change act s x = act s y at hxy
      by_cases hx : x ∈ ψ.source
      · have hy : y ∈ ψ.source := (hsrc s y).1 (hxy ▸ (hsrc s x).2 hx)
        refine ψ.injOn hx hy ((hbij s).1 ?_)
        rw [← hψact s x hx, ← hψact s y hy, hxy]
      · have hy : y ∉ ψ.source := fun hy => hx ((hsrc s x).1 (hxy ▸ (hsrc s y).2 hy))
        simpa [act, hx, hy] using hxy
    · by_cases hy : y ∈ ψ.source
      · obtain ⟨z, hz⟩ := (hbij s).2 (ψ y)
        have hzt : z ∈ ψ.target := hstab s z (hz ▸ ψ.map_source hy)
        exact ⟨ψ.symm z, by
          show act s (ψ.symm z) = y
          simp [act, ψ.map_target hzt, ψ.right_inv hzt, hz, ψ.left_inv hy]⟩
      · exact ⟨y, by show act s y = y; simp [act, hy]⟩
  refine ⟨H, hH, fun x => ?_, fun s x hx => ?_, fun s hs h => ?_⟩
  · show act 0 x = x
    by_cases hx : x ∈ ψ.source <;> simp [act, G, φ, hx, ψ.left_inv]
  · show act s x = x
    by_cases hxs : x ∈ ψ.source
    · have h : ψ x ∉ closedBall a r := fun h =>
        hx (ψ.left_inv hxs ▸ (hball h).2)
      simp [act, hxs, hout s _ h, ψ.left_inv hxs]
    · simp [act, hxs]
  · have := congrArg ψ (show act s p = p from h)
    rw [hψact s p hp] at this
    have h0 : (s : ℝ) • v = 0 := by simpa [G, φ, ← ha] using this
    rcases smul_eq_zero.1 h0 with h0 | h0
    · exact hs (Subtype.ext h0)
    · rw [h0, norm_zero] at hv
      linarith

end TopManifold

end
