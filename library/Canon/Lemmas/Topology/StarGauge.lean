/-
Star-shaped bodies cut out by continuous positively homogeneous functions are balls.
-/
import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Star-shaped bodies are balls

Let `g` be a continuous positively homogeneous function on a finite-dimensional real normed
space, positive off the origin.  The map along the rays that carries `g` to the norm is a
homeomorphism of the space.  So the body `g ≤ 1` is the closed ball, its boundary `g = 1` the
sphere, and every segment from the origin a radius.

## Main results

* `StarGauge.exists_homeomorph`: the map along the rays.
* `StarGauge.exists_homeomorph_of_isCompact`: a compact set with every segment from the origin
  inside but for its end is a ball.
-/

open Metric Filter Set
open scoped Topology

noncomputable section

namespace StarGauge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] {g : E → ℝ}
  (hc : Continuous g) (hh : ∀ (t : ℝ) x, 0 ≤ t → g (t • x) = t * g x)
  (hp : ∀ x, x ≠ 0 → 0 < g x)

include hc hh hp

/-- Such a function dominates a multiple of the norm. -/
theorem exists_pos_mul_norm_le : ∃ c > 0, ∀ x, c * ‖x‖ ≤ g x := by
  rcases (sphere (0 : E) 1).eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun x => ?_⟩
    rcases eq_or_ne x 0 with rfl | hx
    · simpa using (hh 0 0 le_rfl).ge
    · refine absurd (show ‖x‖⁻¹ • x ∈ sphere (0 : E) 1 from ?_) (he ▸ notMem_empty _)
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]
  obtain ⟨u, hu, hmin⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn hne hc.continuousOn
  have hu0 : u ≠ 0 := fun h => by simp [h] at hu
  refine ⟨g u, hp u hu0, fun x => ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simpa using (hh 0 0 le_rfl).ge
  · have hs : ‖x‖⁻¹ • x ∈ sphere (0 : E) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]
    have h1 := hmin hs
    rw [mem_ofPred_eq, hh _ _ (inv_nonneg.2 (norm_nonneg x)), inv_mul_eq_div,
      le_div_iff₀ (norm_pos_iff.2 hx)] at h1
    exact h1

/-- **The map along the rays that carries `g` to the norm** is a homeomorphism; on every ray it
is the multiplication by a positive number. -/
theorem exists_homeomorph : ∃ Φ : E ≃ₜ E, (∀ x, ‖Φ x‖ = g x) ∧
    (∀ x, Φ x = (g x / ‖x‖) • x) ∧ ∀ (t : ℝ) x, 0 ≤ t → Φ (t • x) = t • Φ x := by
  obtain ⟨c, hc0, hle⟩ := exists_pos_mul_norm_le hc hh hp
  have hg0 : g 0 = 0 := by simpa using hh 0 0 le_rfl
  have hnn : ∀ x, 0 ≤ g x := fun x => (mul_nonneg hc0.le (norm_nonneg x)).trans (hle x)
  let φ : E → E := fun x => (g x / ‖x‖) • x
  let ψ : E → E := fun y => (‖y‖ / g y) • y
  have hφn : ∀ x, ‖φ x‖ = g x := fun x => by
    rcases eq_or_ne x 0 with rfl | hx
    · simp [φ, hg0]
    · simp only [φ, norm_smul, Real.norm_eq_abs, abs_div, abs_norm, abs_of_nonneg (hnn x),
        div_mul_cancel₀ _ (norm_ne_zero_iff.2 hx)]
  have hψn : ∀ y, g (ψ y) = ‖y‖ := fun y => by
    rcases eq_or_ne y 0 with rfl | hy
    · simp [ψ, hg0]
    · simp only [ψ, hh _ _ (div_nonneg (norm_nonneg y) (hnn y)),
        div_mul_cancel₀ _ (hp y hy).ne']
  have hφc : Continuous φ := continuous_iff_continuousAt.2 fun x => by
    rcases eq_or_ne x 0 with rfl | hx
    · rw [ContinuousAt, show φ 0 = 0 by simp [φ]]
      exact squeeze_zero_norm (fun x => (hφn x).le) (hg0 ▸ hc.tendsto 0)
    · exact ((hc.continuousAt.div continuous_norm.continuousAt
        (norm_ne_zero_iff.2 hx)).smul continuousAt_id)
  have hψc : Continuous ψ := continuous_iff_continuousAt.2 fun y => by
    rcases eq_or_ne y 0 with rfl | hy
    · rw [ContinuousAt, show ψ 0 = 0 by simp [ψ]]
      refine squeeze_zero_norm (a := fun y : E => c⁻¹ * ‖y‖) (fun y => ?_)
        ((continuous_const.mul continuous_norm).tendsto' 0 0 (by simp))
      rw [← div_eq_inv_mul, le_div_iff₀' hc0]
      exact (hle _).trans (hψn y).le
    · exact ((continuous_norm.continuousAt.div hc.continuousAt (hp y hy).ne').smul
        continuousAt_id)
  refine ⟨⟨⟨φ, ψ, fun x => ?_, fun y => ?_⟩, hφc, hψc⟩, hφn, fun _ => rfl, fun t x ht => ?_⟩
  · rcases eq_or_ne x 0 with rfl | hx
    · simp [φ, ψ]
    · have h1 : 0 < g x := hp x hx
      have h2 : 0 < ‖x‖ := norm_pos_iff.2 hx
      show (‖φ x‖ / g (φ x)) • φ x = x
      rw [hφn, hh _ _ (div_nonneg h1.le h2.le), smul_smul]
      rw [show g x / (g x / ‖x‖ * g x) * (g x / ‖x‖) = 1 by field_simp, one_smul]
  · rcases eq_or_ne y 0 with rfl | hy
    · simp [φ, ψ]
    · have h1 : 0 < g y := hp y hy
      have h2 : 0 < ‖y‖ := norm_pos_iff.2 hy
      show (g (ψ y) / ‖ψ y‖) • ψ y = y
      simp only [hψn y, ψ, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos h2 h1), smul_smul]
      rw [show ‖y‖ / (‖y‖ / g y * ‖y‖) * (‖y‖ / g y) = 1 by field_simp, one_smul]
  · show (g (t • x) / ‖t • x‖) • t • x = t • (g x / ‖x‖) • x
    rcases ht.eq_or_lt with rfl | ht'
    · simp
    · rw [hh t x ht, norm_smul, Real.norm_eq_abs, abs_of_pos ht',
        mul_div_mul_left _ _ ht'.ne', smul_comm]

omit hc hh hp

/-- **A compact star-shaped set is a ball.**  If every segment from the origin to a point of a
compact set lies, but for that point, in its interior, a homeomorphism along the rays carries
the set onto the closed ball and its frontier onto the sphere. -/
theorem exists_homeomorph_of_isCompact {K : Set E} (hK : IsCompact K)
    (h0 : (0 : E) ∈ interior K) (hstar : ∀ x ∈ K, ∀ t ∈ Ico (0 : ℝ) 1, t • x ∈ interior K) :
    ∃ Φ : E ≃ₜ E, Φ '' K = closedBall 0 1 ∧ Φ '' frontier K = sphere 0 1 ∧
      ∀ x, Φ x = (‖Φ x‖ / ‖x‖) • x := by
  have habs : Absorbent ℝ K := absorbent_nhds_zero (mem_interior_iff_mem_nhds.1 h0)
  have hmem : ∀ x ∈ K, ∀ t ∈ Icc (0 : ℝ) 1, t • x ∈ K := fun x hx t ht =>
    ht.2.lt_or_eq.elim (fun h => interior_subset (hstar x hx t ⟨ht.1, h⟩))
      (fun h => by rwa [h, one_smul])
  -- the sublevel sets
  have hle : ∀ a : ℝ, 0 < a → ∀ x, gauge K x ≤ a ↔ a⁻¹ • x ∈ K := by
    intro a ha x
    refine ⟨fun h => ?_, fun h => gauge_le_of_mem ha.le
      ((mem_smul_set_iff_inv_smul_mem₀ ha.ne' _ _).2 h)⟩
    have hb : ∀ b : ℝ, a < b → b⁻¹ • x ∈ K := by
      intro b hab
      obtain ⟨c, hc0, hcb, hc⟩ := exists_lt_of_gauge_lt habs (h.trans_lt hab)
      obtain ⟨k, hk, rfl⟩ := hc
      show b⁻¹ • c • k ∈ K
      rw [smul_smul]
      exact hmem k hk _ ⟨mul_nonneg (inv_nonneg.2 (hc0.trans hcb).le) hc0.le, by rw [inv_mul_le_one₀ (hc0.trans hcb)]; exact hcb.le⟩
    refine hK.isClosed.mem_of_tendsto (f := fun b : ℝ => b⁻¹ • x) (b := 𝓝[>] a) ?_
      (eventually_nhdsWithin_of_forall hb)
    exact ((continuousAt_inv₀ ha.ne').smul continuousAt_const).continuousWithinAt
  have hlt : ∀ a : ℝ, 0 < a → ∀ x, gauge K x < a ↔ a⁻¹ • x ∈ interior K := by
    intro a ha x
    constructor
    · intro h
      obtain ⟨c, hc0, hca, k, hk, rfl⟩ := exists_lt_of_gauge_lt habs h
      show a⁻¹ • c • k ∈ interior K
      rw [smul_smul]
      exact hstar k hk _ ⟨by positivity, by rw [inv_mul_lt_one₀ ha]; exact hca⟩
    · intro h
      have ht : ∀ᶠ t in 𝓝 (1 : ℝ), t • a⁻¹ • x ∈ interior K :=
        ((continuous_id.smul continuous_const).tendsto' 1 _ (one_smul ℝ _)).eventually
          (isOpen_interior.mem_nhds h)
      obtain ⟨t, ht1, htK⟩ := ((ht.filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin (s := Ioi (1 : ℝ)))).exists.imp fun t h => (⟨h.2, h.1⟩ : _ ∧ _)
      have h1 : gauge K x ≤ a / t := (hle (a / t) (by positivity) x).2 (by
        rw [inv_div, div_eq_mul_inv, ← smul_smul]
        exact interior_subset htK)
      exact h1.trans_lt (div_lt_self ha ht1)
  have hh : ∀ (t : ℝ) x, 0 ≤ t → gauge K (t • x) = t * gauge K x := fun t x ht => by
    rw [gauge_smul_of_nonneg ht, smul_eq_mul]
  have hp : ∀ x, x ≠ 0 → 0 < gauge K x := fun x hx =>
    (gauge_pos habs ((NormedSpace.isVonNBounded_iff ℝ).2 hK.isBounded)).2 hx
  have hc : Continuous (gauge K) := continuous_iff_continuousAt.2 fun x => by
    refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
    · rcases lt_or_ge 0 a with ha0 | ha0
      · have ho : IsOpen {y | a⁻¹ • y ∉ K} := hK.isClosed.isOpen_compl.preimage (by fun_prop)
        filter_upwards [ho.mem_nhds (fun h => ((hle a ha0 x).2 h).not_gt ha)] with y hy
        exact not_le.1 fun h => hy ((hle a ha0 y).1 h)
      · rcases ha0.lt_or_eq with ha0 | rfl
        · exact Eventually.of_forall fun y => ha0.trans_le (gauge_nonneg y)
        · have hx : x ≠ 0 := by
            rintro rfl
            simp at ha
          filter_upwards [isOpen_ne.mem_nhds hx] with y hy
          exact hp y hy
    · have ha0 : 0 < a := (gauge_nonneg x).trans_lt ha
      have ho : IsOpen {y : E | a⁻¹ • y ∈ interior K} := isOpen_interior.preimage (by fun_prop)
      filter_upwards [ho.mem_nhds ((hlt a ha0 x).1 ha)] with y hy
      exact (hlt a ha0 y).2 hy
  obtain ⟨Φ, hΦn, hΦ, -⟩ := exists_homeomorph hc hh hp
  refine ⟨Φ, ?_, ?_, fun x => by rw [hΦn, ← hΦ]⟩
  · rw [Φ.image_eq_preimage_symm]
    ext y
    rw [mem_preimage, mem_closedBall_zero_iff, ← Φ.apply_symm_apply y, Φ.symm_apply_apply, hΦn,
      hle 1 one_pos, inv_one, one_smul]
  · rw [hK.isClosed.frontier_eq, Φ.image_eq_preimage_symm]
    ext y
    rw [mem_preimage, mem_sphere_zero_iff_norm, ← Φ.apply_symm_apply y, Φ.symm_apply_apply, hΦn,
      Set.mem_sdiff, le_antisymm_iff, hle 1 one_pos, ← not_lt, hlt 1 one_pos, inv_one, one_smul]

end StarGauge
