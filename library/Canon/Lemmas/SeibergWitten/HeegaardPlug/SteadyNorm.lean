/-
The length of the spinors of a sequence of paths off their zeros.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SteadyOn
import Canon.Lemmas.SeibergWitten.MovingPath.StaticField
import Canon.Lemmas.SeibergWitten.MovingPath.Vacuum

/-!
# Paths off their zeros

For larger and larger strengths we look at solutions near a point where the field has length one
and does not depend on the index. If their main parts `α` are not small there, the length of `α`
tends to one.

## Main result

* `SeibergWitten.HeegaardPlug.PathSequence.IsSteadyAt.eventually_le_norm_sq`
-/

open Filter Manifold MeasureTheory Set Topology
open SeibergWitten.LargeField SeibergWitten.MovingPath
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- The energy of the connections over a part of an open set. -/
private theorem LargeField.IsPathOn.setIntegral_le [T2Space M]
    {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (x : M) → TangentSpace (𝓡 3) x} {v b : M → Fin 3 → ℝ} {r D S : ℝ} {U K : Set M}
    {z : ℝ → MonopoleFloer.Field M} (h : LargeField.IsPathOn he u v b r D S U z) (hr : 0 ≤ r)
    (hz : MonopoleFloer.IsSmoothFamily z) (hS : 0 ≤ S) (hK : K ⊆ U) :
    ∫ p in Icc (-S) S ×ˢ K, ∑ k, deriv (fun s => (z s).1 p.2 k) p.1 ^ 2
      ∂(volume.prod (frameVolume e)) ≤ D * r := by
  have := isFiniteMeasure_frameVolume he
  let f (p : ℝ × M) : ℝ := ‖imQ fun k => deriv (fun s => (z s).1 p.2 k) p.1‖ ^ 2 +
    r * ‖deriv (fun s => (z s).2 p.2) p.1‖ ^ 2
  have hf : Continuous f := continuous_energyDensity hz
  have hi (K : Set M) : IntegrableOn f (Icc (-S) S ×ˢ K) (volume.prod (frameVolume e)) :=
    (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_univ)).mono_set
      (prod_mono_right (subset_univ K))
  have h0 (p : ℝ × M) : 0 ≤ r * ‖deriv (fun s => (z s).2 p.2) p.1‖ ^ 2 := by positivity
  have h1 : ∫ p in Icc (-S) S ×ˢ U, f p ∂(volume.prod (frameVolume e)) ≤ D * r := by
    rw [setIntegral_prod _ (hi U), integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (neg_le_self hS)]
    exact h.integral_le
  refine le_trans (integral_mono_of_nonneg (ae_of_all _ fun p => Finset.sum_nonneg fun k _ =>
    sq_nonneg _) (hi K) (ae_of_all _ fun p => ?_)) ((setIntegral_mono_set (hi U)
      (ae_of_all _ fun p => add_nonneg (sq_nonneg _) (h0 p))
        (prod_mono_right hK).eventuallyLE).trans h1)
  simp only [f, norm_imQ_sq, dotProduct, ← sq]
  exact le_add_of_nonneg_right (h0 p)

namespace HeegaardPlug.PathSequence

variable [T2Space M] {o : Manifold.Orientation (𝓡 3) M} {P : PathSequence o} {D : ℝ}

/-- Where a path has no zeros, the part `α` tends to length one. -/
theorem IsSteadyAt.eventually_le_norm_sq {x : M} (h : P.IsSteadyAt D x)
    (h0 : ∀ᶠ q : ℕ × M in atTop ×ˢ 𝓝 x, ∀ t, |t| ≤ 1 → (t, q.2) ∉ P.smallSet q.1) {k : ℝ}
    (hk : k < 1) : ∀ᶠ q : ℕ × M in atTop ×ˢ 𝓝 x, k ≤ ‖alphaPath (P.field q.1).isFrame
      (fun y => (P.field q.1).vector (P.direction y) y)
        (P.field q.1).field (P.path q.1) 0 q.2‖ ^ 2 := by
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) M
  obtain ⟨p, hp, q, hq, hpq⟩ := eventually_prod_iff.1 h0
  obtain ⟨N, O, v, hO, hxO, hOq, hv, hv1, hvN⟩ := h.exists_unit_field hq
  obtain ⟨C, hC⟩ := exists_isFieldAt_const (P.field N).isFrame (l := fun _ => 1) contMDiff_const hv
    (fun _ => one_pos) hv1
  obtain ⟨B, hB, hxB, hBO⟩ := exists_compact_subset hO.isOpen hxO
  obtain ⟨A, hA, hxA, hAB⟩ := exists_compact_subset isOpen_interior hxB
  obtain ⟨κ, hκ, H⟩ := exists_vacuum_inside (P.contMDiff_direction_field N)
    (P.direction_field_self N) C |D| ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod hB)
      ((isCompact_singleton (x := (0 : ℝ))).prod hA) (by
        rw [interior_prod_eq, interior_Icc]
        exact prod_mono (singleton_subset_iff.2 (by norm_num)) hAB)
  have hlim : Tendsto (fun n => 1 - κ / P.strength n - (κ / P.strength n) ^ 2) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n => κ / P.strength n) atTop (𝓝 0) :=
      P.tendsto_strength.const_div_atTop κ
    simpa using (h1.const_sub 1).sub (h1.pow 2)
  refine eventually_prod_iff.2 ⟨_, (((hp.and (P.tendsto_strength.eventually_ge_atTop κ)).and
    (hlim.eventually_const_le hk)).and (hO.isPathOn 2)).and (eventually_ge_atTop N), _,
      isOpen_interior.mem_nhds hxA, fun {n} hn z hz => ?_⟩
  have hs := hO.isSameOn hvN hn.2
  have hz2 := hs.isPathOn subset_rfl hn.1.2
  have hr0 : 0 < P.strength n := by linarith [hn.1.1.1.2]
  have hsmall (b : ℝ × M) (hb : b ∈ Icc (-1 : ℝ) 1 ×ˢ B) :
      4 * (1 - ‖(P.path n b.1).2 b.2‖ ^ 2) ≤ 1 := by
    have h1 := hpq hn.1.1.1.1 (hOq (hBO hb.2)) b.1 (abs_le.2 hb.1)
    simp only [smallSet, LargeField.smallSet, mem_ofPred_eq, not_lt,
      hs.alphaPath_eq (hBO hb.2)] at h1
    rw [alphaPath] at h1
    rw [norm_sq_eq (φ := (P.path n b.1).2 b.2) (hv1 b.2) (P.direction_field_self N b.2)]
    linarith only [h1, sq_nonneg ‖betaPart (v b.2) (SeibergWitten.direction (P.field N).isFrame
      (fun y => (P.field N).vector (P.direction y) y) b.2) ((P.path n b.1).2 b.2)‖]
  have henergy := ((hz2.mono hr0.le le_rfl hBO one_le_two two_pos).setIntegral_le hr0.le
    (hz2.isPathAt 0 (by norm_num) x hxO).smooth zero_le_one subset_rfl).trans
      (show D * P.strength n ≤ |D| * P.strength n ^ 2 from mul_le_mul (le_abs_self D)
        (le_self_pow₀ (hκ.trans hn.1.1.1.2) two_ne_zero) hr0.le (abs_nonneg D))
  obtain ⟨-, h1, h2, -⟩ := H (fun _ _ => 1) (fun _ => v) (P.strength n) (P.path n) hn.1.1.1.2
    (fun b hb => ⟨hC _ _, isPathAt_const_iff.2 (hz2.isPathAt b.1
      ((abs_le.2 hb.1).trans_lt one_lt_two) b.2 (hBO hb.2)), hsmall b hb⟩) henergy (0, z)
        ⟨rfl, interior_subset hz⟩
  have h3 := norm_sq_eq (φ := (P.path n 0).2 z) (hv1 z) (P.direction_field_self N z)
  rw [mul_comm, ← le_div_iff₀ hr0] at h1 h2
  have h5 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  have h6 := (abs_le.1 h1).2
  rw [hs.alphaPath_eq (hBO (interior_subset (hAB (interior_subset hz))))]
  simp only [defect, betaField, alphaPath] at h5 h6 ⊢
  linarith [hn.1.1.2]

end HeegaardPlug.PathSequence

end SeibergWitten
