/-
Shears of a normed space by a continuous amount with compact support.
-/
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Shears with compact support

Let `a` be a continuous real function on a finite dimensional normed space `E` that vanishes
outside a ball, and let `B` be a vector of `E`.  If `a` varies along the lines of direction `B`
at most half as fast as the parameter of the line, the map `p ↦ p - a p • B`, which moves every
point along its line of direction `B`, is a homeomorphism of `E` onto itself.

* `Homeomorph.exists_sub_smul`: the homeomorphism.
-/

/-- Let `a : E → ℝ` be continuous, vanishing at the points at distance at least `R` from `v`,
with `|a (p + τ • B) - a p| ≤ |τ| / 2` for all points `p` and all real `τ`.  Then
`p ↦ p - a p • B` is a homeomorphism of `E` onto itself. -/
theorem Homeomorph.exists_sub_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {a : E → ℝ} (B : E) (ha : Continuous a) (v : E) (R : ℝ)
    (hsupp : ∀ p, R ≤ ‖p - v‖ → a p = 0)
    (hlip : ∀ (p : E) (τ : ℝ), |a (p + τ • B) - a p| ≤ |τ| / 2) :
    ∃ Φ : E ≃ₜ E, ∀ p, Φ p = p - a p • B := by
  have hcont : Continuous fun p : E => p - a p • B := continuous_id.sub (ha.smul continuous_const)
  -- two points with the same image lie on one line of direction `B`, at parameters `0` and `τ`
  have hinj : Function.Injective fun p : E => p - a p • B := by
    intro p q hpq
    have hp : p = q + (a p - a q) • B :=
      calc p = q - a q • B + a p • B := sub_eq_iff_eq_add.1 hpq
        _ = q + (a p - a q) • B := by rw [sub_smul]; abel
    have hτ : a p - a q = 0 := by
      have h := hlip q (a p - a q)
      rw [← hp] at h
      exact abs_eq_zero.1 (by linarith [abs_nonneg (a p - a q)])
    rw [hp, hτ, zero_smul, add_zero]
  -- the point of the line through `y` whose parameter is the fixed point of a contraction
  have hsurj : Function.Surjective fun p : E => p - a p • B := by
    intro y
    have hg : ContractingWith (1 / 2 : NNReal) fun τ : ℝ => a (y + τ • B) := by
      refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun τ τ' => ?_⟩
      have h := hlip (y + τ' • B) (τ - τ')
      rw [add_assoc, ← add_smul, add_sub_cancel] at h
      rw [Real.dist_eq, Real.dist_eq]
      push_cast
      linarith
    obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, a (y + τ • B) = τ := ⟨_, hg.fixedPoint_isFixedPt⟩
    refine ⟨y + τ • B, ?_⟩
    show y + τ • B - a (y + τ • B) • B = y
    rw [hτ, add_sub_cancel_right]
  -- the map is the identity off the ball, so the preimage of a compact set is compact
  have hproper : IsProperMap fun p : E => p - a p • B := by
    refine isProperMap_iff_isCompact_preimage.2 ⟨hcont, fun K hK => ?_⟩
    refine (hK.union (isCompact_closedBall v R)).of_isClosed_subset (hK.isClosed.preimage hcont)
      fun p hp => ?_
    by_cases hpR : R ≤ ‖p - v‖
    · have hpK : p - a p • B ∈ K := hp
      rw [hsupp p hpR, zero_smul, sub_zero] at hpK
      exact Or.inl hpK
    · exact Or.inr (Metric.mem_closedBall.2 (by rw [dist_eq_norm]; exact (not_le.1 hpR).le))
  exact ⟨(Equiv.ofBijective _ ⟨hinj, hsurj⟩).toHomeomorphOfContinuousClosed hcont
    hproper.isClosedMap, fun p => rfl⟩
