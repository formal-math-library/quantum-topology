import Canon.Topology.BranchedCover.BranchingIndex

/-!
# The cylinder of the local models of branched coverings

* `isOpen_branchingCylinder`, `mem_branchingCylinder`: the cylinder `D × U` over the unit disc.
* `exists_axisScale_mem`: copies of the cylinder scaled about a point of the axis, compatible with
  `(z, t) ↦ (z ^ m, t)`, lie in given neighbourhoods of that point.
-/

noncomputable section

variable {F : Type*} [NormedAddCommGroup F]

/-- The cylinder is open. -/
theorem isOpen_branchingCylinder : IsOpen (branchingCylinder : Set (ℂ × F)) :=
  Metric.isOpen_ball.prod Metric.isOpen_ball

/-- Membership in the cylinder. -/
theorem mem_branchingCylinder_iff {q : ℂ × F} :
    q ∈ branchingCylinder ↔ ‖q.1‖ < 1 ∧ ‖q.2‖ < 1 := by
  simp [branchingCylinder]

/-- Membership in the cylinder `D × (-1, 1)`. -/
theorem mem_branchingCylinder {q : ℂ × ℝ} :
    q ∈ branchingCylinder ↔ ‖q.1‖ < 1 ∧ |q.2| < 1 :=
  mem_branchingCylinder_iff

/-- The origin lies in the cylinder. -/
theorem zero_mem_branchingCylinder : ((0 : ℂ), (0 : F)) ∈ branchingCylinder := by
  simp [branchingCylinder]

variable [NormedSpace ℝ F]

/-- The homeomorphism `(z, t) ↦ (a z, b t + t₀)` of `ℂ × F`. -/
def axisScale (a : ℂ) (ha : a ≠ 0) (b : ℝ) (hb : b ≠ 0) (t₀ : F) : ℂ × F ≃ₜ ℂ × F :=
  (Homeomorph.mulLeft₀ a ha).prodCongr
    ((Homeomorph.smulOfNeZero b hb).trans (Homeomorph.addRight t₀))

/-- The value of `axisScale`. -/
theorem axisScale_apply (a : ℂ) (ha : a ≠ 0) (b : ℝ) (hb : b ≠ 0) (t₀ : F) (q : ℂ × F) :
    axisScale a ha b hb t₀ q = (a * q.1, b • q.2 + t₀) :=
  rfl

/-- Small rescalings of the cylinder about a point of the axis lie in a given neighbourhood of
that point, compatibly with `(z, t) ↦ (z ^ m, t)`. -/
theorem exists_axisScale_mem {m : ℕ} (hm : 0 < m) {t₀ : F} {U U' : Set (ℂ × F)}
    (hU : U ∈ nhds ((0 : ℂ), t₀)) (hU' : U' ∈ nhds ((0 : ℂ), t₀)) :
    ∃ (r : ℝ) (hr : 0 < r) (hrC : (r : ℂ) ≠ 0),
      (∀ q ∈ branchingCylinder, axisScale (r : ℂ) hrC r hr.ne' t₀ q ∈ U) ∧
        ∀ q ∈ branchingCylinder,
          axisScale ((r : ℂ) ^ m) (pow_ne_zero _ hrC) r hr.ne' t₀ q ∈ U' := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨δ', hδ', hball'⟩ := Metric.mem_nhds_iff.1 hU'
  obtain ⟨r, hr, hr1, hrδ, hrδ'⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ r ≤ δ ∧ r ≤ δ' :=
    ⟨min 1 (min δ δ'), by positivity, min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have bound : ∀ (a : ℂ) (q : ℂ × F) (d : ℝ), q ∈ branchingCylinder → ‖a‖ ≤ r → a ≠ 0 → r ≤ d →
      (a * q.1, r • q.2 + t₀) ∈ Metric.ball ((0 : ℂ), t₀) d := by
    intro a q d hq ha ha0 hd
    obtain ⟨hq1, hq2⟩ := mem_branchingCylinder_iff.1 hq
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    constructor
    · rw [dist_zero_right, norm_mul]
      have : ‖a‖ * ‖q.1‖ < ‖a‖ * 1 := mul_lt_mul_of_pos_left hq1 (norm_pos_iff.2 ha0)
      linarith
    · rw [dist_eq_norm, add_sub_cancel_right, norm_smul, Real.norm_of_nonneg hr.le]
      have : r * ‖q.2‖ < r * 1 := mul_lt_mul_of_pos_left hq2 hr
      linarith
  exact ⟨r, hr, hrC, fun q hq => hball (bound (r : ℂ) q δ hq
      (by rw [Complex.norm_real, Real.norm_of_nonneg hr.le]) hrC hrδ),
    fun q hq => hball' (bound ((r : ℂ) ^ m) q δ' hq (by
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.le]
      exact pow_le_of_le_one hr.le hr1 hm.ne') (pow_ne_zero _ hrC) hrδ')⟩
