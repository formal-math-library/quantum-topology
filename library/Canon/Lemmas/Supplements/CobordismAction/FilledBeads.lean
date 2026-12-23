import Canon.Lemmas.Supplements.CobordismAction.CutBeadCone
import Canon.Lemmas.Supplements.CobordismAction.CutGraphs
import Canon.Lemmas.Supplements.CobordismAction.FilledRegion

/-!
# The strand region near the beads

Near the beads the strand region, as a framed family over itself, is the product of the beads with
the balls that fill them.

## Main results

* `Supplements.exists_regionVector_iff_bead`: the vectors near a bead.
* `Supplements.mem_filledRegion_iff_bead`: the product with the ball.
-/

open Function
open scoped Topology
open CobordismSingularities HigherBord HigherFusion

noncomputable section

namespace Supplements

variable {l : ℕ} {len : Fin 3 → ℕ} {q : Fin 3 → ℝ}

/-! ### The points and vectors near a bead -/

/-- Where the radial coordinate of a bead is less than one the offsets from the bead are small. -/
theorem abs_gapOffset_lt_of_bead (h : cutPosition q 0 < 1) (i : Fin 3) : |gapOffset (q i)| < 1 := by
  obtain ⟨hv, -, hm, -⟩ := cutPosition_of_lt_bead h
  obtain ⟨h₀, h₁⟩ := abs_beadMap_le hv h.le
  rw [hm] at h₀ h₁
  have hi : (100 * gapOffset (q i)) ^ 2 ≤ 36 ^ 2 := by
    fin_cases i
    · exact (le_add_of_nonneg_right (sq_nonneg _)).trans h₀
    · exact (le_add_of_nonneg_left (sq_nonneg _)).trans h₀
    · exact (sq_le_sq' (abs_le.1 h₁).1 (abs_le.1 h₁).2).trans (by norm_num)
  refine (sq_lt_one_iff_abs_lt_one _).1 ?_
  linarith

/-- Near a bead the positions lie on the ball. -/
theorem ballEquation_cutPosition (h : cutPosition q 0 < 1) : ballEquation (cutPosition q) = 0 := by
  obtain ⟨⟨e₁, e₂⟩, hv, -⟩ := cutPosition_of_lt_bead h
  have e₁ : lowerRise (cutPosition q 1) ^ 2 + (cutPosition q 3 ^ 2 + cutPosition q 4 ^ 2) = 1 := e₁
  have e₂ : lowerRise (cutPosition q 0) ^ 2 + upperRise (cutPosition q 1) ^ 2 +
    cutPosition q 6 ^ 2 = 1 := e₂
  refine (ballEquation_eq_zero_iff _).2 ⟨(congrFun hv 2).symm, (congrFun hv 5).symm, ?_, ?_⟩
  · rw [add_assoc]
    exact e₁
  · rw [← lowerRise_eq_coneRise h.le]
    exact e₂

/-- Near a bead the vectors of the region are those of the ball. -/
theorem exists_regionVector_iff_bead (h : cutPosition q 0 < 1) {v : (Fin 7 → ℝ) × (Fin 3 → ℝ)} :
    (∃ ξ, regionVector q ξ = v) ↔ fderiv ℝ ballEquation (cutPosition q) v.1 = 0 ∧ v.2 = 0 := by
  have hc : ∀ᶠ q' in 𝓝 q, cutPosition q' 0 < 1 :=
    ((continuous_apply 0).comp contDiff_cutPosition.continuous).continuousAt.eventually
      (Iio_mem_nhds h)
  have hP : ∀ ξ, fderiv ℝ ballEquation (cutPosition q) (fderiv ℝ cutPosition q ξ) = 0 := fun ξ => by
    have h₁ := (contDiff_ballEquation.differentiable (by simp) (cutPosition q)).hasFDerivAt.comp q
      (contDiff_cutPosition.differentiable (by simp) q).hasFDerivAt
    have h₂ := h₁.unique ((hasFDerivAt_const 0 q).congr_of_eventuallyEq
      (hc.mono fun q' hq' => ballEquation_cutPosition hq'))
    exact congrArg (· ξ) h₂
  have hF : ∀ ξ, fderiv ℝ (regionCollapse 1) q ξ = 0 := fun ξ => by
    have h₁ : regionCollapse 1 =ᶠ[𝓝 q] fun _ => gapCentreAt q := by
      have h₀ : ∀ i, ∀ᶠ q' : Fin 3 → ℝ in 𝓝 q, |gapOffset (q' i)| < 1 →
          q' i - gapOffset (q' i) = q i - gapOffset (q i) := fun i =>
        (continuous_apply i).continuousAt.eventually (eventually_sub_gapOffset (q i))
      filter_upwards [hc, h₀ 0, h₀ 1, h₀ 2] with q' hq' h₀ h₁ h₂
      rw [(cutPosition_of_lt_bead hq').2.2.2]
      funext i
      have := abs_gapOffset_lt_of_bead hq'
      fin_cases i
      exacts [h₀ (this 0), h₁ (this 1), h₂ (this 2)]
    rw [h₁.fderiv_eq, fderiv_fun_const]
    rfl
  constructor
  · rintro ⟨ξ, rfl⟩
    exact ⟨hP ξ, hF ξ⟩
  · intro hv
    let D : (Fin 7 → ℝ) × (Fin 3 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) × (Fin 3 → ℝ) :=
      (fderiv ℝ ballEquation (cutPosition q)).toLinearMap.prodMap LinearMap.id
    have hD : ∀ v, v ∈ LinearMap.ker D ↔
        fderiv ℝ ballEquation (cutPosition q) v.1 = 0 ∧ v.2 = 0 := fun v => Prod.ext_iff
    refine exists_regionVector_eq (S := LinearMap.ker D) ?_ (fun ξ => (hD _).2 ⟨hP ξ, hF ξ⟩)
      ((hD v).2 hv)
    have hs : Surjective D := Surjective.prodMap
      (surjective_fderiv_ballEquation _ (ballEquation_cutPosition h)) surjective_id
    have := D.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 hs, finrank_top] at this
    simp only [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at this
    omega

/-- The points of the ball of a bead are points of the strand region. -/
theorem exists_cutPosition_eq_of_ball {c : Fin 3 → ℝ} (hc : gapVector c = 0) {v : Fin 7 → ℝ}
    (h : v 0 < 1) (hv : ballEquation v = 0) : ∃ q, cutPosition q = v ∧ regionCollapse 1 q = c := by
  obtain ⟨h₂, h₅, h₃, h₆⟩ := (ballEquation_eq_zero_iff v).1 hv
  have hs : positionChart v ∈ beadSpace := by
    constructor
    · show lowerRise (v 1) ^ 2 + (v 3 ^ 2 + v 4 ^ 2) = 1
      linarith
    · show lowerRise (v 0) ^ 2 + upperRise (v 1) ^ 2 + v 6 ^ 2 = 1
      rw [lowerRise_eq_coneRise h.le, h₆]
  obtain ⟨e₁, e₂⟩ := cutPosition_add_beadMap hc hs h
  refine ⟨_, e₁.trans (funext fun i => ?_), e₂⟩
  fin_cases i <;> first | rfl | exact h₂.symm | exact h₅.symm

/-- At the beads the framing of the region is that of the balls. -/
theorem cutFrame_of_gapVector_eq_zero {c : Fin 3 → ℝ} (hc : gapVector c = 0) (y : Fin 7 → ℝ)
    (u : (Fin 7 → ℝ) × (Fin 3 → ℝ)) (w : EuclideanSpace ℝ (Fin 0)) :
    cutFrame y c u = ballFrame y (u.1, w) := by
  have h : ∀ i, gapOffset (c i) = 0 := congrFun hc
  have h₁ : strandWeight c = 1 := Real.smoothTransition.one_of_one_le (by
    rw [h, h]
    norm_num)
  have h₂ : beadWeight c = 1 := Real.smoothTransition.one_of_one_le (by
    rw [h]
    norm_num)
  ext d
  fin_cases d <;> simp [cutFrame, ballFrame, h₁, h₂, mul_comm]

/-! ### The product with the ball -/

/-- The products of the beads with the balls that fill them belong to the strand region. -/
theorem mem_filledRegion_of_ball {z : FramedGraph l} (h : z.1.1.1 0 < 1)
    (hz : z ∈ levelProduct Fin.val ballEquation ballFrame (cutGraphs len l 3)) :
    z ∈ filledRegion l := by
  obtain ⟨zS, hS, v, u, hv, hu, e₁, e₂, e₃⟩ := hz
  obtain ⟨e, f₁, f₂, -⟩ := mem_cutGraphs_three_iff.1 hS
  obtain ⟨f₁, f₃⟩ := Prod.ext_iff.1 f₁
  rw [← f₁] at e₁
  rw [← f₂] at e₂
  rw [extend_val_eq_extendZero, zero_add] at e₁
  have hv0 : v 0 < 1 := by
    rw [e₁] at h
    simpa [extendZero] using h
  obtain ⟨q, hq, hF⟩ := exists_cutPosition_eq_of_ball (gapVector_beadPoint e) hv0 hv
  obtain ⟨ξ, hξ⟩ := (exists_regionVector_iff_bead (v := (u, 0)) (hq ▸ hv0)).2 ⟨hq ▸ hu, rfl⟩
  refine ⟨q, ξ, ?_, ?_, ?_, ?_⟩
  · rw [e₁, hq]
  · rw [e₁, hF]
    exact f₃.symm
  · rw [e₂, hξ, extend_val_eq_extendZero]
    exact Prod.ext (zero_add _) rfl
  · rw [e₃, hξ, hq, hF, cutFrame_of_gapVector_eq_zero (gapVector_beadPoint e)]

/-- **Near the beads the strand region is the product with the balls.** -/
theorem mem_filledRegion_iff_bead {z : FramedGraph l} (h : z.1.1.1 0 < 1)
    (hq : z.1.1.2.1 ∈ labelledRegion len) :
    z ∈ filledRegion l ↔ z ∈ levelProduct Fin.val ballEquation ballFrame (cutGraphs len l 3) := by
  refine ⟨?_, mem_filledRegion_of_ball h⟩
  rintro ⟨q, ξ, h₁, h₂, h₃, h₄⟩
  have hq₀ : cutPosition q 0 < 1 := by
    rw [h₁] at h
    simpa [extendZero] using h
  have hc : gapVector (regionCollapse 1 q) = 0 := by
    rw [(cutPosition_of_lt_bead hq₀).2.2.2]
    exact funext fun i => gapOffset_sub_self (q i)
  obtain ⟨e, he⟩ := exists_beadPoint_eq hc (h₂ ▸ hq)
  obtain ⟨hu, hw⟩ := (exists_regionVector_iff_bead hq₀).1 ⟨ξ, rfl⟩
  refine ⟨((((0, (beadPoint e, z.1.1.2.2)), 0), ⟨WithTopology.toTopology ⊥ e, 0⟩) :
    StratumGraph 3 3 (GapBead len) l), mem_cutGraphs_three_iff.2 ⟨e, rfl, rfl, rfl⟩, cutPosition q,
    (regionVector q ξ).1, ballEquation_cutPosition hq₀, hu, ?_, ?_, ?_⟩
  · rw [extend_val_eq_extendZero]
    exact Prod.ext (h₁.trans (zero_add _).symm) (Prod.ext (h₂.trans he.symm) rfl)
  · rw [extend_val_eq_extendZero, h₃, hw]
    exact Prod.ext (zero_add _).symm rfl
  · rw [h₄, cutFrame_of_gapVector_eq_zero hc]

end Supplements
