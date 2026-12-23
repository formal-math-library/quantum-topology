/-
Closed crescents and lenses between two round circles are in charts.
-/
import Canon.Lemmas.FloerAnalysis.ISO.Proofs.RectangleCharts

/-!
# Charts over crescents and lenses

A compact convex set of the plane with a neighbourhood that is embedded in a surface is in one chart
of the surface. So are the common part of two closed round discs, and what is in one closed disc and
not in a second open one: it becomes convex after an inversion about a real point of the second disc
outside the first.

## Main results

* `RefinedNotions.exists_chart_of_convex`: convex sets.
* `RefinedNotions.exists_chart_lens`, `RefinedNotions.exists_chart_crescent`: lenses and crescents.
-/

open Set Metric Complex FloerAnalysis.HS FloerAnalysis.Isotopy
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions

/-- The form is not positive on a closed disc. -/
theorem roundForm_nonpos_iff (x y : ℝ) (z : ℂ) :
    roundForm x y z ≤ 0 ↔ z ∈ closedBall (((x + y) / 2 : ℝ) : ℂ) |(y - x) / 2| := by
  rw [roundForm_eq_norm, sub_nonpos, sq_le_sq, abs_norm, mem_closedBall_iff_norm]

/-- A closed crescent is compact. -/
theorem isCompact_crescent (x y x' y' : ℝ) :
    IsCompact {z | roundForm x y z ≤ 0 ∧ 0 ≤ roundForm x' y' z} := by
  have h : Continuous (roundForm x' y') := by unfold roundForm; fun_prop
  simp only [roundForm_nonpos_iff]
  exact (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const h)

/-- A closed lens is compact and convex. -/
theorem isCompact_and_convex_lens (x y x' y' : ℝ) :
    IsCompact {z | roundForm x y z ≤ 0 ∧ roundForm x' y' z ≤ 0} ∧
      Convex ℝ {z | roundForm x y z ≤ 0 ∧ roundForm x' y' z ≤ 0} := by
  simp only [roundForm_nonpos_iff]
  exact ⟨(isCompact_closedBall _ _).inter (isCompact_closedBall _ _),
    (convex_closedBall _ _).inter (convex_closedBall _ _)⟩

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [PreconnectedSpace S]
  {ψ : ℂ → S} {O : Set ℂ} (hO : IsOpen O) (hc : ContinuousOn ψ O) (hi : InjOn ψ O)
include hO hc hi

/-- **A compact convex set in an embedded region of the plane is in one chart.** -/
theorem exists_chart_of_convex {M : Set ℂ} (hM : IsCompact M) (hMx : Convex ℝ M) (hMO : M ⊆ O) :
    ∃ χ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ψ '' M ⊆ χ.source := by
  rcases M.eq_empty_or_nonempty with rfl | ⟨w, hw⟩
  · exact ⟨chartAt ℂ (ψ 0), IsManifold.chart_mem_maximalAtlas _, by simp⟩
  obtain ⟨δ, hδ, hsub⟩ := hM.exists_cthickening_subset_open hO hMO
  let T := Complex.equivRealProdCLM.symm
  have hint : ∀ z ∈ M, T.symm z ∈ interior (T ⁻¹' cthickening δ M) := fun z hz =>
    preimage_interior_subset_interior_preimage T.continuous
      (show T (T.symm z) ∈ interior _ by
        rw [T.apply_symm_apply]
        exact thickening_subset_interior_cthickening δ M (self_subset_thickening hδ M hz))
  obtain ⟨χ, hχ, hsrc⟩ := exists_chart_of_injOn (G := fun q => ψ (T q))
    (T.toHomeomorph.isCompact_preimage.2 hM.cthickening)
    ((hMx.cthickening δ).linear_preimage T.toLinearMap) ⟨_, hint w hw⟩
    (hc.comp T.continuous.continuousOn fun q hq => hsub hq)
    fun q hq q' hq' h => T.injective (hi (hsub hq) (hsub hq') h)
  refine ⟨χ, hχ, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact hsrc ⟨_, hint z hz, by simp⟩

variable {x y x' y' : ℝ}

/-- **A closed lens in an embedded region of the plane is in one chart.** -/
theorem exists_chart_lens (hL : {z | roundForm x y z ≤ 0 ∧ roundForm x' y' z ≤ 0} ⊆ O) :
    ∃ χ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S,
      ψ '' {z | roundForm x y z ≤ 0 ∧ roundForm x' y' z ≤ 0} ⊆ χ.source :=
  exists_chart_of_convex hO hc hi (isCompact_and_convex_lens x y x' y').1
    (isCompact_and_convex_lens x y x' y').2 hL

/-- **A closed crescent in an embedded region of the plane is in one chart.** -/
theorem exists_chart_crescent {l : ℝ} (hl : 0 < (x - l) * (y - l)) (hl' : (x' - l) * (y' - l) < 0)
    (hL : {z | roundForm x y z ≤ 0 ∧ 0 ≤ roundForm x' y' z} ⊆ O) :
    ∃ χ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S,
      ψ '' {z | roundForm x y z ≤ 0 ∧ 0 ≤ roundForm x' y' z} ⊆ χ.source := by
  have hx : x ≠ l := fun h => by simp [h] at hl
  have hy : y ≠ l := fun h => by simp [h] at hl
  have hx' : x' ≠ l := fun h => by simp [h] at hl'
  have hy' : y' ≠ l := fun h => by simp [h] at hl'
  -- the crescent after the inversion
  let ν : ℂ → ℂ := fun w => l + (1 : ℝ) / w
  let p := roundForm (1 / (x - l)) (1 / (y - l))
  let p' := roundForm (1 / (x' - l)) (1 / (y' - l))
  have hν : ∀ {w : ℂ}, w ≠ 0 → (roundForm x y (ν w) ≤ 0 ↔ p w ≤ 0) ∧
      (0 ≤ roundForm x' y' (ν w) ↔ p' w ≤ 0) := by
    intro w hw
    have h := congrArg SignType.sign (roundForm_inversion 1 l x y hx hy hw)
    have h' := congrArg SignType.sign (roundForm_inversion 1 l x' y' hx' hy' hw)
    rw [sign_mul, sign_pos (normSq_pos.2 hw), mul_one, sign_mul, sign_pos hl, one_mul] at h
    rw [sign_mul, sign_pos (normSq_pos.2 hw), mul_one, sign_mul, sign_neg hl', neg_one_mul,
      ← Left.sign_neg] at h'
    exact ⟨(sign_nonpos_iff.symm.trans (congrArg (· ≤ 0) h).to_iff).trans sign_nonpos_iff,
      (sign_nonneg_iff.symm.trans (congrArg (0 ≤ ·) h').to_iff).trans
        (sign_nonneg_iff.trans neg_nonneg)⟩
  have h0 : ∀ w ∈ {w | p w ≤ 0 ∧ p' w ≤ 0}, w ≠ 0 := by
    rintro _ hw rfl
    have h : p 0 = ((x - l) * (y - l))⁻¹ := by simp [p, roundForm_eq, mul_comm]
    exact hw.1.not_gt (h ▸ inv_pos.2 hl)
  have hνc : ContinuousOn ν {0}ᶜ := continuousOn_const.add (continuousOn_const.div continuousOn_id
    fun w hw => hw)
  obtain ⟨χ, hχ, hsrc⟩ := exists_chart_of_convex
    (hνc.isOpen_inter_preimage isOpen_compl_singleton hO)
    (hc.comp (hνc.mono inter_subset_left) fun w hw => hw.2)
    (fun w hw w' hw' h => by simpa [ν] using hi hw.2 hw'.2 h)
    (isCompact_and_convex_lens _ _ _ _).1 (isCompact_and_convex_lens _ _ _ _).2
    fun w hw => ⟨h0 w hw, hL ⟨(hν (h0 w hw)).1.2 hw.1, (hν (h0 w hw)).2.2 hw.2⟩⟩
  refine ⟨χ, hχ, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have hzl : z - l ≠ 0 := fun h => by
    have h1 := hz.1
    rw [sub_eq_zero.1 h, roundForm_eq] at h1
    simp at h1
    nlinarith
  have hz' : ν (z - l)⁻¹ = z := by simp [ν]
  have h := hν (inv_ne_zero hzl)
  rw [hz'] at h
  exact hsrc ⟨_, ⟨h.1.1 hz.1, h.2.1 hz.2⟩, congrArg ψ hz'⟩

end RefinedNotions
