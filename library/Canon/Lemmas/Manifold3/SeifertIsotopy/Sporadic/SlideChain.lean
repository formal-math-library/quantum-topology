/-
The chain of the charts of a slide.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.LayeredStretch
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.SlideCharts

/-!
# The chain of a slide

At each small height the chain runs along the first arc, rests at the first corner, runs along the
cap, rests at the second corner and runs back along the second arc. It is smooth in the position
and the height, at the rests it is on the knot and between them off it, it repeats a point only
within a rest and it is regular off the rests.

## Main results

* `Manifold3.SeifertIsotopy.Thin.IsSlideCharts.contMDiffOn_slideChain`
* `Manifold3.SeifertIsotopy.Thin.IsSlideCharts.slideChain_eq_or_rest`
* `Manifold3.SeifertIsotopy.Thin.IsSlideCharts.curveVelocity_slideChain_ne_zero`
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy.Thin

variable {M : Type} {h : M → ℝ} {a : ℝ × ℝ → M} {t₀ ε τ z z' : ℝ} {wA wl wB : ℝ → ℝ × ℝ}
  {CA CL CB : ℝ × ℝ → ℝ × ℝ}

/-- The second step is at its start before `-1 / 4`. -/
private theorem capStep_left (hz : z ≤ -1 / 4) : edgeStep (-1 / 4) (1 / 4) z = -1 :=
  edgeStep_of_le (by norm_num) hz

/-- The second step is at its end after `1 / 4`. -/
private theorem capStep_right (hz : 1 / 4 ≤ z) : edgeStep (-1 / 4) (1 / 4) z = 1 :=
  edgeStep_of_ge (by norm_num) hz

/-- Between its ends the first step is strictly between `-1` and `1`. -/
theorem chainStep_mem_Ioo (hz : z ∈ Ioo (-1 : ℝ) (-1 / 2)) :
    chainStep z ∈ Ioo (-1 : ℝ) 1 := by
  constructor
  · exact chainStep_neg_one.symm.trans_lt
      (strictMonoOn_chainStep (left_mem_Icc.2 (by norm_num)) (Ioo_subset_Icc_self hz) hz.1)
  · exact (strictMonoOn_chainStep (Ioo_subset_Icc_self hz) (right_mem_Icc.2 (by norm_num))
      hz.2).trans_eq (chainStep_of_ge le_rfl)

/-- Between its ends the second step is strictly between `-1` and `1`. -/
theorem capStep_mem_Ioo (hz : z ∈ Ioo (-1 / 4 : ℝ) (1 / 4)) :
    edgeStep (-1 / 4) (1 / 4) z ∈ Ioo (-1 : ℝ) 1 := by
  constructor
  · exact (capStep_left le_rfl).symm.trans_lt (strictMonoOn_edgeStep _ _
      (left_mem_Icc.2 (by norm_num)) (Ioo_subset_Icc_self hz) hz.1)
  · exact (strictMonoOn_edgeStep _ _ (Ioo_subset_Icc_self hz) (right_mem_Icc.2 (by norm_num))
      hz.2).trans_eq (capStep_right le_rfl)

namespace IsSlideCharts

variable (Cs : IsSlideCharts h a t₀ wA wl wB CA CL CB ε) (hτ : |τ| ≤ ε)
include Cs hτ

/-- Until the end of the first rest the chain runs along the first chart. -/
theorem slideChain_first (hz : z ≤ -1 / 4) :
    slideChain a CA CL CB (z, τ) = a (CA (chainStep z, τ)) := by
  simp only [slideChain]
  split_ifs with h1 h2
  · rfl
  · rw [capStep_left hz, chainStep_of_ge (by linarith [not_lt.1 h1]), ← Cs.first_corner τ hτ]
  · linarith [not_lt.1 h2]

/-- From the first rest to the second the chain runs along the middle chart. -/
theorem slideChain_cap (hz : z ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    slideChain a CA CL CB (z, τ) = a (CL (edgeStep (-1 / 4) (1 / 4) z, τ)) := by
  simp only [slideChain]
  split_ifs with h1 h2
  · rw [capStep_left (by linarith), chainStep_of_ge hz.1, Cs.first_corner τ hτ]
  · rfl
  · rw [capStep_right (by linarith [not_lt.1 h2]), chainStep_of_ge (by linarith [hz.2]),
      Cs.second_corner τ hτ]

/-- From the second rest on the chain runs back along the last chart. -/
theorem slideChain_second (hz : 1 / 4 ≤ z) :
    slideChain a CA CL CB (z, τ) = a (CB (chainStep (-z), τ)) := by
  simp only [slideChain]
  split_ifs with h1 h2
  · linarith
  · rw [capStep_right hz, chainStep_of_ge (by linarith), Cs.second_corner τ hτ]
  · rfl

/-- The chain starts at the start of the first chart. -/
theorem slideChain_neg_one : slideChain a CA CL CB (-1, τ) = a (CA (-1, τ)) := by
  rw [Cs.slideChain_first hτ (by norm_num), chainStep_neg_one]

/-- The chain ends at the start of the last chart. -/
theorem slideChain_one : slideChain a CA CL CB (1, τ) = a (CB (-1, τ)) := by
  rw [Cs.slideChain_second hτ (by norm_num), chainStep_neg_one]

/-- In the first rest the chain is at the first corner. -/
theorem slideChain_rest_first (hz : z ∈ Icc (-1 / 2 : ℝ) (-1 / 4)) :
    slideChain a CA CL CB (z, τ) = a (CL (-1, τ)) := by
  rw [Cs.slideChain_cap hτ ⟨hz.1, by linarith [hz.2]⟩, capStep_left hz.2]

/-- In the second rest the chain is at the second corner. -/
theorem slideChain_rest_second (hz : z ∈ Icc (1 / 4 : ℝ) (1 / 2)) :
    slideChain a CA CL CB (z, τ) = a (CL (1, τ)) := by
  rw [Cs.slideChain_cap hτ ⟨by linarith [hz.1], hz.2⟩, capStep_right hz.1]

/-- The height along the chain is the height of its layer. -/
theorem height_slideChain (hz : z ∈ Icc (-1 : ℝ) 1) :
    h (slideChain a CA CL CB (z, τ)) = t₀ + τ := by
  rcases le_or_gt z (-1 / 4) with h1 | h1
  · rw [Cs.slideChain_first hτ h1]
    exact Cs.first.height _ (chainStep_mem hz.1) τ hτ
  rcases le_or_gt (1 / 4) z with h2 | h2
  · rw [Cs.slideChain_second hτ h2]
    exact Cs.second.height _ (chainStep_mem (by linarith [hz.2])) τ hτ
  · rw [Cs.slideChain_cap hτ ⟨by linarith, by linarith⟩]
    exact Cs.cap.height _ (edgeStep_mem _ _ _) τ hτ

end IsSlideCharts

variable [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {γ : ℝ → M} {α : ℕ}

/-- An edge of a band is on its knot. -/
theorem IsBandMap.mem_range_of_abs_eq_one (B : IsBandMap γ α a) {p : ℝ × ℝ} (hp : |p.1| = 1) :
    a p ∈ range γ := by
  obtain ⟨c, hc⟩ := B.right_edge
  rcases (abs_eq zero_le_one).1 hp with h1 | h1
  · exact ⟨_, by rw [show p = (1, p.2) from Prod.ext h1 rfl, hc]⟩
  · exact ⟨_, by rw [show p = (-1, p.2) from Prod.ext h1 rfl, B.left_edge]⟩

namespace IsSlideCharts

variable (Cs : IsSlideCharts h a t₀ wA wl wB CA CL CB ε) (B : IsBandMap γ α a)
include Cs B

/-- **The chain is smooth.** -/
theorem contMDiffOn_slideChain :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (slideChain a CA CL CB)
      (univ ×ˢ Ioo (-ε) ε) := by
  intro x hx
  have hτ : ∀ y : ℝ × ℝ, y ∈ (univ : Set ℝ) ×ˢ Ioo (-ε) ε → |y.2| ≤ ε := fun y hy =>
    (abs_lt.2 hy.2).le
  have key : ∀ {C : ℝ × ℝ → ℝ × ℝ} {κ : ℝ → ℝ} {U : Set ℝ}, IsArcChart (h ∘ a) t₀ C ε →
      ContDiff ℝ ∞ κ → IsOpen U → x.1 ∈ U →
      (∀ z ∈ U, ∀ τ, |τ| ≤ ε → slideChain a CA CL CB (z, τ) = a (C (κ z, τ))) →
      ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (slideChain a CA CL CB)
        (univ ×ˢ Ioo (-ε) ε) x := fun {C κ U} hC hκ hU hxU heq => by
    refine ((B.smooth.comp (hC.smooth.comp
      ((hκ.comp contDiff_fst).prodMk contDiff_snd)).contMDiff) x).contMDiffWithinAt
      |>.congr_of_eventuallyEq ?_ (heq x.1 hxU x.2 (hτ x hx))
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (continuous_fst.continuousAt.preimage_mem_nhds (hU.mem_nhds hxU))] with y hy hyU
    exact heq y.1 hyU y.2 (hτ y hy)
  rcases lt_or_ge x.1 (-1 / 4) with h1 | h1
  · exact key Cs.first contDiff_chainStep isOpen_Iio h1
      fun z hz τ hτ => Cs.slideChain_first hτ (le_of_lt hz)
  rcases lt_or_ge x.1 (1 / 3) with h2 | h2
  · exact key Cs.cap (contDiff_edgeStep _ _) isOpen_Ioo
      (show x.1 ∈ Ioo (-1 / 2 : ℝ) (1 / 2) from ⟨by linarith, by linarith⟩)
      fun z hz τ hτ => Cs.slideChain_cap hτ (Ioo_subset_Icc_self hz)
  · exact key Cs.second (contDiff_chainStep.comp contDiff_neg) isOpen_Ioi
      (show x.1 ∈ Ioi (1 / 4 : ℝ) from by simp only [mem_Ioi]; linarith)
      fun z hz τ hτ => Cs.slideChain_second hτ (le_of_lt hz)

variable (hτ : |τ| ≤ ε)
include hτ

/-- The ends and the rests of the chain are on the knot. -/
theorem slideChain_mem_range (hz : z = -1 ∨ z = 1 ∨ z ∈ Icc (-1 / 2 : ℝ) (-1 / 4) ∨
    z ∈ Icc (1 / 4 : ℝ) (1 / 2)) : slideChain a CA CL CB (z, τ) ∈ range γ := by
  rcases hz with rfl | rfl | hz | hz
  · rw [Cs.slideChain_neg_one hτ]
    exact B.mem_range_of_abs_eq_one
      (by rw [Cs.first.fst_end _ _ (Or.inl rfl)]; exact Cs.first.start)
  · rw [Cs.slideChain_one hτ]
    exact B.mem_range_of_abs_eq_one
      (by rw [Cs.second.fst_end _ _ (Or.inl rfl)]; exact Cs.second.start)
  · rw [Cs.slideChain_rest_first hτ hz]
    exact B.mem_range_of_abs_eq_one (by rw [Cs.cap.fst_end _ _ (Or.inl rfl)]; exact Cs.cap.start)
  · rw [Cs.slideChain_rest_second hτ hz]
    exact B.mem_range_of_abs_eq_one (by rw [Cs.cap.fst_end _ _ (Or.inr rfl)]; exact Cs.cap.finish)

/-- Between the ends and the rests the chain is off the knot. -/
theorem slideChain_notMem_range (hz : z ∈ Ioo (-1 : ℝ) (-1 / 2) ∨
    z ∈ Ioo (-1 / 4 : ℝ) (1 / 4) ∨ z ∈ Ioo (1 / 2 : ℝ) 1) :
    slideChain a CA CL CB (z, τ) ∉ range γ := by
  rcases hz with hz | hz | hz
  · rw [Cs.slideChain_first hτ (by linarith [hz.2])]
    exact B.interior_off _ (Cs.first.inside _ (chainStep_mem_Ioo hz) τ)
  · rw [Cs.slideChain_cap hτ ⟨by linarith [hz.1], by linarith [hz.2]⟩]
    exact B.interior_off _ (Cs.cap.inside _ (capStep_mem_Ioo hz) τ)
  · rw [Cs.slideChain_second hτ (by linarith [hz.1])]
    exact B.interior_off _
      (Cs.second.inside _ (chainStep_mem_Ioo ⟨by linarith [hz.2], by linarith [hz.1]⟩) τ)

/-- Off the ends and the rests two points of one layer of the chain differ. -/
private theorem slideChain_inj_inner (hz : z ∈ Ioo (-1 : ℝ) (-1 / 2) ∨
      z ∈ Ioo (-1 / 4 : ℝ) (1 / 4) ∨ z ∈ Ioo (1 / 2 : ℝ) 1)
    (hz' : z' ∈ Ioo (-1 : ℝ) (-1 / 2) ∨ z' ∈ Ioo (-1 / 4 : ℝ) (1 / 4) ∨ z' ∈ Ioo (1 / 2 : ℝ) 1)
    (he : slideChain a CA CL CB (z, τ) = slideChain a CA CL CB (z', τ)) : z = z' := by
  have hkey : ∀ {C C' : ℝ × ℝ → ℝ × ℝ} {y r : ℝ}, |(C (y, τ)).1| < 1 → |(C' (r, τ)).1| < 1 →
      a (C (y, τ)) = a (C' (r, τ)) → ∃ k : ℤ, C (y, τ) = C' (r, τ) + (0, (k : ℝ)) :=
    fun h1 h2 h3 => B.interior_injective _ _ h2 h1 h3.symm
  have hyA : ∀ {v : ℝ}, v ∈ Ioo (-1 : ℝ) (-1 / 2) → chainStep v ∈ Ioo (-1 : ℝ) 1 :=
    fun hv => chainStep_mem_Ioo hv
  have hyB : ∀ {v : ℝ}, v ∈ Ioo (1 / 2 : ℝ) 1 → chainStep (-v) ∈ Ioo (-1 : ℝ) 1 :=
    fun hv => chainStep_mem_Ioo ⟨by linarith [hv.2], by linarith [hv.1]⟩
  rcases hz with hz | hz | hz <;> rcases hz' with hz' | hz' | hz'
  · rw [Cs.slideChain_first (z := z) hτ (by linarith [hz.2]),
      Cs.slideChain_first (z := z') hτ (by linarith [hz'.2])]
      at he
    obtain ⟨k, hk⟩ :=
      hkey (Cs.first.inside _ (hyA hz) τ) (Cs.first.inside _ (hyA hz') τ) he
    exact strictMonoOn_chainStep.injOn (Ioo_subset_Icc_self hz) (Ioo_subset_Icc_self hz')
      (Cs.first.injOn _ (Ioo_subset_Icc_self (hyA hz)) _ (Ioo_subset_Icc_self (hyA hz')) τ τ hτ hτ
        k hk).1
  · rw [Cs.slideChain_first (z := z) hτ (by linarith [hz.2]),
      Cs.slideChain_cap (z := z') hτ ⟨by linarith [hz'.1], by linarith [hz'.2]⟩] at he
    obtain ⟨k, hk⟩ :=
      hkey (Cs.first.inside _ (hyA hz) τ) (Cs.cap.inside _ (capStep_mem_Ioo hz') τ) he
    exact absurd hk (Cs.separate _ (Ioo_subset_Icc_self (hyA hz)) _ (edgeStep_mem _ _ _) τ hτ
      k).2.1
  · rw [Cs.slideChain_first (z := z) hτ (by linarith [hz.2]),
      Cs.slideChain_second (z := z') hτ (by linarith [hz'.1])] at he
    obtain ⟨k, hk⟩ :=
      hkey (Cs.first.inside _ (hyA hz) τ) (Cs.second.inside _ (hyB hz') τ) he
    exact absurd hk (Cs.separate _ (Ioo_subset_Icc_self (hyA hz)) _ (Ioo_subset_Icc_self (hyB hz'))
      τ hτ k).1
  · rw [Cs.slideChain_first (z := z') hτ (by linarith [hz'.2]),
      Cs.slideChain_cap (z := z) hτ ⟨by linarith [hz.1], by linarith [hz.2]⟩] at he
    obtain ⟨k, hk⟩ :=
      hkey (Cs.first.inside _ (hyA hz') τ) (Cs.cap.inside _ (capStep_mem_Ioo hz) τ) he.symm
    exact absurd hk (Cs.separate _ (Ioo_subset_Icc_self (hyA hz')) _ (edgeStep_mem _ _ _) τ hτ
      k).2.1
  · rw [Cs.slideChain_cap (z := z) hτ ⟨by linarith [hz.1], by linarith [hz.2]⟩,
      Cs.slideChain_cap (z := z') hτ ⟨by linarith [hz'.1], by linarith [hz'.2]⟩] at he
    obtain ⟨k, hk⟩ :=
      hkey (Cs.cap.inside _ (capStep_mem_Ioo hz) τ) (Cs.cap.inside _ (capStep_mem_Ioo hz') τ) he
    exact (strictMonoOn_edgeStep _ _).injOn (Ioo_subset_Icc_self hz) (Ioo_subset_Icc_self hz')
      (Cs.cap.injOn _ (edgeStep_mem _ _ _) _ (edgeStep_mem _ _ _) τ τ hτ hτ k hk).1
  · rw [Cs.slideChain_cap (z := z) hτ ⟨by linarith [hz.1], by linarith [hz.2]⟩,
      Cs.slideChain_second (z := z') hτ (by linarith [hz'.1])] at he
    obtain ⟨k, hk⟩ :=
      hkey (Cs.second.inside _ (hyB hz') τ) (Cs.cap.inside _ (capStep_mem_Ioo hz) τ) he.symm
    exact absurd hk (Cs.separate _ (Ioo_subset_Icc_self (hyB hz')) _ (edgeStep_mem _ _ _) τ hτ
      k).2.2
  · rw [Cs.slideChain_first (z := z') hτ (by linarith [hz'.2]),
      Cs.slideChain_second (z := z) hτ (by linarith [hz.1])] at he
    obtain ⟨k, hk⟩ :=
      hkey (Cs.first.inside _ (hyA hz') τ) (Cs.second.inside _ (hyB hz) τ) he.symm
    exact absurd hk (Cs.separate _ (Ioo_subset_Icc_self (hyA hz')) _ (Ioo_subset_Icc_self (hyB hz))
      τ hτ k).1
  · rw [Cs.slideChain_cap (z := z') hτ ⟨by linarith [hz'.1], by linarith [hz'.2]⟩,
      Cs.slideChain_second (z := z) hτ (by linarith [hz.1])] at he
    obtain ⟨k, hk⟩ :=
      hkey (Cs.second.inside _ (hyB hz) τ) (Cs.cap.inside _ (capStep_mem_Ioo hz') τ) he
    exact absurd hk (Cs.separate _ (Ioo_subset_Icc_self (hyB hz)) _ (edgeStep_mem _ _ _) τ hτ
      k).2.2
  · rw [Cs.slideChain_second (z := z) hτ (by linarith [hz.1]),
      Cs.slideChain_second (z := z') hτ (by linarith [hz'.1])] at he
    obtain ⟨k, hk⟩ :=
      hkey (Cs.second.inside _ (hyB hz) τ) (Cs.second.inside _ (hyB hz') τ) he
    exact neg_injective (strictMonoOn_chainStep.injOn
      ⟨by linarith [hz.2], by linarith [hz.1]⟩ ⟨by linarith [hz'.2], by linarith [hz'.1]⟩
      (Cs.second.injOn _ (Ioo_subset_Icc_self (hyB hz)) _ (Ioo_subset_Icc_self (hyB hz')) τ τ hτ hτ
        k hk).1)

/-- **Inside its ends a layer of the chain repeats a point only within a rest.** -/
theorem slideChain_eq_or_rest_of_mem_Ioo (hrests : a (CL (-1, τ)) ≠ a (CL (1, τ)))
    (hz : z ∈ Ioo (-1 : ℝ) 1) (hz' : z' ∈ Ioo (-1 : ℝ) 1)
    (he : slideChain a CA CL CB (z, τ) = slideChain a CA CL CB (z', τ)) :
    z = z' ∨ (z ∈ Icc (-1 / 2 : ℝ) (-1 / 4) ∧ z' ∈ Icc (-1 / 2 : ℝ) (-1 / 4)) ∨
      (z ∈ Icc (1 / 4 : ℝ) (1 / 2) ∧ z' ∈ Icc (1 / 4 : ℝ) (1 / 2)) := by
  have hcases : ∀ {v : ℝ}, v ∈ Ioo (-1 : ℝ) 1 →
      (v ∈ Icc (-1 / 2 : ℝ) (-1 / 4) ∨ v ∈ Icc (1 / 4 : ℝ) (1 / 2)) ∨
      (v ∈ Ioo (-1 : ℝ) (-1 / 2) ∨ v ∈ Ioo (-1 / 4 : ℝ) (1 / 4) ∨ v ∈ Ioo (1 / 2 : ℝ) 1) :=
    fun {v} hv => by
      rcases lt_or_ge v (-1 / 2) with h1 | h1
      · exact Or.inr (Or.inl ⟨hv.1, h1⟩)
      rcases le_or_gt v (-1 / 4) with h2 | h2
      · exact Or.inl (Or.inl ⟨h1, h2⟩)
      rcases lt_or_ge v (1 / 4) with h3 | h3
      · exact Or.inr (Or.inr (Or.inl ⟨h2, h3⟩))
      rcases le_or_gt v (1 / 2) with h4 | h4
      · exact Or.inl (Or.inr ⟨h3, h4⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨h4, hv.2⟩))
  rcases hcases hz with hr | hi <;> rcases hcases hz' with hr' | hi'
  · rcases hr with hr | hr <;> rcases hr' with hr' | hr'
    · exact Or.inr (Or.inl ⟨hr, hr'⟩)
    · rw [Cs.slideChain_rest_first hτ hr, Cs.slideChain_rest_second hτ hr'] at he
      exact absurd he hrests
    · rw [Cs.slideChain_rest_second hτ hr, Cs.slideChain_rest_first hτ hr'] at he
      exact absurd he.symm hrests
    · exact Or.inr (Or.inr ⟨hr, hr'⟩)
  · exact absurd (he ▸ Cs.slideChain_mem_range B hτ (Or.inr (Or.inr hr)))
      (Cs.slideChain_notMem_range B hτ hi')
  · exact absurd (he.symm ▸ Cs.slideChain_mem_range B hτ (Or.inr (Or.inr hr')))
      (Cs.slideChain_notMem_range B hτ hi)
  · exact Or.inl (Cs.slideChain_inj_inner B hτ hi hi' he)

/-- **A layer of the chain repeats a point only within a rest** when its two ends are two points of
a curve which it avoids between them. -/
theorem slideChain_eq_or_rest {g₁ : ℝ → M} (hrests : a (CL (-1, τ)) ≠ a (CL (1, τ)))
    (hends : a (CA (-1, τ)) ≠ a (CB (-1, τ)))
    (hleft : slideChain a CA CL CB (-1, τ) ∈ range g₁)
    (hright : slideChain a CA CL CB (1, τ) ∈ range g₁)
    (hoff : ∀ v ∈ Ioo (-1 : ℝ) 1, slideChain a CA CL CB (v, τ) ∉ range g₁)
    (hz : z ∈ Icc (-1 : ℝ) 1) (hz' : z' ∈ Icc (-1 : ℝ) 1)
    (he : slideChain a CA CL CB (z, τ) = slideChain a CA CL CB (z', τ)) :
    z = z' ∨ (z ∈ Icc (-1 / 2 : ℝ) (-1 / 4) ∧ z' ∈ Icc (-1 / 2 : ℝ) (-1 / 4)) ∨
      (z ∈ Icc (1 / 4 : ℝ) (1 / 2) ∧ z' ∈ Icc (1 / 4 : ℝ) (1 / 2)) := by
  have hne : slideChain a CA CL CB (-1, τ) ≠ slideChain a CA CL CB (1, τ) := by
    rw [Cs.slideChain_neg_one hτ, Cs.slideChain_one hτ]
    exact hends
  have hcases : ∀ {v : ℝ}, v ∈ Icc (-1 : ℝ) 1 → v = -1 ∨ v = 1 ∨ v ∈ Ioo (-1 : ℝ) 1 :=
    fun {v} hv => by
      rcases hv.1.eq_or_lt with h1 | h1
      · exact Or.inl h1.symm
      rcases hv.2.eq_or_lt with h2 | h2
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr ⟨h1, h2⟩)
  rcases hcases hz with h1 | h1 | h1 <;> rcases hcases hz' with h2 | h2 | h2
  · exact Or.inl (h1.trans h2.symm)
  · rw [h1, h2] at he
    exact absurd he hne
  · rw [h1] at he
    exact absurd (he ▸ hleft) (hoff _ h2)
  · rw [h1, h2] at he
    exact absurd he.symm hne
  · exact Or.inl (h1.trans h2.symm)
  · rw [h1] at he
    exact absurd (he ▸ hright) (hoff _ h2)
  · rw [h2] at he
    exact absurd (he.symm ▸ hleft) (hoff _ h1)
  · rw [h2] at he
    exact absurd (he.symm ▸ hright) (hoff _ h1)
  · exact Cs.slideChain_eq_or_rest_of_mem_Ioo B hτ hrests h1 h2 he

/-- The two sides of the middle of a layer meet in the middle only. -/
theorem slideChain_sides {g₁ : ℝ → M} (hrests : a (CL (-1, τ)) ≠ a (CL (1, τ)))
    (hends : a (CA (-1, τ)) ≠ a (CB (-1, τ)))
    (hleft : slideChain a CA CL CB (-1, τ) ∈ range g₁)
    (hright : slideChain a CA CL CB (1, τ) ∈ range g₁)
    (hoff : ∀ v ∈ Ioo (-1 : ℝ) 1, slideChain a CA CL CB (v, τ) ∉ range g₁)
    (hz : z ∈ Icc (-1 : ℝ) 0) (hz' : z' ∈ Icc (0 : ℝ) 1)
    (he : slideChain a CA CL CB (z, τ) = slideChain a CA CL CB (z', τ)) : z = z' := by
  rcases Cs.slideChain_eq_or_rest B hτ hrests hends hleft hright hoff
    ⟨hz.1, by linarith [hz.2]⟩ ⟨by linarith [hz'.1], hz'.2⟩ he with h1 | ⟨-, h1⟩ | ⟨h1, -⟩
  · exact h1
  · linarith [h1.2, hz'.1]
  · linarith [h1.1, hz.2]

/-- **Off the rests a layer of the chain is regular.** -/
theorem curveVelocity_slideChain_ne_zero (hz : z ∈ Icc (-1 : ℝ) 1)
    (h₁ : z ∉ Icc (-1 / 2 : ℝ) (-1 / 4)) (h₂ : z ∉ Icc (1 / 4 : ℝ) (1 / 2)) :
    curveVelocity (fun v => slideChain a CA CL CB (v, τ)) z ≠ 0 := by
  have key : ∀ {C : ℝ × ℝ → ℝ × ℝ} {κ : ℝ → ℝ} {d : ℝ} {U : Set ℝ},
      IsArcChart (h ∘ a) t₀ C ε → HasDerivAt κ d z → d ≠ 0 → κ z ∈ Icc (-1 : ℝ) 1 → U ∈ 𝓝 z →
      (∀ v ∈ U, slideChain a CA CL CB (v, τ) = a (C (κ v, τ))) →
      curveVelocity (fun v => slideChain a CA CL CB (v, τ)) z ≠ 0 := by
    intro C κ d U hC hκ hd hy hU heq
    rw [curveVelocity_congr (eventually_of_mem hU heq)]
    have hk : HasDerivAt (fun v => C (κ v, τ)) (fderiv ℝ C (κ z, τ) (d, 0)) z :=
      (hC.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt z
        (hκ.prodMk (hasDerivAt_const z τ))
    rw [curveVelocity_comp (Φ := a) (k := fun v => C (κ v, τ))
      (B.smooth.mdifferentiableAt (by simp)) hk]
    intro h0
    have hv : fderiv ℝ C (κ z, τ) (d, 0) = 0 :=
      B.immersed _ (hC.abs_fst_le hy τ) (h0.trans
        (_root_.map_zero (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) a (C (κ z, τ)))).symm)
    exact hd (congrArg Prod.fst (hC.immersed _ hy τ hτ (hv.trans (map_zero _).symm)))
  rcases lt_or_ge z (-1 / 2) with h3 | h3
  · exact key Cs.first (contDiff_chainStep.differentiable (by simp) z).hasDerivAt
      (deriv_chainStep_pos ⟨hz.1, h3⟩).ne' (chainStep_mem hz.1)
      (Iio_mem_nhds (show z < -1 / 4 by linarith)) fun v hv =>
        Cs.slideChain_first hτ (le_of_lt hv)
  have h4 : -1 / 4 < z := not_le.1 fun h5 => h₁ ⟨h3, h5⟩
  rcases lt_or_ge z (1 / 4) with h5 | h5
  · exact key Cs.cap ((contDiff_edgeStep _ _).differentiable (by simp) z).hasDerivAt
      (deriv_edgeStep_pos ⟨h4, h5⟩).ne' (edgeStep_mem _ _ _)
      (Ioo_mem_nhds (show -1 / 2 < z by linarith) (show z < 1 / 2 by linarith)) fun v hv =>
        Cs.slideChain_cap hτ (Ioo_subset_Icc_self hv)
  · have h6 : 1 / 2 < z := not_le.1 fun h7 => h₂ ⟨h5, h7⟩
    exact key Cs.second
      ((contDiff_chainStep.differentiable (by simp) (-z)).hasDerivAt.comp z (hasDerivAt_neg z))
      (mul_ne_zero (deriv_chainStep_pos ⟨by linarith [hz.2], by linarith⟩).ne'
        (neg_ne_zero.2 one_ne_zero))
      (chainStep_mem (by linarith [hz.2]))
      (Ioi_mem_nhds (show 1 / 4 < z by linarith)) fun v hv =>
        Cs.slideChain_second hτ (le_of_lt hv)

end IsSlideCharts

end Manifold3.SeifertIsotopy.Thin
