/-
Brown's trick with diffeomorphisms: pushing the closed set at the puncture of a smooth chart to
infinity.
-/
import Canon.Lemmas.Schoenflies.Smooth.Radial
import Canon.Lemmas.Schoenflies.Smooth.Glue
import Canon.Lemmas.Schoenflies.Limit
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Brown's trick, smoothly

This file repeats the steps of `Canon.Lemmas.Schoenflies.Push` and
`Canon.Lemmas.Schoenflies.Limit` with diffeomorphisms.  The setting is a chart `Ψ` of the
punctured inner product space `E ∖ 0` into `E`, smooth both ways, whose puncture is filled by a
closed set `B` with bounded complement.  The radial homeomorphisms of the topological proof are
replaced by the radial diffeomorphisms of `Canon.Lemmas.Schoenflies.Smooth.Radial`, so every
homeomorphism built on the way is smooth with smooth inverse, and the limit, which near every
point off `B` agrees with one of them, is a diffeomorphism of the complement of `B` onto `E`.

* `Schoenflies.exists_smooth_crush_swap`, `Schoenflies.exists_smooth_embed_near`,
  `Schoenflies.exists_smooth_push_of_chart`: the three steps.
* `Schoenflies.exists_diffeo_compl_of_push`: the limit statement.
* `Schoenflies.exists_diffeo_compl_of_chart`: the conclusion.
-/

open Set Metric Topology
open scoped ContDiff

namespace Schoenflies

section Conj

variable {X : Type*} [TopologicalSpace X] (Ψ : OpenPartialHomeomorph X X) (h : X ≃ₜ X)

/-- The conjugate of a homeomorphism `h` of a space by the inverse of a chart `Ψ`: the open
partial homeomorphism `y ↦ Ψ (h (Ψ.symm y))`. -/
noncomputable def conjChart : OpenPartialHomeomorph X X :=
  conjHomeo Ψ.symm h

/-- Membership in the source of the conjugate by the inverse chart. -/
theorem mem_conjChart_source {y : X} :
    y ∈ (conjChart Ψ h).source ↔ y ∈ Ψ.target ∧ h (Ψ.symm y) ∈ Ψ.source := by
  simp [conjChart, mem_conjHomeo_source]

/-- Membership in the target of the conjugate by the inverse chart. -/
theorem mem_conjChart_target {y : X} :
    y ∈ (conjChart Ψ h).target ↔ y ∈ Ψ.target ∧ h.symm (Ψ.symm y) ∈ Ψ.source := by
  simp [conjChart, mem_conjHomeo_target]

/-- The conjugate by the inverse chart acts as `y ↦ Ψ (h (Ψ.symm y))`. -/
theorem conjChart_apply (y : X) : conjChart Ψ h y = Ψ (h (Ψ.symm y)) := rfl

/-- The inverse of the conjugate by the inverse chart acts as `y ↦ Ψ (h.symm (Ψ.symm y))`. -/
theorem conjChart_symm_apply (y : X) : (conjChart Ψ h).symm y = Ψ (h.symm (Ψ.symm y)) := rfl

end Conj

/-- The conjugate of a diffeomorphism by the inverse of a chart which is smooth both ways is
smooth both ways. -/
theorem isSmoothPartial_conjChart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ψ : OpenPartialHomeomorph E E) (h : E ≃ₜ E) (hΨ : IsSmoothPartial Ψ)
    (h1 : ContDiff ℝ ∞ h) (h2 : ContDiff ℝ ∞ h.symm) : IsSmoothPartial (conjChart Ψ h) :=
  hΨ.symm.conjHomeo h1 h2

section Push

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Ψ : OpenPartialHomeomorph E E} {B : Set E} {u : E}

/-- Brown's trick, first step, smoothly. In a chart `Ψ` of the punctured space around a closed
set `B`, conjugating a slide `h` (a diffeomorphism with `h u = 0` and `h 0 = -u / 2` which fixes
the points of norm greater than `4`) moves the puncture: there is an open partial homeomorphism
`γ` of `E`, smooth both ways, defined off `B` and the point `Ψ u`, with image the complement of
`B` and of the point `Ψ (-u / 2)`, which is `Ψ ∘ h ∘ Ψ⁻¹` in the chart. -/
theorem exists_smooth_crush_swap (hΨ : Ψ.source = {0}ᶜ) (hΨs : IsSmoothPartial Ψ)
    (hdisj : Disjoint B Ψ.target)
    (hclosed : IsClosed (B ∪ Ψ '' (closedBall 0 4 \ {0}))) (hu : ‖u‖ = 1) (h : E ≃ₜ E)
    (hh1 : ContDiff ℝ ∞ h) (hh2 : ContDiff ℝ ∞ h.symm) (hhu : h u = 0)
    (hh0 : h 0 = -((1 / 2 : ℝ) • u)) (hhfix : ∀ z, 4 < ‖z‖ → h z = z ∧ h.symm z = z) :
    ∃ γ : OpenPartialHomeomorph E E, IsSmoothPartial γ ∧
      (∀ y, y ∉ B → y ≠ Ψ u → y ∈ γ.source) ∧ γ.source ⊆ Bᶜ ∧
      (∀ y, y ∉ B → y ≠ Ψ (-((1 / 2 : ℝ) • u)) → y ∈ γ.target) ∧ γ.target ⊆ Bᶜ ∧
      Ψ (-((1 / 2 : ℝ) • u)) ∉ γ.target ∧
      (∀ z, z ≠ 0 → z ≠ u → γ (Ψ z) = Ψ (h z)) ∧
      (∀ w, w ≠ 0 → w ≠ -((1 / 2 : ℝ) • u) → γ.symm (Ψ w) = Ψ (h.symm w)) := by
  have hu0 : u ≠ 0 := by
    intro h'
    rw [h', norm_zero] at hu
    exact zero_ne_one hu
  have hsrc : ∀ z : E, z ∈ Ψ.source ↔ z ≠ 0 := by
    intro z
    rw [hΨ]
    simp
  have ha0 : -((1 / 2 : ℝ) • u) ≠ 0 := by
    simp [hu0]
  have hhs : h.symm (-((1 / 2 : ℝ) • u)) = 0 := by
    rw [← hh0, Homeomorph.symm_apply_apply]
  have himg : ∀ s : Set E, s ⊆ {0}ᶜ → Ψ '' s ⊆ Ψ.target := by
    intro s hs
    rintro _ ⟨z, hz, rfl⟩
    exact Ψ.map_source ((hsrc z).2 (hs hz))
  have hO : IsOpen (B ∪ Ψ '' (closedBall 0 4 \ {0}))ᶜ := hclosed.isOpen_compl
  -- compatibility on the overlaps
  have hfar : ∀ y, y ∈ Ψ.target → y ∈ (B ∪ Ψ '' (closedBall 0 4 \ {0}))ᶜ → 4 < ‖Ψ.symm y‖ := by
    intro y hy hyO
    by_contra hle
    rw [not_lt] at hle
    refine hyO (Or.inr ⟨Ψ.symm y, ⟨?_, ?_⟩, Ψ.right_inv hy⟩)
    · simpa using hle
    · exact (hsrc _).1 (Ψ.map_target hy)
  have h1 : ∀ y ∈ (conjChart Ψ h).source ∩ (B ∪ Ψ '' (closedBall 0 4 \ {0}))ᶜ,
      conjChart Ψ h y = y := by
    rintro y ⟨hys, hyO⟩
    rw [mem_conjChart_source] at hys
    rw [conjChart_apply, (hhfix _ (hfar y hys.1 hyO)).1, Ψ.right_inv hys.1]
  have h2 : ∀ y ∈ (conjChart Ψ h).target ∩ (B ∪ Ψ '' (closedBall 0 4 \ {0}))ᶜ,
      (conjChart Ψ h).symm y = y := by
    rintro y ⟨hys, hyO⟩
    rw [mem_conjChart_target] at hys
    rw [conjChart_symm_apply, (hhfix _ (hfar y hys.1 hyO)).2, Ψ.right_inv hys.1]
  refine ⟨glueId (conjChart Ψ h) _ hO h1 h2,
    (isSmoothPartial_conjChart Ψ h hΨs hh1 hh2).glueId _ hO h1 h2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hyB hyu
    rw [glueId_source]
    by_cases hy : y ∈ Ψ.target
    · refine Or.inl ((mem_conjChart_source Ψ h).2 ⟨hy, (hsrc _).2 fun h0 => hyu ?_⟩)
      have : Ψ.symm y = u := h.injective (h0.trans hhu.symm)
      rw [← this, Ψ.right_inv hy]
    · refine Or.inr fun hmem => hmem.elim hyB fun h' => hy (himg _ ?_ h')
      exact fun z hz => hz.2
  · rw [glueId_source]
    rintro y (hy | hy)
    · exact fun hyB => Set.disjoint_left.1 hdisj hyB ((mem_conjChart_source Ψ h).1 hy).1
    · exact fun hyB => hy (Or.inl hyB)
  · intro y hyB hya
    rw [glueId_target]
    by_cases hy : y ∈ Ψ.target
    · refine Or.inl ((mem_conjChart_target Ψ h).2 ⟨hy, (hsrc _).2 fun h0 => hya ?_⟩)
      have : Ψ.symm y = -((1 / 2 : ℝ) • u) := by
        rw [← hh0, ← h0, Homeomorph.apply_symm_apply]
      rw [← this, Ψ.right_inv hy]
    · refine Or.inr fun hmem => hmem.elim hyB fun h' => hy (himg _ ?_ h')
      exact fun z hz => hz.2
  · rw [glueId_target]
    rintro y (hy | hy)
    · exact fun hyB => Set.disjoint_left.1 hdisj hyB ((mem_conjChart_target Ψ h).1 hy).1
    · exact fun hyB => hy (Or.inl hyB)
  · rw [glueId_target]
    rintro (hy | hy)
    · rw [mem_conjChart_target, Ψ.left_inv ((hsrc _).2 ha0), hhs] at hy
      exact (hsrc _).1 hy.2 rfl
    · refine hy (Or.inr ⟨_, ⟨?_, ha0⟩, rfl⟩)
      rw [mem_closedBall, dist_zero_right, norm_neg, norm_smul, hu]
      norm_num
  · intro z hz hzu
    have hmem : Ψ z ∈ (conjChart Ψ h).source := by
      rw [mem_conjChart_source, Ψ.left_inv ((hsrc z).2 hz)]
      refine ⟨Ψ.map_source ((hsrc z).2 hz), (hsrc _).2 fun h0 => hzu ?_⟩
      exact h.injective (h0.trans hhu.symm)
    rw [glueId_apply_of_mem_source _ _ hO h1 h2 hmem, conjChart_apply,
      Ψ.left_inv ((hsrc z).2 hz)]
  · intro w hw hwa
    have hmem : Ψ w ∈ (conjChart Ψ h).target := by
      rw [mem_conjChart_target, Ψ.left_inv ((hsrc w).2 hw)]
      refine ⟨Ψ.map_source ((hsrc w).2 hw), (hsrc _).2 fun h0 => hwa ?_⟩
      rw [← hh0, ← h0, Homeomorph.apply_symm_apply]
    rw [glueId_symm_apply_of_mem_target _ _ hO h1 h2 hmem, conjChart_symm_apply,
      Ψ.left_inv ((hsrc w).2 hw)]

/-- Brown's trick, second step, smoothly. With a chart `Ψ` around the closed set `B` as before,
the complement of the point `Ψ u` embeds in any prescribed neighbourhood
`B ∪ Ψ (ball 0 ρ ∖ 0)` of `B` by an open partial homeomorphism which is smooth both ways and is
the identity on `B`. -/
theorem exists_smooth_embed_near (hΨ : Ψ.source = {0}ᶜ) (hΨs : IsSmoothPartial Ψ)
    (hdisj : Disjoint B Ψ.target)
    (hclosed : ∀ ρ : ℝ, 0 < ρ → IsClosed (B ∪ Ψ '' (closedBall 0 ρ \ {0})))
    (hopen : ∀ ρ : ℝ, 0 < ρ → IsOpen (B ∪ Ψ '' (ball 0 ρ \ {0})))
    (hcobdd : ∃ R : ℝ, ∀ y : E, R ≤ ‖y‖ → y ∈ B) (hu : ‖u‖ = 1) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ g : OpenPartialHomeomorph E E, IsSmoothPartial g ∧
      (∀ y, y ≠ Ψ u → y ∈ g.source) ∧
      (∀ y ∈ g.source, g y ∈ B ∪ Ψ '' (ball 0 ρ \ {0})) ∧ ∀ y ∈ B, g y = y := by
  obtain ⟨h, hh1, hh2, hhu, hh0, hhfix⟩ := exists_smooth_slide hu
  obtain ⟨γ, hγs, hγ1, hγ2, hγ3, hγ4, hγ5, hγ6, hγ7⟩ :=
    exists_smooth_crush_swap hΨ hΨs hdisj (hclosed 4 (by norm_num)) hu h hh1 hh2 hhu hh0 hhfix
  obtain ⟨R₀, hR₀⟩ := hcobdd
  have hu0 : u ≠ 0 := by
    intro h'
    rw [h', norm_zero] at hu
    exact zero_ne_one hu
  have hsrc : ∀ z : E, z ∈ Ψ.source ↔ z ≠ 0 := by
    intro z
    rw [hΨ]
    simp
  have ha0 : -((1 / 2 : ℝ) • u) ≠ 0 := by
    simp [hu0]
  have hhs : h.symm (-((1 / 2 : ℝ) • u)) = 0 := by
    rw [← hh0, Homeomorph.symm_apply_apply]
  set a' : E := -((1 / 2 : ℝ) • u) with ha'
  set x' : E := Ψ a' with hx'
  have hx't : x' ∈ Ψ.target := Ψ.map_source ((hsrc a').2 ha0)
  -- the radius `ε` around `x'`
  have hcont1 : ContinuousAt (fun w => h.symm (Ψ.symm w)) x' :=
    h.symm.continuous.continuousAt.comp (Ψ.continuousAt_symm hx't)
  have hval1 : h.symm (Ψ.symm x') = 0 := by
    rw [hx', Ψ.left_inv ((hsrc a').2 ha0), hhs]
  have hT : Ψ.target ∩ {w | ‖h.symm (Ψ.symm w)‖ < ρ} ∈ 𝓝 x' := by
    refine Filter.inter_mem (Ψ.open_target.mem_nhds hx't) ?_
    have : {z : E | ‖z‖ < ρ} ∈ 𝓝 (h.symm (Ψ.symm x')) := by
      rw [hval1]
      have := ball_mem_nhds (0 : E) hρ
      simpa [ball, dist_zero_right] using this
    exact hcont1 this
  obtain ⟨ε, hε, hεT⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hT
  -- the radius `ρ₁` around the origin of the chart
  have hcont2 : ContinuousAt (fun z => Ψ (h z)) 0 := by
    refine ContinuousAt.comp ?_ h.continuous.continuousAt
    rw [hh0]
    exact Ψ.continuousAt ((hsrc a').2 ha0)
  have hval2 : Ψ (h 0) = x' := by rw [hh0]
  obtain ⟨ρ₀, hρ₀, hρ₀'⟩ := Metric.continuousAt_iff.1 hcont2 (ε / 2) (half_pos hε)
  set ρ₁ : ℝ := min ρ₀ (min ρ (1 / 2)) with hρ₁
  have hρ₁pos : 0 < ρ₁ := lt_min hρ₀ (lt_min hρ (by norm_num))
  have hρ₁ρ : ρ₁ ≤ ρ := (min_le_right _ _).trans (min_le_left _ _)
  have hρ₁half : ρ₁ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hnear : ∀ z : E, ‖z‖ < ρ₁ → dist (Ψ (h z)) x' < ε / 2 := by
    intro z hz
    have := hρ₀' (x := z) (by rw [dist_zero_right]; exact lt_of_lt_of_le hz (min_le_left _ _))
    rwa [hval2] at this
  -- the contraction `k` about `x'`
  set r : ℝ := ε / 2 with hr
  have hrpos : 0 < r := half_pos hε
  set R₂ : ℝ := |R₀| + ‖x'‖ with hR₂
  have hR₂nn : 0 ≤ R₂ := by positivity
  obtain ⟨k, hk1, hk2, hkfix, hksmall'⟩ := exists_smooth_contract x' hrpos hR₂nn
  have hkx' : k x' = x' := (hkfix x' (by simpa using hrpos.le)).1
  have hksmall : ∀ y : E, ‖y - x'‖ ≤ R₂ → ‖k y - x'‖ < ε := by
    intro y hy
    have := hksmall' y hy
    rw [hr] at this
    linarith
  have hoff : ∀ y : E, y ∉ B → ‖y - x'‖ ≤ R₂ := by
    intro y hy
    have h1 : ‖y‖ < R₀ := by
      by_contra h'
      exact hy (hR₀ y (not_lt.1 h'))
    have h2 : ‖y - x'‖ ≤ ‖y‖ + ‖x'‖ := norm_sub_le y x'
    have h3 : R₀ ≤ |R₀| := le_abs_self R₀
    linarith
  -- facts on `k (γ y)`
  have hkγ : ∀ y ∈ γ.source, ‖k (γ y) - x'‖ < ε ∧ k (γ y) ≠ x' ∧ k (γ y) ∈ Ψ.target := by
    intro y hy
    have hγy : γ y ∈ γ.target := γ.map_source hy
    have h1 : ‖k (γ y) - x'‖ < ε := hksmall _ (hoff _ (hγ4 hγy))
    refine ⟨h1, fun h' => hγ5 ?_, ?_⟩
    · have : γ y = x' := k.injective (h'.trans hkx'.symm)
      rw [← this]
      exact hγy
    · refine (hεT ?_).1
      rw [mem_closedBall, dist_eq_norm]
      exact h1.le
  -- compatibility of the conjugate with the identity near `B`
  have hN : ∀ y ∈ γ.source, y ∈ B ∪ Ψ '' (ball 0 ρ₁ \ {0}) → ‖γ y - x'‖ ≤ r := by
    rintro y hy (hyB | ⟨z, ⟨hz, hz0⟩, rfl⟩)
    · exact absurd hyB (hγ2 hy)
    · have hzn : ‖z‖ < ρ₁ := by simpa using hz
      have hzu : z ≠ u := by
        intro h'
        rw [h', hu] at hzn
        linarith
      rw [hγ6 z hz0 hzu, ← dist_eq_norm]
      exact (hnear z hzn).le
  have h1 : ∀ y ∈ (conjHomeo γ k).source ∩ (B ∪ Ψ '' (ball 0 ρ₁ \ {0})),
      conjHomeo γ k y = y := by
    rintro y ⟨hys, hyN⟩
    rw [mem_conjHomeo_source] at hys
    rw [conjHomeo_apply, (hkfix _ (hN y hys.1 hyN)).1, γ.left_inv hys.1]
  have h2 : ∀ y ∈ (conjHomeo γ k).target ∩ (B ∪ Ψ '' (ball 0 ρ₁ \ {0})),
      (conjHomeo γ k).symm y = y := by
    rintro y ⟨hys, hyN⟩
    rw [mem_conjHomeo_target] at hys
    rw [conjHomeo_symm_apply, (hkfix _ (hN y hys.1 hyN)).2, γ.left_inv hys.1]
  refine ⟨glueId (conjHomeo γ k) _ (hopen ρ₁ hρ₁pos) h1 h2,
    (hγs.conjHomeo hk1 hk2).glueId _ (hopen ρ₁ hρ₁pos) h1 h2, ?_, ?_, ?_⟩
  · intro y hy
    rw [glueId_source]
    by_cases hyB : y ∈ B
    · exact Or.inr (Or.inl hyB)
    · have hys : y ∈ γ.source := hγ1 y hyB hy
      obtain ⟨-, hne, ht⟩ := hkγ y hys
      refine Or.inl (mem_conjHomeo_source.2 ⟨hys, hγ3 _ ?_ hne⟩)
      exact fun hB' => Set.disjoint_left.1 hdisj hB' ht
  · intro y hy
    by_cases hys : y ∈ (conjHomeo γ k).source
    · rw [glueId_apply_of_mem_source _ _ (hopen ρ₁ hρ₁pos) h1 h2 hys, conjHomeo_apply]
      rw [mem_conjHomeo_source] at hys
      obtain ⟨hlt, hne, ht⟩ := hkγ y hys.1
      set w : E := k (γ y) with hw
      have hw's : Ψ.symm w ∈ Ψ.source := Ψ.map_target ht
      have hw'a : Ψ.symm w ≠ a' := by
        intro h'
        apply hne
        rw [← Ψ.right_inv ht, h']
      have hw0 : h.symm (Ψ.symm w) ≠ 0 := by
        intro h'
        apply hw'a
        rw [← hh0, ← h', Homeomorph.apply_symm_apply]
      have hwρ : ‖h.symm (Ψ.symm w)‖ < ρ := by
        refine (hεT ?_).2
        rw [mem_closedBall, dist_eq_norm]
        exact hlt.le
      refine Or.inr ⟨h.symm (Ψ.symm w), ⟨by simpa using hwρ, hw0⟩, ?_⟩
      rw [← hγ7 _ ((hsrc _).1 hw's) hw'a, Ψ.right_inv ht]
    · have hyN : y ∈ B ∪ Ψ '' (ball 0 ρ₁ \ {0}) := by
        rw [glueId_source] at hy
        exact hy.resolve_left hys
      rw [glueId_apply_of_mem _ _ (hopen ρ₁ hρ₁pos) h1 h2 hyN]
      refine hyN.imp id fun h' => ?_
      exact image_mono (sdiff_subset_sdiff_left (ball_subset_ball hρ₁ρ)) h'
  · intro y hy
    exact glueId_apply_of_mem _ _ (hopen ρ₁ hρ₁pos) h1 h2 (Or.inl hy)

/-- Brown's trick, third step, smoothly: the closed set `B` at the puncture of the chart `Ψ` can
be pushed out of any bounded region by a diffeomorphism of `E` supported in any prescribed
neighbourhood `B ∪ Ψ (ball 0 ρ ∖ 0)` of `B`. -/
theorem exists_smooth_push_of_chart [ProperSpace E] (hΨ : Ψ.source = {0}ᶜ)
    (hΨs : IsSmoothPartial Ψ) (hB : IsClosed B) (hdisj : Disjoint B Ψ.target)
    (hclosed : ∀ ρ : ℝ, 0 < ρ → IsClosed (B ∪ Ψ '' (closedBall 0 ρ \ {0})))
    (hopen : ∀ ρ : ℝ, 0 < ρ → IsOpen (B ∪ Ψ '' (ball 0 ρ \ {0})))
    (hcobdd : ∃ R : ℝ, ∀ y : E, R ≤ ‖y‖ → y ∈ B) (hu : ‖u‖ = 1) {ρ : ℝ} (hρ : 0 < ρ) (R : ℝ) :
    ∃ σ : E ≃ₜ E, ContDiff ℝ ∞ σ ∧ ContDiff ℝ ∞ σ.symm ∧
      (∀ y, y ∉ B ∪ Ψ '' (ball 0 ρ \ {0}) → σ y = y) ∧ ∀ y ∈ B, R ≤ ‖σ y‖ := by
  obtain ⟨g, hgs, hg1, hg2, hg3⟩ :=
    exists_smooth_embed_near hΨ hΨs hdisj hclosed hopen hcobdd hu hρ
  obtain ⟨R₀, hR₀⟩ := hcobdd
  have hu0 : u ≠ 0 := by
    intro h
    rw [h, norm_zero] at hu
    exact zero_ne_one hu
  set x₀ : E := Ψ u with hx₀
  have hx₀t : x₀ ∈ Ψ.target := Ψ.map_source (by rw [hΨ]; simpa using hu0)
  have hx₀B : x₀ ∉ B := fun h => Set.disjoint_left.1 hdisj h hx₀t
  have hBsrc : ∀ b ∈ B, b ∈ g.source := fun b hb => hg1 b fun h => hx₀B (h ▸ hb)
  obtain ⟨ε₀, hε₀, hε₀B⟩ := Metric.isOpen_iff.1 hB.isOpen_compl x₀ hx₀B
  set r₀ : ℝ := ε₀ / 3 with hr₀
  have hr₀pos : 0 < r₀ := by positivity
  have hBfar : ∀ b ∈ B, 3 * r₀ ≤ ‖b - x₀‖ := by
    intro b hb
    by_contra h
    rw [not_le] at h
    have hb' : b ∈ ball x₀ ε₀ := by
      rw [mem_ball, dist_eq_norm]
      rw [hr₀] at h
      linarith
    exact hε₀B hb' hb
  set R' : ℝ := max R 0 + |R₀| + ‖x₀‖ + 1 with hR'
  have hR'pos : 0 < R' := by positivity
  obtain ⟨σ₀, hσ₀1, hσ₀2, hσ₀fix, hσ₀K₀, hσ₀K₀', hσ₀push⟩ :=
    exists_smooth_expand x₀ hr₀pos hR'pos
  have hσ₀B : ∀ b ∈ B, R ≤ ‖σ₀ b‖ ∧ σ₀ b ∈ B := by
    intro b hb
    have h3 : R' ≤ ‖σ₀ b - x₀‖ := hσ₀push b (hBfar b hb)
    have h4 : ‖σ₀ b - x₀‖ ≤ ‖σ₀ b‖ + ‖x₀‖ := norm_sub_le _ _
    have h5 : R ≤ max R 0 := le_max_left _ _
    have h6 : (0 : ℝ) ≤ max R 0 := le_max_right _ _
    have h7 : R₀ ≤ |R₀| := le_abs_self _
    have h8 : (0 : ℝ) ≤ |R₀| := abs_nonneg _
    exact ⟨by linarith, hR₀ _ (by linarith)⟩
  -- the closed set carrying the support
  set K : Set E := (ball x₀ (2 * r₀))ᶜ with hK
  have hKclosed : IsClosed K := isOpen_ball.isClosed_compl
  have hKmem : ∀ y : E, y ∈ K ↔ 2 * r₀ ≤ ‖y - x₀‖ := by
    intro y
    rw [hK, mem_compl_iff, mem_ball, dist_eq_norm, not_lt]
  have hKsrc : K ⊆ g.source := by
    intro y hy
    refine hg1 y fun h => ?_
    rw [hKmem, h, sub_self, norm_zero] at hy
    linarith
  have hσ₀K : MapsTo σ₀ K K := by
    intro y hy
    rw [hKmem] at hy ⊢
    exact hσ₀K₀ y hy
  have hσ₀K' : MapsTo σ₀.symm K K := by
    intro y hy
    rw [hKmem] at hy ⊢
    exact hσ₀K₀' y hy
  have hnotK : ∀ y : E, y ∉ K → σ₀ y = y := by
    intro y hy
    rw [hKmem, not_le] at hy
    exact hσ₀fix y hy.le
  -- the conjugate of `σ₀` by `g`
  set e : OpenPartialHomeomorph E E := conjHomeo g.symm σ₀ with he
  have hes' : IsSmoothPartial e := hgs.symm.conjHomeo hσ₀1 hσ₀2
  have hes : ∀ y : E, y ∈ e.source ↔ y ∈ g.target ∧ σ₀ (g.symm y) ∈ g.source := by
    intro y
    rw [he, mem_conjHomeo_source]
    simp
  have het : ∀ y : E, y ∈ e.target ↔ y ∈ g.target ∧ σ₀.symm (g.symm y) ∈ g.source := by
    intro y
    rw [he, mem_conjHomeo_target]
    simp
  have hea : ∀ y : E, e y = g (σ₀ (g.symm y)) := fun y => rfl
  have hK'closed : IsClosed (g '' K) := by
    have hsplit : g '' K = g '' (K ∩ closedBall 0 |R₀|) ∪ (K \ ball 0 |R₀|) := by
      ext y
      constructor
      · rintro ⟨q, hq, rfl⟩
        by_cases hqn : ‖q‖ < |R₀|
        · exact Or.inl ⟨q, ⟨hq, by simpa using hqn.le⟩, rfl⟩
        · rw [not_lt] at hqn
          have hqB : q ∈ B := hR₀ q ((le_abs_self _).trans hqn)
          rw [hg3 q hqB]
          exact Or.inr ⟨hq, by simpa using hqn⟩
      · rintro (⟨q, hq, rfl⟩ | ⟨hy, hyn⟩)
        · exact ⟨q, hq.1, rfl⟩
        · have hyn' : |R₀| ≤ ‖y‖ := by simpa using hyn
          have hyB : y ∈ B := hR₀ y ((le_abs_self _).trans hyn')
          exact ⟨y, hy, hg3 y hyB⟩
    rw [hsplit]
    refine IsClosed.union ?_ (hKclosed.sdiff isOpen_ball)
    have hcomp : IsCompact (K ∩ closedBall 0 |R₀|) :=
      (isCompact_closedBall 0 _).inter_left hKclosed
    exact (hcomp.image_of_continuousOn
      (g.continuousOn.mono (inter_subset_left.trans hKsrc))).isClosed
  have hK's : g '' K ⊆ e.source := by
    rintro _ ⟨q, hq, rfl⟩
    rw [hes, g.left_inv (hKsrc hq)]
    exact ⟨g.map_source (hKsrc hq), hKsrc (hσ₀K hq)⟩
  have hK't : g '' K ⊆ e.target := by
    rintro _ ⟨q, hq, rfl⟩
    rw [het, g.left_inv (hKsrc hq)]
    exact ⟨g.map_source (hKsrc hq), hKsrc (hσ₀K' hq)⟩
  have hmaps : MapsTo e (g '' K) (g '' K) := by
    rintro _ ⟨q, hq, rfl⟩
    rw [hea, g.left_inv (hKsrc hq)]
    exact ⟨_, hσ₀K hq, rfl⟩
  have hid : ∀ y ∈ e.source, y ∉ g '' K → e y = y := by
    intro y hy hyK
    rw [hes] at hy
    have hq : g.symm y ∉ K := fun h => hyK ⟨_, h, g.right_inv hy.1⟩
    rw [hea, hnotK _ hq, g.right_inv hy.1]
  obtain ⟨σ, hσs1, hσs2, hσ1, hσ2, -⟩ :=
    exists_diffeo_of_eq_id_off e hes' hK'closed hK's hK't hmaps hid
  refine ⟨σ, hσs1, hσs2, fun y hy => hσ2 y ?_, fun b hb => ?_⟩
  · rintro ⟨q, hq, rfl⟩
    exact hy (hg2 q (hKsrc hq))
  · have hbs : b ∈ g.source := hBsrc b hb
    have hbt : b ∈ g.target := by
      have := g.map_source hbs
      rwa [hg3 b hb] at this
    have hsymm : g.symm b = b := by
      have := g.left_inv hbs
      rwa [hg3 b hb] at this
    obtain ⟨hR, hσ₀b⟩ := hσ₀B b hb
    have hbe : b ∈ e.source := by
      rw [hes, hsymm]
      exact ⟨hbt, hBsrc _ hσ₀b⟩
    rw [hσ1 b hbe, hea, hsymm, hg3 _ hσ₀b]
    exact hR

end Push

section Limit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

/-- One step of the smooth limit construction: from a diffeomorphism `p` which keeps the
`ε`-thickening of `B` outside the ball of radius `n`, the pushing hypothesis gives a
diffeomorphism `q` agreeing with `p` off that thickening and a smaller thickening which `q` keeps
outside the ball of radius `n + 1`. -/
theorem exists_smooth_push_step {B : Set E} (hB : IsClosed B)
    (hpush : ∀ δ : ℝ, 0 < δ → ∀ R : ℝ, ∃ σ : E ≃ₜ E, ContDiff ℝ ∞ σ ∧ ContDiff ℝ ∞ σ.symm ∧
      (∀ y, y ∉ thickening δ B → σ y = y) ∧ ∀ y ∈ B, R ≤ ‖σ y‖)
    (p : E ≃ₜ E) (hp1 : ContDiff ℝ ∞ p) (hp2 : ContDiff ℝ ∞ p.symm) {ε : ℝ} (hε : 0 < ε)
    (n : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ (q : E ≃ₜ E) (ε' : ℝ), ContDiff ℝ ∞ q ∧ ContDiff ℝ ∞ q.symm ∧ 0 < ε' ∧ ε' ≤ ε ∧ ε' ≤ η ∧
      (∀ y, y ∉ thickening ε B → q y = p y) ∧
      ∀ y, y ∈ thickening ε' B → ((n : ℝ) + 1) ≤ ‖q y‖ := by
  obtain ⟨R, hR⟩ := exists_forall_le_norm_imp_lt_norm_apply p ((n : ℝ) + 1)
  obtain ⟨σ, hσs1, hσs2, hσ1, hσ2⟩ := hpush ε hε R
  let q : E ≃ₜ E := σ.trans p
  have hq1 : ContDiff ℝ ∞ q := hp1.comp hσs1
  have hq2 : ContDiff ℝ ∞ q.symm := hσs2.comp hp2
  have hqB : ∀ y ∈ B, ((n : ℝ) + 1) < ‖q y‖ := fun y hy => hR _ (hσ2 y hy)
  have hK : IsCompact (q.symm '' closedBall (0 : E) ((n : ℝ) + 1)) :=
    (isCompact_closedBall 0 _).image q.symm.continuous
  have hdisj : Disjoint (q.symm '' closedBall (0 : E) ((n : ℝ) + 1)) B := by
    rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ hzB
    have := hqB _ hzB
    rw [Homeomorph.apply_symm_apply] at this
    rw [mem_closedBall, dist_zero_right] at hz
    linarith
  obtain ⟨d, hd, hdd⟩ := hdisj.exists_thickenings hK hB
  refine ⟨q, min (min ε η) d, hq1, hq2, by positivity, (min_le_left _ _).trans (min_le_left _ _),
    (min_le_left _ _).trans (min_le_right _ _), fun y hy => ?_, fun y hy => ?_⟩
  · show p (σ y) = p y
    rw [hσ1 y hy]
  · by_contra hlt
    rw [not_le] at hlt
    have h1 : y ∈ q.symm '' closedBall (0 : E) ((n : ℝ) + 1) :=
      ⟨q y, by simpa using hlt.le, by simp⟩
    have h2 : y ∈ thickening d B := thickening_mono (min_le_right _ _) B hy
    exact Set.disjoint_left.1 hdd (self_subset_thickening hd _ h1) h2

/-- Pushing a closed set to infinity, smoothly. Let `B` be a closed subset of a proper real
normed space `E`. Suppose that for every `δ > 0` and every `R` some diffeomorphism of `E` is the
identity off the `δ`-thickening of `B` and moves every point of `B` to norm at least `R`. Then,
for every `δ > 0`, the complement of `B` is diffeomorphic to `E`: there is a homeomorphism `Φ` of
the complement onto `E`, the identity off the `δ`-thickening of `B`, which is the restriction of a
map `F` of `E` smooth at every point off `B`, and whose inverse is smooth as a map into `E`. -/
theorem exists_diffeo_compl_of_push {B : Set E} (hB : IsClosed B)
    (hpush : ∀ δ : ℝ, 0 < δ → ∀ R : ℝ, ∃ σ : E ≃ₜ E, ContDiff ℝ ∞ σ ∧ ContDiff ℝ ∞ σ.symm ∧
      (∀ y, y ∉ thickening δ B → σ y = y) ∧ ∀ y ∈ B, R ≤ ‖σ y‖)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (Φ : ↥Bᶜ ≃ₜ E) (F : E → E), (∀ y : ↥Bᶜ, Φ y = F y) ∧
      (∀ y, y ∉ B → ContDiffAt ℝ ∞ F y) ∧ ContDiff ℝ ∞ (fun z => ((Φ.symm z : ↥Bᶜ) : E)) ∧
      ∀ y : ↥Bᶜ, (y : E) ∉ thickening δ B → Φ y = y := by
  classical
  -- the sequence of diffeomorphisms and radii
  obtain ⟨f, hf0, hfP, hfR⟩ := exists_seq_of_step
    (P := fun (n : ℕ) (a : (E ≃ₜ E) × ℝ) => (ContDiff ℝ ∞ a.1 ∧ ContDiff ℝ ∞ a.1.symm) ∧
      0 < a.2 ∧ a.2 ≤ δ / ((n : ℝ) + 1) ∧ ∀ y, y ∈ thickening a.2 B → (n : ℝ) ≤ ‖a.1 y‖)
    (R := fun (_ : ℕ) (a b : (E ≃ₜ E) × ℝ) => b.2 ≤ a.2 ∧
      ∀ y, y ∉ thickening a.2 B → b.1 y = a.1 y)
    (Homeomorph.refl E, δ) ⟨⟨contDiff_id, contDiff_id⟩, hδ, by simp, fun y _ => by simp⟩
    (by
      rintro n ⟨p, ε⟩ ⟨⟨hp1, hp2⟩, hε, hε', hp⟩
      obtain ⟨q, ε', hq1, hq2, h1, h2, h3, h4, h5⟩ :=
        exists_smooth_push_step hB hpush p hp1 hp2 hε n (η := δ / ((n : ℝ) + 1 + 1))
          (by positivity)
      refine ⟨(q, ε'), ⟨⟨hq1, hq2⟩, h1, ?_, ?_⟩, h2, h4⟩
      · simpa using h3
      · intro y hy
        simpa using h5 y hy)
  -- radii decrease
  have hmono : ∀ n m, n ≤ m → (f m).2 ≤ (f n).2 := by
    intro n m hnm
    induction m, hnm using Nat.le_induction with
    | base => exact le_rfl
    | succ m _ ih => exact (hfR m).1.trans ih
  -- stabilisation
  have hstab : ∀ n m, n ≤ m → ∀ y, y ∉ thickening (f n).2 B → (f m).1 y = (f n).1 y := by
    intro n m hnm y hy
    induction m, hnm using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      rw [← ih]
      exact (hfR m).2 y fun h => hy (thickening_mono (hmono n m hm) B h)
  -- every point off `B` is eventually off the thickenings, uniformly near it
  have hnear : ∀ y : E, y ∉ B → ∃ n : ℕ, ∀ᶠ z in 𝓝 y, z ∉ thickening (f n).2 B := by
    intro y hy
    obtain ⟨ε, hε, hεB⟩ := Metric.isOpen_iff.1 hB.isOpen_compl y hy
    obtain ⟨n, hn⟩ : ∃ n : ℕ, δ / ((n : ℝ) + 1) < ε / 2 := by
      obtain ⟨n, hn⟩ := exists_nat_gt (δ / (ε / 2))
      refine ⟨n, ?_⟩
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ (by positivity)] at hn
      nlinarith
    refine ⟨n, ?_⟩
    filter_upwards [ball_mem_nhds y (half_pos hε)] with z hz hzB
    rw [mem_thickening_iff] at hzB
    obtain ⟨b, hb, hzb⟩ := hzB
    have hyb : dist b y < ε := by
      calc dist b y ≤ dist b z + dist z y := dist_triangle _ _ _
        _ < ε / 2 + ε / 2 := by
          have h1 : dist z b < ε / 2 := lt_of_lt_of_le hzb ((hfP n).2.2.1.trans hn.le)
          rw [dist_comm] at h1
          rw [mem_ball] at hz
          linarith
        _ = ε := by ring
    exact hεB (mem_ball.2 hyb) hb
  have hex : ∀ y : ↥Bᶜ, ∃ n : ℕ, (y : E) ∉ thickening (f n).2 B := by
    intro y
    obtain ⟨n, hn⟩ := hnear y y.2
    exact ⟨n, hn.self_of_nhds⟩
  let N : ↥Bᶜ → ℕ := fun y => Nat.find (hex y)
  let F : ↥Bᶜ → E := fun y => (f (N y)).1 y
  have hF : ∀ (y : ↥Bᶜ) (n : ℕ), (y : E) ∉ thickening (f n).2 B → F y = (f n).1 y := by
    intro y n hn
    have h1 := hstab (N y) (max (N y) n) (le_max_left _ _) y (Nat.find_spec (hex y))
    have h2 := hstab n (max (N y) n) (le_max_right _ _) y hn
    exact h1.symm.trans h2
  have hFloc : ∀ y : ↥Bᶜ, ∃ n : ℕ, ∀ᶠ z in 𝓝 y, F z = (f n).1 z := by
    intro y
    obtain ⟨n, hn⟩ := hnear y y.2
    refine ⟨n, ?_⟩
    have := continuous_subtype_val.continuousAt.eventually hn
    filter_upwards [this] with z hz using hF z n hz
  have hcont : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro y
    obtain ⟨n, hn⟩ := hFloc y
    have hc : ContinuousAt (fun z : ↥Bᶜ => (f n).1 z) y :=
      ((f n).1.continuous.comp continuous_subtype_val).continuousAt
    exact hc.congr (hn.mono fun z hz => hz.symm)
  have hopen : IsOpenMap F := by
    rw [isOpenMap_iff_nhds_le]
    intro y
    obtain ⟨n, hn⟩ := hFloc y
    have hom : IsOpenMap (fun z : ↥Bᶜ => (f n).1 z) :=
      (f n).1.isOpenMap.comp hB.isOpen_compl.isOpenMap_subtype_val
    have h1 := hom.nhds_le y
    rw [hn.self_of_nhds, Filter.map_congr hn]
    exact h1
  have hinj : Function.Injective F := by
    intro y z hyz
    have hy := hstab (N y) (max (N y) (N z)) (le_max_left _ _) y (Nat.find_spec (hex y))
    have hz := hstab (N z) (max (N y) (N z)) (le_max_right _ _) z (Nat.find_spec (hex z))
    have : (f (max (N y) (N z))).1 y = (f (max (N y) (N z))).1 z := by
      rw [hy, hz]
      exact hyz
    exact Subtype.ext ((f (max (N y) (N z))).1.injective this)
  have hsurj : Function.Surjective F := by
    intro z
    obtain ⟨n, hn⟩ := exists_nat_gt ‖z‖
    have hy : (f n).1.symm z ∉ thickening (f n).2 B := by
      intro h
      have := (hfP n).2.2.2 _ h
      rw [Homeomorph.apply_symm_apply] at this
      linarith
    have hyB : (f n).1.symm z ∈ Bᶜ := fun h => hy (self_subset_thickening (hfP n).2.1 B h)
    refine ⟨⟨_, hyB⟩, ?_⟩
    rw [hF ⟨_, hyB⟩ n hy]
    simp
  set Φ : ↥Bᶜ ≃ₜ E :=
    (Equiv.ofBijective F ⟨hinj, hsurj⟩).toHomeomorphOfContinuousOpen hcont hopen with hΦ
  have hΦF : ∀ y : ↥Bᶜ, Φ y = F y := fun y => rfl
  refine ⟨Φ, fun y => if hy : y ∈ B then y else F ⟨y, hy⟩, fun y => ?_, fun y hy => ?_, ?_,
    fun y hy => ?_⟩
  · rw [hΦF]
    show F y = if hy : (y : E) ∈ B then (y : E) else F ⟨y, hy⟩
    rw [dif_neg y.2]
  · obtain ⟨n, hn⟩ := hnear y hy
    have hev : ∀ᶠ z in 𝓝 y, (if hz : z ∈ B then z else F ⟨z, hz⟩) = (f n).1 z := by
      filter_upwards [hn, hB.isOpen_compl.mem_nhds hy] with z hz1 hz2
      rw [dif_neg hz2]
      exact hF ⟨z, hz2⟩ n hz1
    exact ((hfP n).1.1.contDiffAt).congr_of_eventuallyEq hev
  · rw [contDiff_iff_contDiffAt]
    intro z
    obtain ⟨n, hn⟩ := hnear (Φ.symm z : ↥Bᶜ) (Φ.symm z).2
    have hfy : (f n).1.symm z = ((Φ.symm z : ↥Bᶜ) : E) := by
      have h1 : F (Φ.symm z) = (f n).1 (Φ.symm z : ↥Bᶜ) := hF _ n hn.self_of_nhds
      have h2 : F (Φ.symm z) = z := by
        rw [← hΦF, Homeomorph.apply_symm_apply]
      rw [h2] at h1
      have h3 := congrArg (f n).1.symm h1
      rw [Homeomorph.symm_apply_apply] at h3
      exact h3
    have hcont' : Filter.Tendsto (f n).1.symm (𝓝 z) (𝓝 ((Φ.symm z : ↥Bᶜ) : E)) := by
      rw [← hfy]
      exact (f n).1.symm.continuous.continuousAt
    have hev : ∀ᶠ z' in 𝓝 z, ((Φ.symm z' : ↥Bᶜ) : E) = (f n).1.symm z' := by
      filter_upwards [hcont'.eventually hn,
        hcont'.eventually (hB.isOpen_compl.mem_nhds (Φ.symm z).2)] with z' hz1 hz2
      have h3 : Φ ⟨(f n).1.symm z', hz2⟩ = z' := by
        rw [hΦF, hF ⟨_, hz2⟩ n hz1]
        simp
      have h4 := congrArg Φ.symm h3
      rw [Homeomorph.symm_apply_apply] at h4
      rw [← h4]
    exact ((hfP n).1.2.contDiffAt).congr_of_eventuallyEq hev
  · have h0 : (y : E) ∉ thickening (f 0).2 B := by
      rw [hf0]
      exact hy
    rw [hΦF, hF y 0 h0, hf0]
    rfl

end Limit

section Chart

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Ψ : OpenPartialHomeomorph E E} {B : Set E}

/-- The complement of a closed set at the puncture of a smooth chart is the whole space,
smoothly. Let `Ψ` be an open partial homeomorphism of a nontrivial proper real inner product
space `E`, smooth both ways, with source the punctured space, and let `B` be a closed set with
bounded complement, disjoint from the image of `Ψ`, such that the sets `B ∪ Ψ (ball 0 ρ ∖ 0)` are
open, form a basis of neighbourhoods of `B`, and the sets `B ∪ Ψ (closedBall 0 ρ ∖ 0)` are
closed. Then the complement of `B` is diffeomorphic to `E`, by a map which is the identity off
any prescribed `B ∪ Ψ (ball 0 ρ ∖ 0)`: a homeomorphism `Φ` of the complement onto `E` which is
the restriction of a map `F` of `E` smooth at every point off `B`, with inverse smooth as a map
into `E`. -/
theorem exists_diffeo_compl_of_chart [ProperSpace E] [Nontrivial E]
    (hΨ : Ψ.source = {0}ᶜ) (hΨs : IsSmoothPartial Ψ) (hB : IsClosed B)
    (hdisj : Disjoint B Ψ.target)
    (hclosed : ∀ ρ : ℝ, 0 < ρ → IsClosed (B ∪ Ψ '' (closedBall 0 ρ \ {0})))
    (hopen : ∀ ρ : ℝ, 0 < ρ → IsOpen (B ∪ Ψ '' (ball 0 ρ \ {0})))
    (hnhds : ∀ U : Set E, IsOpen U → B ⊆ U → ∃ ρ : ℝ, 0 < ρ ∧ Ψ '' (ball 0 ρ \ {0}) ⊆ U)
    (hcobdd : ∃ R : ℝ, ∀ y : E, R ≤ ‖y‖ → y ∈ B) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (Φ : ↥Bᶜ ≃ₜ E) (F : E → E), (∀ y : ↥Bᶜ, Φ y = F y) ∧
      (∀ y, y ∉ B → ContDiffAt ℝ ∞ F y) ∧ ContDiff ℝ ∞ (fun z => ((Φ.symm z : ↥Bᶜ) : E)) ∧
      ∀ y : ↥Bᶜ, (y : E) ∉ B ∪ Ψ '' (ball 0 ρ \ {0}) → Φ y = y := by
  obtain ⟨u, hu⟩ := (NormedSpace.sphere_nonempty (E := E) (x := 0) (r := 1)).2 zero_le_one
  rw [mem_sphere_zero_iff_norm] at hu
  have hpush : ∀ δ : ℝ, 0 < δ → ∀ R : ℝ, ∃ σ : E ≃ₜ E, ContDiff ℝ ∞ σ ∧ ContDiff ℝ ∞ σ.symm ∧
      (∀ y, y ∉ thickening δ B → σ y = y) ∧ ∀ y ∈ B, R ≤ ‖σ y‖ := by
    intro δ hδ R
    obtain ⟨ρ', hρ', hsub⟩ := hnhds _ isOpen_thickening (self_subset_thickening hδ B)
    obtain ⟨σ, hσs1, hσs2, hσ1, hσ2⟩ :=
      exists_smooth_push_of_chart hΨ hΨs hB hdisj hclosed hopen hcobdd hu hρ' R
    refine ⟨σ, hσs1, hσs2, fun y hy => hσ1 y ?_, hσ2⟩
    rintro (h | h)
    · exact hy (self_subset_thickening hδ B h)
    · exact hy (hsub h)
  obtain ⟨R₀, hR₀⟩ := hcobdd
  have hcomp : IsCompact (B ∪ Ψ '' (ball 0 ρ \ {0}))ᶜ := by
    refine Metric.isCompact_of_isClosed_isBounded (hopen ρ hρ).isClosed_compl ?_
    refine (Metric.isBounded_closedBall (x := (0 : E)) (r := |R₀|)).subset fun y hy => ?_
    rw [mem_closedBall, dist_zero_right]
    by_contra h
    rw [not_le] at h
    exact hy (Or.inl (hR₀ y ((le_abs_self _).trans h.le)))
  have hdisj' : Disjoint (B ∪ Ψ '' (ball 0 ρ \ {0}))ᶜ B :=
    Set.disjoint_left.2 fun y hy hyB => hy (Or.inl hyB)
  obtain ⟨δ, hδ, hδd⟩ := hdisj'.exists_thickenings hcomp hB
  obtain ⟨Φ, F, hΦF, hF, hΦs, hΦ⟩ := exists_diffeo_compl_of_push hB hpush hδ
  refine ⟨Φ, F, hΦF, hF, hΦs, fun y hy => hΦ y fun hyt => ?_⟩
  exact Set.disjoint_left.1 hδd (self_subset_thickening hδ _ hy) hyt

end Chart

end Schoenflies
