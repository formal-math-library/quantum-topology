/-
Brown's trick: pushing the closed set at the puncture of a chart to infinity.
-/
import Canon.Lemmas.Schoenflies.Radial
import Canon.Lemmas.Schoenflies.PartialGlue
import Canon.Lemmas.Schoenflies.Limit
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Brown's trick

The heart of M. Brown's proof of the generalized Schoenflies theorem, in a form that needs no
compactification and no invariance of domain. The setting is a chart `Ψ` of the punctured space
`E ∖ 0` into `E` whose puncture is filled by a closed set `B` with bounded complement: `B` is
disjoint from the image of `Ψ` and the sets `B ∪ Ψ (ball 0 ρ ∖ 0)` are its neighbourhoods.

Sliding the chart by a homeomorphism which moves a point `u` to the origin gives a partial
homeomorphism `γ` of `E` under which `B` corresponds to the point `Ψ (-u / 2)`, around which `E`
has round balls. Conjugating a radial contraction about that point by `γ` embeds the complement
of the point `Ψ u` into any neighbourhood of `B`, fixing `B`; conjugating a radial expansion
about `Ψ u` by this embedding gives homeomorphisms of `E` supported near `B` which push `B`
arbitrarily far. The limit argument of `Canon.Lemmas.Schoenflies.Limit` then shows that the
complement of `B` is homeomorphic to `E`.

* `Schoenflies.exists_crush_swap`, `Schoenflies.exists_embed_near`,
  `Schoenflies.exists_push_of_chart`: the three steps.
* `Schoenflies.exists_homeomorph_compl_of_chart`: the conclusion.
-/

open Set Metric Topology

namespace Schoenflies

section Push

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (Ψ : OpenPartialHomeomorph E E) (B : Set E) (u : E)

/-- The first partial homeomorphism of Brown's trick, in the chart: `y ↦ Ψ (h (Ψ.symm y))`, where
`h` is the sliding homeomorphism moving `u` to the origin. -/
noncomputable def slideChart : OpenPartialHomeomorph E E :=
  conjHomeo Ψ.symm (slideHomeo u)

/-- Membership in the source of the slid chart. -/
theorem mem_slideChart_source {y : E} :
    y ∈ (slideChart Ψ u).source ↔ y ∈ Ψ.target ∧ slideHomeo u (Ψ.symm y) ∈ Ψ.source := by
  simp [slideChart, mem_conjHomeo_source]

/-- Membership in the target of the slid chart. -/
theorem mem_slideChart_target {y : E} :
    y ∈ (slideChart Ψ u).target ↔ y ∈ Ψ.target ∧ (slideHomeo u).symm (Ψ.symm y) ∈ Ψ.source := by
  simp [slideChart, mem_conjHomeo_target]

/-- The slid chart acts as `y ↦ Ψ (h (Ψ.symm y))`, `h` the sliding homeomorphism. -/
theorem slideChart_apply (y : E) : slideChart Ψ u y = Ψ (slideHomeo u (Ψ.symm y)) := rfl

/-- The inverse of the slid chart acts as `y ↦ Ψ (h.symm (Ψ.symm y))`. -/
theorem slideChart_symm_apply (y : E) :
    (slideChart Ψ u).symm y = Ψ ((slideHomeo u).symm (Ψ.symm y)) := rfl

/-- For a unit vector `u` the sliding homeomorphism and its inverse fix every point of norm greater than `4`. -/
theorem slideHomeo_apply_of_four_lt {u z : E} (hu : ‖u‖ = 1) (hz : 4 < ‖z‖) :
    slideHomeo u z = z ∧ (slideHomeo u).symm z = z := by
  have h3 : 3 * ‖u‖ ≤ ‖z + u‖ := by
    have := norm_sub_norm_le z (-u)
    rw [sub_neg_eq_add, norm_neg] at this
    linarith
  exact ⟨slideHomeo_apply_of_le u h3, slideHomeo_symm_apply_of_le u h3⟩

variable {Ψ B u}

/-- Brown's trick, first step. In a chart `Ψ` of the punctured space around a closed set `B`
(which sits at the puncture), sliding the chart moves the puncture: there is an open partial
homeomorphism `γ` of `E`, defined off `B` and the point `Ψ u`, with image the complement of `B`
and of the point `Ψ (-u / 2)`, which is `Ψ ∘ slide ∘ Ψ⁻¹` in the chart. -/
theorem exists_crush_swap (hΨ : Ψ.source = {0}ᶜ) (hdisj : Disjoint B Ψ.target)
    (hclosed : IsClosed (B ∪ Ψ '' (closedBall 0 4 \ {0}))) (hu : ‖u‖ = 1) :
    ∃ γ : OpenPartialHomeomorph E E,
      (∀ y, y ∉ B → y ≠ Ψ u → y ∈ γ.source) ∧ γ.source ⊆ Bᶜ ∧
      (∀ y, y ∉ B → y ≠ Ψ (-((1 / 2 : ℝ) • u)) → y ∈ γ.target) ∧ γ.target ⊆ Bᶜ ∧
      Ψ (-((1 / 2 : ℝ) • u)) ∉ γ.target ∧
      (∀ z, z ≠ 0 → z ≠ u → γ (Ψ z) = Ψ (slideHomeo u z)) ∧
      (∀ w, w ≠ 0 → w ≠ -((1 / 2 : ℝ) • u) → γ.symm (Ψ w) = Ψ ((slideHomeo u).symm w)) := by
  have hu0 : u ≠ 0 := by
    intro h
    rw [h, norm_zero] at hu
    exact zero_ne_one hu
  have hsrc : ∀ z : E, z ∈ Ψ.source ↔ z ≠ 0 := by
    intro z
    rw [hΨ]
    simp
  have ha0 : -((1 / 2 : ℝ) • u) ≠ 0 := by
    simp [hu0]
  have hhu : slideHomeo u u = 0 := slideHomeo_apply_self u
  have hh0 : slideHomeo u 0 = -((1 / 2 : ℝ) • u) := slideHomeo_apply_zero u
  have hhs : (slideHomeo u).symm (-((1 / 2 : ℝ) • u)) = 0 := by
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
  have h1 : ∀ y ∈ (slideChart Ψ u).source ∩ (B ∪ Ψ '' (closedBall 0 4 \ {0}))ᶜ,
      slideChart Ψ u y = y := by
    rintro y ⟨hys, hyO⟩
    rw [mem_slideChart_source] at hys
    rw [slideChart_apply, (slideHomeo_apply_of_four_lt hu (hfar y hys.1 hyO)).1, Ψ.right_inv hys.1]
  have h2 : ∀ y ∈ (slideChart Ψ u).target ∩ (B ∪ Ψ '' (closedBall 0 4 \ {0}))ᶜ,
      (slideChart Ψ u).symm y = y := by
    rintro y ⟨hys, hyO⟩
    rw [mem_slideChart_target] at hys
    rw [slideChart_symm_apply, (slideHomeo_apply_of_four_lt hu (hfar y hys.1 hyO)).2,
      Ψ.right_inv hys.1]
  refine ⟨glueId (slideChart Ψ u) _ hO h1 h2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hyB hyu
    rw [glueId_source]
    by_cases hy : y ∈ Ψ.target
    · refine Or.inl ((mem_slideChart_source Ψ u).2 ⟨hy, (hsrc _).2 fun h0 => hyu ?_⟩)
      have : Ψ.symm y = u := (slideHomeo u).injective (h0.trans hhu.symm)
      rw [← this, Ψ.right_inv hy]
    · refine Or.inr fun hmem => hmem.elim hyB fun h' => hy (himg _ ?_ h')
      exact fun z hz => hz.2
  · rw [glueId_source]
    rintro y (hy | hy)
    · exact fun hyB => Set.disjoint_left.1 hdisj hyB ((mem_slideChart_source Ψ u).1 hy).1
    · exact fun hyB => hy (Or.inl hyB)
  · intro y hyB hya
    rw [glueId_target]
    by_cases hy : y ∈ Ψ.target
    · refine Or.inl ((mem_slideChart_target Ψ u).2 ⟨hy, (hsrc _).2 fun h0 => hya ?_⟩)
      have : Ψ.symm y = -((1 / 2 : ℝ) • u) := by
        rw [← hh0, ← h0, Homeomorph.apply_symm_apply]
      rw [← this, Ψ.right_inv hy]
    · refine Or.inr fun hmem => hmem.elim hyB fun h' => hy (himg _ ?_ h')
      exact fun z hz => hz.2
  · rw [glueId_target]
    rintro y (hy | hy)
    · exact fun hyB => Set.disjoint_left.1 hdisj hyB ((mem_slideChart_target Ψ u).1 hy).1
    · exact fun hyB => hy (Or.inl hyB)
  · rw [glueId_target]
    rintro (hy | hy)
    · rw [mem_slideChart_target, Ψ.left_inv ((hsrc _).2 ha0), hhs] at hy
      exact (hsrc _).1 hy.2 rfl
    · refine hy (Or.inr ⟨_, ⟨?_, ha0⟩, rfl⟩)
      rw [mem_closedBall, dist_zero_right, norm_neg, norm_smul, hu]
      norm_num
  · intro z hz hzu
    have hmem : Ψ z ∈ (slideChart Ψ u).source := by
      rw [mem_slideChart_source, Ψ.left_inv ((hsrc z).2 hz)]
      refine ⟨Ψ.map_source ((hsrc z).2 hz), (hsrc _).2 fun h0 => hzu ?_⟩
      exact (slideHomeo u).injective (h0.trans hhu.symm)
    rw [glueId_apply_of_mem_source _ _ hO h1 h2 hmem, slideChart_apply,
      Ψ.left_inv ((hsrc z).2 hz)]
  · intro w hw hwa
    have hmem : Ψ w ∈ (slideChart Ψ u).target := by
      rw [mem_slideChart_target, Ψ.left_inv ((hsrc w).2 hw)]
      refine ⟨Ψ.map_source ((hsrc w).2 hw), (hsrc _).2 fun h0 => hwa ?_⟩
      rw [← hh0, ← h0, Homeomorph.apply_symm_apply]
    rw [glueId_symm_apply_of_mem_target _ _ hO h1 h2 hmem, slideChart_symm_apply,
      Ψ.left_inv ((hsrc w).2 hw)]


/-- Brown's trick, second step. With a chart `Ψ` around the closed set `B` as before, the
complement of the point `Ψ u` embeds in any prescribed neighbourhood `B ∪ Ψ (ball 0 ρ ∖ 0)` of `B`
by an open partial homeomorphism which is the identity on `B`. -/
theorem exists_embed_near (hΨ : Ψ.source = {0}ᶜ) (hdisj : Disjoint B Ψ.target)
    (hclosed : ∀ ρ : ℝ, 0 < ρ → IsClosed (B ∪ Ψ '' (closedBall 0 ρ \ {0})))
    (hopen : ∀ ρ : ℝ, 0 < ρ → IsOpen (B ∪ Ψ '' (ball 0 ρ \ {0})))
    (hcobdd : ∃ R : ℝ, ∀ y : E, R ≤ ‖y‖ → y ∈ B) (hu : ‖u‖ = 1) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ g : OpenPartialHomeomorph E E,
      (∀ y, y ≠ Ψ u → y ∈ g.source) ∧
      (∀ y ∈ g.source, g y ∈ B ∪ Ψ '' (ball 0 ρ \ {0})) ∧ ∀ y ∈ B, g y = y := by
  obtain ⟨γ, hγ1, hγ2, hγ3, hγ4, hγ5, hγ6, hγ7⟩ :=
    exists_crush_swap hΨ hdisj (hclosed 4 (by norm_num)) hu
  obtain ⟨R₀, hR₀⟩ := hcobdd
  have hu0 : u ≠ 0 := by
    intro h
    rw [h, norm_zero] at hu
    exact zero_ne_one hu
  have hsrc : ∀ z : E, z ∈ Ψ.source ↔ z ≠ 0 := by
    intro z
    rw [hΨ]
    simp
  have ha0 : -((1 / 2 : ℝ) • u) ≠ 0 := by
    simp [hu0]
  have hh0 : slideHomeo u 0 = -((1 / 2 : ℝ) • u) := slideHomeo_apply_zero u
  have hhs : (slideHomeo u).symm (-((1 / 2 : ℝ) • u)) = 0 := by
    rw [← hh0, Homeomorph.symm_apply_apply]
  set a' : E := -((1 / 2 : ℝ) • u) with ha'
  set x' : E := Ψ a' with hx'
  have hx't : x' ∈ Ψ.target := Ψ.map_source ((hsrc a').2 ha0)
  -- the radius `ε` around `x'`
  have hcont1 : ContinuousAt (fun w => (slideHomeo u).symm (Ψ.symm w)) x' :=
    (slideHomeo u).symm.continuous.continuousAt.comp (Ψ.continuousAt_symm hx't)
  have hval1 : (slideHomeo u).symm (Ψ.symm x') = 0 := by
    rw [hx', Ψ.left_inv ((hsrc a').2 ha0), hhs]
  have hT : Ψ.target ∩ {w | ‖(slideHomeo u).symm (Ψ.symm w)‖ < ρ} ∈ 𝓝 x' := by
    refine Filter.inter_mem (Ψ.open_target.mem_nhds hx't) ?_
    have : {z : E | ‖z‖ < ρ} ∈ 𝓝 ((slideHomeo u).symm (Ψ.symm x')) := by
      rw [hval1]
      have := ball_mem_nhds (0 : E) hρ
      simpa [ball, dist_zero_right] using this
    exact hcont1 this
  obtain ⟨ε, hε, hεT⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hT
  -- the radius `ρ₁` around the origin of the chart
  have hcont2 : ContinuousAt (fun z => Ψ (slideHomeo u z)) 0 := by
    refine ContinuousAt.comp ?_ (slideHomeo u).continuous.continuousAt
    rw [hh0]
    exact Ψ.continuousAt ((hsrc a').2 ha0)
  have hval2 : Ψ (slideHomeo u 0) = x' := by rw [hh0]
  obtain ⟨ρ₀, hρ₀, hρ₀'⟩ := Metric.continuousAt_iff.1 hcont2 (ε / 2) (half_pos hε)
  set ρ₁ : ℝ := min ρ₀ (min ρ (1 / 2)) with hρ₁
  have hρ₁pos : 0 < ρ₁ := lt_min hρ₀ (lt_min hρ (by norm_num))
  have hρ₁ρ : ρ₁ ≤ ρ := (min_le_right _ _).trans (min_le_left _ _)
  have hρ₁half : ρ₁ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hnear : ∀ z : E, ‖z‖ < ρ₁ → dist (Ψ (slideHomeo u z)) x' < ε / 2 := by
    intro z hz
    have := hρ₀' (x := z) (by rw [dist_zero_right]; exact lt_of_lt_of_le hz (min_le_left _ _))
    rwa [hval2] at this
  -- the contraction `k` about `x'`
  set r : ℝ := ε / 2 with hr
  have hrpos : 0 < r := half_pos hε
  set R₂ : ℝ := |R₀| + ‖x'‖ with hR₂
  have hR₂nn : 0 ≤ R₂ := by positivity
  set M : ℝ := r / (r + R₂ + 1) - 1 with hM
  have hden : 0 < r + R₂ + 1 := by positivity
  have hM1 : -1 < M := by
    have : 0 < r / (r + R₂ + 1) := div_pos hrpos hden
    linarith
  set k : E ≃ₜ E := stretchHomeo x' hrpos.le hM1 with hk
  have hkfix : ∀ y : E, ‖y - x'‖ ≤ r → k y = y ∧ k.symm y = y := fun y hy =>
    ⟨stretchHomeo_apply_of_le x' hrpos.le hM1 hy, stretchHomeo_symm_apply_of_le x' hrpos.le hM1 hy⟩
  have hkx' : k x' = x' := (hkfix x' (by simpa using hrpos.le)).1
  have hksmall : ∀ y : E, ‖y - x'‖ ≤ R₂ → ‖k y - x'‖ < ε := by
    intro y hy
    rw [hk, norm_stretchHomeo_sub]
    rcases le_total ‖y - x'‖ r with h | h
    · rw [stretch_of_le h]
      linarith
    · rw [stretch_of_ge h]
      have h1 : (1 + M) * (‖y - x'‖ - r) ≤ r / (r + R₂ + 1) * R₂ := by
        have : 1 + M = r / (r + R₂ + 1) := by rw [hM]; ring
        rw [this]
        exact mul_le_mul_of_nonneg_left (by linarith) (div_pos hrpos hden).le
      have h2 : r / (r + R₂ + 1) * R₂ < r := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
        nlinarith
      have h3 : ‖y - x'‖ + M * (‖y - x'‖ - r) = r + (1 + M) * (‖y - x'‖ - r) := by ring
      rw [h3]
      linarith
  have hoff : ∀ y : E, y ∉ B → ‖y - x'‖ ≤ R₂ := by
    intro y hy
    have h1 : ‖y‖ < R₀ := by
      by_contra h
      exact hy (hR₀ y (not_lt.1 h))
    have h2 : ‖y - x'‖ ≤ ‖y‖ + ‖x'‖ := norm_sub_le y x'
    have h3 : R₀ ≤ |R₀| := le_abs_self R₀
    linarith
  -- facts on `k (γ y)`
  have hkγ : ∀ y ∈ γ.source, ‖k (γ y) - x'‖ < ε ∧ k (γ y) ≠ x' ∧ k (γ y) ∈ Ψ.target := by
    intro y hy
    have hγy : γ y ∈ γ.target := γ.map_source hy
    have h1 : ‖k (γ y) - x'‖ < ε := hksmall _ (hoff _ (hγ4 hγy))
    refine ⟨h1, fun h => hγ5 ?_, ?_⟩
    · have : γ y = x' := k.injective (h.trans hkx'.symm)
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
        intro h
        rw [h, hu] at hzn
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
  refine ⟨glueId (conjHomeo γ k) _ (hopen ρ₁ hρ₁pos) h1 h2, ?_, ?_, ?_⟩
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
        intro h
        apply hne
        rw [← Ψ.right_inv ht, h]
      have hw0 : (slideHomeo u).symm (Ψ.symm w) ≠ 0 := by
        intro h
        apply hw'a
        rw [← hh0, ← h, Homeomorph.apply_symm_apply]
      have hwρ : ‖(slideHomeo u).symm (Ψ.symm w)‖ < ρ := by
        refine (hεT ?_).2
        rw [mem_closedBall, dist_eq_norm]
        exact hlt.le
      refine Or.inr ⟨(slideHomeo u).symm (Ψ.symm w), ⟨by simpa using hwρ, hw0⟩, ?_⟩
      rw [← hγ7 _ ((hsrc _).1 hw's) hw'a, Ψ.right_inv ht]
    · have hyN : y ∈ B ∪ Ψ '' (ball 0 ρ₁ \ {0}) := by
        rw [glueId_source] at hy
        exact hy.resolve_left hys
      rw [glueId_apply_of_mem _ _ (hopen ρ₁ hρ₁pos) h1 h2 hyN]
      refine hyN.imp id fun h => ?_
      exact image_mono (sdiff_subset_sdiff_left (ball_subset_ball hρ₁ρ)) h
  · intro y hy
    exact glueId_apply_of_mem _ _ (hopen ρ₁ hρ₁pos) h1 h2 (Or.inl hy)


/-- Brown's trick, third step: the closed set `B` at the puncture of the chart `Ψ` can be pushed
out of any bounded region by a homeomorphism of `E` supported in any prescribed neighbourhood
`B ∪ Ψ (ball 0 ρ ∖ 0)` of `B`. -/
theorem exists_push_of_chart [ProperSpace E] (hΨ : Ψ.source = {0}ᶜ) (hB : IsClosed B)
    (hdisj : Disjoint B Ψ.target)
    (hclosed : ∀ ρ : ℝ, 0 < ρ → IsClosed (B ∪ Ψ '' (closedBall 0 ρ \ {0})))
    (hopen : ∀ ρ : ℝ, 0 < ρ → IsOpen (B ∪ Ψ '' (ball 0 ρ \ {0})))
    (hcobdd : ∃ R : ℝ, ∀ y : E, R ≤ ‖y‖ → y ∈ B) (hu : ‖u‖ = 1) {ρ : ℝ} (hρ : 0 < ρ) (R : ℝ) :
    ∃ σ : E ≃ₜ E, (∀ y, y ∉ B ∪ Ψ '' (ball 0 ρ \ {0}) → σ y = y) ∧ ∀ y ∈ B, R ≤ ‖σ y‖ := by
  obtain ⟨g, hg1, hg2, hg3⟩ := exists_embed_near hΨ hdisj hclosed hopen hcobdd hu hρ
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
  set M₀ : ℝ := R' / r₀ with hM₀
  have hM₀pos : 0 < M₀ := div_pos hR'pos hr₀pos
  have h2r₀ : (0 : ℝ) ≤ 2 * r₀ := by positivity
  set σ₀ : E ≃ₜ E := stretchHomeo x₀ h2r₀ (by linarith : (-1 : ℝ) < M₀) with hσ₀
  have hσ₀fix : ∀ y : E, ‖y - x₀‖ ≤ 2 * r₀ → σ₀ y = y := fun y hy =>
    stretchHomeo_apply_of_le x₀ h2r₀ _ hy
  have hσ₀norm : ∀ y : E, 2 * r₀ ≤ ‖y - x₀‖ →
      ‖σ₀ y - x₀‖ = ‖y - x₀‖ + M₀ * (‖y - x₀‖ - 2 * r₀) := by
    intro y hy
    rw [hσ₀, norm_stretchHomeo_sub, stretch_of_ge hy]
  have hσ₀B : ∀ b ∈ B, R ≤ ‖σ₀ b‖ ∧ σ₀ b ∈ B := by
    intro b hb
    have h1 := hBfar b hb
    have h2 := hσ₀norm b (by linarith)
    have h3 : R' ≤ ‖σ₀ b - x₀‖ := by
      rw [h2]
      have : M₀ * r₀ = R' := by rw [hM₀]; field_simp
      nlinarith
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
    rw [hσ₀norm y hy]
    nlinarith
  have hσ₀K' : MapsTo σ₀.symm K K := by
    intro y hy
    by_contra h
    rw [hKmem, not_le] at h
    have := hσ₀fix _ h.le
    rw [Homeomorph.apply_symm_apply] at this
    rw [← this] at h
    rw [hKmem] at hy
    linarith
  have hnotK : ∀ y : E, y ∉ K → σ₀ y = y := by
    intro y hy
    rw [hKmem, not_le] at hy
    exact hσ₀fix y hy.le
  -- the conjugate of `σ₀` by `g`
  set e : OpenPartialHomeomorph E E := conjHomeo g.symm σ₀ with he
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
  obtain ⟨σ, hσ1, hσ2, -⟩ := exists_homeomorph_of_eq_id_off e hK'closed hK's hK't hmaps hid
  refine ⟨σ, fun y hy => hσ2 y ?_, fun b hb => ?_⟩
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


/-- The complement of a closed set at the puncture of a chart is the whole space. Let `Ψ` be an
open partial homeomorphism of a nontrivial proper real normed space `E` with source the punctured
space, and let `B` be a closed set with bounded complement, disjoint from the image of `Ψ`, such
that the sets `B ∪ Ψ (ball 0 ρ ∖ 0)` are open, form a basis of neighbourhoods of `B`, and the sets
`B ∪ Ψ (closedBall 0 ρ ∖ 0)` are closed. Then the complement of `B` is homeomorphic to `E`, by a
homeomorphism which is the identity off any prescribed `B ∪ Ψ (ball 0 ρ ∖ 0)`. -/
theorem exists_homeomorph_compl_of_chart [ProperSpace E] [Nontrivial E]
    (hΨ : Ψ.source = {0}ᶜ) (hB : IsClosed B) (hdisj : Disjoint B Ψ.target)
    (hclosed : ∀ ρ : ℝ, 0 < ρ → IsClosed (B ∪ Ψ '' (closedBall 0 ρ \ {0})))
    (hopen : ∀ ρ : ℝ, 0 < ρ → IsOpen (B ∪ Ψ '' (ball 0 ρ \ {0})))
    (hnhds : ∀ U : Set E, IsOpen U → B ⊆ U → ∃ ρ : ℝ, 0 < ρ ∧ Ψ '' (ball 0 ρ \ {0}) ⊆ U)
    (hcobdd : ∃ R : ℝ, ∀ y : E, R ≤ ‖y‖ → y ∈ B) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ Φ : ↥Bᶜ ≃ₜ E, ∀ y : ↥Bᶜ, (y : E) ∉ B ∪ Ψ '' (ball 0 ρ \ {0}) → Φ y = y := by
  obtain ⟨u, hu⟩ := (NormedSpace.sphere_nonempty (E := E) (x := 0) (r := 1)).2 zero_le_one
  rw [mem_sphere_zero_iff_norm] at hu
  have hpush : ∀ δ : ℝ, 0 < δ → ∀ R : ℝ, ∃ σ : E ≃ₜ E,
      (∀ y, y ∉ thickening δ B → σ y = y) ∧ ∀ y ∈ B, R ≤ ‖σ y‖ := by
    intro δ hδ R
    obtain ⟨ρ', hρ', hsub⟩ := hnhds _ isOpen_thickening (self_subset_thickening hδ B)
    obtain ⟨σ, hσ1, hσ2⟩ := exists_push_of_chart hΨ hB hdisj hclosed hopen hcobdd hu hρ' R
    refine ⟨σ, fun y hy => hσ1 y ?_, hσ2⟩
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
  obtain ⟨Φ, hΦ⟩ := exists_homeomorph_compl_of_push hB hpush hδ
  refine ⟨Φ, fun y hy => hΦ y fun hyt => ?_⟩
  exact Set.disjoint_left.1 hδd (self_subset_thickening hδ _ hy) hyt

end Push

end Schoenflies
