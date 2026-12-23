import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.Collar
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.CrossingChart
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.RegularCrossing
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A regular height in the collar of a surface

A smooth surface has a collar of the boundary, as thin as we like, in which a quarter of the
height is regular on the surface. A function that is this height less a quarter low in the collar
and positive above divides the manifold there.

## Main results

* `Canon.exists_regularCollar`: the collar.
* `Canon.IsSurfaceCollar.exists_heightFunction`: the function.
-/

noncomputable section

open Set Filter MeasureTheory Topology
open scoped Manifold ContDiff

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  {S : Set M} {c : manifoldBoundary 3 M × Ico (0 : ℝ) 1 → M} {ρ : M → M} {τ : M → ℝ}

/-- The lower part of a collar, its height scaled up, is a collar. -/
theorem IsSurfaceCollar.exists_scaled (h : IsSurfaceCollar S c ρ τ) {κ : ℝ} (hκ : 0 < κ)
    (hκ1 : κ ≤ 1) :
    ∃ c' : manifoldBoundary 3 M × Ico (0 : ℝ) 1 → M, IsSurfaceCollar S c' ρ (κ⁻¹ • τ) ∧
      ∀ z ∈ range c', z ∈ range c ∧ τ z < κ := by
  let σ : Ico (0 : ℝ) 1 → Ico (0 : ℝ) 1 := fun t => ⟨κ * t, mul_nonneg hκ.le t.2.1,
    (mul_lt_of_lt_one_right hκ t.2.2).trans_le hκ1⟩
  have hσ : IsOpenEmbedding σ := by
    refine ⟨⟨.of_comp (by fun_prop) continuous_subtype_val
      (((Homeomorph.mulLeft₀ κ hκ.ne').isInducing.comp IsInducing.subtypeVal :)),
      fun a b hab => Subtype.ext (mul_left_cancel₀ hκ.ne' (congrArg Subtype.val hab :))⟩, ?_⟩
    rw [show range σ = Subtype.val ⁻¹' Iio κ from ext fun t => ⟨fun ⟨u, hu⟩ => hu ▸
      mul_lt_of_lt_one_right hκ u.2.2, fun ht => ⟨⟨t / κ, div_nonneg t.2.1 hκ.le,
        (div_lt_one hκ).2 ht⟩, Subtype.ext (mul_div_cancel₀ _ hκ.ne')⟩⟩]
    exact isOpen_Iio.preimage continuous_subtype_val
  set c' : manifoldBoundary 3 M × Ico (0 : ℝ) 1 → M := c ∘ Prod.map id σ
  have hr : range c' ⊆ range c := range_comp_subset_range _ _
  refine ⟨c', IsSurfaceCollar.of_scaled hκ (h.isOpenEmbedding.comp
    (IsOpenEmbedding.id.prodMap hσ)) (h.smooth_proj.mono hr) (h.smooth_height.mono hr)
    (fun p => h.proj_apply _) (fun p => h.height_apply _) (fun a => ?_) (fun p => h.mem_iff _)
    fun z hz => h.injective_mfderiv z (hr hz), ?_⟩
  · show c (a, σ _) = a
    rw [show σ ⟨0, by simp⟩ = ⟨0, by simp⟩ from Subtype.ext (mul_zero κ), h.apply_zero]
  · rintro _ ⟨p, rfl⟩
    refine ⟨⟨_, rfl⟩, ?_⟩
    show τ (c (p.1, σ p.2)) < κ
    rw [h.height_apply]
    exact mul_lt_of_lt_one_right hκ p.2.2.2

variable [IsManifold (𝓡∂ 3) ∞ M]

/-- A smooth surface has a collar inside a given neighbourhood of the boundary in which a quarter
of the height is regular on the surface. -/
theorem exists_regularCollar [T2Space M] [CompactSpace M] {U V : Set M} {l : M → ℝ}
    (hS : IsClosed S) (hU : IsOpen U) (hl : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ l U)
    (hSl : S = {x ∈ U | l x = 0})
    (hreg : ∀ x ∈ S, ∃ v : E3, (x ∈ (𝓡∂ 3).boundary M → v 0 = 0) ∧
      mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) l x v ≠ (0 : ℝ))
    (hV : IsOpen V) (hbV : manifoldBoundary 3 M ⊆ V) :
    ∃ (c : manifoldBoundary 3 M × Ico (0 : ℝ) 1 → M) (ρ : M → M) (τ : M → ℝ),
      IsSurfaceCollar S c ρ τ ∧ range c ⊆ V ∧ ∀ x ∈ S ∩ range c, τ x = 1 / 4 →
        ∃ v : E3, mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) l x v = (0 : ℝ) ∧
          mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) τ x v ≠ (0 : ℝ) := by
  have : SecondCountableTopology (EuclideanHalfSpace 3) :=
    inferInstanceAs (SecondCountableTopology {p : EuclideanSpace ℝ (Fin 3) // 0 ≤ p 0})
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  obtain ⟨c, ρ, τ, -, hc, -⟩ :=
    IsSmoothTwoSidedSurface.exists_boundaryCollar hS hU hl hSl hreg
  have : CompactSpace (manifoldBoundary 3 M) :=
    isCompact_iff_compactSpace.1 isClosed_manifoldBoundary.isCompact
  obtain ⟨B₁, B₂, -, hB₂, hB₁, hB₂0, hB⟩ := generalized_tube_lemma
    (isCompact_univ (X := manifoldBoundary 3 M))
    (isCompact_singleton (x := (⟨0, by simp⟩ : Ico (0 : ℝ) 1)))
    (hV.preimage hc.isOpenEmbedding.continuous) (by
      rintro ⟨a, t⟩ ⟨-, rfl : t = _⟩
      rw [mem_preimage, hc.apply_zero]
      exact hbV a.2)
  obtain ⟨η, hη, hηB⟩ := Metric.isOpen_iff.1 hB₂ _ (hB₂0 rfl)
  have hτW : ∀ z ∈ range c, τ z < η → z ∈ V := by
    rintro _ ⟨p, rfl⟩ hp
    refine hB ⟨hB₁ (mem_univ p.1), hηB ?_⟩
    rw [hc.height_apply] at hp
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    simpa [abs_of_nonneg p.2.2.1] using hp
  have hτ : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ τ (range c) := hc.smooth_height
  have hro : IsOpen (range c) := hc.isOpenEmbedding.isOpen_range
  obtain ⟨t₀, ht₀, hcrit⟩ := not_subset.1 fun hsub => by
    have := measure_mono_null (show Ioo 0 (min η 1 / 4) ⊆ _ from hsub)
      (volume_image_critical_onLevel_eq_zero hro hτ hU hl)
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at this
    linarith [lt_min hη one_pos]
  have hκ : 0 < 4 * t₀ := by linarith [ht₀.1]
  obtain ⟨c', hc', hc'r⟩ := hc.exists_scaled hκ (by linarith [ht₀.2, min_le_right η 1])
  refine ⟨c', ρ, _, hc', fun z hz => hτW z (hc'r z hz).1
    ((hc'r z hz).2.trans_le (by linarith [ht₀.2, min_le_left η 1])), fun x hx hx4 => ?_⟩
  have hxc := (hc'r x hx.2).1
  have hxt : τ x = t₀ := by
    have h4 : (4 * t₀)⁻¹ * τ x = 1 / 4 := hx4
    rw [inv_mul_eq_iff_eq_mul₀ hκ.ne'] at h4
    linarith
  have hxi : x ∉ (𝓡∂ 3).boundary M := fun hb => by
    rw [← manifoldBoundary_eq_boundary] at hb
    obtain ⟨p, rfl⟩ := hxc
    have he := congrArg τ (hc.apply_zero ⟨c p, hb⟩)
    rw [hc.height_apply, hxt] at he
    exact ht₀.1.ne he
  have hxS : x ∈ U ∧ l x = 0 := hSl.subset hx.1
  by_contra! hall
  refine hcrit ⟨x, ⟨hxc, hxS.1, hxS.2, hxi, (hreg x hx.1).imp fun v hv => hv.2, fun v hv => ?_⟩,
    hxt⟩
  have h := hall v hv
  rw [const_smul_mfderiv ((hτ.contMDiffAt (hro.mem_nhds hxc)).mdifferentiableAt (by simp))] at h
  exact (mul_eq_zero.1 h).resolve_left (inv_ne_zero hκ.ne')

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- A collar gives a smooth function that is the height less a quarter low in it, has the sign of
that everywhere in it and is positive off it. -/
theorem IsSurfaceCollar.exists_heightFunction [T2Space M] [CompactSpace M]
    (h : IsSurfaceCollar S c ρ τ) :
    ∃ g : M → ℝ, ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ g ∧ (∀ z, |g z| ≤ 1) ∧
      (∀ z ∉ range c, 0 < g z) ∧ ∀ z ∈ range c, (g z = 0 ↔ τ z = 1 / 4) ∧
        (0 < g z ↔ 1 / 4 < τ z) ∧ (τ z ≤ 1 / 2 → g z = τ z - 1 / 4) := by
  classical
  let ζ : ℝ → ℝ := fun t =>
    (1 - Real.smoothTransition (4 * t - 2)) * (t - 1 / 4) + Real.smoothTransition (4 * t - 2)
  have hs : ContDiff ℝ ∞ fun t : ℝ => Real.smoothTransition (4 * t - 2) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hζ : ContDiff ℝ ∞ ζ :=
    ((contDiff_const.sub hs).mul (contDiff_id.sub contDiff_const)).add hs
  have hlow : ∀ t ≤ (1 / 2 : ℝ), ζ t = t - 1 / 4 := fun t ht => by
    simp [ζ, Real.smoothTransition.zero_of_nonpos (by linarith : 4 * t - 2 ≤ 0)]
  have htop : ∀ t, (3 / 4 : ℝ) ≤ t → ζ t = 1 := fun t ht => by
    simp [ζ, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 4 * t - 2)]
  have hup : ∀ t, (1 / 2 : ℝ) ≤ t → 0 < ζ t := fun t ht => by
    have h0 := Real.smoothTransition.nonneg (4 * t - 2)
    have h1 := Real.smoothTransition.le_one (4 * t - 2)
    simp only [ζ]
    nlinarith
  have habs : ∀ t ∈ Ico (0 : ℝ) 1, |ζ t| ≤ 1 := fun t ht => by
    have h0 := Real.smoothTransition.nonneg (4 * t - 2)
    have h1 := Real.smoothTransition.le_one (4 * t - 2)
    rw [abs_le]
    constructor <;> simp only [ζ] <;> nlinarith [ht.1, ht.2]
  let g : M → ℝ := fun z => if z ∈ range c then ζ (τ z) else 1
  have : CompactSpace (manifoldBoundary 3 M) :=
    isCompact_iff_compactSpace.1 isClosed_manifoldBoundary.isCompact
  set L := c '' {p | (p.2 : ℝ) ≤ 3 / 4}
  have hL : IsClosed L := by
    have hcpt : IsCompact {t : Ico (0 : ℝ) 1 | (t : ℝ) ≤ 3 / 4} := by
      refine IsInducing.subtypeVal.isCompact_iff.2 ?_
      rw [show {t : Ico (0 : ℝ) 1 | (t : ℝ) ≤ 3 / 4} = Subtype.val ⁻¹' Icc 0 (3 / 4) from
        ext fun t => ⟨fun ht => ⟨t.2.1, ht⟩, fun ht => ht.2⟩, Subtype.image_preimage_coe,
        inter_eq_right.2 (Icc_subset_Ico_right (by norm_num))]
      exact isCompact_Icc
    rw [show L = c '' (univ ×ˢ {t : Ico (0 : ℝ) 1 | (t : ℝ) ≤ 3 / 4}) from
      congrArg (c '' ·) (by ext; simp)]
    exact ((isCompact_univ.prod hcpt).image h.isOpenEmbedding.continuous).isClosed
  refine ⟨g, fun z => ?_, fun z => ?_, fun z hz => by simp only [g, if_neg hz, one_pos],
    fun z hz => ?_⟩
  · by_cases hz : z ∈ range c
    · refine ((hζ.contMDiff.comp_contMDiffOn h.smooth_height).contMDiffAt
        (h.isOpenEmbedding.isOpen_range.mem_nhds hz)).congr_of_eventuallyEq ?_
      filter_upwards [h.isOpenEmbedding.isOpen_range.mem_nhds hz] with y hy
      simp only [g, Function.comp_apply, if_pos hy]
    · refine (contMDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hL.isOpen_compl.mem_nhds fun hzL => hz (image_subset_range _ _ hzL)]
        with y hy
      by_cases hy' : y ∈ range c
      · obtain ⟨p, rfl⟩ := hy'
        simp only [g, if_pos (mem_range_self p), h.height_apply]
        exact htop _ (not_lt.1 fun hlt => hy ⟨p, hlt.le, rfl⟩)
      · simp only [g, if_neg hy']
  · by_cases hz : z ∈ range c
    · obtain ⟨p, rfl⟩ := hz
      simpa only [g, if_pos (mem_range_self p), h.height_apply] using habs _ p.2.2
    · simp only [g, if_neg hz, abs_one, le_refl]
  · simp only [g, if_pos hz]
    rcases le_total (τ z) (1 / 2) with ht | ht
    · rw [hlow _ ht, sub_eq_zero, sub_pos]
      simp
    · have := hup _ ht
      exact ⟨iff_of_false this.ne' fun e => by linarith, iff_of_true this (by linarith),
        fun ht' => hlow _ ht'⟩

end Canon

end
