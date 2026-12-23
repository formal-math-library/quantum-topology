/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BandGerm

/-!
# Slices of a map which is smooth on a product with a convex set

The components with ends of a germ of a tangle are maps of the strip `[0, 1] × ℝ` into a
manifold with boundary, smooth on the strip, and their families are smooth on the product of a
space of parameters with the strip.  This file has the versions *within a set* of the slice
lemmas of `Canon/Lemmas/Skein/BandPerturbation.lean`: for a map `Φ` of a product `P × E₂` into a
manifold which is smooth on `univ ×ˢ s`, the slices `q ↦ Φ (p, q)` are smooth on `s`; near a
point at which the differential within `s` of the slice is injective, the differentials within
`s` of the slices are injective, and the map `x ↦ (x.1, Φ x)` is injective.  Differentials
within `s` are read in a chart of the target as derivatives within `s`; the local injectivity
comes from the mean value inequality on a convex set in place of a strict derivative.

## Main results

* `Skein.KRel.injective_mfderivWithin_iff_fderivWithin_extChartAt_comp`: injectivity of the
  differential within a set, read in a chart of the target.
* `Skein.KRel.contMDiffOn_slice_prod`, `Skein.KRel.eventually_injective_mfderivWithin_slice_prod`,
  `Skein.KRel.exists_nhds_injOn_prodMk_of_injective_mfderivWithin_slice_prod`: the slices of a
  map which is smooth on `univ ×ˢ s`.
* `Skein.KRel.uniqueDiffOn_strip`, `Skein.KRel.convex_strip`: the strip `[0, 1] × ℝ` is a set
  to which these apply.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- Read in a chart of the target, a map from a normed space which is smooth on a set `D` is
smooth on the part of `D` which is mapped into the domain of the chart, and this part is cut out
of `D` by an open set. -/
theorem exists_isOpen_contDiffOn_extChartAt_comp {f : E' → M} {D : Set E'}
    (hf : ContMDiffOn 𝓘(ℝ, E') I ∞ f D) (y : M) :
    ∃ O : Set E', IsOpen O ∧ D ∩ f ⁻¹' (extChartAt I y).source = D ∩ O ∧
      ContDiffOn ℝ ∞ (extChartAt I y ∘ f) (D ∩ O) := by
  obtain ⟨O, hO, hOeq⟩ :=
    (continuousOn_iff'.1 hf.continuousOn) _ (isOpen_extChartAt_source (I := I) y)
  have heq : D ∩ f ⁻¹' (extChartAt I y).source = D ∩ O := by
    rw [inter_comm, hOeq, inter_comm]
  refine ⟨O, hO, heq, ?_⟩
  rw [← contMDiffOn_iff_contDiffOn]
  have h1 : ContMDiffOn I 𝓘(ℝ, E) ∞ (extChartAt I y) (chartAt H y).source :=
    contMDiffOn_extChartAt
  refine h1.comp (hf.mono inter_subset_left) fun x hx => ?_
  have : x ∈ D ∩ f ⁻¹' (extChartAt I y).source := heq ▸ hx
  rw [← extChartAt_source I]
  exact this.2

/-- The differential within a set with unique differentials of a map from a normed space into a
manifold, smooth on the set, is injective at a point exactly when the derivative within the set
of the map read in a chart of the target is. -/
theorem injective_mfderivWithin_iff_fderivWithin_extChartAt_comp {f : E' → M} {s : Set E'}
    (hs : UniqueDiffOn ℝ s) (hf : ContMDiffOn 𝓘(ℝ, E') I ∞ f s) (y : M) {p : E'} (hp : p ∈ s)
    (hy : f p ∈ (extChartAt I y).source) :
    Function.Injective (mfderivWithin 𝓘(ℝ, E') I f s p) ↔
      Function.Injective (fderivWithin ℝ (extChartAt I y ∘ f) s p) := by
  have hfd : MDifferentiableWithinAt 𝓘(ℝ, E') I f s p :=
    (hf p hp).mdifferentiableWithinAt (by simp)
  have hcd : MDifferentiableAt I 𝓘(ℝ, E) (extChartAt I y) (f p) :=
    mdifferentiableAt_extChartAt (by rwa [extChartAt_source] at hy)
  have hcomp := mfderiv_comp_mfderivWithin p hcd hfd (hs p hp).uniqueMDiffWithinAt
  rw [mfderivWithin_eq_fderivWithin] at hcomp
  rw [hcomp]
  have hinv := isInvertible_mfderiv_extChartAt (I := I) hy
  exact ⟨fun h => hinv.injective.comp h, fun h => Function.Injective.of_comp h⟩

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]

omit [IsManifold I ∞ M] in
/-- The slice `q ↦ Φ (p, q)` of a map of `P × E₂` which is smooth on `univ ×ˢ s` is smooth
on `s`. -/
theorem contMDiffOn_slice_prod {Φ : P × E₂ → M} {s : Set E₂}
    (hΦ : ContMDiffOn 𝓘(ℝ, P × E₂) I ∞ Φ (univ ×ˢ s)) (p : P) :
    ContMDiffOn 𝓘(ℝ, E₂) I ∞ (fun q : E₂ => Φ (p, q)) s :=
  hΦ.comp (contMDiff_iff_contDiff.2 (contDiff_const.prodMk contDiff_id)).contMDiffOn
    fun _ hq => ⟨mem_univ _, hq⟩

/-- The derivative within `s` of a slice of a map of `P × E₂`, read in a chart of the target:
it is the derivative within `univ ×ˢ s` of the whole map restricted to the second factor. -/
theorem fderivWithin_extChartAt_comp_slice_prod {Φ : P × E₂ → M} {s : Set E₂}
    (hs : UniqueDiffOn ℝ s) (hΦ : ContMDiffOn 𝓘(ℝ, P × E₂) I ∞ Φ (univ ×ˢ s)) (y : M)
    {x : P × E₂} (hx : x ∈ (univ : Set P) ×ˢ s) (hy : Φ x ∈ (extChartAt I y).source) :
    fderivWithin ℝ (extChartAt I y ∘ fun q : E₂ => Φ (x.1, q)) s x.2 =
      (fderivWithin ℝ (extChartAt I y ∘ Φ) (univ ×ˢ s) x).comp
        (ContinuousLinearMap.inr ℝ P E₂) := by
  obtain ⟨O, hO, hOeq, hg⟩ := exists_isOpen_contDiffOn_extChartAt_comp hΦ y
  have hxO : x ∈ (univ : Set P) ×ˢ s ∩ O := hOeq ▸ ⟨hx, hy⟩
  have hgd : DifferentiableWithinAt ℝ (extChartAt I y ∘ Φ) (univ ×ˢ s) x :=
    ((hg x hxO).differentiableWithinAt (by simp)).mono_of_mem_nhdsWithin
      (inter_mem_nhdsWithin _ (hO.mem_nhds hxO.2))
  have hι : HasFDerivWithinAt (fun q : E₂ => (x.1, q)) (ContinuousLinearMap.inr ℝ P E₂) s x.2 :=
    ((hasFDerivAt_const x.1 x.2).prodMk (hasFDerivAt_id x.2)).hasFDerivWithinAt
  have hmaps : MapsTo (fun q : E₂ => (x.1, q)) s (univ ×ˢ s) := fun _ hq => ⟨mem_univ _, hq⟩
  have hcomp : HasFDerivWithinAt ((extChartAt I y ∘ Φ) ∘ fun q : E₂ => (x.1, q))
      ((fderivWithin ℝ (extChartAt I y ∘ Φ) (univ ×ˢ s) x).comp
        (ContinuousLinearMap.inr ℝ P E₂)) s x.2 :=
    HasFDerivWithinAt.comp x.2 (by exact hgd.hasFDerivWithinAt) hι hmaps
  exact hcomp.fderivWithin (hs x.2 hx.2)

/-- The derivative within `univ ×ˢ s`, read in a chart of the target, of a map of `P × E₂`
smooth on `univ ×ˢ s` is continuous on the part of `univ ×ˢ s` mapped into the chart. -/
theorem continuousOn_fderivWithin_extChartAt_comp {Φ : P × E₂ → M} {s : Set E₂}
    (hs : UniqueDiffOn ℝ s) (hΦ : ContMDiffOn 𝓘(ℝ, P × E₂) I ∞ Φ (univ ×ˢ s)) (y : M) :
    ContinuousOn (fderivWithin ℝ (extChartAt I y ∘ Φ) (univ ×ˢ s))
      (univ ×ˢ s ∩ Φ ⁻¹' (extChartAt I y).source) := by
  obtain ⟨O, hO, hOeq, hg⟩ := exists_isOpen_contDiffOn_extChartAt_comp hΦ y
  rw [hOeq]
  have hu : UniqueDiffOn ℝ ((univ : Set P) ×ˢ s ∩ O) := (uniqueDiffOn_univ.prod hs).inter hO
  refine (hg.continuousOn_fderivWithin hu (by simp)).congr fun x hx => ?_
  exact (fderivWithin_inter (hO.mem_nhds hx.2)).symm

/-- Near a point where the differential within `s` of the slice is injective, the differentials
within `s` of the slices of a map of `P × E₂` smooth on `univ ×ˢ s` are injective. -/
theorem eventually_injective_mfderivWithin_slice_prod [FiniteDimensional ℝ E₂]
    {Φ : P × E₂ → M} {s : Set E₂} (hs : UniqueDiffOn ℝ s)
    (hΦ : ContMDiffOn 𝓘(ℝ, P × E₂) I ∞ Φ (univ ×ˢ s)) {x₀ : P × E₂}
    (hx₀ : x₀ ∈ (univ : Set P) ×ˢ s)
    (hinj : Function.Injective (mfderivWithin 𝓘(ℝ, E₂) I (fun q : E₂ => Φ (x₀.1, q)) s x₀.2)) :
    ∀ᶠ x in 𝓝[univ ×ˢ s] x₀,
      Function.Injective (mfderivWithin 𝓘(ℝ, E₂) I (fun q : E₂ => Φ (x.1, q)) s x.2) := by
  set y : M := Φ x₀ with hy
  set W : Set (P × E₂) := univ ×ˢ s ∩ Φ ⁻¹' (extChartAt I y).source with hWdef
  have hx₀W : x₀ ∈ W := ⟨hx₀, mem_extChartAt_source (I := I) y⟩
  have hcont : ContinuousOn (fun x : P × E₂ =>
      (fderivWithin ℝ (extChartAt I y ∘ Φ) (univ ×ˢ s) x).comp
        (ContinuousLinearMap.inr ℝ P E₂)) W :=
    (continuousOn_fderivWithin_extChartAt_comp hs hΦ y).clm_comp continuousOn_const
  have hWnhds : W ∈ 𝓝[univ ×ˢ s] x₀ := by
    obtain ⟨O, hO, hOeq, -⟩ := exists_isOpen_contDiffOn_extChartAt_comp hΦ y
    have hx₀O : x₀ ∈ (univ : Set P) ×ˢ s ∩ O := hOeq ▸ hx₀W
    rw [hWdef, hOeq]
    exact inter_mem_nhdsWithin _ (hO.mem_nhds hx₀O.2)
  have hmem : (fderivWithin ℝ (extChartAt I y ∘ Φ) (univ ×ˢ s) x₀).comp
      (ContinuousLinearMap.inr ℝ P E₂) ∈ {L : E₂ →L[ℝ] E | Function.Injective L} := by
    rw [mem_ofPred_eq, ← fderivWithin_extChartAt_comp_slice_prod hs hΦ y hx₀ hx₀W.2]
    exact (injective_mfderivWithin_iff_fderivWithin_extChartAt_comp hs
      (contMDiffOn_slice_prod hΦ x₀.1) y hx₀.2 hx₀W.2).1 hinj
  have hev := ((hcont x₀ hx₀W).eventually
    (ContinuousLinearMap.isOpen_injective.mem_nhds hmem)).filter_mono
      (nhdsWithin_le_of_mem hWnhds)
  filter_upwards [hev, hWnhds] with x hx hxW
  rw [← fderivWithin_extChartAt_comp_slice_prod hs hΦ y hxW.1 hxW.2] at hx
  exact (injective_mfderivWithin_iff_fderivWithin_extChartAt_comp hs
    (contMDiffOn_slice_prod hΦ x.1) y hxW.1.2 hxW.2).2 hx

/-- Near a point where the differential within the convex set `s` of the slice is injective, a
map of `P × E₂` smooth on `univ ×ˢ s` is injective on each slice: the map `x ↦ (x.1, Φ x)` is
injective on the part in `univ ×ˢ s` of a neighbourhood. -/
theorem exists_nhds_injOn_prodMk_of_injective_mfderivWithin_slice_prod [FiniteDimensional ℝ P]
    [FiniteDimensional ℝ E₂] {Φ : P × E₂ → M} {s : Set E₂} (hs : UniqueDiffOn ℝ s)
    (hconv : Convex ℝ s) (hΦ : ContMDiffOn 𝓘(ℝ, P × E₂) I ∞ Φ (univ ×ˢ s)) {x₀ : P × E₂}
    (hx₀ : x₀ ∈ (univ : Set P) ×ˢ s)
    (hinj : Function.Injective (mfderivWithin 𝓘(ℝ, E₂) I (fun q : E₂ => Φ (x₀.1, q)) s x₀.2)) :
    ∃ U ∈ 𝓝 x₀, InjOn (fun x : P × E₂ => (x.1, Φ x)) (U ∩ univ ×ˢ s) := by
  set y : M := Φ x₀ with hy
  obtain ⟨O, hO, hOeq, hg⟩ := exists_isOpen_contDiffOn_extChartAt_comp hΦ y
  have hx₀y : Φ x₀ ∈ (extChartAt I y).source := mem_extChartAt_source (I := I) y
  have hx₀O : x₀ ∈ (univ : Set P) ×ˢ s ∩ O := hOeq ▸ ⟨hx₀, hx₀y⟩
  set g : P × E₂ → E := extChartAt I y ∘ Φ with hgdef
  set D' : P × E₂ → (P × E₂ →L[ℝ] P × E) := fun x =>
    (ContinuousLinearMap.fst ℝ P E₂).prod (fderivWithin ℝ g (univ ×ˢ s) x) with hD'
  have hG : ∀ x ∈ (univ : Set P) ×ˢ s ∩ O,
      HasFDerivWithinAt (fun x : P × E₂ => (x.1, g x)) (D' x) (univ ×ˢ s) x := by
    intro x hx
    have hgd : DifferentiableWithinAt ℝ g (univ ×ˢ s) x :=
      ((hg x hx).differentiableWithinAt (by simp)).mono_of_mem_nhdsWithin
        (inter_mem_nhdsWithin _ (hO.mem_nhds hx.2))
    exact hasFDerivWithinAt_fst.prodMk hgd.hasFDerivWithinAt
  have hD'cont : ContinuousOn D' ((univ : Set P) ×ˢ s ∩ O) := by
    have h1 := continuousOn_fderivWithin_extChartAt_comp hs hΦ y
    rw [hOeq] at h1
    exact (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp_continuousOn
      (continuousOn_const.prodMk h1)
  have hslice : Function.Injective
      ((fderivWithin ℝ g (univ ×ˢ s) x₀).comp (ContinuousLinearMap.inr ℝ P E₂)) := by
    rw [← fderivWithin_extChartAt_comp_slice_prod hs hΦ y hx₀ hx₀y]
    exact (injective_mfderivWithin_iff_fderivWithin_extChartAt_comp hs
      (contMDiffOn_slice_prod hΦ x₀.1) y hx₀.2 hx₀y).1 hinj
  have hDinj : Function.Injective (D' x₀) := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨du, dq⟩ hw
    simp only [hD', ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
      Prod.mk_eq_zero] at hw
    obtain ⟨hdu, hw2⟩ := hw
    subst hdu
    have h0 : (fderivWithin ℝ g (univ ×ˢ s) x₀).comp (ContinuousLinearMap.inr ℝ P E₂) dq = 0 := by
      simpa using hw2
    have hdq : dq = 0 := by
      apply hslice
      rw [h0, map_zero]
    rw [hdq]
    rfl
  obtain ⟨K, hK0, hK⟩ := (D' x₀ : P × E₂ →ₗ[ℝ] P × E).exists_antilipschitzWith
    (LinearMap.ker_eq_bot.2 hDinj)
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK0
  obtain ⟨r₁, hr₁, hr₁O⟩ := Metric.isOpen_iff.1 hO x₀ hx₀O.2
  obtain ⟨r₂, hr₂, hr₂c⟩ := Metric.continuousWithinAt_iff.1 (hD'cont x₀ hx₀O) ((K : ℝ)⁻¹ / 2)
    (by positivity)
  refine ⟨Metric.ball x₀ (min r₁ r₂), Metric.ball_mem_nhds _ (lt_min hr₁ hr₂), ?_⟩
  set T : Set (P × E₂) := Metric.ball x₀ (min r₁ r₂) ∩ univ ×ˢ s with hT
  have hTconv : Convex ℝ T := (convex_ball _ _).inter (convex_univ.prod hconv)
  have hTsub : T ⊆ (univ : Set P) ×ˢ s ∩ O := fun x hx =>
    ⟨hx.2, hr₁O (Metric.ball_subset_ball (min_le_left _ _) hx.1)⟩
  have hF : ∀ x ∈ T, HasFDerivWithinAt (fun x : P × E₂ => (x.1, g x) - D' x₀ x)
      (D' x - D' x₀) T x := fun x hx =>
    ((hG x (hTsub hx)).mono inter_subset_right).sub (D' x₀).hasFDerivWithinAt
  have hbound : ∀ x ∈ T, ‖D' x - D' x₀‖ ≤ (K : ℝ)⁻¹ / 2 := fun x hx => by
    have h1 := hr₂c (hTsub hx) (Metric.ball_subset_ball (min_le_right _ _) hx.1)
    rw [dist_eq_norm] at h1
    exact h1.le
  intro a ha b hb hab
  simp only [Prod.mk.injEq] at hab
  have hGab : (a.1, g a) = (b.1, g b) := by
    rw [hab.1, hgdef, Function.comp_apply, Function.comp_apply, hab.2]
  have h1 := hTconv.norm_image_sub_le_of_norm_hasFDerivWithin_le hF hbound ha hb
  simp only [hGab] at h1
  have h2 : ‖b - a‖ ≤ K * ‖D' x₀ (b - a)‖ := by
    have := hK.le_mul_dist b a
    simpa [dist_eq_norm, ← map_sub] using this
  have h3 : ‖D' x₀ (b - a)‖ ≤ (K : ℝ)⁻¹ / 2 * ‖b - a‖ := by
    have h4 : (b.1, g b) - D' x₀ b - ((b.1, g b) - D' x₀ a) = -(D' x₀ (b - a)) := by
      rw [map_sub]
      abel
    rw [h4, norm_neg] at h1
    exact h1
  have h5 : ‖b - a‖ ≤ ‖b - a‖ / 2 := by
    calc ‖b - a‖ ≤ K * ‖D' x₀ (b - a)‖ := h2
      _ ≤ K * ((K : ℝ)⁻¹ / 2 * ‖b - a‖) := mul_le_mul_of_nonneg_left h3 hKpos.le
      _ = ‖b - a‖ / 2 := by field_simp
  have h6 : ‖b - a‖ = 0 := by
    have := norm_nonneg (b - a)
    linarith
  exact (sub_eq_zero.1 (norm_eq_zero.1 h6)).symm

/-! ### The strip -/

/-- The strip `[0, 1] × ℝ` has unique differentials. -/
theorem uniqueDiffOn_strip : UniqueDiffOn ℝ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :=
  (uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ

/-- The strip `[0, 1] × ℝ` is convex. -/
theorem convex_strip : Convex ℝ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :=
  (convex_Icc 0 1).prod convex_univ

end Skein.KRel
