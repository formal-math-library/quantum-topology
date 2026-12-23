/-
Lemmas on curves crossing once: locality, invariance, and the smooth criterion.
-/
import Canon.Surface.CrossOnce
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Data.Set.Card

/-!
# Lemmas on `Surface.CrossOnce`

* `Surface.CrossOnce.exists_chart_subset`: the chart of a crossing can be shrunk into any
  neighbourhood of the crossing point.
* `Surface.CrossOnce.symm`, `Surface.CrossOnce.image`, `Surface.CrossOnce.of_image`,
  `Surface.crossOnce_image_homeomorph`, `Surface.crossOnce_inter_open_iff`,
  `Surface.crossOnce_preimage_iff`: symmetry, invariance and locality.
* `Surface.crossOnce_of_transverse`: two `C¹` arcs of the plane with independent tangent
  vectors at their only common point cross once.
* `Surface.circleArc`: a chart of the circle about `1`, for examples on the torus.
-/

open Topology Metric Set

namespace Surface

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A radial map of the plane onto the open square of half-side `ε` about the origin: every
point is multiplied by a positive number. -/
noncomputable def planeShrink (ε : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  ε • (OpenPartialHomeomorph.univUnitBall : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)) p

/-- The radial map multiplies each point by an explicit positive factor. -/
theorem planeShrink_eq (ε : ℝ) (p : ℝ × ℝ) :
    planeShrink ε p = (ε * (√(1 + ‖p‖ ^ 2))⁻¹) • p := by
  simp [planeShrink, OpenPartialHomeomorph.univUnitBall_apply, smul_smul]

/-- The radial map is an open embedding of the plane into itself. -/
theorem isOpenEmbedding_planeShrink {ε : ℝ} (hε : 0 < ε) : IsOpenEmbedding (planeShrink ε) :=
  (Homeomorph.smulOfNeZero ε hε.ne').isOpenEmbedding.comp
    (OpenPartialHomeomorph.univUnitBall.isOpenEmbedding rfl)

/-- The radial map fixes the origin. -/
theorem planeShrink_zero (ε : ℝ) : planeShrink ε 0 = 0 := by
  simp [planeShrink_eq]

/-- The radial map takes its values in the open square of half-side `ε`. -/
theorem planeShrink_mem_ball {ε : ℝ} (hε : 0 < ε) (p : ℝ × ℝ) :
    planeShrink ε p ∈ ball (0 : ℝ × ℝ) ε := by
  have h : (OpenPartialHomeomorph.univUnitBall : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)) p ∈
      ball (0 : ℝ × ℝ) 1 :=
    OpenPartialHomeomorph.univUnitBall.map_source (mem_univ p)
  rw [mem_ball_zero_iff] at h ⊢
  rw [planeShrink, norm_smul, Real.norm_of_nonneg hε.le]
  nlinarith

/-- The radial map preserves the vertical axis and its complement. -/
theorem planeShrink_fst_eq_zero {ε : ℝ} (hε : 0 < ε) (p : ℝ × ℝ) :
    (planeShrink ε p).1 = 0 ↔ p.1 = 0 := by
  have hk : 0 < ε * (√(1 + ‖p‖ ^ 2))⁻¹ := by positivity
  rw [planeShrink_eq]
  simp [hk.ne']

/-- The radial map preserves the horizontal axis and its complement. -/
theorem planeShrink_snd_eq_zero {ε : ℝ} (hε : 0 < ε) (p : ℝ × ℝ) :
    (planeShrink ε p).2 = 0 ↔ p.2 = 0 := by
  have hk : 0 < ε * (√(1 + ‖p‖ ^ 2))⁻¹ := by positivity
  rw [planeShrink_eq]
  simp [hk.ne']

/-- The chart of a transversal crossing can be taken inside any open set that contains the
crossing point. -/
theorem CrossOnce.exists_chart_subset {a b : Set X} (h : CrossOnce a b) {U : Set X}
    (hU : IsOpen U) (hx : a ∩ b ⊆ U) :
    ∃ φ : ℝ × ℝ → X, IsOpenEmbedding φ ∧ a ∩ b = {φ (0, 0)} ∧
      φ ⁻¹' a = {p | p.2 = 0} ∧ φ ⁻¹' b = {p | p.1 = 0} ∧ range φ ⊆ U := by
  obtain ⟨φ, hφ, hab, ha, hb⟩ := h
  have h0 : φ (0, 0) ∈ U := hx (hab ▸ mem_singleton _)
  have hV : φ ⁻¹' U ∈ 𝓝 ((0, 0) : ℝ × ℝ) := (hU.preimage hφ.continuous).mem_nhds h0
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hV
  refine ⟨φ ∘ planeShrink ε, hφ.comp (isOpenEmbedding_planeShrink hε), ?_, ?_, ?_, ?_⟩
  · rw [hab]
    have : planeShrink ε (0, 0) = (0, 0) := planeShrink_zero ε
    simp [this]
  · ext p
    have : planeShrink ε p ∈ φ ⁻¹' a ↔ (planeShrink ε p).2 = 0 := by rw [ha]; rfl
    simpa [planeShrink_snd_eq_zero hε] using this
  · ext p
    have : planeShrink ε p ∈ φ ⁻¹' b ↔ (planeShrink ε p).1 = 0 := by rw [hb]; rfl
    simpa [planeShrink_fst_eq_zero hε] using this
  · rintro _ ⟨p, rfl⟩
    exact hball (planeShrink_mem_ball hε p)

/-- Crossing once is symmetric in the two curves. -/
theorem CrossOnce.symm {a b : Set X} (h : CrossOnce a b) : CrossOnce b a := by
  obtain ⟨φ, hφ, hab, ha, hb⟩ := h
  refine ⟨φ ∘ Prod.swap, hφ.comp (Homeomorph.prodComm ℝ ℝ).isOpenEmbedding, ?_, ?_, ?_⟩
  · rw [inter_comm, hab]
    rfl
  · rw [preimage_comp, hb]
    rfl
  · rw [preimage_comp, ha]
    rfl

/-- The image of a transversal crossing under an open embedding is a transversal crossing. -/
theorem CrossOnce.image {a b : Set Y} (h : CrossOnce a b) {ι : Y → X} (hι : IsOpenEmbedding ι) :
    CrossOnce (ι '' a) (ι '' b) := by
  obtain ⟨φ, hφ, hab, ha, hb⟩ := h
  refine ⟨ι ∘ φ, hι.comp hφ, ?_, ?_, ?_⟩
  · rw [← image_inter hι.injective, hab, image_singleton]
    rfl
  · rw [preimage_comp, preimage_image_eq _ hι.injective, ha]
  · rw [preimage_comp, preimage_image_eq _ hι.injective, hb]

/-- A transversal crossing of two images under an open embedding comes from a transversal
crossing in the source. -/
theorem CrossOnce.of_image {a b : Set Y} {ι : Y → X} (hι : IsOpenEmbedding ι)
    (h : CrossOnce (ι '' a) (ι '' b)) : CrossOnce a b := by
  obtain ⟨φ, hφ, hab, ha, hb, hU⟩ := h.exists_chart_subset hι.isOpen_range
    (inter_subset_left.trans (image_subset_range ι a))
  choose ψ hψ using fun p => hU (mem_range_self p)
  have hcomp : ι ∘ ψ = φ := funext hψ
  have hψo : IsOpenEmbedding ψ := (IsOpenEmbedding.of_comp_iff ψ hι).1 (hcomp ▸ hφ)
  refine ⟨ψ, hψo, ?_, ?_, ?_⟩
  · apply hι.injective.image_injective
    rw [image_inter hι.injective, hab, image_singleton, hψ]
  · rw [← ha, ← hcomp, preimage_comp, preimage_image_eq _ hι.injective]
  · rw [← hb, ← hcomp, preimage_comp, preimage_image_eq _ hι.injective]

/-- Crossing once is invariant under homeomorphisms. -/
theorem crossOnce_image_homeomorph (e : Y ≃ₜ X) {a b : Set Y} :
    CrossOnce (e '' a) (e '' b) ↔ CrossOnce a b :=
  ⟨CrossOnce.of_image e.isOpenEmbedding, fun h => h.image e.isOpenEmbedding⟩

/-- Crossing once is a local property: the parts of the two sets outside an open set containing
their common points play no role. -/
theorem crossOnce_inter_open_iff {a b U : Set X} (hU : IsOpen U) (hab : a ∩ b ⊆ U) :
    CrossOnce (a ∩ U) (b ∩ U) ↔ CrossOnce a b := by
  have hinter : (a ∩ U) ∩ (b ∩ U) = a ∩ b := by
    ext x
    constructor
    · rintro ⟨⟨ha, -⟩, hb, -⟩
      exact ⟨ha, hb⟩
    · intro hx
      exact ⟨⟨hx.1, hab hx⟩, hx.2, hab hx⟩
  constructor
  · intro h
    obtain ⟨φ, hφ, hx, ha, hb, hφU⟩ := h.exists_chart_subset hU (hinter ▸ hab)
    have hpre : φ ⁻¹' U = univ := eq_univ_of_forall fun p => hφU (mem_range_self p)
    refine ⟨φ, hφ, hinter ▸ hx, ?_, ?_⟩
    · rw [← ha, preimage_inter, hpre, inter_univ]
    · rw [← hb, preimage_inter, hpre, inter_univ]
  · intro h
    obtain ⟨φ, hφ, hx, ha, hb, hφU⟩ := h.exists_chart_subset hU hab
    have hpre : φ ⁻¹' U = univ := eq_univ_of_forall fun p => hφU (mem_range_self p)
    refine ⟨φ, hφ, hinter.symm ▸ hx, ?_, ?_⟩
    · rw [preimage_inter, hpre, inter_univ, ha]
    · rw [preimage_inter, hpre, inter_univ, hb]

/-- Crossing once can be tested in a chart: if the common points of `a` and `b` lie in the
range of an open embedding `χ`, then `a` and `b` cross once exactly when their preimages under
`χ` do. -/
theorem crossOnce_preimage_iff {a b : Set X} {χ : Y → X} (hχ : IsOpenEmbedding χ)
    (hab : a ∩ b ⊆ range χ) : CrossOnce (χ ⁻¹' a) (χ ⁻¹' b) ↔ CrossOnce a b := by
  rw [← crossOnce_inter_open_iff hχ.isOpen_range hab, ← image_preimage_eq_inter_range,
    ← image_preimage_eq_inter_range]
  exact ⟨fun h => h.image hχ, CrossOnce.of_image hχ⟩

/-- Two sets that cross once have exactly one common point. -/
theorem CrossOnce.encard_inter {a b : Set X} (h : CrossOnce a b) : (a ∩ b).encard = 1 := by
  obtain ⟨φ, -, hab, -, -⟩ := h
  rw [hab, encard_singleton]

/-- No set crosses itself once. -/
theorem not_crossOnce_self (a : Set X) : ¬ CrossOnce a a := by
  rintro ⟨φ, hφ, hab, ha, hb⟩
  have h1 : ((1, 0) : ℝ × ℝ) ∈ φ ⁻¹' a := by rw [ha]; rfl
  have h2 : ((1, 0) : ℝ × ℝ) ∈ φ ⁻¹' a := h1
  rw [hb] at h2
  exact one_ne_zero h2

/-- Disjoint sets do not cross once. -/
theorem not_crossOnce_of_disjoint {a b : Set X} (h : Disjoint a b) : ¬ CrossOnce a b := by
  intro hc
  have := hc.encard_inter
  rw [h.inter_eq, encard_empty] at this
  exact zero_ne_one this

/-- A continuous map of the plane whose second coordinate vanishes nowhere off the horizontal
axis keeps the sign of that coordinate on the open upper half plane. -/
theorem snd_pos_of_snd_ne_zero {φ : ℝ × ℝ → ℝ × ℝ} (hφ : Continuous φ)
    (hne : ∀ p : ℝ × ℝ, p.2 ≠ 0 → (φ p).2 ≠ 0) {p q : ℝ × ℝ} (hp : 0 < p.2) (hq : 0 < q.2)
    (hpos : 0 < (φ p).2) : 0 < (φ q).2 := by
  by_contra hcon
  have hq' : (φ q).2 ≤ 0 := not_lt.1 hcon
  let γ : ℝ → ℝ × ℝ := fun t => ((1 - t) * p.1 + t * q.1, (1 - t) * p.2 + t * q.2)
  have hγ : Continuous γ := by fun_prop
  have hg : ContinuousOn (fun t => (φ (γ t)).2) (Icc (0 : ℝ) 1) :=
    (continuous_snd.comp (hφ.comp hγ)).continuousOn
  have h0 : γ 0 = p := by simp [γ]
  have h1 : γ 1 = q := by simp [γ]
  have hmem : (0 : ℝ) ∈ Icc ((φ (γ 1)).2) ((φ (γ 0)).2) := by
    rw [h0, h1]
    exact ⟨hq', hpos.le⟩
  obtain ⟨t, ht, hzero⟩ := intermediate_value_Icc' (zero_le_one) hg hmem
  have hpos2 : 0 < (γ t).2 := by
    have : (γ t).2 = (1 - t) * p.2 + t * q.2 := rfl
    rw [this]
    rcases eq_or_lt_of_le ht.1 with h | h
    · subst h
      simpa using hp
    · have := mul_pos h hq
      have := mul_nonneg (sub_nonneg.2 ht.2) hp.le
      linarith
  exact hne (γ t) hpos2.ne' hzero

/-- The linear map `(s, t) ↦ s • u + t • v` of the plane, an isomorphism when `u` and `v` are
linearly independent. -/
noncomputable def planeFrame (u v : ℝ × ℝ) (h : u.1 * v.2 - u.2 * v.1 ≠ 0) :
    (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  ContinuousLinearEquiv.equivOfInverse
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight u + (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight v)
    ((u.1 * v.2 - u.2 * v.1)⁻¹ •
      ((v.2 • ContinuousLinearMap.fst ℝ ℝ ℝ - v.1 • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (u.1 • ContinuousLinearMap.snd ℝ ℝ ℝ - u.2 • ContinuousLinearMap.fst ℝ ℝ ℝ)))
    (by
      intro p
      ext
      · simp
        field_simp
        ring
      · simp
        field_simp
        ring)
    (by
      intro p
      ext
      · simp
        field_simp
        ring
      · simp
        field_simp
        ring)

/-- The value of the linear map attached to two independent vectors. -/
theorem planeFrame_apply (u v : ℝ × ℝ) (h : u.1 * v.2 - u.2 * v.1 ≠ 0) (p : ℝ × ℝ) :
    planeFrame u v h p = p.1 • u + p.2 • v := rfl

/-- The smooth criterion.  Let `a` and `b` be subsets of the plane with only the point `x` in
common.  Suppose that near `x` the set `a` is the image of arbitrarily short parameter intervals
under a curve `f` with `f 0 = x`, and `b` likewise under a curve `g` with `g 0 = x`, and that
`f` and `g` are strictly differentiable at `0` with linearly independent derivatives `u`, `v`.
Then `a` and `b` cross once. -/
theorem crossOnce_of_transverse {a b : Set (ℝ × ℝ)} {x : ℝ × ℝ} (hab : a ∩ b = {x})
    {f g : ℝ → ℝ × ℝ} {u v : ℝ × ℝ}
    (hf : HasStrictDerivAt f u 0) (hg : HasStrictDerivAt g v 0) (hf0 : f 0 = x) (hg0 : g 0 = x)
    (huv : u.1 * v.2 - u.2 * v.1 ≠ 0)
    (ha : ∀ ε > 0, ∀ᶠ y in 𝓝 x, y ∈ a ↔ y ∈ f '' Ioo (-ε) ε)
    (hb : ∀ ε > 0, ∀ᶠ y in 𝓝 x, y ∈ b ↔ y ∈ g '' Ioo (-ε) ε) : CrossOnce a b := by
  -- the map `(s, t) ↦ f s + g t - x` is a local homeomorphism at the origin
  set Φ : ℝ × ℝ → ℝ × ℝ := fun p => f p.1 + g p.2 - x with hΦ
  have hΦd : HasStrictFDerivAt Φ (planeFrame u v huv : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))
      ((0, 0) : ℝ × ℝ) := by
    have h1 : HasStrictFDerivAt (fun p : ℝ × ℝ => f p.1)
        ((ContinuousLinearMap.toSpanSingleton ℝ u).comp (ContinuousLinearMap.fst ℝ ℝ ℝ))
        ((0, 0) : ℝ × ℝ) :=
      HasStrictFDerivAt.comp (f := Prod.fst) ((0, 0) : ℝ × ℝ) hf hasStrictFDerivAt_fst
    have h2 : HasStrictFDerivAt (fun p : ℝ × ℝ => g p.2)
        ((ContinuousLinearMap.toSpanSingleton ℝ v).comp (ContinuousLinearMap.snd ℝ ℝ ℝ))
        ((0, 0) : ℝ × ℝ) :=
      HasStrictFDerivAt.comp (f := Prod.snd) ((0, 0) : ℝ × ℝ) hg hasStrictFDerivAt_snd
    have h3 := (h1.add h2).sub_const x
    have heq : ((ContinuousLinearMap.toSpanSingleton ℝ u).comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
        (ContinuousLinearMap.toSpanSingleton ℝ v).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)) =
        (planeFrame u v huv : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) := by
      ext <;> simp [planeFrame_apply]
    rw [← heq]
    exact h3
  set e := hΦd.toOpenPartialHomeomorph Φ with he
  have he_coe : (e : ℝ × ℝ → ℝ × ℝ) = Φ := hΦd.toOpenPartialHomeomorph_coe
  have h0src : ((0, 0) : ℝ × ℝ) ∈ e.source := hΦd.mem_toOpenPartialHomeomorph_source
  have hΦ0 : Φ (0, 0) = x := by simp [hΦ, hf0, hg0]
  -- a square inside the domain of injectivity
  obtain ⟨ε, hε, hεsrc⟩ := Metric.mem_nhds_iff.1 (e.open_source.mem_nhds h0src)
  -- a neighbourhood of `x` on which `a` and `b` are the two arcs
  have hW : ∀ᶠ y in 𝓝 x, (y ∈ a ↔ y ∈ f '' Ioo (-ε) ε) ∧ (y ∈ b ↔ y ∈ g '' Ioo (-ε) ε) :=
    (ha ε hε).and (hb ε hε)
  have hcont : ContinuousAt Φ (0, 0) := hΦd.continuousAt
  have hW' : ∀ᶠ p in 𝓝 ((0, 0) : ℝ × ℝ),
      (Φ p ∈ a ↔ Φ p ∈ f '' Ioo (-ε) ε) ∧ (Φ p ∈ b ↔ Φ p ∈ g '' Ioo (-ε) ε) := by
    have : Filter.Tendsto Φ (𝓝 ((0, 0) : ℝ × ℝ)) (𝓝 x) := hΦ0 ▸ hcont.tendsto
    exact this.eventually hW
  obtain ⟨δ', hδ', hδW⟩ := Metric.mem_nhds_iff.1 hW'
  set δ := min δ' ε with hδdef
  have hδ : 0 < δ := lt_min hδ' hε
  have hδε : ball ((0, 0) : ℝ × ℝ) δ ⊆ ball ((0, 0) : ℝ × ℝ) ε :=
    ball_subset_ball (min_le_right _ _)
  have hδδ' : ball ((0, 0) : ℝ × ℝ) δ ⊆ ball ((0, 0) : ℝ × ℝ) δ' :=
    ball_subset_ball (min_le_left _ _)
  have hsh : ∀ p, planeShrink δ p ∈ ball ((0, 0) : ℝ × ℝ) δ := planeShrink_mem_ball hδ
  have hinj : InjOn Φ (ball ((0, 0) : ℝ × ℝ) ε) := by
    rw [← he_coe]
    exact e.injOn.mono hεsrc
  have hmem : ∀ s : ℝ, s ∈ Ioo (-ε) ε → ((s, 0) : ℝ × ℝ) ∈ ball ((0, 0) : ℝ × ℝ) ε ∧
      ((0, s) : ℝ × ℝ) ∈ ball ((0, 0) : ℝ × ℝ) ε := by
    intro s hs
    have : |s| < ε := abs_lt.2 hs
    constructor <;> simp [Prod.dist_eq, this]
  refine ⟨Φ ∘ planeShrink δ, ?_, ?_, ?_, ?_⟩
  · -- open embedding
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_
    · refine continuous_iff_continuousAt.2 fun p => ?_
      have hp : planeShrink δ p ∈ e.source := hεsrc (hδε (hsh p))
      have : ContinuousAt e (planeShrink δ p) := e.continuousAt hp
      rw [he_coe] at this
      exact this.comp (isOpenEmbedding_planeShrink hδ).continuous.continuousAt
    · intro p q hpq
      exact (isOpenEmbedding_planeShrink hδ).injective
        (hinj (hδε (hsh p)) (hδε (hsh q)) hpq)
    · intro U hU
      have hU' : IsOpen (planeShrink δ '' U) := (isOpenEmbedding_planeShrink hδ).isOpenMap U hU
      have hsub : planeShrink δ '' U ⊆ e.source := by
        rintro _ ⟨p, -, rfl⟩
        exact hεsrc (hδε (hsh p))
      have := e.isOpen_image_of_subset_source hU' hsub
      rwa [he_coe, ← image_comp] at this
  · rw [hab, Function.comp_apply]
    have : planeShrink δ (0, 0) = (0, 0) := planeShrink_zero δ
    rw [this, hΦ0]
  · ext p
    have hq := hsh p
    obtain ⟨hqa, -⟩ := hδW (hδδ' hq)
    simp only [mem_preimage, Function.comp_apply, mem_ofPred_eq]
    rw [← planeShrink_snd_eq_zero hδ p, hqa]
    constructor
    · rintro ⟨s, hs, hs'⟩
      have h1 : Φ (s, 0) = f s := by simp [hΦ, hg0]
      have := hinj (hmem s hs).1 (hδε hq) (h1.trans hs')
      rw [← this]
    · intro h2
      have hq1 : (planeShrink δ p).1 ∈ Ioo (-ε) ε := by
        have := hδε hq
        rw [mem_ball, Prod.dist_eq] at this
        have h3 := (max_lt_iff.1 this).1
        rw [Real.dist_eq, sub_zero] at h3
        exact abs_lt.1 h3
      refine ⟨(planeShrink δ p).1, hq1, ?_⟩
      have : planeShrink δ p = ((planeShrink δ p).1, 0) := Prod.ext rfl h2
      rw [this]
      simp [hΦ, hg0]
  · ext p
    have hq := hsh p
    obtain ⟨-, hqb⟩ := hδW (hδδ' hq)
    simp only [mem_preimage, Function.comp_apply, mem_ofPred_eq]
    rw [← planeShrink_fst_eq_zero hδ p, hqb]
    constructor
    · rintro ⟨s, hs, hs'⟩
      have h1 : Φ (0, s) = g s := by simp [hΦ, hf0]
      have := hinj (hmem s hs).2 (hδε hq) (h1.trans hs')
      rw [← this]
    · intro h2
      have hq1 : (planeShrink δ p).2 ∈ Ioo (-ε) ε := by
        have := hδε hq
        rw [mem_ball, Prod.dist_eq] at this
        have h3 := (max_lt_iff.1 this).2
        rw [Real.dist_eq, sub_zero] at h3
        exact abs_lt.1 h3
      refine ⟨(planeShrink δ p).2, hq1, ?_⟩
      have : planeShrink δ p = (0, (planeShrink δ p).2) := Prod.ext h2 rfl
      rw [this]
      simp [hΦ, hf0]

/-- An open arc of the circle about `1`, parametrised by the real line with `0` sent to `1`. -/
noncomputable def circleArc (s : ℝ) : Circle :=
  Circle.exp ((OpenPartialHomeomorph.univUnitBall : OpenPartialHomeomorph ℝ ℝ) s)

/-- The parameter of the arc stays within one radian. -/
theorem abs_univUnitBall_lt_one (s : ℝ) :
    |(OpenPartialHomeomorph.univUnitBall : OpenPartialHomeomorph ℝ ℝ) s| < 1 := by
  have h : (OpenPartialHomeomorph.univUnitBall : OpenPartialHomeomorph ℝ ℝ) s ∈
      ball (0 : ℝ) 1 := OpenPartialHomeomorph.univUnitBall.map_source (mem_univ s)
  rwa [mem_ball_zero_iff, Real.norm_eq_abs] at h

/-- The arc is an open embedding of the line into the circle. -/
theorem isOpenEmbedding_circleArc : IsOpenEmbedding circleArc := by
  have hu : IsOpenEmbedding (OpenPartialHomeomorph.univUnitBall : OpenPartialHomeomorph ℝ ℝ) :=
    OpenPartialHomeomorph.univUnitBall.isOpenEmbedding rfl
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    (Circle.exp.continuous.comp hu.continuous) ?_
    (isLocalHomeomorph_circleExp.isOpenMap.comp hu.isOpenMap)
  intro s t hst
  apply hu.injective
  have hs := abs_univUnitBall_lt_one s
  have ht := abs_univUnitBall_lt_one t
  have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  refine Circle.exp_injOn_Icc (a := -1) (b := 1) (by linarith) ?_ ?_ hst
  · exact ⟨(abs_lt.1 hs).1.le, (abs_lt.1 hs).2.le⟩
  · exact ⟨(abs_lt.1 ht).1.le, (abs_lt.1 ht).2.le⟩

/-- The arc passes through `1` at parameter `0`. -/
theorem circleArc_zero : circleArc 0 = 1 := by
  simp [circleArc, OpenPartialHomeomorph.univUnitBall_apply_zero]

/-- The arc passes through `1` only at parameter `0`. -/
theorem circleArc_eq_one {s : ℝ} : circleArc s = 1 ↔ s = 0 := by
  constructor
  · intro h
    exact isOpenEmbedding_circleArc.injective (h.trans circleArc_zero.symm)
  · rintro rfl
    exact circleArc_zero

end Surface
