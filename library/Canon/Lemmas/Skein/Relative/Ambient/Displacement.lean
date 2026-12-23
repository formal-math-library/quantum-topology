/-
Isotopy extension up to the boundary of a manifold, from local displacements.
-/
import Canon.Lemmas.Skein.Relative.Ambient.Implant
import Canon.Lemmas.Analysis.Seeley.LocalExtension
import Mathlib.Geometry.Manifold.BumpFunction

/-!
# Isotopy extension up to the boundary

Let `G u`, `u ∈ [0, 1]`, be a moving family of maps of a compact set of parameters into a manifold
with boundary.  Suppose that near each point of each time the motion is the restriction of small
displacements of the ambient space which vanish on the boundary: in the chart at the point,
`G (u₀ + w) x` is `y + d (w, y)` for `y = G u₀ x`, where `d` is smooth on an open set of the model
vector space and vanishes for `w = 0` and on the boundary of the half-space.  Then an ambient
isotopy which fixes every point of the boundary carries `G 0` to `G 1`.

The set is moved inside one chart at a time.  The times reached by the points are smooth functions
on the manifold; in a chart they are extended across the boundary by Seeley's theorem, and the
displacements with these times, added to the identity, are diffeomorphisms for small times.

## Main definitions

* `Skein.HasDisplacementAt n A G u₀ p₀`: the hypothesis at the time `u₀` and the point `p₀`.

## Main results

* `Skein.isotopyCarriesFixing_of_displacement`: the isotopy extension theorem.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace Skein

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]

/-- A smooth function on a manifold with boundary, read in a chart, agrees on a compact part of
the half-space with a smooth function on the whole vector space. -/
theorem exists_contDiff_eqOn_chart [IsManifold (𝓡∂ n) ∞ M] (p₀ : M)
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC : IsCompact C)
    (hCt : C ∩ range (𝓡∂ n) ⊆ (extChartAt (𝓡∂ n) p₀).target) {T : M → ℝ}
    (hT : ContMDiff (𝓡∂ n) 𝓘(ℝ, ℝ) ∞ T) :
    ∃ F : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ F ∧
      ∀ y ∈ C ∩ range (𝓡∂ n), F y = T ((extChartAt (𝓡∂ n) p₀).symm y) := by
  obtain ⟨F, hF, hFT⟩ := SeeleyExtension.exists_contMDiff_eqOn_of_local
    (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (C := C ∩ range (𝓡∂ n))
    (f := fun y => T ((extChartAt (𝓡∂ n) p₀).symm y)) (hC.isClosed.inter (𝓡∂ n).isClosed_range)
    fun y hy => by
      obtain ⟨U, hU, hyU, hUt⟩ := mem_nhdsWithin.1
        (extChartAt_target_mem_nhdsWithin_of_mem (I := 𝓡∂ n) (hCt hy))
      have h1 : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, ℝ) ∞
          (fun y => T ((extChartAt (𝓡∂ n) p₀).symm y)) (extChartAt (𝓡∂ n) p₀).target :=
        hT.comp_contMDiffOn (contMDiffOn_extChartAt_symm p₀)
      rw [contMDiffOn_iff_contDiffOn] at h1
      rw [range_modelWithCornersEuclideanHalfSpace] at hUt
      obtain ⟨g, O, hO, hyO, hg, hgf⟩ := SeeleyExtension.exists_contDiffOn_extension_halfSpace_nhds
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin n)) (e := EuclideanSpace.single 0 1) (a := 0)
        (by simp) (h1.mono hUt) (hU.mem_nhds hyU)
      refine ⟨O, hO.mem_nhds hyO, g, contMDiffOn_iff_contDiffOn.2 hg, fun z hz => hgf z hz.1 ?_⟩
      have := hz.2.2
      rwa [range_modelWithCornersEuclideanHalfSpace] at this
  exact ⟨F, hF.contDiff, hFT⟩

variable {α : Type*}

variable (n) in
/-- Near the point `p₀` the motion of the family `G` after the time `u₀` is given by *displacements
of the ambient space which vanish on the boundary*: a map `d` which is smooth for the times
`|w| < ε` and the points of an open set `O` of the model vector space around the chart reading of
`p₀`, which vanishes for `w = 0` and on the hyperplane `y 0 = 0`, such that in the chart at `p₀`
the point `G (u₀ + w) x` is `y + d (w, y)` whenever `y ∈ O` is the reading of `G u₀ x`. -/
def HasDisplacementAt (A : Set α) (G : ℝ → α → M) (u₀ : ℝ) (p₀ : M) : Prop :=
  ∃ (d : ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (O : Set (EuclideanSpace ℝ (Fin n))) (ε : ℝ), 0 < ε ∧ IsOpen O ∧
    extChartAt (𝓡∂ n) p₀ p₀ ∈ O ∧ ContDiffOn ℝ ∞ d (Ioo (-ε) ε ×ˢ O) ∧
    (∀ y ∈ O, d (0, y) = 0) ∧ (∀ w ∈ Ioo (-ε) ε, ∀ y ∈ O, y 0 = 0 → d (w, y) = 0) ∧
    ∀ x ∈ A, G u₀ x ∈ (extChartAt (𝓡∂ n) p₀).source → extChartAt (𝓡∂ n) p₀ (G u₀ x) ∈ O →
      ∀ w ∈ Ioo (-ε) ε, u₀ + w ∈ Icc (0 : ℝ) 1 →
        G (u₀ + w) x ∈ (extChartAt (𝓡∂ n) p₀).source ∧
        extChartAt (𝓡∂ n) p₀ (G (u₀ + w) x) =
          extChartAt (𝓡∂ n) p₀ (G u₀ x) + d (w, extChartAt (𝓡∂ n) p₀ (G u₀ x))

/-- The displacements may be taken to be smooth on the whole vector space and to vanish outside a
ball whose part in the half-space lies in the chart. -/
theorem HasDisplacementAt.exists_global {A : Set α} {G : ℝ → α → M} {u₀ : ℝ} {p₀ : M}
    (h : HasDisplacementAt n A G u₀ p₀) :
    ∃ (D : ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (r ε : ℝ), 0 < r ∧ 0 < ε ∧
      ContDiff ℝ ∞ D ∧ (∀ y, D (0, y) = 0) ∧ (∀ w y, y 0 = 0 → D (w, y) = 0) ∧
      (∀ w, ∀ y ∉ closedBall (extChartAt (𝓡∂ n) p₀ p₀) (3 * r), D (w, y) = 0) ∧
      closedBall (extChartAt (𝓡∂ n) p₀ p₀) (4 * r) ∩ range (𝓡∂ n) ⊆
        (extChartAt (𝓡∂ n) p₀).target ∧
      ∀ x ∈ A, G u₀ x ∈ (extChartAt (𝓡∂ n) p₀).source →
        extChartAt (𝓡∂ n) p₀ (G u₀ x) ∈ ball (extChartAt (𝓡∂ n) p₀ p₀) (2 * r) →
        ∀ w, |w| < ε → u₀ + w ∈ Icc (0 : ℝ) 1 → G (u₀ + w) x ∈ (extChartAt (𝓡∂ n) p₀).source ∧
          extChartAt (𝓡∂ n) p₀ (G (u₀ + w) x) =
            extChartAt (𝓡∂ n) p₀ (G u₀ x) + D (w, extChartAt (𝓡∂ n) p₀ (G u₀ x)) := by
  obtain ⟨d, O, ε, hε, hO, hp, hd, hd0, hdb, hdG⟩ := h
  set κ := extChartAt (𝓡∂ n) p₀ with hκ
  obtain ⟨U, hU, hpU, hUt⟩ := mem_nhdsWithin.1 (extChartAt_target_mem_nhdsWithin (I := 𝓡∂ n) p₀)
  obtain ⟨r', hr', hball⟩ := nhds_basis_closedBall.mem_iff.1 ((hO.inter hU).mem_nhds ⟨hp, hpU⟩)
  obtain ⟨r, hr, e4⟩ : ∃ r : ℝ, 0 < r ∧ 4 * r = r' := ⟨r' / 4, by positivity, by ring⟩
  let β : ContDiffBump (κ p₀) := ⟨2 * r, 3 * r, by positivity, by linarith⟩
  let b : ContDiffBump (0 : ℝ) := ⟨ε / 3, ε / 2, by positivity, by linarith⟩
  have hω : ∀ w, b w * w ∈ Ioo (-ε) ε := fun w => by
    rw [mem_Ioo, ← abs_lt]
    by_cases hw : |w| < ε / 2
    · rw [abs_mul, abs_of_nonneg b.nonneg]
      calc b w * |w| ≤ 1 * |w| := mul_le_mul_of_nonneg_right b.le_one (abs_nonneg _)
        _ < ε := by linarith
    · rw [b.zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; exact not_lt.1 hw), zero_mul, abs_zero]
      exact hε
  have hβ0 : ∀ y ∉ ball (κ p₀) (3 * r), β y = 0 := fun y hy => β.zero_of_le_dist (by
    rw [mem_ball, not_lt] at hy
    exact hy)
  refine ⟨fun q => β q.2 • d (b q.1 * q.1, q.2), r, ε / 3, hr, by positivity, ?_, fun y => ?_,
    fun w y hy => ?_, fun w y hy => ?_, ?_, fun x hx hxs hxb w hw hwI => ?_⟩
  · refine contDiff_iff_contDiffAt.2 fun q => ?_
    by_cases hq : q.2 ∈ O
    · refine (β.contDiff.comp contDiff_snd).contDiffAt.smul ?_
      have h1 : ContDiffAt ℝ ∞ d (b q.1 * q.1, q.2) :=
        hd.contDiffAt ((isOpen_Ioo.prod hO).mem_nhds ⟨hω _, hq⟩)
      exact h1.comp q (((b.contDiff.comp contDiff_fst).mul contDiff_fst).prodMk
        contDiff_snd).contDiffAt
    · have hq' : q.2 ∈ (closedBall (κ p₀) (3 * r))ᶜ := fun hc => hq (hball (by
        rw [← e4]
        exact closedBall_subset_closedBall (by linarith) hc)).1
      refine (contDiffAt_const (c := (0 : EuclideanSpace ℝ (Fin n)))).congr_of_eventuallyEq ?_
      filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
        (isClosed_closedBall.isOpen_compl.mem_nhds hq')] with z hz
      rw [hβ0 z.2 fun hc => hz (ball_subset_closedBall hc), zero_smul]
  · by_cases hy : y ∈ O
    · simp only [mul_zero, hd0 y hy, smul_zero]
    · simp only [hβ0 y fun hc => hy (hball (by
        rw [← e4]
        exact closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hc))).1, zero_smul]
  · by_cases hyO : y ∈ O
    · simp only [hdb _ (hω w) y hyO hy, smul_zero]
    · simp only [hβ0 y fun hc => hyO (hball (by
        rw [← e4]
        exact closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hc))).1, zero_smul]
  · simp only [hβ0 y fun hc => hy (ball_subset_closedBall hc), zero_smul]
  · rintro y ⟨hy, hyr⟩
    exact hUt ⟨(hball (by rwa [← e4])).2, hyr⟩
  · have hw' : b w = 1 := b.one_of_mem_closedBall (by
      rw [mem_closedBall, Real.dist_eq, sub_zero]
      exact hw.le)
    have hxO : κ (G u₀ x) ∈ O := (hball (by
      rw [← e4]
      exact closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hxb))).1
    have hβ1 : β (κ (G u₀ x)) = 1 := β.one_of_mem_closedBall (ball_subset_closedBall hxb)
    have := hdG x hx hxs hxO w (abs_lt.1 (by linarith)) hwI
    simpa only [hw', hβ1, one_mul, one_smul] using this

variable [T2Space M] [IsManifold (𝓡∂ n) ∞ M]

/-- **One chart step.**  If near `p₀` the motion is given by displacements, there is a bump function
`ρ` at `p₀` such that for every smooth time function `T` with values in `[0, 1]` and all small `v`
the points at the times `u₀ + v * T` are carried to the points at the times
`u₀ + v * (T + ρ * (1 - T))` by an isotopy which fixes the boundary. -/
theorem HasDisplacementAt.exists_bump [TopologicalSpace α] {A : Set α} (hA : IsCompact A)
    {G : ℝ → α → M} (hGc : ContinuousOn (fun z : ℝ × α => G z.1 z.2) (univ ×ˢ A)) {u₀ : ℝ}
    (hu₀ : u₀ ∈ Icc (0 : ℝ) 1) {p₀ : M} (h : HasDisplacementAt n A G u₀ p₀) :
    ∃ ρ : M → ℝ, ContMDiff (𝓡∂ n) 𝓘(ℝ, ℝ) ∞ ρ ∧ (∀ x, ρ x ∈ Icc (0 : ℝ) 1) ∧
      (∀ᶠ x in 𝓝 p₀, ρ x = 1) ∧
      ∀ T : M → ℝ, ContMDiff (𝓡∂ n) 𝓘(ℝ, ℝ) ∞ T → (∀ x, T x ∈ Icc (0 : ℝ) 1) →
        ∀ᶠ v in 𝓝 (0 : ℝ), u₀ + v ∈ Icc (0 : ℝ) 1 →
          IsotopyCarriesFixing (𝓡∂ n) ((𝓡∂ n).boundary M) A
            (fun x => G (u₀ + v * T (G u₀ x)) x)
            (fun x => G (u₀ + v * (T (G u₀ x) + ρ (G u₀ x) * (1 - T (G u₀ x)))) x) := by
  obtain ⟨D, r, ε, hr, hε, hD, hD0, hDb, hDC, hball, hDG⟩ := h.exists_global
  set κ := extChartAt (𝓡∂ n) p₀ with hκ
  let ρ : SmoothBumpFunction (𝓡∂ n) p₀ := ⟨⟨r / 2, r, by positivity, by linarith⟩, fun y hy =>
    hball ⟨closedBall_subset_closedBall (by linarith) hy.1, hy.2⟩⟩
  have hρs : ∀ x ∈ κ.source, ρ x = ρ.toContDiffBump (κ x) := fun x hx =>
    ρ.eqOn_source (by rwa [hκ, extChartAt_source] at hx)
  have hρn : ∀ x ∉ κ.source, ρ x = 0 := fun x hx => by
    by_contra hne
    refine hx ?_
    rw [hκ, extChartAt_source]
    exact ρ.support_subset_source hne
  refine ⟨ρ, ρ.contMDiff, fun x => ρ.mem_Icc, ρ.eventuallyEq_one, fun T hT hT01 => ?_⟩
  -- the time functions in the chart
  obtain ⟨F, hF, hFT⟩ :=
    exists_contDiff_eqOn_chart p₀ (isCompact_closedBall (κ p₀) (4 * r)) hball hT
  let F₂ : EuclideanSpace ℝ (Fin n) → ℝ := fun y => F y + ρ.toContDiffBump y * (1 - F y)
  have hF₂ : ContDiff ℝ ∞ F₂ := hF.add (ρ.toContDiffBump.contDiff.mul (contDiff_const.sub hF))
  -- the two perturbations of the identity
  have hpert : ∀ {f : EuclideanSpace ℝ (Fin n) → ℝ}, ContDiff ℝ ∞ f →
      ∃ δ > (0 : ℝ), ∀ σ : ℝ → ℝ, ContDiff ℝ ∞ σ → σ 0 = 0 → (∀ t, ‖σ t‖ < δ) →
        Manifold.IsSupportedFamily (ball (κ p₀) (4 * r)) fun t y => y + D (σ t * f y, y) :=
    fun {f} hf => by
      refine Manifold.exists_forall_isSupportedFamily_add (P := ℝ) (G := fun q y => D (q * f y, y))
        (hD.comp ((contDiff_fst.mul (hf.comp contDiff_snd)).prodMk contDiff_snd))
        (fun y => by simp only [zero_mul, hD0]) (isCompact_closedBall (κ p₀) (3 * r))
        (closedBall_subset_ball (by linarith)) fun q y hy => hDC _ y hy
  obtain ⟨δ₁, hδ₁, h₁⟩ := hpert hF
  obtain ⟨δ₂, hδ₂, h₂⟩ := hpert hF₂
  -- the bump does not spread much
  have hc1 : ∀ᶠ v in 𝓝 (0 : ℝ), ∀ y ∈ closedBall (κ p₀) r, ‖D (v * F y, y)‖ < r / 2 := by
    refine (isCompact_closedBall (κ p₀) r).eventually_forall_of_forall_eventually fun y _ => ?_
    have hcont : Continuous fun z : ℝ × EuclideanSpace ℝ (Fin n) => ‖D (z.1 * F z.2, z.2)‖ :=
      (hD.continuous.comp ((continuous_fst.mul (hF.continuous.comp continuous_snd)).prodMk
        continuous_snd)).norm
    refine hcont.continuousAt.eventually (Iio_mem_nhds ?_)
    show ‖D (0 * F y, y)‖ < r / 2
    rw [zero_mul, hD0, norm_zero]
    positivity
  -- the parameters outside the window stay outside the support
  have hAc : CompactSpace A := isCompact_iff_compactSpace.1 hA
  have hGA : Continuous fun z : ℝ × A => G z.1 z.2 :=
    hGc.comp_continuous (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
      fun z => ⟨mem_univ _, z.2.2⟩
  have hopen : IsOpen (κ.source ∩ κ ⁻¹' ball (κ p₀) (2 * r)) :=
    (continuousOn_extChartAt p₀).isOpen_inter_preimage (isOpen_extChartAt_source p₀) isOpen_ball
  obtain ⟨Cfar, hCfardef⟩ : ∃ Cfar : Set A,
      Cfar = {x : A | G u₀ (x : α) ∉ κ.source ∩ κ ⁻¹' ball (κ p₀) (2 * r)} := ⟨_, rfl⟩
  have hCfar : IsCompact Cfar := by
    rw [hCfardef]
    exact (hopen.isClosed_compl.preimage
      (hGA.comp (continuous_const.prodMk continuous_id))).isCompact
  have hsub : closedBall (κ p₀) (3 / 2 * r) ∩ range (𝓡∂ n) ⊆ κ.target := fun y hy =>
    hball ⟨closedBall_subset_closedBall (by linarith) hy.1, hy.2⟩
  have hclosed : IsClosed (κ.symm '' (closedBall (κ p₀) (3 / 2 * r) ∩ range (𝓡∂ n))) :=
    (((isCompact_closedBall _ _).inter_right (𝓡∂ n).isClosed_range).image_of_continuousOn
      ((continuousOn_extChartAt_symm p₀).mono hsub)).isClosed
  have hc2 : ∀ᶠ v in 𝓝 (0 : ℝ), ∀ p ∈ Cfar ×ˢ Icc (0 : ℝ) 1,
      G (u₀ + v * p.2) p.1 ∉ κ.symm '' (closedBall (κ p₀) (3 / 2 * r) ∩ range (𝓡∂ n)) := by
    refine IsCompact.eventually_forall_of_forall_eventually (hCfar.prod isCompact_Icc) ?_
    rintro ⟨x, l⟩ ⟨hx, -⟩
    have hcont : Continuous fun z : ℝ × A × ℝ => G (u₀ + z.1 * z.2.2) z.2.1 :=
      hGA.comp ((continuous_const.add (continuous_fst.mul continuous_snd.snd)).prodMk
        continuous_snd.fst)
    refine hcont.continuousAt.eventually (hclosed.isOpen_compl.mem_nhds ?_)
    show G (u₀ + 0 * l) x ∉ _
    rw [zero_mul, add_zero]
    rw [hCfardef] at hx
    rintro ⟨y, hy, hyx⟩
    refine hx ?_
    rw [← hyx]
    refine ⟨κ.map_target (hsub hy), ?_⟩
    rw [mem_preimage, κ.right_inv (hsub hy)]
    exact closedBall_subset_ball (by linarith) hy.1
  have hsmall : ∀ {δ : ℝ}, 0 < δ → ∀ᶠ v in 𝓝 (0 : ℝ), |v| < δ := fun {δ} hδ => by
    filter_upwards [ball_mem_nhds (0 : ℝ) hδ] with v hv
    rwa [mem_ball, Real.dist_eq, sub_zero] at hv
  filter_upwards [hc1, hc2, hsmall hδ₁, hsmall hδ₂, hsmall hε] with v hv1 hv2 hvδ₁ hvδ₂ hvε huv
  -- convexity of the interval of times
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, u₀ + v * t ∈ Icc (0 : ℝ) 1 := by
    intro t ht
    have e : u₀ + v * t = (1 - t) * u₀ + t * (u₀ + v) := by ring
    rw [e]
    constructor
    · have h3 : 0 ≤ (1 - t) * u₀ := mul_nonneg (by linarith [ht.2]) hu₀.1
      have h4 : 0 ≤ t * (u₀ + v) := mul_nonneg ht.1 huv.1
      linarith
    · have h3 : (1 - t) * u₀ ≤ (1 - t) * 1 := mul_le_mul_of_nonneg_left hu₀.2 (by linarith [ht.2])
      have h4 : t * (u₀ + v) ≤ t * 1 := mul_le_mul_of_nonneg_left huv.2 ht.1
      linarith
  -- the two families
  let σ : ℝ → ℝ := fun t => v * Real.smoothTransition t
  have hσ : ContDiff ℝ ∞ σ := contDiff_const.mul Real.smoothTransition.contDiff
  have hσ0 : σ 0 = 0 := by simp [σ, Real.smoothTransition.zero]
  have hσ1 : σ 1 = v := by simp [σ, Real.smoothTransition.one]
  have hσv : ∀ t, ‖σ t‖ ≤ |v| := fun t => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg t)]
    exact mul_le_of_le_one_right (abs_nonneg v) (Real.smoothTransition.le_one t)
  have hS₁ := h₁ σ hσ hσ0 fun t => (hσv t).trans_lt hvδ₁
  have hS₂ := h₂ σ hσ hσ0 fun t => (hσv t).trans_lt hvδ₂
  obtain ⟨Θ', hΘ', hinv⟩ := hS₁.exists_inverse
  have hfr : ∀ {y : EuclideanSpace ℝ (Fin n)}, y ∈ frontier (range (𝓡∂ n)) → y 0 = 0 := by
    intro y hy
    rw [frontier_range_modelWithCornersEuclideanHalfSpace] at hy
    exact Eq.symm hy
  have hΘ'fix : ∀ t, ∀ y ∈ frontier (range (𝓡∂ n)), Θ' t y = y := fun t y hy => by
    have := (hinv t y).1
    simpa only [hDb _ y (hfr hy), add_zero] using this
  refine isotopyCarriesFixing_of_isSupportedFamily p₀ (hS₂.comp hΘ')
    (fun y hy => hball ⟨ball_subset_closedBall hy.1, hy.2⟩) (fun t y hy => ?_) fun x hx => ?_
  · simp only [hΘ'fix t y hy, hDb _ y (hfr hy), add_zero]
  · obtain ⟨l, hl⟩ : ∃ l, l = T (G u₀ x) := ⟨_, rfl⟩
    obtain ⟨l', hl'⟩ : ∃ l', l' = l + ρ (G u₀ x) * (1 - l) := ⟨_, rfl⟩
    have hl01 : l ∈ Icc (0 : ℝ) 1 := hl ▸ hT01 _
    have hl'01 : l' ∈ Icc (0 : ℝ) 1 := by
      rw [hl']
      have h0 := ρ.nonneg (x := G u₀ x)
      have h1 := ρ.le_one (x := G u₀ x)
      constructor
      · nlinarith [hl01.1, hl01.2]
      · nlinarith [hl01.1, hl01.2]
    simp only [← hl, ← hl']
    by_cases hxn : G u₀ x ∈ κ.source ∩ κ ⁻¹' ball (κ p₀) (2 * r)
    · -- inside the window
      have hvl : ∀ {l : ℝ}, l ∈ Icc (0 : ℝ) 1 → |v * l| < ε := fun {l} hl => by
        rw [abs_mul, abs_of_nonneg hl.1]
        exact (mul_le_of_le_one_right (abs_nonneg v) hl.2).trans_lt hvε
      have k1 := hDG x hx hxn.1 hxn.2 (v * l) (hvl hl01) (hmem l hl01)
      have k2 := hDG x hx hxn.1 hxn.2 (v * l') (hvl hl'01) (hmem l' hl'01)
      have hFx : F (κ (G u₀ x)) = l := by
        rw [hFT _ ⟨closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hxn.2),
          extChartAt_target_subset_range p₀ (κ.map_source hxn.1)⟩, κ.left_inv hxn.1, hl]
      have hF₂x : F₂ (κ (G u₀ x)) = l' := by
        simp only [F₂, hFx, ← hρs _ hxn.1, hl']
      refine ⟨fun _ => ?_, fun hn => absurd k1.1 hn⟩
      have e1 : Θ' 1 (κ (G (u₀ + v * l) x)) = κ (G u₀ x) := by
        rw [k1.2]
        have := (hinv 1 (κ (G u₀ x))).1
        simpa only [hσ1, hFx] using this
      rw [e1, hσ1, hF₂x, ← k2.2, κ.left_inv k2.1]
    · -- outside the window nothing moves
      have hρ0 : ρ (G u₀ x) = 0 := by
        by_cases hs : G u₀ x ∈ κ.source
        · rw [hρs _ hs]
          refine ρ.toContDiffBump.zero_of_le_dist ?_
          have h3 : ¬ dist (κ (G u₀ x)) (κ p₀) < 2 * r := fun hlt => hxn ⟨hs, hlt⟩
          show r ≤ _
          linarith [not_lt.1 h3]
        · exact hρn _ hs
      have ell : l' = l := by rw [hl', hρ0, zero_mul, add_zero]
      refine ⟨fun hs => ?_, fun _ => by rw [ell]⟩
      have hfar : G (u₀ + v * l) x ∉ κ.symm '' (closedBall (κ p₀) (3 / 2 * r) ∩ range (𝓡∂ n)) :=
        hv2 (⟨x, hx⟩, l) ⟨by rw [hCfardef]; exact hxn, hl01⟩
      set z := κ (G (u₀ + v * l) x) with hz
      have hzfar : z ∉ closedBall (κ p₀) (3 / 2 * r) := fun hc => hfar
        ⟨z, ⟨hc, extChartAt_target_subset_range p₀ (κ.map_source hs)⟩, κ.left_inv hs⟩
      -- the preimage lies outside the support of the bump
      have hy := (hinv 1 z).2
      set y := Θ' 1 z with hy'
      simp only [hσ1] at hy
      have hyr : y ∉ closedBall (κ p₀) r := fun hc => hzfar (by
        have h3 := hv1 y hc
        rw [mem_closedBall, dist_eq_norm] at hc ⊢
        have e3 : z - κ p₀ = (y - κ p₀) + D (v * F y, y) := by
          rw [← hy]
          abel
        rw [e3]
        exact (norm_add_le _ _).trans (by linarith))
      have hρy : ρ.toContDiffBump y = 0 := ρ.toContDiffBump.zero_of_le_dist (by
        rw [mem_closedBall, not_le] at hyr
        exact hyr.le)
      have hF₂y : F₂ y = F y := by simp only [F₂, hρy, zero_mul, add_zero]
      rw [hσ1, hF₂y, hy, hz, κ.left_inv hs, ell]

/-- **Isotopy extension near one time, from local displacements.**  Under the hypotheses of
`Skein.isotopyCarriesFixing_of_displacement` the map of a time `u₀ ∈ [0, 1]` is carried to the map
of every nearby time of `[0, 1]`. -/
theorem eventually_isotopyCarriesFixing_of_displacement [TopologicalSpace α] {A : Set α}
    (hA : IsCompact A) {G : ℝ → α → M}
    (hGc : ContinuousOn (fun z : ℝ × α => G z.1 z.2) (univ ×ˢ A)) {u₀ : ℝ}
    (hu₀ : u₀ ∈ Icc (0 : ℝ) 1) (hd : ∀ x ∈ A, HasDisplacementAt n A G u₀ (G u₀ x)) :
    ∀ᶠ v in 𝓝 (0 : ℝ), u₀ + v ∈ Icc (0 : ℝ) 1 →
      IsotopyCarriesFixing (𝓡∂ n) ((𝓡∂ n).boundary M) A (G u₀) (G (u₀ + v)) := by
  classical
  have hG0c : ContinuousOn (G u₀) A :=
    hGc.comp (continuous_const.prodMk continuous_id).continuousOn fun x hx => ⟨mem_univ _, hx⟩
  have key : ∀ c : A, ∃ ρ : M → ℝ, ContMDiff (𝓡∂ n) 𝓘(ℝ, ℝ) ∞ ρ ∧ (∀ x, ρ x ∈ Icc (0 : ℝ) 1) ∧
      (∀ᶠ x in 𝓝 (G u₀ c), ρ x = 1) ∧
      ∀ T : M → ℝ, ContMDiff (𝓡∂ n) 𝓘(ℝ, ℝ) ∞ T → (∀ x, T x ∈ Icc (0 : ℝ) 1) →
        ∀ᶠ v in 𝓝 (0 : ℝ), u₀ + v ∈ Icc (0 : ℝ) 1 →
          IsotopyCarriesFixing (𝓡∂ n) ((𝓡∂ n).boundary M) A
            (fun x => G (u₀ + v * T (G u₀ x)) x)
            (fun x => G (u₀ + v * (T (G u₀ x) + ρ (G u₀ x) * (1 - T (G u₀ x)))) x) :=
    fun c => (hd c c.2).exists_bump hA hGc hu₀
  choose ρ hρs hρ01 hρ1 hstep using key
  -- finitely many windows cover the set
  obtain ⟨t, ht⟩ := hA.elim_nhdsWithin_subcover' (fun c hc => G u₀ ⁻¹' {x | ρ ⟨c, hc⟩ x = 1})
    fun c hc => (hG0c c hc).eventually (hρ1 ⟨c, hc⟩)
  have step : ∀ s : Finset A, ∃ T : M → ℝ, ContMDiff (𝓡∂ n) 𝓘(ℝ, ℝ) ∞ T ∧
      (∀ x, T x ∈ Icc (0 : ℝ) 1) ∧ (∀ c ∈ s, ∀ x, ρ c x = 1 → T x = 1) ∧
      ∀ᶠ v in 𝓝 (0 : ℝ), u₀ + v ∈ Icc (0 : ℝ) 1 →
        IsotopyCarriesFixing (𝓡∂ n) ((𝓡∂ n).boundary M) A (G u₀)
          (fun x => G (u₀ + v * T (G u₀ x)) x) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨fun _ => 0, contMDiff_const, fun _ => ⟨le_rfl, zero_le_one⟩,
        fun c hc => absurd hc (Finset.notMem_empty c), Filter.Eventually.of_forall fun v _ => ?_⟩
      simp only [mul_zero, add_zero]
      exact IsotopyCarriesFixing.refl _ _ _
    | insert c s hcs ih =>
      obtain ⟨T, hT, hT01, hT1, hev⟩ := ih
      refine ⟨fun x => T x + ρ c x * (1 - T x), hT.add ((hρs c).mul (contMDiff_const.sub hT)),
        fun x => ?_, fun c' hc' x hx => ?_, ?_⟩
      · obtain ⟨a0, a1⟩ := hT01 x
        obtain ⟨b0, b1⟩ := hρ01 c x
        constructor
        · nlinarith
        · nlinarith
      · rcases Finset.mem_insert.1 hc' with rfl | hc'
        · simp only [hx]
          ring
        · simp only [hT1 c' hc' x hx]
          ring
      · filter_upwards [hev, hstep c T hT hT01] with v h1 h2 huv
        exact (h1 huv).trans (h2 huv)
  obtain ⟨T, -, -, hT1, hev⟩ := step t
  filter_upwards [hev] with v hv huv
  refine (hv huv).congr_right fun x hx => ?_
  obtain ⟨c, hct, hc⟩ := mem_iUnion₂.1 (ht hx)
  rw [hT1 c hct _ hc, mul_one]

/-- **Isotopy extension up to the boundary, from local displacements.**  Let `G u`, `u ∈ ℝ`, be a
family of maps of a compact set `A` of parameters into a Hausdorff manifold with boundary,
continuous in both variables.  If near every point `G u₀ x`, `u₀ ∈ [0, 1]`, `x ∈ A`, the motion is
given by displacements which vanish on the boundary, then `G 0` is carried to `G 1` on `A` by an
ambient isotopy which fixes every point of the boundary at all times. -/
theorem isotopyCarriesFixing_of_displacement [TopologicalSpace α] {A : Set α}
    (hA : IsCompact A) {G : ℝ → α → M}
    (hGc : ContinuousOn (fun z : ℝ × α => G z.1 z.2) (univ ×ˢ A))
    (hd : ∀ u₀ ∈ Icc (0 : ℝ) 1, ∀ x ∈ A, HasDisplacementAt n A G u₀ (G u₀ x)) :
    IsotopyCarriesFixing (𝓡∂ n) ((𝓡∂ n).boundary M) A (G 0) (G 1) := by
  refine isPreconnected_Icc.induction₂' (s := Icc (0 : ℝ) 1)
    (fun u u' => IsotopyCarriesFixing (𝓡∂ n) ((𝓡∂ n).boundary M) A (G u) (G u'))
    (fun u₀ hu₀ => ?_) (fun _ _ _ _ _ _ h h' => h.trans h') ⟨le_rfl, zero_le_one⟩
    ⟨zero_le_one, le_rfl⟩
  have h := eventually_isotopyCarriesFixing_of_displacement hA hGc hu₀ (hd u₀ hu₀)
  have ht : Tendsto (fun u : ℝ => u - u₀) (𝓝[Icc 0 1] u₀) (𝓝 0) := by
    have h1 : Tendsto (fun u : ℝ => u - u₀) (𝓝 u₀) (𝓝 (u₀ - u₀)) :=
      (continuous_id.sub continuous_const : Continuous fun u : ℝ => u - u₀).tendsto u₀
    rw [sub_self] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  filter_upwards [ht.eventually h, self_mem_nhdsWithin] with u hu huI
  rw [add_sub_cancel] at hu
  exact ⟨hu huI, (hu huI).symm⟩

end Skein
