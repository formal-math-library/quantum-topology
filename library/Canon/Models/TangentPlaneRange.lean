import Canon.Geometry.Manifold.EmbeddedSubmanifold.Space
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

open Manifold Set
open scoped ContDiff

noncomputable section

namespace TangentPlaneRange

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The velocity at `0` of a smooth curve of `M` that stays in `W` lies in the range of the
differential of the inclusion `W → M` at the curve's point, when the inclusion is a smooth
embedding: the curve lifts to a smooth curve of `W`.
See more: none.

Catalogue: none; auxiliary to qt-def-prebord-n. -/
theorem tangentPlane_le_range_mfderiv [IsManifold I ∞ M] {d : ℕ} (W : Set M)
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) W] [IsManifold (𝓡 d) ∞ W]
    (hemb : IsSmoothEmbedding (𝓡 d) I ∞ (Subtype.val : W → M)) (w : W) :
    tangentPlane I W w ≤ LinearMap.range (mfderiv (𝓡 d) I (Subtype.val : W → M) w).toLinearMap := by
  rw [tangentPlane, Submodule.span_le]
  rintro v ⟨γ, hγ, h0, hW, rfl⟩
  let c : ℝ → W := fun t => ⟨γ t, hW t⟩
  have hcont : Continuous c := hemb.isEmbedding.continuous_iff.2 hγ.continuous
  have hc : ContMDiff 𝓘(ℝ) (𝓡 d) ∞ c :=
    (ContMDiff.iff_comp_isImmersion hemb.isImmersion).2 ⟨hcont, hγ⟩
  have hc0 : c 0 = w := Subtype.ext h0
  subst hc0
  have hval : MDifferentiableAt (𝓡 d) I (Subtype.val : W → M) (c 0) :=
    hemb.isImmersion.contMDiff.mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp (0 : ℝ) hval (hc.mdifferentiableAt (by simp))
  refine ⟨mfderiv 𝓘(ℝ) (𝓡 d) c 0 (1 : ℝ), ?_⟩
  change mfderiv (𝓡 d) I (Subtype.val : W → M) (c 0) (mfderiv 𝓘(ℝ) (𝓡 d) c 0 (1 : ℝ)) =
    mfderiv 𝓘(ℝ) I (Subtype.val ∘ c) 0 (1 : ℝ)
  rw [hcomp]
  rfl

/-- Every vector in the range of the differential of the inclusion `W → M` at `w` is in the
tangent plane of `W` at `w`: a bounded line `t ↦ e⁻¹ (e w + (δ arctan t) • u)` in a chart `e` of
`W` at `w` is a smooth curve of `M` in `W` with velocity `δ` times the image of `u`.
See more: none.

Catalogue: none; auxiliary to qt-def-prebord-n. -/
theorem range_mfderiv_le_tangentPlane [IsManifold I ∞ M] {d : ℕ} (W : Set M)
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) W] [IsManifold (𝓡 d) ∞ W]
    (hemb : IsSmoothEmbedding (𝓡 d) I ∞ (Subtype.val : W → M)) (w : W) :
    LinearMap.range (mfderiv (𝓡 d) I (Subtype.val : W → M) w).toLinearMap ≤
      tangentPlane I W w := by
  rintro v ⟨u₀, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : EuclideanSpace ℝ (Fin d), u = u₀ := ⟨u₀, rfl⟩
  subst hu
  set e := extChartAt (𝓡 d) w with he
  have hwt : e w ∈ e.target := mem_extChartAt_target w
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (isOpen_extChartAt_target w) (e w) hwt
  set δ : ℝ := r / (4 * (‖u‖ + 1)) with hδ
  have hu1 : 0 < ‖u‖ + 1 := by positivity
  have hδpos : 0 < δ := by positivity
  set g : ℝ → EuclideanSpace ℝ (Fin d) := fun t => e w + (δ * Real.arctan t) • u with hg
  have hgt : ∀ t, g t ∈ e.target := by
    intro t
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, hg]
    simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hδpos]
    have h1 : |Real.arctan t| < 2 := by
      rw [abs_lt]
      constructor
      · linarith [Real.neg_pi_div_two_lt_arctan t, Real.pi_le_four]
      · linarith [Real.arctan_lt_pi_div_two t, Real.pi_le_four]
    have h2 : δ * |Real.arctan t| * ‖u‖ ≤ δ * 2 * (‖u‖ + 1) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left h1.le hδpos.le) (by linarith)
        (norm_nonneg u) (by positivity)
    have h3 : δ * 2 * (‖u‖ + 1) = r / 2 := by
      rw [hδ]
      field_simp
      ring
    linarith
  have hgs : ContDiff ℝ ∞ g :=
    contDiff_const.add ((contDiff_const.mul Real.contDiff_arctan).smul contDiff_const)
  let c : ℝ → W := e.symm ∘ g
  have hc : ContMDiff 𝓘(ℝ) (𝓡 d) ∞ c :=
    (contMDiffOn_extChartAt_symm w).comp_contMDiff (contMDiff_iff_contDiff.2 hgs) hgt
  have hg0 : g 0 = e w := by simp [hg]
  have hc0 : c 0 = w := by
    change e.symm (g 0) = w
    rw [hg0, he, extChartAt_to_inv]
  have hγ : ContMDiff 𝓘(ℝ) I ∞ (Subtype.val ∘ c) := hemb.isImmersion.contMDiff.comp hc
  have hderiv : HasDerivAt g ((δ * (1 / (1 + (0 : ℝ) ^ 2))) • u) 0 :=
    (((Real.hasDerivAt_arctan 0).const_mul δ).smul_const u).const_add (e w)
  have hwritten : writtenInExtChartAt 𝓘(ℝ) (𝓡 d) (0 : ℝ) c = g := by
    funext t
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
      PartialEquiv.refl_coe, Function.comp_apply, id_eq, hc0]
    exact e.right_inv (hgt t)
  have hcd : mfderiv 𝓘(ℝ) (𝓡 d) c 0 (1 : ℝ) = δ • u := by
    rw [(hc.mdifferentiableAt (by simp)).mfderiv, hwritten]
    simp only [modelWithCornersSelf_coe, range_id, fderivWithin_univ,
      extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq]
    rw [hderiv.hasFDerivAt.fderiv]
    simp only [one_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      inv_one, mul_one]
    exact one_smul ℝ (δ • u)
  have hval : MDifferentiableAt (𝓡 d) I (Subtype.val : W → M) (c 0) :=
    hemb.isImmersion.contMDiff.mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp (0 : ℝ) hval (hc.mdifferentiableAt (by simp))
  have hmem : mfderiv 𝓘(ℝ) I (Subtype.val ∘ c) 0 (1 : ℝ) ∈ tangentPlane I W (c 0) :=
    Submodule.subset_span ⟨Subtype.val ∘ c, hγ, rfl, fun t => (c t).2, rfl⟩
  rw [hcomp] at hmem
  change mfderiv (𝓡 d) I (Subtype.val : W → M) (c 0) (mfderiv 𝓘(ℝ) (𝓡 d) c 0 (1 : ℝ)) ∈ _
    at hmem
  rw [hcd] at hmem
  rw [show (mfderiv (𝓡 d) I (Subtype.val : W → M) (c 0)) (δ • u) =
      δ • (mfderiv (𝓡 d) I (Subtype.val : W → M) (c 0)) u from
    (mfderiv (𝓡 d) I (Subtype.val : W → M) (c 0)).map_smul δ u] at hmem
  rw [hc0] at hmem
  have := Submodule.smul_mem _ δ⁻¹ hmem
  rwa [smul_smul, inv_mul_cancel₀ hδpos.ne', one_smul] at this

/-- For `W ⊆ M` an embedded `d`-dimensional submanifold (a `d`-manifold structure on `W` for
which the inclusion is a smooth embedding), `T_w W = range d(ι)_w`: the span of the velocities of
smooth curves of `M` in `W` is the range of the differential of the inclusion.
Catalogue: none; auxiliary to qt-def-prebord-n. -/
theorem tangentPlane_eq_range_mfderiv [IsManifold I ∞ M] {d : ℕ} (W : Set M)
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) W] [IsManifold (𝓡 d) ∞ W]
    (hemb : IsSmoothEmbedding (𝓡 d) I ∞ (Subtype.val : W → M)) (w : W) :
    tangentPlane I W w = LinearMap.range (mfderiv (𝓡 d) I (Subtype.val : W → M) w).toLinearMap :=
  le_antisymm (tangentPlane_le_range_mfderiv W hemb w) (range_mfderiv_le_tangentPlane W hemb w)

end TangentPlaneRange
