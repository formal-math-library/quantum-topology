/-
A chart of a three-manifold adapted to a local diffeomorphism of `ℝ³` at the origin.
-/
import Canon.Lemmas.Manifold.Orientation.LocallyConstant
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold3.FlatCrossing
import Canon.Lemmas.Skein.BallCompress
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Charts adapted to a local diffeomorphism of `ℝ³`

Let `ψ : ℝ³ → M` be a smooth injective orientation-preserving map into an oriented
three-manifold and `Φ` a smooth map of a neighbourhood of the origin of `ℝ³` into `ℝ³` whose
derivative at the origin is injective.  Then `ψ ∘ Φ`, rescaled by small factors in the three
coordinate directions and with the third coordinate reversed if `Φ` reverses the orientation,
agrees on the cube `|q k| ≤ 4` with a smooth injective orientation-preserving map `φ : ℝ³ → M`
defined on all of `ℝ³`.  The map `φ` is `ψ ∘ Φ` after a compression of `ℝ³` into the open cube
`|q k| < 5` which is the identity on the cube `|q k| ≤ 4`, and after the rescaling.

This is how a point where a moving arc meets another strand of a link is put into the position
of the standard crossing: `Φ` is built from the arc, the direction of its motion and the
strand.

## Main definitions and results

* `Skein.Homotopy.squashLine`: a smooth increasing function of the line, the identity on
  `[-4, 4]`, with values in `(-5, 5)`.
* `Skein.Homotopy.squashScale d`: the map of `ℝ³` applying `squashLine` to each coordinate and
  multiplying the `k`-th coordinate by `d k`.
* `Skein.Homotopy.exists_cube_injOn_bijective_fderiv`: a cube on which a map with injective
  derivative at the origin is injective with bijective derivative.
* `Skein.Homotopy.exists_chart_of_injective_fderiv`: the adapted chart.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein.Homotopy

/-- The compression of the line into the interval `(-5, 5)` which is the identity on `[-4, 4]`. -/
def squashLine (t : ℝ) : ℝ :=
  4 / 3 * compressLine (3 / 4) (3 / 4 * t)

/-- The compression of the line is smooth. -/
theorem contDiff_squashLine : ContDiff ℝ ∞ squashLine :=
  contDiff_const.mul ((contDiff_compressLine _).comp (contDiff_const.mul contDiff_id))

/-- The compression of the line is the identity on `[-4, 4]`. -/
theorem squashLine_of_abs_le {t : ℝ} (ht : |t| ≤ 4) : squashLine t = t := by
  have h : |3 / 4 * t| ≤ 3 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4)]
    linarith
  rw [squashLine, compressLine_of_abs_le (by norm_num) h]
  ring

/-- The compression of the line takes its values in `(-5, 5)`. -/
theorem abs_squashLine_lt (t : ℝ) : |squashLine t| < 5 := by
  have h := abs_compressLine_lt (ε := 3 / 4) (by norm_num) (3 / 4 * t)
  rw [squashLine, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 3)]
  linarith

/-- The derivative of the compression of the line. -/
theorem hasDerivAt_squashLine (t : ℝ) :
    HasDerivAt squashLine (deriv (compressLine (3 / 4)) (3 / 4 * t)) t := by
  have h1 : HasDerivAt (compressLine (3 / 4)) (deriv (compressLine (3 / 4)) (3 / 4 * t))
      (3 / 4 * t) := ((contDiff_compressLine _).differentiable (by simp) _).hasDerivAt
  have h2 : HasDerivAt (fun t : ℝ => 3 / 4 * t) (3 / 4) t := by
    simpa using (hasDerivAt_id t).const_mul (3 / 4 : ℝ)
  have h3 := (h1.comp t h2).const_mul (4 / 3 : ℝ)
  refine h3.congr_deriv ?_
  ring

/-- The compression of the line has positive derivative. -/
theorem deriv_squashLine_pos (t : ℝ) : 0 < deriv squashLine t := by
  rw [(hasDerivAt_squashLine t).deriv]
  exact deriv_compressLine_pos (by norm_num) _

/-- The compression of the line is injective. -/
theorem injective_squashLine : Injective squashLine :=
  (strictMono_of_deriv_pos deriv_squashLine_pos).injective

/-- The compression of the line has derivative `1` at the origin. -/
theorem deriv_squashLine_zero : deriv squashLine 0 = 1 := by
  have hev : squashLine =ᶠ[𝓝 0] id := by
    have hopen : IsOpen {t : ℝ | |t| < 4} := isOpen_lt continuous_abs continuous_const
    filter_upwards [hopen.mem_nhds (by simp : |(0 : ℝ)| < 4)] with t ht
    exact squashLine_of_abs_le (le_of_lt ht)
  rw [hev.deriv_eq, deriv_id]

/-- The map of `ℝ³` which applies the compression of the line to each coordinate and then
multiplies the coordinates by the numbers `d k`. -/
def squashScale (d : Fin 3 → ℝ) (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun k => d k * squashLine (q k)

/-- The coordinates of the compressed and rescaled point. -/
@[simp]
theorem squashScale_apply (d : Fin 3 → ℝ) (q : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) :
    squashScale d q k = d k * squashLine (q k) :=
  rfl

/-- The compression with rescaling is smooth. -/
theorem contDiff_squashScale (d : Fin 3 → ℝ) : ContDiff ℝ ∞ (squashScale d) := by
  rw [contDiff_euclidean]
  intro k
  exact contDiff_const.mul (contDiff_squashLine.comp (contDiff_euclidean.1 contDiff_id k))

/-- On the cube `|q k| ≤ 4` the compression with rescaling is the rescaling. -/
theorem squashScale_of_abs_le (d : Fin 3 → ℝ) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : ∀ k, |q k| ≤ 4) : squashScale d q = WithLp.toLp 2 fun k => d k * q k := by
  ext k
  rw [squashScale_apply, squashLine_of_abs_le (hq k)]

/-- The compression with rescaling by nonzero factors is injective. -/
theorem injective_squashScale {d : Fin 3 → ℝ} (hd : ∀ k, d k ≠ 0) : Injective (squashScale d) := by
  intro q q' h
  ext k
  have hk := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p k) h
  simp only [squashScale_apply] at hk
  exact injective_squashLine (mul_left_cancel₀ (hd k) hk)

/-- The derivative of the compression with rescaling is diagonal. -/
theorem fderiv_squashScale_apply (d : Fin 3 → ℝ) (q v : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) :
    fderiv ℝ (squashScale d) q v k = d k * deriv squashLine (q k) * v k := by
  have hd : DifferentiableAt ℝ (squashScale d) q :=
    (contDiff_squashScale d).differentiable (by simp) q
  have h1 := ((hasFDerivWithinAt_euclidean (t := univ)).1
    hd.hasFDerivAt.hasFDerivWithinAt k).hasFDerivAt Filter.univ_mem
  have hl : HasDerivAt (fun t => d k * squashLine t) (d k * deriv squashLine (q k)) (q k) :=
    ((contDiff_squashLine.differentiable (by simp) (q k)).hasDerivAt).const_mul (d k)
  have hp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => y k)
      (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) q :=
    (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  have h2 := hl.comp_hasFDerivAt q hp
  have h3 := h1.unique h2
  have h4 := congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L v) h3
  simpa [mul_comm] using h4

/-- **A cube on which a map with injective derivative at the origin is a local diffeomorphism.**
Let `Φ` be a smooth map of an open neighbourhood `Ω` of the origin of `ℝ³` into `ℝ³` whose
derivative at the origin is injective.  Then some open cube `|q k| < η` lies in `Ω`, the map `Φ`
is injective on it, and its derivative is bijective at every point of it. -/
theorem exists_cube_injOn_bijective_fderiv
    {Φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsOpen Ω) (h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ Ω)
    (hΦ : ContDiffOn ℝ ∞ Φ Ω) (hinj : Injective (fderiv ℝ Φ 0)) :
    ∃ η > 0, {q : EuclideanSpace ℝ (Fin 3) | ∀ k, |q k| < η} ⊆ Ω ∧
      InjOn Φ {q : EuclideanSpace ℝ (Fin 3) | ∀ k, |q k| < η} ∧
      ∀ q : EuclideanSpace ℝ (Fin 3), (∀ k, |q k| < η) → Bijective (fderiv ℝ Φ q) := by
  have hsurj : Surjective (fderiv ℝ Φ 0) :=
    (LinearMap.injective_iff_surjective
      (f := ((fderiv ℝ Φ 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)))).1 hinj
  let A₀ : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    ContinuousLinearEquiv.ofBijective (fderiv ℝ Φ 0) (LinearMap.ker_eq_bot.2 hinj)
      (LinearMap.range_eq_top.2 hsurj)
  have hA₀ : (A₀ : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) = fderiv ℝ Φ 0 :=
    ContinuousLinearMap.ext fun v => rfl
  have hΦ0 : ContDiffAt ℝ ∞ Φ 0 := hΦ.contDiffAt (hΩ.mem_nhds h0)
  have hd0 : HasFDerivAt Φ (A₀ : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) 0 := by
    rw [hA₀]
    exact (hΦ0.differentiableAt (by simp)).hasFDerivAt
  have hstrict := hΦ0.hasStrictFDerivAt' hd0 (by simp)
  let P := hstrict.toOpenPartialHomeomorph Φ
  have hP0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ P.source :=
    hstrict.mem_toOpenPartialHomeomorph_source
  have hU₂ : IsOpen (Ω ∩ fderiv ℝ Φ ⁻¹' range ((↑) : (EuclideanSpace ℝ (Fin 3) ≃L[ℝ]
      EuclideanSpace ℝ (Fin 3)) → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))) :=
    (hΦ.continuousOn_fderiv_of_isOpen hΩ (by simp)).isOpen_inter_preimage hΩ
      (ContinuousLinearEquiv.isOpen (𝕜 := ℝ))
  have hmem : (0 : EuclideanSpace ℝ (Fin 3)) ∈ P.source ∩ (Ω ∩ fderiv ℝ Φ ⁻¹' range
      ((↑) : (EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3)) →
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))) :=
    ⟨hP0, h0, A₀, hA₀⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (P.open_source.inter hU₂) 0 hmem
  have hcube : ∀ q : EuclideanSpace ℝ (Fin 3), (∀ k, |q k| < ε / 2) →
      q ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) ε := by
    intro q hq
    rw [Metric.mem_ball, dist_zero_right, EuclideanSpace.norm_eq, Real.sqrt_lt' hε,
      Fin.sum_univ_three]
    have hk : ∀ k, ‖q k‖ ^ 2 < (ε / 2) ^ 2 := fun k => by
      rw [Real.norm_eq_abs]
      exact pow_lt_pow_left₀ (hq k) (abs_nonneg _) (by norm_num)
    nlinarith [hk 0, hk 1, hk 2]
  refine ⟨ε / 2, by positivity, fun q hq => (hball (hcube q hq)).2.1, fun q hq q' hq' h => ?_,
    fun q hq => ?_⟩
  · exact P.injOn (hball (hcube q hq)).1 (hball (hcube q' hq')).1 h
  · obtain ⟨A, hA⟩ := (hball (hcube q hq)).2.2
    rw [← hA]
    exact A.bijective

/-- The derivative of the compression with rescaling by nonzero factors is bijective. -/
theorem bijective_fderiv_squashScale {d : Fin 3 → ℝ} (hd : ∀ k, d k ≠ 0)
    (q : EuclideanSpace ℝ (Fin 3)) : Bijective (fderiv ℝ (squashScale d) q) := by
  have hinj : Injective (fderiv ℝ (squashScale d) q) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    ext k
    have hk := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p k) hv
    simp only [fderiv_squashScale_apply] at hk
    have h1 : d k * deriv squashLine (q k) ≠ 0 :=
      mul_ne_zero (hd k) (deriv_squashLine_pos (q k)).ne'
    exact (mul_eq_zero.1 hk).resolve_left h1
  exact ⟨hinj, (LinearMap.injective_iff_surjective
    (f := ((fderiv ℝ (squashScale d) q : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :
      EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)))).1 hinj⟩

/-- The compression with rescaling fixes the origin. -/
theorem squashScale_zero (d : Fin 3 → ℝ) : squashScale d 0 = 0 := by
  ext k
  rw [squashScale_apply, squashLine_of_abs_le (by simp)]
  simp

/-- At the origin the derivative of the compression with rescaling multiplies the `j`-th basis
vector by `d j`. -/
theorem fderiv_squashScale_zero_single (d : Fin 3 → ℝ) (j : Fin 3) :
    fderiv ℝ (squashScale d) 0 (EuclideanSpace.single j (1 : ℝ)) =
      d j • EuclideanSpace.single j (1 : ℝ) := by
  ext k
  rw [fderiv_squashScale_apply]
  have h0 : (0 : EuclideanSpace ℝ (Fin 3)) k = 0 := rfl
  rw [h0, deriv_squashLine_zero]
  by_cases hkj : k = j
  · subst hkj
    simp
  · simp [hkj]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The differential of an orientation-preserving map of `ℝ³` into a manifold after a smooth map
of `ℝ³` with bijective derivative is bijective. -/
theorem bijective_mfderiv_comp_of_preserves {o : Manifold.Orientation I M}
    {ψ : EuclideanSpace ℝ (Fin 3) → M} (hψ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ ψ)
    (hψo : (Manifold.Orientation.euclidean 3).Preserves o ψ)
    {G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hG : ContDiff ℝ ∞ G)
    (q : EuclideanSpace ℝ (Fin 3)) (hGb : Bijective (fderiv ℝ G q)) :
    Bijective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I (fun q => ψ (G q)) q) := by
  have h2 : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I (ψ ∘ G) q =
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ψ (G q)).comp
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) G q) :=
    mfderiv_comp q (hψ.mdifferentiableAt (by simp)) (hG.contMDiff.mdifferentiableAt (by simp))
  obtain ⟨B, hB, -⟩ := hψo (G q)
  have e1 : ⇑(mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ψ (G q)) = ⇑B :=
    funext fun v => (hB v).symm
  have e2 : ⇑(mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) G q) =
      ⇑(fderiv ℝ G q) := by
    rw [mfderiv_eq_fderiv]
    rfl
  have e3 : ⇑(mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I (fun q => ψ (G q)) q) =
      ⇑B ∘ ⇑(fderiv ℝ G q) := by
    show ⇑(mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I (ψ ∘ G) q) = _
    rw [h2, ← e1, ← e2]
    rfl
  rw [e3]
  exact B.bijective.comp hGb

/-- **The chart adapted to a local diffeomorphism.**  Let `ψ : ℝ³ → M` be a smooth injective
orientation-preserving map into an oriented manifold and `Φ` a smooth map of an open
neighbourhood `Ω` of the origin of `ℝ³` into `ℝ³` whose derivative at the origin is injective.
Then there are a sign `σ = ±1` and a cube `|q k| < η` in `Ω` on which `Φ` is injective such that
for all positive `a`, `b`, `c` with `5a, 5b, 5c ≤ η` some smooth injective
orientation-preserving map `φ : ℝ³ → M` is given on the cube `|q k| ≤ 4` by
`φ q = ψ (Φ (a q₀, b q₁, σ c q₂))`. -/
theorem exists_chart_of_injective_fderiv (o : Manifold.Orientation I M)
    {ψ : EuclideanSpace ℝ (Fin 3) → M} (hψ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ ψ)
    (hψi : Injective ψ) (hψo : (Manifold.Orientation.euclidean 3).Preserves o ψ)
    {Φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsOpen Ω) (h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ Ω)
    (hΦ : ContDiffOn ℝ ∞ Φ Ω) (hinj : Injective (fderiv ℝ Φ 0)) :
    ∃ σ : ℝ, |σ| = 1 ∧ ∃ η > 0, {q : EuclideanSpace ℝ (Fin 3) | ∀ k, |q k| < η} ⊆ Ω ∧
      InjOn Φ {q : EuclideanSpace ℝ (Fin 3) | ∀ k, |q k| < η} ∧
      ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → 5 * a ≤ η → 5 * b ≤ η → 5 * c ≤ η →
        ∃ φ : EuclideanSpace ℝ (Fin 3) → M, ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ φ ∧
          Injective φ ∧ (Manifold.Orientation.euclidean 3).Preserves o φ ∧
          ∀ q : EuclideanSpace ℝ (Fin 3), (∀ k, |q k| ≤ 4) →
            φ q = ψ (Φ !₂[a * q 0, b * q 1, σ * c * q 2]) := by
  obtain ⟨η, hη, hcubeΩ, hΦinj, hΦbij⟩ := exists_cube_injOn_bijective_fderiv hΩ h0 hΦ hinj
  -- the determinant of the derivative of `Φ` at the origin
  have hD₀ : (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
      (fun j => fderiv ℝ Φ 0 (EuclideanSpace.single j (1 : ℝ))) ≠ 0 := by
    have h1 := Module.Basis.det_comp (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      ((fderiv ℝ Φ 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    have h2 : (fun j => fderiv ℝ Φ 0 (EuclideanSpace.single j (1 : ℝ))) =
        ⇑((fderiv ℝ Φ 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :
          EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) ∘
          ⇑(EuclideanSpace.basisFun (Fin 3) ℝ).toBasis := by
      funext j
      simp
    rw [h2, h1, Module.Basis.det_self, mul_one]
    have h3 := LinearEquiv.isUnit_det' (LinearEquiv.ofInjectiveEndo
      ((fderiv ℝ Φ 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) hinj)
    exact h3.ne_zero
  obtain ⟨σ, hσ, hσD⟩ : ∃ σ : ℝ, |σ| = 1 ∧ 0 < σ * (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
      (fun j => fderiv ℝ Φ 0 (EuclideanSpace.single j (1 : ℝ))) := by
    rcases lt_or_gt_of_ne hD₀ with h | h
    · exact ⟨-1, by simp, by linarith⟩
    · exact ⟨1, by simp, by linarith⟩
  refine ⟨σ, hσ, η, hη, hcubeΩ, hΦinj, fun a b c ha hb hc haη hbη hcη => ?_⟩
  have hσne : σ ≠ 0 := by
    rintro rfl
    simp at hσ
  have hdne : ∀ k, (![a, b, σ * c] : Fin 3 → ℝ) k ≠ 0 := by
    intro k
    fin_cases k
    · simpa using ha.ne'
    · simpa using hb.ne'
    · simpa using mul_ne_zero hσne hc.ne'
  have hdη : ∀ k, 5 * |(![a, b, σ * c] : Fin 3 → ℝ) k| ≤ η := by
    intro k
    fin_cases k
    · simpa [abs_of_pos ha] using haη
    · simpa [abs_of_pos hb] using hbη
    · simpa [abs_mul, hσ, abs_of_pos hc] using hcη
  have hKcube : ∀ (q : EuclideanSpace ℝ (Fin 3)) (k : Fin 3),
      |squashScale ![a, b, σ * c] q k| < η := by
    intro q k
    rw [squashScale_apply, abs_mul]
    have h1 := abs_squashLine_lt (q k)
    have h2 : 0 < |(![a, b, σ * c] : Fin 3 → ℝ) k| := abs_pos.2 (hdne k)
    nlinarith [hdη k, abs_nonneg (squashLine (q k))]
  have hG : ContDiff ℝ ∞ fun q => Φ (squashScale ![a, b, σ * c] q) :=
    hΦ.comp_contDiff (contDiff_squashScale _) fun q => hcubeΩ (hKcube q)
  have hGinj : Injective fun q => Φ (squashScale ![a, b, σ * c] q) := fun q q' h =>
    injective_squashScale hdne (hΦinj (hKcube q) (hKcube q') h)
  have hfd : ∀ q, fderiv ℝ (fun q => Φ (squashScale ![a, b, σ * c] q)) q =
      (fderiv ℝ Φ (squashScale ![a, b, σ * c] q)).comp
        (fderiv ℝ (squashScale ![a, b, σ * c]) q) := fun q =>
    fderiv_comp q ((hΦ.contDiffAt (hΩ.mem_nhds (hcubeΩ (hKcube q)))).differentiableAt (by simp))
      ((contDiff_squashScale _).differentiable (by simp) q)
  have hGbij : ∀ q, Bijective (fderiv ℝ (fun q => Φ (squashScale ![a, b, σ * c] q)) q) := by
    intro q
    rw [hfd q]
    exact (hΦbij _ (hKcube q)).comp (bijective_fderiv_squashScale hdne q)
  have hG0 : (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.euclidean 3)
      (fun q => Φ (squashScale ![a, b, σ * c] q)) 0 := by
    rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos]
    have hcol : (fun j => fderiv ℝ (fun q => Φ (squashScale ![a, b, σ * c] q)) 0
        (EuclideanSpace.single j (1 : ℝ))) = fun j => (![a, b, σ * c] : Fin 3 → ℝ) j •
          fderiv ℝ Φ 0 (EuclideanSpace.single j (1 : ℝ)) := by
      funext j
      rw [hfd 0, ContinuousLinearMap.comp_apply, fderiv_squashScale_zero_single, squashScale_zero,
        map_smul]
    rw [hcol]
    have hmul := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det.toMultilinearMap.map_smul_univ
      (![a, b, σ * c] : Fin 3 → ℝ) fun j => fderiv ℝ Φ 0 (EuclideanSpace.single j (1 : ℝ))
    rw [AlternatingMap.coe_multilinearMap] at hmul
    rw [hmul, Fin.prod_univ_three, smul_eq_mul]
    have h3 : (![a, b, σ * c] : Fin 3 → ℝ) 0 * (![a, b, σ * c] : Fin 3 → ℝ) 1 *
        (![a, b, σ * c] : Fin 3 → ℝ) 2 = a * b * (σ * c) := by
      simp
    rw [h3]
    have h4 : 0 < a * b * c := by positivity
    nlinarith [mul_pos h4 hσD]
  have hφ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞
      fun q => ψ (Φ (squashScale ![a, b, σ * c] q)) := hψ.comp hG.contMDiff
  have hφ0 : (Manifold.Orientation.euclidean 3).PreservesAt o
      (fun q => ψ (Φ (squashScale ![a, b, σ * c] q))) 0 :=
    (hψo _).comp hG0 (hψ.mdifferentiableAt (by simp)) (hG.contMDiff.mdifferentiableAt (by simp))
  refine ⟨fun q => ψ (Φ (squashScale ![a, b, σ * c] q)), hφ, hψi.comp hGinj, fun q => ?_,
    fun q hq => ?_⟩
  · exact Manifold.Orientation.carriesOrientation_mfderiv_of_isPreconnected isOpen_univ
      isPreconnected_univ ((hφ.of_le (by simp)).contMDiffOn)
      (fun q _ => bijective_mfderiv_comp_of_preserves hψ hψo hG q (hGbij q)) (mem_univ 0) hφ0
      (mem_univ q)
  · have hK : squashScale ![a, b, σ * c] q = !₂[a * q 0, b * q 1, σ * c * q 2] := by
      rw [squashScale_of_abs_le _ hq]
      ext k
      fin_cases k <;> simp
    show ψ (Φ (squashScale ![a, b, σ * c] q)) = _
    rw [hK]

end Skein.Homotopy
