/-
Puncture balls and curves in a positively oriented chart at a puncture.
-/
import Canon.Skein.RogerYang
import Canon.Lemmas.Skein.RogerYang.Span.StraightenArc
import Canon.Lemmas.Skein.BallCompress
import Canon.Lemmas.Skein.SurfaceChart

/-!
# Balls and curves in a positive chart

In a positively oriented smooth chart centred at a puncture a small square, turned and scaled by
a complex number and thickened by a change of heights, is a puncture ball; a curve with nonzero
velocity in the chart is immersed in the surface.

## Main definitions and statements

* `Skein.RogerYang.Poisson.IsPositiveChart o χ`, `chartBall χ ζ c h`.
* `Skein.RogerYang.Poisson.isPunctureBall_chartBall`.
* `Skein.RogerYang.Poisson.injective_mfderivWithin_symm_comp`.
-/

open scoped Manifold ContDiff
open Set Skein.RogerYang.Straighten

noncomputable section

namespace Skein.RogerYang.Poisson

/-- The Euclidean plane as the complex line. -/
def planeC : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℂ :=
  Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv

theorem planeC_re (q : EuclideanSpace ℝ (Fin 2)) : (planeC q).re = q 0 := by
  have h : Complex.orthonormalBasisOneI.repr (planeC q) = q :=
    Complex.orthonormalBasisOneI.repr.apply_symm_apply q
  conv_rhs => rw [← h]
  simp

theorem planeC_im (q : EuclideanSpace ℝ (Fin 2)) : (planeC q).im = q 1 := by
  have h : Complex.orthonormalBasisOneI.repr (planeC q) = q :=
    Complex.orthonormalBasisOneI.repr.apply_symm_apply q
  conv_rhs => rw [← h]
  simp

theorem planeC_symm_zero (z : ℂ) : planeC.symm z 0 = z.re := by
  rw [← planeC_re, planeC.apply_symm_apply]

theorem planeC_symm_one (z : ℂ) : planeC.symm z 1 = z.im := by
  rw [← planeC_im, planeC.apply_symm_apply]

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] {V : Set Sbar} {v : Sbar} {χ : OpenPartialHomeomorph Sbar ℂ}

/-- The chart carries the orientation of the surface to the standard one of the complex line. -/
def IsPositiveChart (o : Manifold.Orientation (𝓡 2) Sbar) (χ : OpenPartialHomeomorph Sbar ℂ) :
    Prop :=
  ∀ z ∈ χ.target,
    (Manifold.Orientation.euclidean 2).PreservesAt o (χ.symm ∘ planeC) (planeC.symm z)

omit [IsManifold (𝓡 2) ∞ Sbar] in
/-- The inverse of a chart at a puncture has injective differential. -/
theorem injective_mfderiv_symm (hχ : IsEndChart V χ v) {z : ℂ} (hz : z ∈ χ.target) :
    Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) χ.symm z) := by
  have h1 : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 2) χ.symm z :=
    (hχ.contMDiffOn_symm.mdifferentiableOn (by simp)).mdifferentiableAt
      (χ.open_target.mem_nhds hz)
  have h2 : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) χ (χ.symm z) :=
    (hχ.contMDiffOn.mdifferentiableOn (by simp)).mdifferentiableAt
      (χ.open_source.mem_nhds (χ.map_target hz))
  have h3 := mfderiv_comp z h2 h1
  have h4 : χ ∘ χ.symm =ᶠ[nhds z] id := by
    filter_upwards [χ.open_target.mem_nhds hz] with w hw using χ.right_inv hw
  rw [h4.mfderiv_eq, mfderiv_id] at h3
  intro x y hxy
  have h5 := congrArg (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) χ (χ.symm z)) hxy
  have e : ∀ x, mfderiv (𝓡 2) 𝓘(ℝ, ℂ) χ (χ.symm z) (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) χ.symm z x) = x :=
    fun x => (DFunLike.congr_fun h3 x).symm
  rwa [e x, e y] at h5

omit [IsManifold (𝓡 2) ∞ Sbar] in
/-- **A curve with nonzero velocity in the chart is immersed.** -/
theorem injective_mfderivWithin_symm_comp (hχ : IsEndChart V χ v) {z : ℝ → ℂ} {S : Set ℝ} {t : ℝ}
    (hS : UniqueDiffWithinAt ℝ S t) {z' : ℂ} (hz : HasDerivWithinAt z z' S t) (hz' : z' ≠ 0)
    (ht : z t ∈ χ.target) :
    Function.Injective (mfderivWithin 𝓘(ℝ, ℝ) (𝓡 2) (χ.symm ∘ z) S t) := by
  have h1 : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 2) χ.symm (z t) :=
    (hχ.contMDiffOn_symm.mdifferentiableOn (by simp)).mdifferentiableAt
      (χ.open_target.mem_nhds ht)
  rw [mfderiv_comp_mfderivWithin t h1 hz.differentiableWithinAt.mdifferentiableWithinAt
    hS.uniqueMDiffWithinAt]
  refine (injective_mfderiv_symm hχ ht).comp ?_
  rw [mfderivWithin_eq_fderivWithin, hz.hasFDerivWithinAt.fderivWithin hS]
  refine (injective_iff_map_eq_zero _).2 fun (x : ℝ) hx => ?_
  change x • z' = 0 at hx
  exact (smul_eq_zero.1 hx).resolve_right hz'

/-- The point of the chart over a point of space, turned and scaled by `ζ` and `c`. -/
def boxPoint (ζ : ℂ) (c : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ζ * ⟨c * compressLine 1 (p 0), c * compressLine 1 (p 1)⟩

/-- The square of the chart turned and scaled by `ζ` and `c`, thickened by the heights `h`. -/
def chartBall (χ : OpenPartialHomeomorph Sbar ℂ) (ζ : ℂ) (c : ℝ) (h : ℝ → ℝ)
    (p : EuclideanSpace ℝ (Fin 3)) : Sbar × ℝ :=
  (χ.symm (boxPoint ζ c p), h (p 2))

theorem norm_boxPoint_le {ζ : ℂ} {c : ℝ} (hc : 0 ≤ c) (p : EuclideanSpace ℝ (Fin 3)) :
    ‖boxPoint ζ c p‖ ≤ 10 * c * ‖ζ‖ := by
  rw [boxPoint, norm_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [abs_mul, abs_of_nonneg hc]
  nlinarith [abs_compressLine_lt (ε := 1) one_pos (p 0), abs_compressLine_lt (ε := 1) one_pos (p 1)]

omit [IsManifold (𝓡 2) ∞ Sbar] in
/-- On the standard ball the square is scaled linearly. -/
theorem boxPoint_of_mem {ζ : ℂ} {c : ℝ} {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ standardBall) :
    boxPoint ζ c p = ζ * ⟨c * p 0, c * p 1⟩ := by
  rw [boxPoint, compressLine_of_abs_le one_pos (hp 0), compressLine_of_abs_le one_pos (hp 1)]

/-- **Puncture balls in a positive chart.** -/
theorem isPunctureBall_chartBall (o : Manifold.Orientation (𝓡 2) Sbar) (hχ : IsEndChart V χ v)
    (hv : v ∈ V) (hpos : IsPositiveChart o χ) {ζ : ℂ} (hζ : ζ ≠ 0) {c : ℝ} (hc : 0 < c)
    (hball : ∀ z : ℂ, ‖z‖ ≤ 10 * c * ‖ζ‖ → z ∈ χ.target) {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    (hd : ∀ t, 0 < deriv h t) : IsPunctureBall o V v (chartBall χ ζ c h) := by
  set g : EuclideanSpace ℝ (Fin 2) → ℂ := fun q =>
    ζ * ⟨c * compressLine 1 (q 0), c * compressLine 1 (q 1)⟩ with hg
  set ψ : EuclideanSpace ℝ (Fin 2) → Sbar := χ.symm ∘ g with hψ
  have hgd : ContDiff ℝ ∞ g := by
    refine contDiff_const.mul ?_
    have hc' : ∀ j : Fin 2, ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 2) =>
        c * compressLine 1 (q j) := fun j =>
      contDiff_const.mul ((contDiff_compressLine 1).comp (contDiff_euclidean.1 contDiff_id j))
    exact Complex.equivRealProdCLM.symm.contDiff.comp ((hc' 0).prodMk (hc' 1))
  have hgt : ∀ q, g q ∈ χ.target := fun q => by
    refine hball _ ?_
    simpa [boxPoint, g] using norm_boxPoint_le (ζ := ζ) hc.le !₂[q 0, q 1, (0 : ℝ)]
  have hψd : ContMDiff (𝓡 2) (𝓡 2) ∞ ψ :=
    hχ.contMDiffOn_symm.comp_contMDiff hgd.contMDiff hgt
  have hψi : Function.Injective ψ := fun q q' e => by
    have e1 : ζ * ⟨c * compressLine 1 (q 0), c * compressLine 1 (q 1)⟩ =
        ζ * ⟨c * compressLine 1 (q' 0), c * compressLine 1 (q' 1)⟩ :=
      χ.symm.injOn (hgt q) (hgt q') e
    simp only [mul_eq_mul_left_iff, hζ, or_false, Complex.mk.injEq, mul_eq_mul_left_iff, hc.ne']
      at e1
    ext k
    fin_cases k
    exacts [(strictMono_of_deriv_pos (deriv_compressLine_pos one_pos)).injective e1.1,
      (strictMono_of_deriv_pos (deriv_compressLine_pos one_pos)).injective e1.2]
  -- the orientation
  have hψo : (Manifold.Orientation.euclidean 2).Preserves o ψ := fun q => by
    have e : ψ = (χ.symm ∘ planeC) ∘ (planeC.symm ∘ g) := funext fun x => by
      simp [hψ, Function.comp_def]
    rw [e]
    have hG : ContDiff ℝ ∞ (planeC.symm ∘ g) := planeC.symm.contDiff.comp hgd
    refine Manifold.Orientation.PreservesAt.comp (f := planeC.symm ∘ g) (g := χ.symm ∘ planeC)
      (hpos (g q) (hgt q)) ?_ ?_ (hG.contMDiff.mdifferentiable (by simp) q)
    · rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos, Module.Basis.det_apply,
        Matrix.det_fin_two]
      have hq : ∀ j : Fin 2, HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) =>
          c * compressLine 1 (x j))
          (c • deriv (compressLine 1) (q j) • EuclideanSpace.proj (𝕜 := ℝ) j) q := fun j =>
        (((contDiff_compressLine 1).differentiable (by simp) (q j)).hasDerivAt.comp_hasFDerivAt
          (f := fun x : EuclideanSpace ℝ (Fin 2) => x j) q
          (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt).const_mul c
      have hd' : HasFDerivAt (planeC.symm ∘ g) (fderiv ℝ (planeC.symm ∘ g) q) q :=
        (hG.differentiable (by simp) q).hasFDerivAt
      have e0 := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp q hd').unique
        ((((hq 0).const_mul ζ.re).sub ((hq 1).const_mul ζ.im)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun x => by simp [g, planeC_symm_zero]))
      have e1 := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp q hd').unique
        ((((hq 1).const_mul ζ.re).add ((hq 0).const_mul ζ.im)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun x => by simp [g, planeC_symm_one]))
      have f0 : ∀ w, fderiv ℝ (planeC.symm ∘ g) q w 0 =
          ζ.re * (c * (deriv (compressLine 1) (q 0) * w 0)) -
            ζ.im * (c * (deriv (compressLine 1) (q 1) * w 1)) := fun w => by
        simpa using DFunLike.congr_fun e0 w
      have f1 : ∀ w, fderiv ℝ (planeC.symm ∘ g) q w 1 =
          ζ.re * (c * (deriv (compressLine 1) (q 1) * w 1)) +
            ζ.im * (c * (deriv (compressLine 1) (q 0) * w 0)) := fun w => by
        simpa using DFunLike.congr_fun e1 w
      simp only [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
        EuclideanSpace.basisFun_repr, f0, f1]
      simp
      have hn : 0 < ζ.re * ζ.re + ζ.im * ζ.im := Complex.normSq_pos.2 hζ
      have := mul_pos hn (mul_pos (mul_pos hc (deriv_compressLine_pos (ε := 1) one_pos (q 0)))
        (mul_pos hc (deriv_compressLine_pos (ε := 1) one_pos (q 1))))
      nlinarith [this]
    · simp only [Function.comp_apply]
      exact ((hχ.contMDiffOn_symm.mdifferentiableOn (by simp)).mdifferentiableAt
        (χ.open_target.mem_nhds (by simpa using hgt q))).comp _
          (planeC.contDiff.contMDiff.mdifferentiable (n := ∞) (by simp) _)
  have hb := isOrientedBall_surfaceChart hψd hψo hψi.injOn
  have hφ : chartBall χ ζ c h = Prod.map (id : Sbar → Sbar) h ∘
      fun p : EuclideanSpace ℝ (Fin 3) => (ψ !₂[p 0, p 1], p 2) := funext fun p => by
    simp [chartBall, hψ, g, boxPoint]
  have hh' : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
      (Prod.map (id : Sbar → Sbar) h) := contMDiff_id.prodMap hh.contMDiff
  have hinj : Function.Injective (Prod.map (id : Sbar → Sbar) h) :=
    Function.injective_id.prodMap (strictMono_of_deriv_pos hd).injective
  refine ⟨⟨hφ ▸ hh'.comp hb.1, fun p => ?_, hφ ▸ hinj.comp_injOn hb.2.2⟩,
    fun q => ψ !₂[q.1, q.2], h, strictMono_of_deriv_pos hd, ?_, fun p => ?_, fun p hp => ?_⟩
  · rw [hφ]
    exact (thickenedOrientation_preserves_prodMap_id o (hh.differentiable (by simp)) hd _).comp
      (hb.2.1 p) (hh'.mdifferentiable (by simp) _) (hb.1.mdifferentiable (by simp) p)
  · have h0 : compressLine 1 0 = 0 := compressLine_of_abs_le one_pos (by norm_num)
    have hv0 : χ.symm 0 = v := hχ.map_self ▸ χ.left_inv hχ.mem_source
    simp [hψ, g, h0, show (⟨0, 0⟩ : ℂ) = 0 from rfl, hv0]
  · simp [chartBall, hψ, g, boxPoint]
  · rw [show (chartBall χ ζ c h p).1 = χ.symm (boxPoint ζ c p) from rfl]
    have ht : boxPoint ζ c p ∈ χ.target := hball _ (norm_boxPoint_le hc.le p)
    constructor
    · intro hV
      have h2 := χ.right_inv ht
      rw [mem_singleton_iff.1 (hχ.inter_subset ⟨χ.map_target ht, hV⟩), hχ.map_self,
        boxPoint_of_mem hp] at h2
      simpa [hζ, Complex.ext_iff, hc.ne', eq_comm] using h2
    · rintro ⟨h0, h1⟩
      rw [boxPoint_of_mem hp, h0, h1, mul_zero, show (⟨0, 0⟩ : ℂ) = 0 from rfl, mul_zero,
        ← hχ.map_self, χ.left_inv hχ.mem_source]
      exact hv

end Skein.RogerYang.Poisson
