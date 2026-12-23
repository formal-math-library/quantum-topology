/-
The meridian relation for a torus shell whose meridian bounds a disc.
-/
import Canon.Lemmas.Skein.Algebra
import Canon.Lemmas.Skein.CoverBand
import Canon.Lemmas.Skein.CurveLink
import Canon.Lemmas.Knot.StandardCurves
import Canon.Lemmas.Skein.TorusShellTwist

/-!
# The meridian relation of a torus shell

Let `j` embed the thickened torus `(Circle × Circle) × ℝ` in an oriented three-manifold `M`.
If the band over the meridian, the curve of slope `(0, 1)`, at some heights below `0` is carried
to the standard flat annulus of an oriented coordinate ball of `M` which the images of the
points of positive height miss, then the meridian is killed on the right: in the skein module,
applying `j` after multiplying on the right by the class of the meridian is multiplying by
`-(A² + A⁻²)`.  This is the hypothesis of the twist formula
`Skein.thread_comp_torusSlopeBand_one_neg_one`.

The second statement is the case of a shell inside a tube: a map `π : ℝ³ → M` whose fibres are
the cosets of the integer multiples of the first basis vector.  There the ball is a small cube
about a point of the axis, and the hypotheses are that `j` carries the band over the meridian at
the heights between `log (1/8)` and `log (1/4)` to the image of the flat annulus of radii `1/8`
and `1/4` about the axis in the plane across it, and the points of positive height to points at
distance at least `1` from the axis.

## Main results

* `Skein.KCF.map_mul_torusThreaded_meridian_of_isOrientedBall`: the meridian relation from a
  coordinate ball.
* `Skein.KCF.map_mul_torusThreaded_meridian_of_tube`: the meridian relation in a tube.
* `Skein.KCF.image_meridian_eq_of_forall_exp`: the image of the band over the meridian for a
  shell which turns around the axis at the radius `exp t`.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace Skein.KCF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {R : Type*} [CommRing R]

/-- **The meridian relation from a coordinate ball.**  Let `j` be a smooth injective
orientation-preserving map of the thickened torus into `M` which carries the band over the
curve of slope `(0, 1)` at the heights between `h₀` and `h₁ ≤ 0` onto the standard flat annulus
of an oriented coordinate ball `β`, and the points of positive height outside the ball.  Then
applying `j` after multiplying on the right by the class of the curve of slope `(0, 1)` is
multiplying by `-(A² + A⁻²)`. -/
theorem map_mul_torusThreaded_meridian_of_isOrientedBall [T2Space M]
    (o : Manifold.Orientation I M) (A : Rˣ) {j : (Circle × Circle) × ℝ → M}
    (hj : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) I ∞ j) (hinj : Injective j)
    (ho : (thickenedOrientation Surface.torusOrientation).Preserves o j)
    {β : EuclideanSpace ℝ (Fin 3) → M} (hβ : IsOrientedBall o β) {h₀ h₁ : ℝ} (h01 : h₀ < h₁)
    (h1 : h₁ ≤ 0)
    (hann : j '' (range (Torus.slopeParam 0 1) ×ˢ Icc h₀ h₁) = β '' standardAnnulus)
    (hfar : ∀ x : (Circle × Circle) × ℝ, 0 < x.2 → j x ∉ β '' standardBall)
    (x : SkeinModule (thickenedOrientation Surface.torusOrientation) R A) :
    SkeinModule.map (thickenedOrientation Surface.torusOrientation) o R A j
        (x * torusThreaded R A (0, 1)) =
      (-((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2)) •
        SkeinModule.map (thickenedOrientation Surface.torusOrientation) o R A j x := by
  classical
  -- the meridian band, at the heights between `h₀` and `h₁`
  set m : ℝ := (h₁ + h₀) / 2 with hm
  set r : ℝ := (h₁ - h₀) / 2 with hr
  have hr0 : 0 < r := by
    rw [hr]
    linarith
  have hcop : IsCoprime (0 : ℤ) 1 := isCoprime_one_right
  set bm : Fin 1 → ℝ × ℝ → (Circle × Circle) × ℝ :=
    fun _ => verticalBand (Torus.slopeParam 0 1) (fun _ => m) r with hbm
  have hband : IsBandFamily (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) bm :=
    isBandFamily_verticalBand_const (γ := fun _ : Fin 1 => Torus.slopeParam 0 1)
      (m := fun _ => m) (r := fun _ => r) (fun _ => hr0)
      (fun _ => Torus.contMDiff_slopeParam 0 1) (fun _ => Torus.periodic_slopeParam 0 1)
      (fun _ t => Torus.mfderiv_slopeParam_ne_zero (Or.inr one_ne_zero) t)
      (fun _ t t' e => (Torus.slopeParam_eq_iff hcop).1 e)
      (fun i j hij => absurd (Subsingleton.elim i j) hij)
      (fun _ _ => BoundarylessManifold.isInteriorPoint)
  set M₀ : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ) :=
    ⟨bandSet bm, ⟨1, bm, hband, rfl⟩⟩ with hM₀
  have hM₀set : (M₀ : Set ((Circle × Circle) × ℝ)) =
      range (Torus.slopeParam 0 1) ×ˢ Icc h₀ h₁ := by
    have h1 : (M₀ : Set ((Circle × Circle) × ℝ)) = bandSet bm := rfl
    rw [h1, hbm, bandSet_verticalBand_const_const (fun _ : Fin 1 => Torus.slopeParam 0 1) m hr0,
      iUnion_const]
    congr 2 <;> rw [hm, hr] <;> ring
  have hM₀mk : SkeinModule.mk (thickenedOrientation Surface.torusOrientation) R A M₀ =
      torusThreaded R A (0, 1) := by
    rw [← thread_X (thickenedOrientation Surface.torusOrientation) A hband M₀ rfl,
      torusThreaded_of_isCoprime R A hcop, ← range_slopeParam_eq_torusCurve]
    have h := thread_verticalBand_const Surface.torusOrientation A
      (Torus.contMDiff_slopeParam 0 1) (Torus.periodic_slopeParam 0 1)
      (fun t => Torus.mfderiv_slopeParam_ne_zero (Or.inr one_ne_zero) t)
      (fun t t' e => (Torus.slopeParam_eq_iff hcop).1 e)
      (fun _ => BoundarylessManifold.isInteriorPoint) m hr0 (Polynomial.X : Polynomial R)
    rw [Polynomial.aeval_X] at h
    exact h
  haveI : T2Space (Circle × Circle) := inferInstance
  -- reduction to the classes of framed links
  set c : R := -((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2) with hc
  set Φ := SkeinModule.map (thickenedOrientation Surface.torusOrientation) o R A j with hΦ
  have key : Φ.comp (LinearMap.mulRight R (torusThreaded R A (0, 1))) = c • Φ := by
    refine SkeinModule.hom_ext _ R A fun L => ?_
    rw [LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.smul_apply]
    -- push the link to positive heights
    set L₁ := L.stack ∅ with hL₁
    have hL₁mk : SkeinModule.mk (thickenedOrientation Surface.torusOrientation) R A L =
        SkeinModule.mk (thickenedOrientation Surface.torusOrientation) R A L₁ :=
      (SkeinModule.mk_eq_of_isotopic _ R A (FramedLink.stack_empty_isotopic L)).symm
    have hL₁pos : ∀ p ∈ (L₁ : Set ((Circle × Circle) × ℝ)), 0 < p.2 := by
      intro p hp
      rw [hL₁, FramedLink.coe_stack] at hp
      rcases hp with ⟨q, -, rfl⟩ | ⟨q, hq, -⟩
      · exact Height.up_pos _
      · exact absurd hq (by simp)
    have hdisj : Disjoint (L₁ : Set ((Circle × Circle) × ℝ))
        (M₀ : Set ((Circle × Circle) × ℝ)) := by
      rw [Set.disjoint_left]
      intro p hp hp'
      rw [hM₀set] at hp'
      linarith [hL₁pos p hp, hp'.2.2]
    set U := L₁.union M₀ with hU
    have hUset : (U : Set ((Circle × Circle) × ℝ)) =
        (L₁ : Set ((Circle × Circle) × ℝ)) ∪ (M₀ : Set ((Circle × Circle) × ℝ)) :=
      FramedLink.coe_union hdisj
    have hmul : SkeinModule.mk (thickenedOrientation Surface.torusOrientation) R A L₁ *
        SkeinModule.mk (thickenedOrientation Surface.torusOrientation) R A M₀ =
        SkeinModule.mk (thickenedOrientation Surface.torusOrientation) R A U := by
      refine SkeinAlgebra.mk_mul_mk_of_above Surface.torusOrientation R A (fun p hp q hq _ => ?_)
        hUset
      rw [hM₀set] at hq
      linarith [hL₁pos p hp, hq.2.2]
    rw [hL₁mk, ← hM₀mk, hmul, hΦ, SkeinModule.map_mk hj hinj ho, SkeinModule.map_mk hj hinj ho]
    have htriv : IsTrivialUnion o (L₁.map j) (U.map j) := by
      refine ⟨β, hβ, ?_, ?_⟩
      · rw [FramedLink.coe_map hj hinj ho, Set.disjoint_left]
        rintro y hy ⟨x, hx, rfl⟩
        exact hfar x (hL₁pos x hx) hy
      · rw [FramedLink.coe_map hj hinj ho, FramedLink.coe_map hj hinj ho, hUset,
          Set.image_union, hM₀set, hann]
    rw [SkeinModule.mk_trivialUnion _ R A htriv, hc, neg_smul]
    congr 2
    ring
  have := LinearMap.congr_fun key x
  rwa [LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.smul_apply] at this

/-! ### The ball across the axis of a tube -/

/-- The chart of a cube about the origin across the first axis: the third coordinate of the
cube runs along the first axis, and the plane of its first two coordinates is the plane across
the axis, all scaled by `l`. -/
def axisChart (l : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[l * p 2, l * p 0, l * p 1]

/-- The matrix of the chart across the first axis. -/
def axisChartMatrix (l : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 0, l; l, 0, 0; 0, l, 0]

/-- The chart across the first axis is the linear map of its matrix. -/
theorem axisChart_eq_toLpLin (l : ℝ) :
    axisChart l = (Matrix.toLpLin 2 2 (axisChartMatrix l)).toContinuousLinearMap := by
  funext p
  ext k
  fin_cases k <;>
    simp [axisChart, axisChartMatrix, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three]

/-- The chart across the first axis is smooth. -/
theorem contDiff_axisChart (l : ℝ) : ContDiff ℝ ∞ (axisChart l) := by
  rw [axisChart_eq_toLpLin]
  exact ContinuousLinearMap.contDiff _

/-- The Jacobian determinant of the chart across the first axis is positive. -/
theorem det_fderiv_axisChart_pos {l : ℝ} (hl : 0 < l) (p : EuclideanSpace ℝ (Fin 3)) :
    0 < (fderiv ℝ (axisChart l) p).det := by
  rw [axisChart_eq_toLpLin, ContinuousLinearMap.fderiv, ContinuousLinearMap.det]
  have : ((Matrix.toLpLin 2 2 (axisChartMatrix l)).toContinuousLinearMap :
      EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) =
      Matrix.toLpLin 2 2 (axisChartMatrix l) := rfl
  rw [this, Matrix.toLpLin_eq_toLin, LinearMap.det_toLin]
  have h : (axisChartMatrix l).det = l ^ 3 := by
    simp only [axisChartMatrix, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_fin_one,
      Matrix.head_cons, Matrix.tail_cons, Matrix.head_fin_const]
    ring
  rw [h]
  positivity

/-- The coordinates of the chart across the first axis. -/
theorem axisChart_apply (l : ℝ) (p : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) :
    axisChart l p k = ![l * p 2, l * p 0, l * p 1] k := by
  fin_cases k <;> simp [axisChart]

/-- The image of the standard flat annulus under the chart across the first axis of scale
`1/8`: the annulus of radii `1/8` and `1/4` about the origin in the plane across the axis. -/
theorem axisChart_image_standardAnnulus :
    axisChart (1 / 8) '' standardAnnulus =
      {q | q 0 = 0 ∧ 1 / 64 ≤ q 1 ^ 2 + q 2 ^ 2 ∧ q 1 ^ 2 + q 2 ^ 2 ≤ 1 / 16} := by
  ext q
  constructor
  · rintro ⟨p, ⟨hp2, hp1, hp4⟩, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [axisChart_apply]
      simp [hp2]
    · rw [axisChart_apply, axisChart_apply]
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
      nlinarith
    · rw [axisChart_apply, axisChart_apply]
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
      nlinarith
  · rintro ⟨h0, h1, h4⟩
    refine ⟨!₂[8 * q 1, 8 * q 2, 0], ⟨by simp, ?_, ?_⟩, ?_⟩
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith
    · ext k
      rw [axisChart_apply]
      fin_cases k <;> simp [h0]

variable {π : EuclideanSpace ℝ (Fin 3) → M} {o : Manifold.Orientation I M}

omit [IsManifold I ∞ M] in
/-- A point of a tube at the same place as a point of the cube of the chart across the axis is
the point of the cube up to an integer translation along the axis. -/
theorem exists_int_of_apply_eq_axisChart
    (hπ : IsLatticeCover I π (AddSubgroup.zmultiples
      (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))))
    {l : ℝ} {q p : EuclideanSpace ℝ (Fin 3)} (h : π q = π (axisChart l p)) :
    ∃ k : ℤ, q 0 = l * p 2 + k ∧ q 1 = l * p 0 ∧ q 2 = l * p 1 := by
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 ((hπ.2.2.2 _ _).1 h)
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hk
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hk
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) hk
  simp only [PiLp.smul_apply, PiLp.sub_apply, axisChart_apply, PiLp.single_apply,
    zsmul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, if_true, Fin.reduceEq, if_false, mul_one, mul_zero,
    one_ne_zero] at h0 h1 h2
  exact ⟨k, by linarith, by linarith, by linarith⟩

/-- The cube of scale `l < 1/6` about a point of the axis of an orientation-preserving tube,
across the axis, is an oriented coordinate ball. -/
theorem isOrientedBall_axisChart
    (hπ : IsLatticeCover I π (AddSubgroup.zmultiples
      (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))))
    (hπo : (Manifold.Orientation.euclidean 3).Preserves o π) {l : ℝ} (hl : 0 < l)
    (hl' : 6 * l < 1) : IsOrientedBall o fun p => π (axisChart l p) := by
  refine ⟨hπ.1.comp (contDiff_axisChart l).contMDiff, fun x => ?_, fun p hp q hq hpq => ?_⟩
  · have h1 := Manifold.Orientation.preservesAt_ofModel_of_det_pos
      (_root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 3))
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation) (det_fderiv_axisChart_pos hl x)
    exact Manifold.Orientation.PreservesAt.comp
      (f := axisChart l) (g := π) (x := x) (hπo (axisChart l x)) h1
      (hπ.1.mdifferentiableAt (by simp))
      ((contDiff_axisChart l).contMDiff.mdifferentiableAt (by simp))
  · obtain ⟨k, h0, h1, h2⟩ := exists_int_of_apply_eq_axisChart hπ hpq
    rw [axisChart_apply] at h0 h1 h2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons] at h0 h1 h2
    have hp2 := abs_le.1 (hp 2)
    have hq2 := abs_le.1 (hq 2)
    have hk : k = 0 := by
      have hk1 : (k : ℝ) < 1 := by nlinarith
      have hk2 : (-1 : ℝ) < k := by nlinarith
      have hk1' : k < 1 := by exact_mod_cast hk1
      have hk2' : -1 < k := by exact_mod_cast hk2
      omega
    rw [hk] at h0
    ext i
    fin_cases i
    · exact mul_left_cancel₀ hl.ne' h1
    · exact mul_left_cancel₀ hl.ne' h2
    · exact mul_left_cancel₀ hl.ne' (by simpa using h0)

/-- **The meridian relation in a tube.**  Let `π` be an orientation-preserving map of `ℝ³` to
`M` whose fibres are the cosets of the integer multiples of the first basis vector, and `j` a
smooth injective orientation-preserving map of the thickened torus into `M` which carries the
band over the curve of slope `(0, 1)` at the heights between `log (1/8)` and `log (1/4)` onto
the image of the flat annulus of radii `1/8` and `1/4` about the origin in the plane across the
first axis, and every point of positive height to the image of a point at distance at least `1`
from the axis.  Then applying `j` after multiplying on the right by the class of the curve of
slope `(0, 1)` is multiplying by `-(A² + A⁻²)`. -/
theorem map_mul_torusThreaded_meridian_of_tube [T2Space M] (A : Rˣ)
    (hπ : IsLatticeCover I π (AddSubgroup.zmultiples
      (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))))
    (hπo : (Manifold.Orientation.euclidean 3).Preserves o π)
    {j : (Circle × Circle) × ℝ → M}
    (hj : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) I ∞ j) (hinj : Injective j)
    (ho : (thickenedOrientation Surface.torusOrientation).Preserves o j)
    (hann : j '' (range (Torus.slopeParam 0 1) ×ˢ Icc (Real.log (1 / 8)) (Real.log (1 / 4))) =
      π '' {q | q 0 = 0 ∧ 1 / 64 ≤ q 1 ^ 2 + q 2 ^ 2 ∧ q 1 ^ 2 + q 2 ^ 2 ≤ 1 / 16})
    (hfar : ∀ x : (Circle × Circle) × ℝ, 0 < x.2 →
      ∃ q : EuclideanSpace ℝ (Fin 3), j x = π q ∧ 1 ≤ q 1 ^ 2 + q 2 ^ 2)
    (x : SkeinModule (thickenedOrientation Surface.torusOrientation) R A) :
    SkeinModule.map (thickenedOrientation Surface.torusOrientation) o R A j
        (x * torusThreaded R A (0, 1)) =
      (-((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2)) •
        SkeinModule.map (thickenedOrientation Surface.torusOrientation) o R A j x := by
  refine map_mul_torusThreaded_meridian_of_isOrientedBall o A hj hinj ho
    (isOrientedBall_axisChart hπ hπo (l := 1 / 8) (by norm_num) (by norm_num))
    (Real.log_lt_log (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num : (1 / 8 : ℝ) < 1 / 4))
    (Real.log_nonpos (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1)) ?_ ?_ x
  · rw [hann, ← axisChart_image_standardAnnulus, image_image]
  · rintro y hy ⟨p, hp, hpy⟩
    obtain ⟨q, hq, hq1⟩ := hfar y hy
    obtain ⟨k, -, h1, h2⟩ := exists_int_of_apply_eq_axisChart hπ (hq.symm.trans hpy.symm)
    have hp0 := abs_le.1 (hp 0)
    have hp1 := abs_le.1 (hp 1)
    rw [h1, h2] at hq1
    nlinarith

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] in
/-- The image of the band over the meridian of a shell which turns around the axis of a tube at
the radius `exp t`: if `j` sends the point of height `t` over the point of angle `φ` of the
curve of slope `(0, 1)` to the image of the point of the plane across the first axis with polar
radius `exp t`, at the angle `φ` clockwise from the unit vector `(a, b)`, then the band over
this curve at the heights between `log (1/8)` and `log (1/4)` goes onto the image of the annulus
of radii `1/8` and `1/4`. -/
theorem image_meridian_eq_of_forall_exp {j : (Circle × Circle) × ℝ → M} {a b : ℝ}
    (hab : a ^ 2 + b ^ 2 = 1)
    (hmer : ∀ φ t : ℝ, j (((1 : Circle), Circle.exp φ), t) =
      π !₂[0, Real.exp t * (a * Real.cos φ + b * Real.sin φ), Real.exp t * (b * Real.cos φ - a * Real.sin φ)]) :
    j '' (range (Torus.slopeParam 0 1) ×ˢ Icc (Real.log (1 / 8)) (Real.log (1 / 4))) =
      π '' {q | q 0 = 0 ∧ 1 / 64 ≤ q 1 ^ 2 + q 2 ^ 2 ∧ q 1 ^ 2 + q 2 ^ 2 ≤ 1 / 16} := by
  have hpi := Real.pi_pos
  ext y
  constructor
  · rintro ⟨x, ⟨⟨s, hs⟩, hx2⟩, rfl⟩
    have hx : x = (((1 : Circle), Circle.exp (2 * Real.pi * s)), x.2) := by
      refine Prod.ext ?_ rfl
      rw [← hs]
      simp [Torus.slopeParam]
    have h1 : (1 / 8 : ℝ) ≤ Real.exp x.2 := by
      have := Real.exp_le_exp.2 hx2.1
      rwa [Real.exp_log (by norm_num)] at this
    have h2 : Real.exp x.2 ≤ 1 / 4 := by
      have := Real.exp_le_exp.2 hx2.2
      rwa [Real.exp_log (by norm_num)] at this
    have hcs := Real.sin_sq_add_cos_sq (2 * Real.pi * s)
    have e3 : (Real.exp x.2 * (a * Real.cos (2 * Real.pi * s) + b * Real.sin (2 * Real.pi * s))) ^ 2 +
        (Real.exp x.2 * (b * Real.cos (2 * Real.pi * s) - a * Real.sin (2 * Real.pi * s))) ^ 2 = Real.exp x.2 ^ 2 := by
      linear_combination (Real.exp x.2 ^ 2 * (a ^ 2 + b ^ 2)) * hcs + Real.exp x.2 ^ 2 * hab
    rw [hx, hmer]
    refine ⟨_, ⟨?_, ?_, ?_⟩, rfl⟩
    · simp
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
      rw [e3]
      nlinarith
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
      rw [e3]
      nlinarith
  · rintro ⟨q, ⟨h0, h1, h4⟩, rfl⟩
    set ρ : ℝ := Real.sqrt (q 1 ^ 2 + q 2 ^ 2) with hρdef
    have hρsq : ρ ^ 2 = q 1 ^ 2 + q 2 ^ 2 := Real.sq_sqrt (by positivity)
    have hρnn : 0 ≤ ρ := Real.sqrt_nonneg _
    have hρ1 : 1 / 8 ≤ ρ := by nlinarith
    have hρ2 : ρ ≤ 1 / 4 := by nlinarith
    have hρ0 : 0 < ρ := by linarith
    obtain ⟨φ, hc, hsn⟩ := Knot.exists_cos_eq_sin_eq
      (x := (a * q 1 + b * q 2) / ρ) (y := (b * q 1 - a * q 2) / ρ) (by
        field_simp
        linear_combination (q 1 ^ 2 + q 2 ^ 2) * hab - hρsq)
    refine ⟨(((1 : Circle), Circle.exp φ), Real.log ρ), ⟨⟨φ / (2 * Real.pi), ?_⟩, ?_, ?_⟩, ?_⟩
    · have e : 2 * Real.pi * (φ / (2 * Real.pi)) = φ := by field_simp
      simp [Torus.slopeParam, e]
    · exact Real.log_le_log (by norm_num) hρ1
    · exact Real.log_le_log hρ0 hρ2
    · rw [hmer, Real.exp_log hρ0, hc, hsn]
      congr 1
      ext k
      fin_cases k
      · simp [h0]
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
        field_simp
        linear_combination (q 1) * hab
      · simp only [Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
        field_simp
        linear_combination (q 2) * hab

end Skein.KCF
