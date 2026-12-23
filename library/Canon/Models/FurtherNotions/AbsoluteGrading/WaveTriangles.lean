/-
The two triangles between a circle of the torus, a dual circle and a wave over the first.
-/
import Canon.Lemmas.FloerAnalysis.Triangle.ScaledTriangle
import Canon.Lemmas.FurtherNotions.ChernSquare.NoSquare
import Canon.Models.FloerAnalysis.SineBigonGrading

/-!
# Triangles of the unknot with the framing zero

On the torus of two angles the circles `y = 0` and `x = π / 2` cut the upper one of the two bigons
between `y = 0` and the wave `y = sin x` into two triangles.  The one that ends at `x = π` has index
zero, the one that ends at `x = 0` has index `-1`, and both are off the point `(π, π)`.

## Main result

* `FurtherNotions.AbsoluteGrading.exists_waveTriangle`: the two classes of triangles.
-/

open scoped Manifold Real Topology
open Set Metric Complex HeegaardFloer HeegaardFloer.ModelDisk FloerAnalysis
open FloerAnalysis.TorusTranslate FloerAnalysis.FramedUnknot FloerAnalysis.TorusCircles
open FurtherNotions.ChernSquare (single)

noncomputable section

namespace FurtherNotions.AbsoluteGrading

open TriangleModel PlaneTriangle HeegaardFloer.PlaneModel

/-- The curved triangle between `x = π / 2` and `x = π / 2 + ε π / 2` in the coordinates of a
straight one. -/
def planeTriangle (ε : ℝ) (w : ℂ) : ℂ :=
  ((π / 2 * (1 + ε * w.re) : ℝ) : ℂ) + ((Real.sin (π / 2 * w.im) : ℝ) : ℂ) * I

/-- The curved triangle as a map of the disc to the first power of the torus. -/
def waveDisk (ε : ℝ) : C(closedBall (0 : ℂ) 1, Fin 1 → AngleTorus) :=
  ⟨fun z _ => AngleTorus.proj (planeTriangle ε (triangleMap z)), continuous_pi fun _ =>
    AngleTorus.continuous_proj.comp ((by unfold planeTriangle; fun_prop :
      Continuous (planeTriangle ε)).comp triangleDisk.continuous)⟩

variable {ε : ℝ}

/-- The angles of a point of the triangle. -/
theorem waveDisk_apply (z : closedBall (0 : ℂ) 1) (k : Fin 1) :
    (waveDisk ε z k).1 = Circle.exp (π / 2 * (1 + ε * (triangleMap z).re)) ∧
      (waveDisk ε z k).2 = Circle.exp (Real.sin (π / 2 * (triangleMap z).im)) := by
  constructor <;> refine congrArg Circle.exp ?_ <;> simp [planeTriangle, -ofReal_sin]

/-- The three arcs go to the three circles. -/
theorem waveDisk_mem (hε : ε = 1 ∨ ε = -1) (z : closedBall (0 : ℂ) 1) (hz : ‖(z : ℂ)‖ = 1)
    (k : Fin 1) : (0 ≤ (z : ℂ).re → waveDisk ε z k ∈ range (curveA 0)) ∧
      ((z : ℂ).re ≤ 0 → 0 ≤ (z : ℂ).im → waveDisk ε z k ∈ range (wave 0)) ∧
      ((z : ℂ).re ≤ 0 → (z : ℂ).im ≤ 0 → waveDisk ε z k ∈ range (dual 0)) := by
  obtain ⟨ha, hc, hb⟩ := triangleDisk_mem z hz
  obtain ⟨h1, h2⟩ := waveDisk_apply (ε := ε) z k
  refine ⟨fun h => mem_range_meridianCurve.2 ?_, fun h hi => mem_range_graphCurve.2 ?_,
    fun h hi => mem_range_longitudeCurve.2 ?_⟩
  · have e : (triangleMap z).im = 0 := ha h
    rw [h2, e, mul_zero, Real.sin_zero, Circle.exp_zero]
  · have e : (triangleMap z).re + (triangleMap z).im = 1 := hc h hi
    rw [h2, h1, wave_exp]
    congr 1
    rw [show (triangleMap z).im = 1 - (triangleMap z).re by linarith, mul_one_sub,
      Real.sin_pi_div_two_sub, mul_one_add, add_comm, Real.sin_add_pi_div_two]
    rcases hε with rfl | rfl <;> simp
  · have e : (triangleMap z).re = 0 := hb h hi
    rw [h1, e, mul_zero, add_zero, mul_one]

/-- The last corner of the triangle. -/
def lastAngle (ε : ℝ) : ℝ := π / 2 * (1 + ε)

/-- The curved triangle is a Whitney triangle. -/
theorem isWhitneyTriangle_waveDisk (hε : ε = 1 ∨ ε = -1) :
    IsWhitneyTriangle (torus (range ∘ curveA)) (torus (range ∘ dual)) (torus (range ∘ wave))
      (single (π / 2) 0) (single (π / 2) 1) (single (lastAngle ε) 0)
      ((torusSym.toHomeomorph : C(Fin 1 → AngleTorus, SymmetricProductSpace AngleTorus 1)).comp
        (waveDisk ε)) := by
  obtain ⟨h0, h1, hI⟩ := triangleMap_corners
  have hmem : ∀ {g : Fin 1 → Circle → AngleTorus} {z : closedBall (0 : ℂ) 1},
      (∀ k, waveDisk ε z k ∈ range (g k)) →
        SymmetricProductSpace.mk (waveDisk ε z) ∈ torus (range ∘ g) := fun h => ⟨_, h, rfl⟩
  refine ⟨fun z hz => congrArg SymmetricProductSpace.mk (funext fun k => ?_),
    fun z hz => congrArg SymmetricProductSpace.mk (funext fun k => ?_),
    fun z hz => congrArg SymmetricProductSpace.mk (funext fun k => ?_),
    fun z hz hr => hmem fun k => Subsingleton.elim 0 k ▸ (waveDisk_mem hε z hz 0).1 hr,
    fun z hz hr hi => hmem fun k => Subsingleton.elim 0 k ▸ (waveDisk_mem hε z hz 0).2.2 hr hi,
    fun z hz hr hi => hmem fun k => Subsingleton.elim 0 k ▸ (waveDisk_mem hε z hz 0).2.1 hr hi⟩ <;>
  obtain ⟨e1, e2⟩ := waveDisk_apply (ε := ε) z k <;>
  refine Prod.ext (e1.trans ?_) (e2.trans ?_) <;>
  simp [hz, h0, h1, hI, AngleTorus.mk, lastAngle]

/-- The direction of the wave at a point of it. -/
def slope (p : AngleTorus) : ℂ := 1 + (((p.1 : ℂ).re : ℝ) : ℂ) * I

/-- The direction of the wave is not zero. -/
theorem slope_ne_zero (p : AngleTorus) : slope p ≠ 0 := fun h => by
  simpa [slope] using congrArg Complex.re h

/-- The directions of the three circles. -/
theorem isTangentVector_circles (p : AngleTorus) :
    (p ∈ range (curveA 0) → IsTangentVector (range (curveA 0)) p 1) ∧
      (p ∈ range (dual 0) → IsTangentVector (range (dual 0)) p I) ∧
      (p ∈ range (wave 0) → IsTangentVector (range (wave 0)) p (slope p)) := by
  obtain ⟨-, ha, hb, hc, -⟩ := ChernSquare.isPointedTriple ChernSquare.point_mem_offTriple
  have key : ∀ {g : Fin 1 → Circle → AngleTorus}, CurveFamily.IsCurveFamily g → ∀ s,
      IsTangentVector (range (g 0)) (g 0 s) (velocity (g 0) s) := fun h s => by
    simpa using CurveFamily.isTangentVector_range_real_mul (h.contMDiff 0) s 1
  refine ⟨?_, ?_, ?_⟩ <;> rintro ⟨s, rfl⟩
  · exact velocity_meridianCurve 1 0 s ▸
      key (Diag.isCurveFamily_of_isSmoothEmbedding ha.1 ha.2.1) s
  · exact velocity_longitudeCurve (Circle.exp (π / 2)) 0 s ▸
      key (Diag.isCurveFamily_of_isSmoothEmbedding hb.1 hb.2.1) s
  · obtain ⟨t, rfl⟩ := Circle.exp_surjective s
    have h := key (Diag.isCurveFamily_of_isSmoothEmbedding hc.1 hc.2.1) (Circle.exp t)
    rw [velocity_wave] at h
    convert h
    rw [slope, show (wave 0 (Circle.exp t)).1 = Circle.exp t from rfl, Circle.coe_exp,
      Complex.exp_ofReal_mul_I_re]

/-- The directions of the three circles along the sides of the triangle. -/
theorem isBoundaryAngle_waveDisk (hε : ε = 1 ∨ ε = -1) :
    IsBoundaryAngle (fun p : Fin 1 → AngleTorus => p) (range ∘ curveA) (waveDisk ε)
        (fun _ => ContinuousLinearMap.id ℂ (Fin 1 → ℂ)) (-(π / 2)) (π / 2) (fun _ => 0) ∧
      IsBoundaryAngle (fun p : Fin 1 → AngleTorus => p) (range ∘ wave) (waveDisk ε)
        (fun _ => ContinuousLinearMap.id ℂ (Fin 1 → ℂ)) (π / 2) π
        (fun t => 2 * Real.arctan ((waveDisk ε (circlePt t) 0).1 : ℂ).re) ∧
      IsBoundaryAngle (fun p : Fin 1 → AngleTorus => p) (range ∘ dual) (waveDisk ε)
        (fun _ => ContinuousLinearMap.id ℂ (Fin 1 → ℂ)) π (3 * π / 2) (fun _ => π) := by
  have hmem := fun t => waveDisk_mem hε (circlePt t) (norm_circlePt t) 0
  have hπ := Real.pi_pos
  refine ⟨isBoundaryAngle_torus one_ne_zero (fun t ht => (hmem t).1 ?_)
    (fun p hp => (isTangentVector_circles p).1 hp) (by simp), ⟨?_, fun t => waveDisk ε (circlePt t),
      fun t k => slope (waveDisk ε (circlePt t) k), fun t => slope (waveDisk ε (circlePt t) 0),
      fun t ht => ⟨?_, fun k => ?_, ?_, slope_ne_zero _, ?_⟩⟩,
    isBoundaryAngle_torus I_ne_zero (fun t ht => (hmem t).2.2 ?_ ?_)
      (fun p hp => (isTangentVector_circles p).2.1 hp) (by simp)⟩
  · rw [re_circlePt]; exact cos_nonneg_of_mem ht
  · exact (continuous_const.mul (Real.continuous_arctan.comp (Complex.continuous_re.comp
      (continuous_subtype_val.comp (AngleTorus.continuous_fst.comp ((continuous_apply 0).comp
        ((waveDisk ε).continuous.comp continuous_circlePt))))))).continuousOn
  · have h : Complex.exp (t * I) ∈ closedBall (0 : ℂ) 1 := (circlePt t).2
    unfold diskExtension
    rw [dif_pos h]
    rfl
  · obtain rfl := Subsingleton.elim 0 k
    have := (hmem t).2.1 (by rw [re_circlePt]; exact cos_nonpos_of_mem ⟨ht.1, by linarith [ht.2]⟩)
      (by rw [im_circlePt]; exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) ht.2)
    exact ⟨this, (isTangentVector_circles _).2.2 this⟩
  · exact ((TorusModel.det_eq (fun _ => ContinuousLinearMap.id ℂ (Fin 1 → ℂ))
      (Complex.exp (t * I)) (waveDisk ε (circlePt t))
      fun k => slope (waveDisk ε (circlePt t) k)).trans (by simp [scalar])).symm
  · simp only [slope]
    conv_lhs => rw [SineBigon.one_add_mul_I]
    rw [mul_pow, ← Complex.exp_nat_mul]
    push_cast
    ring_nf
  · rw [re_circlePt]; exact cos_nonpos_of_mem ⟨by linarith [ht.1], ht.2⟩
  · rw [im_circlePt, show Real.sin t = -Real.sin (t - π) by simp [Real.sin_sub_pi]]
    exact neg_nonpos.2 (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1])
      (by linarith [ht.2]))

/-- The corners lie on the circles. -/
theorem corners_mem (hε : ε = 1 ∨ ε = -1) :
    (Real.cos (lastAngle ε) = -ε ∧ Real.sin (lastAngle ε) = 0) ∧
      AngleTorus.mk (Circle.exp (lastAngle ε)) (Circle.exp 0) ∈ range (wave 0) ∧
      AngleTorus.mk (Circle.exp (π / 2)) (Circle.exp 1) ∈ range (wave 0) := by
  have h : Real.cos (lastAngle ε) = -ε ∧ Real.sin (lastAngle ε) = 0 := by
    rcases hε with rfl | rfl
    · rw [lastAngle, show π / 2 * (1 + 1) = π by ring]; simp
    · simp [lastAngle]
  refine ⟨h, mem_range_graphCurve.2 ?_, mem_range_graphCurve.2 ?_⟩
  · exact (congrArg Circle.exp h.2.symm).trans (wave_exp _).symm
  · exact (congrArg Circle.exp Real.sin_pi_div_two.symm).trans (wave_exp _).symm

/-- **The two triangles** between the circle, its dual circle and the wave: the one that ends at the
angle `π` has index zero, the one that ends at the angle `0` has index `-1`, and both are off the
basepoint. -/
theorem exists_waveTriangle (hε : ε = 1 ∨ ε = -1) {μ : ℤ} (hμ : 2 * (μ : ℝ) = ε - 1) :
    ∃ ψ : TriangleClass (torus (range ∘ curveA)) (torus (range ∘ dual)) (torus (range ∘ wave))
      (single (π / 2) 0) (single (π / 2) 1) (single (lastAngle ε) 0),
      IsTriangleIndex (range ∘ curveA) (range ∘ dual) (range ∘ wave) ψ μ ∧
        IsTriangleMultiplicity point ψ 0 := by
  have hu := isWhitneyTriangle_waveDisk hε
  obtain ⟨ha, hc, hb⟩ := isBoundaryAngle_waveDisk hε
  obtain ⟨⟨hcos, -⟩, hv, hy⟩ := corners_mem hε
  obtain ⟨-, hv1, hI⟩ := triangleMap_corners
  have hA : ∀ t : ℝ, AngleTorus.mk (Circle.exp t) (Circle.exp 0) ∈ range (curveA 0) := fun t =>
    mem_range_meridianCurve.2 Circle.exp_zero
  have hB : ∀ t : ℝ, AngleTorus.mk (Circle.exp (π / 2)) (Circle.exp t) ∈ range (dual 0) := fun t =>
    mem_range_longitudeCurve.2 rfl
  refine ⟨Quot.mk _ ⟨_, hu⟩, ⟨_, hu, rfl, _, fun _ => 0, fun _ => π, _, _, _, _,
    MaslovTransport.isTrivialization_comp torusSym ((TorusModel.isTrivialization_iff _
      fun _ => ContinuousLinearMap.id ℂ (Fin 1 → ℂ)).2 fun _ _ =>
        ⟨⟨ContinuousLinearMap.id ℂ _, ContinuousLinearMap.comp_id _⟩, continuousWithinAt_const⟩),
    MaslovTransport.isBoundaryAngle_comp torusSym ha,
    MaslovTransport.isBoundaryAngle_comp torusSym hc,
    MaslovTransport.isBoundaryAngle_comp torusSym hb,
    MaslovTransport.isCornerAngle_comp torusSym (isCornerAngle_torus (hA (π / 2))
      ((isTangentVector_circles _).1 (hA _)) one_ne_zero ((isTangentVector_circles _).2.1 (hB 0))
      I_ne_zero),
    MaslovTransport.isCornerAngle_comp torusSym (isCornerAngle_torus (hB 1)
      ((isTangentVector_circles _).2.1 (hB 1)) I_ne_zero ((isTangentVector_circles _).2.2 hy)
      (slope_ne_zero _)),
    MaslovTransport.isCornerAngle_comp torusSym (isCornerAngle_torus (hA (lastAngle ε))
      ((isTangentVector_circles _).1 (hA _)) one_ne_zero ((isTangentVector_circles _).2.2 hv)
      (slope_ne_zero _)), ?_⟩, ⟨_, hu, rfl, ?_⟩⟩
  · have hx : lineAngle 1 I = π / 2 := lineAngle_one_I
    have hθ : lineAngle I (slope (AngleTorus.mk (Circle.exp (π / 2)) (Circle.exp 1))) = π / 2 := by
      have e : slope (AngleTorus.mk (Circle.exp (π / 2)) (Circle.exp 1)) = 1 := by
        simp [slope, AngleTorus.mk, Circle.coe_exp]
      rw [e, lineAngle, if_neg (by simp)]
      simp
    have hr : ((AngleTorus.mk (Circle.exp (lastAngle ε)) (Circle.exp 0)).1 : ℂ).re = -ε := by
      show ((Circle.exp (lastAngle ε) : Circle) : ℂ).re = -ε
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, hcos]
    have hl := SineBigon.lineAngle_sub_arctan (r := -ε) (by
      rcases hε with rfl | rfl <;> simp)
    have h1 : ((waveDisk ε (circlePt π) 0).1 : ℂ).re = 0 := by
      rw [(waveDisk_apply _ 0).1, coe_circlePt, Complex.exp_pi_mul_I, hI]
      simp [Circle.coe_exp]
    have h2 : ((waveDisk ε (circlePt (π / 2)) 0).1 : ℂ).re = -ε := by
      rw [(waveDisk_apply _ 0).1, coe_circlePt_pi_div_two, hv1, ← hcos, Circle.coe_exp,
        Complex.exp_ofReal_mul_I_re, Complex.one_re, mul_one, lastAngle]
    rw [hx, hθ, h1, h2, slope, hr, Real.arctan_zero]
    linear_combination π * hμ - 2 * hl
  · refine (ComplexTransport.hasMultiplicity_comp_iff torusSym.toHomeomorph.injective
      (fun _ => rfl) _ _ _).2 ⟨∅, fun _ => 0, fun z hz =>
        ⟨fun ⟨p, hp, k, hk⟩ => ?_, fun h => absurd h (Finset.notMem_empty z)⟩, by simp, by simp⟩
    have h := (waveDisk_apply (ε := ε) ⟨z, hz⟩ k).2
    rw [show waveDisk ε ⟨z, hz⟩ = p from (dif_pos hz).symm.trans hp.symm, hk] at h
    refine (exp_mul_im_ne 1 (Circle.exp (π / 2 * (triangleMap z).im)) ?_).elim
    rw [Set.Icc.coe_one, one_mul, wave_exp]
    exact h.symm

end FurtherNotions.AbsoluteGrading

end
