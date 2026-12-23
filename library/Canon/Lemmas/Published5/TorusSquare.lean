/-
The square on the torus of two angles between two meridians and two longitudes.
-/
import Canon.Lemmas.HeegaardFloer.CurveFamily
import Canon.Lemmas.Published5.LeftArc
import Canon.Lemmas.Published5.SquareDisk
import Canon.Lemmas.RiemannSurface.AngleTorusSurface

/-!
# A square on the torus

The circles of second angle `0` and `π` and those of first angle `0` and `π` bound the image of the
unit square, stretched `π` times.

## Main results

* `Published5.level`, `Published5.column`: the two kinds of circles, as families with one member.
* `Published5.onTorus_square_mem`, `Published5.onTorus_square_corners`: the edges and the corners of
  the square.
* `Published5.isBoundaryAngle_square`, `Published5.isCornerAngle_circles`: its angles.
-/

noncomputable section

open Complex Metric Set
open HeegaardFloer HeegaardFloer.CurveFamily HeegaardFloer.ModelDisk HeegaardFloer.AngleTorus
open scoped Real Topology Manifold

namespace Published5

/-- The circle of second angle `t`. -/
def level (t : ℝ) : Fin 1 → Circle → AngleTorus := fun _ u => AngleTorus.mk u (Circle.exp t)

/-- The circle of first angle `t`. -/
def column (t : ℝ) : Fin 1 → Circle → AngleTorus := fun _ u => AngleTorus.mk (Circle.exp t) u

variable {t : ℝ} {k : Fin 1} {p : AngleTorus}

theorem velocity_level (t : ℝ) (k : Fin 1) (s : Circle) : velocity (level t k) s = 1 :=
  AngleTorus.deriv_chartAt_fst _ s

theorem velocity_column (t : ℝ) (k : Fin 1) (s : Circle) : velocity (column t k) s = I :=
  AngleTorus.deriv_chartAt_snd _ s

theorem isCurveFamily_level (t : ℝ) : IsCurveFamily (level t) where
  injective _ _ _ h := congrArg Prod.fst h
  disjoint i j hij := absurd (Subsingleton.elim i j) hij
  contMDiff _ := (AngleTorus.contMDiff_fst _).of_le (WithTop.coe_le_coe.2 le_top)
  velocity_ne_zero _ _ := by simp [velocity_level]

theorem isCurveFamily_column (t : ℝ) : IsCurveFamily (column t) where
  injective _ _ _ h := congrArg Prod.snd h
  disjoint i j hij := absurd (Subsingleton.elim i j) hij
  contMDiff _ := (AngleTorus.contMDiff_snd _).of_le (WithTop.coe_le_coe.2 le_top)
  velocity_ne_zero _ _ := by simp [velocity_column]

theorem crosses_level_column (s t : ℝ) :
    Crosses (level s) (column t) ∧ Crosses (column t) (level s) :=
  ⟨fun _ _ _ _ _ => by simp [velocity_level, velocity_column],
    fun _ _ _ _ _ => by simp [velocity_level, velocity_column]⟩

/-- A point lies on the circle when its angle is right. -/
theorem mem_range_level : p ∈ range (level t k) ↔ p.2 = Circle.exp t :=
  ⟨by rintro ⟨u, rfl⟩; rfl, fun h => ⟨p.1, Prod.ext rfl h.symm⟩⟩

theorem mem_range_column : p ∈ range (column t k) ↔ p.1 = Circle.exp t :=
  ⟨by rintro ⟨u, rfl⟩; rfl, fun h => ⟨p.2, Prod.ext h.symm rfl⟩⟩

/-- The circles have constant tangent vectors. -/
theorem isTangentVector_level (hp : p ∈ range (level t k)) :
    IsTangentVector (range (level t k)) p 1 := by
  obtain ⟨u, rfl⟩ := hp
  simpa [velocity_level] using
    isTangentVector_range_real_mul ((isCurveFamily_level t).contMDiff k) u 1

theorem isTangentVector_column (hp : p ∈ range (column t k)) :
    IsTangentVector (range (column t k)) p I := by
  obtain ⟨u, rfl⟩ := hp
  simpa [velocity_column] using
    isTangentVector_range_real_mul ((isCurveFamily_column t).contMDiff k) u 1

/-- The image of a point of the plane lies on a circle when its coordinate is right. -/
theorem proj_mem_level {w : ℂ} {r : ℝ} (h : w.im = r) : proj (π * w) ∈ range (level (π * r) k) :=
  mem_range_level.2 (by simp [proj, AngleTorus.mk, h])

theorem proj_mem_column {w : ℂ} {r : ℝ} (h : w.re = r) : proj (π * w) ∈ range (column (π * r) k) :=
  mem_range_column.2 (by simp [proj, AngleTorus.mk, h])

/-! ### The square -/

variable {f : ℂ} {z : closedBall (0 : ℂ) 1}

/-- The corners of the square on the torus. -/
theorem onTorus_square_corners (hf : ‖f‖ = 1) (hre : f.re < 0) (him : 0 < f.im)
    (z : closedBall (0 : ℂ) 1) :
    ((z : ℂ) = -I → onTorus (squareDisk f) z = fun _ => proj 0) ∧
      ((z : ℂ) = -1 → onTorus (squareDisk f) z = fun _ => proj (π * I)) ∧
      ((z : ℂ) = f → onTorus (squareDisk f) z = fun _ => proj (π * (1 + I))) ∧
      ((z : ℂ) = I → onTorus (squareDisk f) z = fun _ => proj π) := by
  obtain ⟨h1, h2, h3, h4⟩ := squareMap_corners hf hre him
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> funext _ <;>
    show proj (π * squareMap f z) = _
  · rw [h, h1, mul_zero]
  · rw [h, h2]
  · rw [h, h3]
  · rw [h, h4, mul_one]

/-- The edges of the square on the torus. -/
theorem onTorus_square_mem (hf : ‖f‖ = 1) (hre : f.re < 0) (him : 0 < f.im)
    (hz : ‖(z : ℂ)‖ = 1) :
    (0 ≤ (z : ℂ).re → onTorus (squareDisk f) z k ∈ range (level 0 k)) ∧
      ((z : ℂ).im ≤ 0 → onTorus (squareDisk f) z k ∈ range (column 0 k)) ∧
      ((z : ℂ).re ≤ 0 → 0 ≤ (z : ℂ).im → (z : ℂ).im ≤ f.im →
        onTorus (squareDisk f) z k ∈ range (level π k)) ∧
      (f.im ≤ (z : ℂ).im → onTorus (squareDisk f) z k ∈ range (column π k)) := by
  obtain ⟨h1, h2, h3, h4⟩ := squareMap_mem hf hre him hz
  refine ⟨fun h => ?_, fun h => ?_, fun h h' h'' => ?_, fun h => ?_⟩
  · exact mul_zero π ▸ proj_mem_level (h1 h)
  · exact mul_zero π ▸ proj_mem_column (h2 h)
  · exact mul_one π ▸ proj_mem_level (h3 h h' h'')
  · exact mul_one π ▸ proj_mem_column (h4 h)

/-! ### Angles -/

/-- In the constant frame the boundary angle along a circle of constant second angle is zero, and
along one of constant first angle it is `π`. -/
theorem isBoundaryAngle_circles {W : C(closedBall (0 : ℂ) 1, Fin 1 → AngleTorus)} {s₀ s₁ t : ℝ} :
    ((∀ θ ∈ Icc s₀ s₁, W (circlePt θ) 0 ∈ range (level t 0)) →
      IsBoundaryAngle (fun p : Fin 1 → AngleTorus => p) (fun k => range (level t k)) W
        (fun _ => ContinuousLinearMap.id ℂ (Fin 1 → ℂ)) s₀ s₁ fun _ => 0) ∧
      ((∀ θ ∈ Icc s₀ s₁, W (circlePt θ) 0 ∈ range (column t 0)) →
        IsBoundaryAngle (fun p : Fin 1 → AngleTorus => p) (fun k => range (column t k)) W
          (fun _ => ContinuousLinearMap.id ℂ (Fin 1 → ℂ)) s₀ s₁ fun _ => π) :=
  ⟨fun h => FloerAnalysis.TriangleModel.isBoundaryAngle_torus one_ne_zero h
      (fun p hp => isTangentVector_level (k := 0) hp) (by simp),
    fun h => FloerAnalysis.TriangleModel.isBoundaryAngle_torus I_ne_zero h
      (fun p hp => isTangentVector_column (k := 0) hp) (by simp)⟩

/-- The circles meet in right angles, in both orders. -/
theorem isCornerAngle_circles {s t : ℝ} :
    IsCornerAngle (fun q : Fin 1 → AngleTorus => q) (fun k => range (level s k))
        (fun k => range (column t k)) (fun _ => proj ⟨t, s⟩) (π / 2) ∧
      IsCornerAngle (fun q : Fin 1 → AngleTorus => q) (fun k => range (column t k))
        (fun k => range (level s k)) (fun _ => proj ⟨t, s⟩) (π / 2) := by
  have h : proj ⟨t, s⟩ ∈ range (level s 0) := mem_range_level.2 rfl
  have h' : proj ⟨t, s⟩ ∈ range (column t 0) := mem_range_column.2 rfl
  exact ⟨PlaneModel.lineAngle_one_I ▸ FloerAnalysis.TriangleModel.isCornerAngle_torus h
      (isTangentVector_level h) one_ne_zero (isTangentVector_column h') I_ne_zero,
    PlaneModel.lineAngle_I_one ▸ FloerAnalysis.TriangleModel.isCornerAngle_torus h'
      (isTangentVector_column h') I_ne_zero (isTangentVector_level h) one_ne_zero⟩

/-- The boundary angles of the square in the constant frame. -/
theorem isBoundaryAngle_square (hf : ‖f‖ = 1) (hre : f.re < 0) (him : 0 < f.im) :
    (IsBoundaryAngle (fun p : Fin 1 → AngleTorus => p) (fun k => range (level 0 k))
        (onTorus (squareDisk f)) (fun _ => ContinuousLinearMap.id ℂ (Fin 1 → ℂ)) (-(π / 2)) (π / 2)
        fun _ => 0) ∧
      (IsBoundaryAngle (fun p : Fin 1 → AngleTorus => p) (fun k => range (column π k))
        (onTorus (squareDisk f)) (fun _ => ContinuousLinearMap.id ℂ (Fin 1 → ℂ)) (π / 2) f.arg
        fun _ => π) ∧
      (IsBoundaryAngle (fun p : Fin 1 → AngleTorus => p) (fun k => range (level π k))
        (onTorus (squareDisk f)) (fun _ => ContinuousLinearMap.id ℂ (Fin 1 → ℂ)) f.arg π
        fun _ => 0) ∧
      IsBoundaryAngle (fun p : Fin 1 → AngleTorus => p) (fun k => range (column 0 k))
        (onTorus (squareDisk f)) (fun _ => ContinuousLinearMap.id ℂ (Fin 1 → ℂ)) π (3 * π / 2)
        fun _ => π := by
  obtain ⟨t1, t2⟩ := arg_mem_of_neg_of_pos hre him
  have e := (exp_arg_of_norm_eq_one hf).2
  have hm := fun θ => onTorus_square_mem (k := 0) hf hre him (norm_circlePt θ)
  have hπ := Real.pi_pos
  refine ⟨isBoundaryAngle_circles.1 fun θ hθ => (hm θ).1 ?_,
    isBoundaryAngle_circles.2 fun θ hθ => (hm θ).2.2.2 ?_,
    isBoundaryAngle_circles.1 fun θ hθ => (hm θ).2.2.1 ?_ ?_ ?_,
    isBoundaryAngle_circles.2 fun θ hθ => (hm θ).2.1 ?_⟩
  · rw [re_circlePt]
    exact Real.cos_nonneg_of_mem_Icc hθ
  · rw [im_circlePt, ← e]
    exact sin_le_sin_of_le hθ.1 hθ.2 t2.le
  · rw [re_circlePt]
    exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [hθ.1]) (by linarith [hθ.2])
  · rw [im_circlePt]
    exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1]) hθ.2
  · rw [im_circlePt, ← e]
    exact sin_le_sin_of_le t1.le hθ.1 hθ.2
  · rw [im_circlePt, ← Real.sin_sub_two_pi]
    exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [hθ.2]) (by linarith [hθ.1])

end Published5
