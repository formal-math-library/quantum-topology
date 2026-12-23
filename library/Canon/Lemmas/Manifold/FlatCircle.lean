/-
The unit circle of a plane in space, and how smooth closed curves cross a plane.
-/
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Manifold.Period

/-!
# A closed curve that crosses a plane in both directions

The unit circle of the plane `z = 0` in `ℝ³` is an embedded smooth circle.  It crosses the plane
`x = 0` twice, in opposite directions, and is parallel to this plane in two other points.  Every
smooth closed curve is parallel to the plane `x = 0` somewhere, and if it meets this plane, then it
does not always cross it towards growing `x`.

## Main definitions and results

* `Manifold.flatCircle`: the circle as a smooth map.
* `Manifold.angularForm_flatCircle_ne_zero`: it crosses the plane `x = 0` transversely.
* `Manifold.exists_angularForm_eq_zero`: a smooth closed curve is parallel to the plane `x = 0`
  somewhere.
* `Manifold.exists_angularForm_nonpos`: a smooth closed curve does not cross this plane in one
  direction only.
-/

open Set Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

/-- The unit circle of the plane `z = 0`, as a smooth map from the circle to `ℝ³`. -/
def flatCircle : C^∞⟮𝓡 1, Circle; 𝓡 3, EuclideanSpace ℝ (Fin 3)⟯ :=
  ⟨fun z => !₂[(z : ℂ).re, (z : ℂ).im, 0], by
    have h : ContDiff ℝ ∞ fun w : ℂ => (!₂[w.re, w.im, 0] : EuclideanSpace ℝ (Fin 3)) := by
      refine contDiff_euclidean.2 fun i => ?_
      fin_cases i
      · exact Complex.reCLM.contDiff
      · exact Complex.imCLM.contDiff
      · exact contDiff_const
    exact h.contMDiff.comp Manifold.contMDiff_circle_coe⟩

theorem flatCircle_exp (t : ℝ) :
    flatCircle (Circle.exp t) = !₂[Real.cos t, Real.sin t, 0] := by
  show !₂[(Circle.exp t : ℂ).re, (Circle.exp t : ℂ).im, 0] = _
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- The circle is embedded. -/
theorem isEmbedding_flatCircle : IsEmbedding flatCircle := by
  refine (flatCircle.contMDiff.continuous.isClosedEmbedding fun z w h => ?_).isEmbedding
  exact Circle.ext (Complex.ext (congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h)
    (congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) h))

/-- The velocity of a smooth closed curve in space is computed coordinate by coordinate. -/
theorem hasDerivAt_coord (c : C^∞⟮𝓡 1, Circle; 𝓡 3, EuclideanSpace ℝ (Fin 3)⟯) (t : ℝ)
    (i : Fin 3) : HasDerivAt (fun s : ℝ => c (Circle.exp s) i)
      ((show EuclideanSpace ℝ (Fin 3) from
        mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s : ℝ => c (Circle.exp s)) t (1 : ℝ)) i) t := by
  have hc : ContDiff ℝ ∞ fun s : ℝ => c (Circle.exp s) :=
    (c.contMDiff.comp contMDiff_circleExp).contDiff
  rw [mfderiv_eq_fderiv]
  exact ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp t
    (hc.differentiable (by simp) t).hasFDerivAt).hasDerivAt

/-- The velocity of the circle. -/
theorem mfderiv_flatCircle (t : ℝ) :
    (show EuclideanSpace ℝ (Fin 3) from
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s : ℝ => flatCircle (Circle.exp s)) t (1 : ℝ)) =
      !₂[-Real.sin t, Real.cos t, 0] := by
  have h : ∀ i, (fun s : ℝ => flatCircle (Circle.exp s) i) =
      fun s => (!₂[Real.cos s, Real.sin s, 0] : EuclideanSpace ℝ (Fin 3)) i := fun i =>
    funext fun s => by rw [flatCircle_exp]
  ext i
  refine (hasDerivAt_coord flatCircle t i).unique (h i ▸ ?_)
  fin_cases i
  · exact Real.hasDerivAt_cos t
  · exact Real.hasDerivAt_sin t
  · exact hasDerivAt_const t (0 : ℝ)

/-- The circle is immersed. -/
theorem mfderiv_flatCircle_ne_zero (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s : ℝ => flatCircle (Circle.exp s)) t (1 : ℝ) ≠ 0 := fun h => by
  have h' := (mfderiv_flatCircle t).symm.trans h
  have h0 : -Real.sin t = 0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h'
  have h1 : Real.cos t = 0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) h'
  nlinarith [Real.sin_sq_add_cos_sq t]

/-- The angular form of the function `exp (i x)` on `ℝ³` is `dx / 2π`. -/
theorem angularForm_exp_coord (y v : EuclideanSpace ℝ (Fin 3)) :
    angularForm (𝓡 3) (fun p : EuclideanSpace ℝ (Fin 3) => Complex.exp (p 0 * Complex.I)) y
      (fun _ => v) = (2 * Real.pi)⁻¹ * v 0 := by
  have h : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 3) => Complex.exp (p 0 * Complex.I))
      (Complex.exp (y 0 * Complex.I) •
        Complex.I • (Complex.ofRealCLM ∘L EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3))) y :=
    (((Complex.ofRealCLM ∘L EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt).mul_const
      Complex.I).cexp
  have hv : mfderiv (𝓡 3) 𝓘(ℝ, ℂ)
      (fun p : EuclideanSpace ℝ (Fin 3) => Complex.exp (p 0 * Complex.I)) y v =
        Complex.exp (y 0 * Complex.I) * (Complex.I * (v 0 : ℂ)) := by
    rw [mfderiv_eq_fderiv, h.fderiv]
    rfl
  refine congrArg ((2 * Real.pi)⁻¹ * ·) ?_
  refine (congrArg (fun z : ℂ => (starRingEnd ℂ (Complex.exp (y 0 * Complex.I)) * z).im)
    hv).trans ?_
  show (starRingEnd ℂ (Complex.exp (y 0 * Complex.I)) *
    (Complex.exp (y 0 * Complex.I) * (Complex.I * (v 0 : ℂ)))).im = v 0
  rw [← mul_assoc, Complex.conj_mul', Complex.norm_exp_ofReal_mul_I]
  simp

/-- The circle crosses the plane `x = 0` transversely. -/
theorem angularForm_flatCircle_ne_zero {t : ℝ}
    (h : Complex.exp (flatCircle (Circle.exp t) 0 * Complex.I) = 1) :
    angularForm (𝓡 3) (fun p : EuclideanSpace ℝ (Fin 3) => Complex.exp (p 0 * Complex.I))
      (flatCircle (Circle.exp t)) (fun _ =>
        mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s : ℝ => flatCircle (Circle.exp s)) t (1 : ℝ)) ≠ 0 := by
  have hx : flatCircle (Circle.exp t) 0 = Real.cos t := by rw [flatCircle_exp]; rfl
  have hc : Real.sin (Real.cos t) = 0 := by
    have := congrArg Complex.im h
    rwa [hx, Complex.exp_ofReal_mul_I_im, Complex.one_im] at this
  have h0 : Real.cos t = 0 := by
    have hp := Real.two_le_pi
    refine (Real.sin_eq_zero_iff_of_lt_of_lt ?_ ?_).1 hc
    · linarith [Real.neg_one_le_cos t]
    · linarith [Real.cos_le_one t]
  have h1 : Real.sin t ≠ 0 := fun h1 => by nlinarith [Real.sin_sq_add_cos_sq t]
  refine (angularForm_exp_coord _ _).trans_ne ?_
  refine mul_ne_zero (inv_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)) ?_
  exact (congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) (mfderiv_flatCircle t)).trans_ne
    (neg_ne_zero.2 h1)

/-- A smooth closed curve in space is parallel to the plane `x = 0` somewhere. -/
theorem exists_angularForm_eq_zero (c : C^∞⟮𝓡 1, Circle; 𝓡 3, EuclideanSpace ℝ (Fin 3)⟯) :
    ∃ t : ℝ, angularForm (𝓡 3)
      (fun p : EuclideanSpace ℝ (Fin 3) => Complex.exp (p 0 * Complex.I)) (c (Circle.exp t))
      (fun _ => mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s : ℝ => c (Circle.exp s)) t (1 : ℝ)) = 0 := by
  obtain ⟨t, -, ht⟩ := exists_deriv_eq_zero (f := fun s => c (Circle.exp s) 0)
    (show (0 : ℝ) < 2 * Real.pi by positivity)
    (fun s _ => (hasDerivAt_coord c s 0).continuousAt.continuousWithinAt)
    (by rw [Circle.exp_two_pi, Circle.exp_zero])
  refine ⟨t, (angularForm_exp_coord _ _).trans ?_⟩
  rw [(hasDerivAt_coord c t 0).deriv] at ht
  rw [ht, mul_zero]

/-- A smooth closed curve in space that meets the plane `x = 0` does not always cross it towards
growing `x`. -/
theorem exists_angularForm_nonpos (c : C^∞⟮𝓡 1, Circle; 𝓡 3, EuclideanSpace ℝ (Fin 3)⟯) {a : ℝ}
    (ha : c (Circle.exp a) 0 = 0) :
    ∃ t : ℝ, c (Circle.exp t) 0 = 0 ∧ angularForm (𝓡 3)
      (fun p : EuclideanSpace ℝ (Fin 3) => Complex.exp (p 0 * Complex.I)) (c (Circle.exp t))
      (fun _ => mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s : ℝ => c (Circle.exp s)) t (1 : ℝ)) ≤ 0 := by
  set f : ℝ → ℝ := fun s => c (Circle.exp s) 0 with hf
  have hd := fun t => hasDerivAt_coord c t 0
  have hcont : Continuous f := continuous_iff_continuousAt.2 fun t => (hd t).continuousAt
  suffices h : ∃ t, f t = 0 ∧ (show EuclideanSpace ℝ (Fin 3) from
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s : ℝ => c (Circle.exp s)) t (1 : ℝ)) 0 ≤ 0 by
    obtain ⟨t, h0, h1⟩ := h
    exact ⟨t, h0, (angularForm_exp_coord _ _).trans_le
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) h1)⟩
  by_cases hm : ∀ x, f x ≤ 0
  · have hmax : IsLocalMax f a := Eventually.of_forall fun x => (hm x).trans ha.ge
    exact ⟨a, ha, (hmax.hasDerivAt_eq_zero (hd a)).le⟩
  push Not at hm
  obtain ⟨m, hm⟩ := hm
  obtain ⟨k, hk⟩ := exists_nat_ge ((m - a) / (2 * Real.pi))
  have hS : (Ici m ∩ {x | f x ≤ 0}).Nonempty := by
    refine ⟨a + k * (2 * Real.pi), ?_, ?_⟩
    · rw [div_le_iff₀ (by positivity)] at hk
      exact mem_Ici.2 (by linarith)
    · show c (Circle.exp (a + k * (2 * Real.pi))) 0 ≤ 0
      rw [Circle.periodic_exp.nat_mul k a]
      exact ha.le
  have hb : BddBelow (Ici m ∩ {x | f x ≤ 0}) := ⟨m, fun x hx => hx.1⟩
  have hz := (isClosed_Ici.inter (isClosed_le hcont continuous_const)).csInf_mem hS hb
  set z := sInf (Ici m ∩ {x | f x ≤ 0})
  have hpos : ∀ x ∈ Ico m z, 0 < f x := fun x hx => not_le.1 fun h =>
    notMem_of_lt_csInf hx.2 hb ⟨hx.1, h⟩
  have hmz : m < z := lt_of_le_of_ne hz.1 fun e => (hm.trans_eq (congrArg f e)).not_ge hz.2
  have hnhds : Ico m z ∈ 𝓝[<] z := Ico_mem_nhdsLT hmz
  have h0 : f z = 0 := le_antisymm hz.2 (ge_of_tendsto
    (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (mem_of_superset hnhds fun x (hx : x ∈ Ico m z) => (hpos x hx).le))
  refine ⟨z, h0, ?_⟩
  have hmin : IsLocalMinOn f (Iic z) z := by
    refine mem_of_superset (Icc_mem_nhdsLE hmz) fun x hx => ?_
    show f z ≤ f x
    rcases hx.2.eq_or_lt with rfl | h
    · exact le_rfl
    · exact h0.trans_le (hpos x ⟨hx.1, h⟩).le
  have h1 := hmin.hasFDerivWithinAt_nonneg (hd z).hasFDerivAt.hasFDerivWithinAt (y := -1)
    (mem_posTangentConeAt_of_segment_subset
      ((convex_Iic z).segment_subset (mem_Iic.2 le_rfl) (mem_Iic.2 (by linarith))))
  simpa using h1

end Manifold
