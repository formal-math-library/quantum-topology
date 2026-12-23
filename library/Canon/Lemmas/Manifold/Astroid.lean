/-
A smooth closed curve with cusps.
-/
import Canon.Lemmas.Manifold.ImmersionCriterion

/-!
# The astroid

The astroid `t ↦ (cos³ t, sin³ t, 0)` is a smooth injective map from the circle to `ℝ³` whose image
has four cusps.  The image is no smoothly embedded circle: every smooth map from the circle into it
stands still where it passes the cusp `(1, 0, 0)`.

## Main definitions and results

* `Manifold.astroid`: the astroid as a smooth map from the circle.
* `Manifold.isEmbedding_astroid`: it is a topological embedding.
* `Manifold.mfderiv_eq_zero_of_mem_astroid`: a smooth map from the circle into the image of the
  astroid has velocity zero at the cusp.
* `Manifold.exists_mfderiv_eq_zero_of_range_astroid`: the image of the astroid is no union of
  immersed circles.
-/

open Set Topology Asymptotics
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

/-- The astroid of the plane `z = 0`: the smooth map `z ↦ ((re z)³, (im z)³, 0)` from the circle to
`ℝ³`, that is `t ↦ (cos³ t, sin³ t, 0)`. -/
def astroid : C^∞⟮𝓡 1, Circle; 𝓡 3, EuclideanSpace ℝ (Fin 3)⟯ :=
  ⟨fun z => !₂[(z : ℂ).re ^ 3, (z : ℂ).im ^ 3, 0], by
    have h : ContDiff ℝ ∞ fun w : ℂ => (!₂[w.re ^ 3, w.im ^ 3, 0] : EuclideanSpace ℝ (Fin 3)) := by
      refine contDiff_euclidean.2 fun i => ?_
      fin_cases i
      · exact Complex.reCLM.contDiff.pow 3
      · exact Complex.imCLM.contDiff.pow 3
      · exact contDiff_const
    exact h.contMDiff.comp Manifold.contMDiff_circle_coe⟩

theorem astroid_apply (z : Circle) :
    astroid z = !₂[(z : ℂ).re ^ 3, (z : ℂ).im ^ 3, 0] :=
  rfl

/-- The astroid is a topological embedding of the circle. -/
theorem isEmbedding_astroid : IsEmbedding astroid := by
  refine (astroid.contMDiff.continuous.isClosedEmbedding fun z w h => ?_).isEmbedding
  have h0 : (z : ℂ).re ^ 3 = (w : ℂ).re ^ 3 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h
  have h1 : (z : ℂ).im ^ 3 = (w : ℂ).im ^ 3 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) h
  have h3 : Odd 3 := by decide
  exact Circle.ext (Complex.ext (h3.strictMono_pow.injective h0) (h3.strictMono_pow.injective h1))

/-- The image of the astroid passes the cusp `(1, 0, 0)`. -/
theorem cusp_mem_range_astroid :
    (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈ range astroid :=
  ⟨1, by rw [astroid_apply]; simp⟩

/-- Near the cusp the astroid lies to the left of it, and its height is small against the distance
from the cusp. -/
theorem sq_le_of_mem_range_astroid {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ range astroid) :
    p 0 ≤ 1 ∧ p 1 ^ 2 ≤ (2 * (p 0 - 1)) ^ 2 ∧ p 2 = 0 := by
  obtain ⟨z, rfl⟩ := hp
  have hz : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
    have := Circle.normSq_coe z
    rw [Complex.normSq_apply] at this
    linarith
  set a := (z : ℂ).re
  set b := (z : ℂ).im
  have h : -1 ≤ a ∧ a ≤ 1 := abs_le.1 ((sq_le_one_iff_abs_le_one a).1 (by nlinarith [sq_nonneg b]))
  have ha : a ^ 3 ≤ a ^ 2 := by nlinarith [mul_nonneg (sq_nonneg a) (sub_nonneg.2 h.2)]
  have hl : -1 ≤ a ^ 3 := by nlinarith [mul_nonneg (sq_nonneg a) (neg_le_iff_add_nonneg.1 h.1)]
  refine ⟨show a ^ 3 ≤ 1 by nlinarith [sq_nonneg b], ?_, rfl⟩
  show (b ^ 3) ^ 2 ≤ (2 * (a ^ 3 - 1)) ^ 2
  have h1 : b ^ 2 ≤ 1 - a ^ 3 := by linarith
  have h2 : (b ^ 2) ^ 3 ≤ (1 - a ^ 3) ^ 3 := pow_le_pow_left₀ (sq_nonneg b) h1 3
  nlinarith [sq_nonneg (1 - a ^ 3), mul_nonneg (sq_nonneg (1 - a ^ 3)) (by linarith : 0 ≤ 1 + a ^ 3)]

/-- A curve in the image of the astroid that passes the cusp `(1, 0, 0)`, and is differentiable
there in the first coordinate, has velocity zero at the cusp. -/
theorem hasDerivAt_zero_of_mem_astroid {c : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hr : ∀ s, c s ∈ range astroid) (ht : c t = !₂[1, 0, 0])
    (hd : DifferentiableAt ℝ (fun s => c s 0) t) : HasDerivAt c 0 t := by
  have h0 : c t 0 = 1 := by rw [ht]; rfl
  have h1 : c t 1 = 0 := by rw [ht]; rfl
  have hx : HasDerivAt (fun s => c s 0) 0 t := by
    have hm : IsLocalMax (fun s => c s 0) t :=
      Filter.Eventually.of_forall fun s => (sq_le_of_mem_range_astroid (hr s)).1.trans h0.ge
    exact hm.deriv_eq_zero ▸ hd.hasDerivAt
  have hx' : (fun s => c s 0 - 1) =o[𝓝 t] fun s => s - t := by
    have := hasDerivAt_iff_isLittleO.1 hx
    simpa [h0] using this
  have hy : HasDerivAt (fun s => c s 1) 0 t := by
    refine hasDerivAt_iff_isLittleO.2 ?_
    have hb : (fun s => c s 1) =O[𝓝 t] fun s => c s 0 - 1 :=
      IsBigO.of_bound 2 (Filter.Eventually.of_forall fun s => by
        have h := sq_le_sq.1 (sq_le_of_mem_range_astroid (hr s)).2.1
        rwa [abs_mul, abs_two] at h)
    simpa [h1] using hb.trans_isLittleO hx'
  have hz : HasDerivAt (fun s => c s 2) 0 t := by
    have : (fun s => c s 2) = fun _ => 0 := funext fun s => (sq_le_of_mem_range_astroid (hr s)).2.2
    exact this ▸ hasDerivAt_const t 0
  have hi : ∀ i, HasDerivAt (fun s => c s i) 0 t := fun i => by
    fin_cases i
    exacts [hx, hy, hz]
  have h : HasFDerivWithinAt c (0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) univ t :=
    hasFDerivWithinAt_euclidean.2 fun i => by
      simpa [hasDerivAt_iff_hasFDerivAt] using hi i
  simpa [hasDerivAt_iff_hasFDerivAt] using h

/-- **No smooth circle has a cusp**: a smooth map from the circle whose image lies in that of the
astroid has velocity zero where it passes the cusp `(1, 0, 0)`. -/
theorem mfderiv_eq_zero_of_mem_astroid {c : C^∞⟮𝓡 1, Circle; 𝓡 3, EuclideanSpace ℝ (Fin 3)⟯}
    (hr : range c ⊆ range astroid) {t : ℝ} (ht : c (Circle.exp t) = !₂[1, 0, 0]) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s : ℝ => c (Circle.exp s)) t (1 : ℝ) = 0 := by
  have hc : ContDiff ℝ ∞ fun s : ℝ => c (Circle.exp s) :=
    (c.contMDiff.comp contMDiff_circleExp).contDiff
  have h := hasDerivAt_zero_of_mem_astroid (c := fun s => c (Circle.exp s))
    (fun s => hr (mem_range_self _)) ht
    ((contDiff_euclidean.1 hc 0).differentiable (by simp)).differentiableAt
  rw [mfderiv_eq_fderiv]
  exact h.deriv

/-- The image of the astroid is no union of immersed circles: if smooth maps from the circle cover
exactly this image, then one of them stands still somewhere. -/
theorem exists_mfderiv_eq_zero_of_range_astroid {ι : Type*}
    {c : ι → C^∞⟮𝓡 1, Circle; 𝓡 3, EuclideanSpace ℝ (Fin 3)⟯}
    (h : range astroid = ⋃ k, range (c k)) :
    ∃ (k : ι) (t : ℝ),
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s : ℝ => c k (Circle.exp s)) t (1 : ℝ) = 0 := by
  obtain ⟨k, z, hz⟩ := mem_iUnion.1 (h ▸ cusp_mem_range_astroid)
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  exact ⟨k, t, mfderiv_eq_zero_of_mem_astroid (h ▸ subset_iUnion (fun k => range (c k)) k) hz⟩

end Manifold
