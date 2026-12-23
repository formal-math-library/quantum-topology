import Canon.Topology.ManifoldGraph.Overlap
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# A kink and a straight arc in the plane

Two labelled graphs in `ℂ` that agree off the open disc of radius `2` about the origin:

* `arcGraph`, the straight edge from `-3` to `3`;
* `kinkGraph`, the same edge with a kink: it runs from `-3` along the real axis, bends into the
  origin with slope `1`, goes once round a lobe in the upper half plane, passes the origin again
  with slope `-1` and returns to the real axis, which it follows to `3`.

The file records what a first Reidemeister move between the two needs at the level of graphs: the
tangents at the double point, the points on the circle of radius `2`, the parts inside the closed
disc, and the agreement off the open disc.  It does not use crossings, so that it can be read over
any definition of diagrams with crossings built on `LabeledManifoldGraph`.
-/

open Set Metric
open scoped Manifold ContDiff

namespace ManifoldGraph.KinkModel

/-! ### The bent strands -/

/-- The cut-off `x ↦ smoothTransition (2 - 2 x²)`: it is `1` at `0` and `0` off `(-1, 1)`. -/
noncomputable def cutoff (x : ℝ) : ℝ := Real.smoothTransition (2 - 2 * x ^ 2)

/-- The cut-off is smooth. -/
theorem contDiff_cutoff : ContDiff ℝ ∞ cutoff :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul (contDiff_id.pow 2)))

/-- The cut-off is `1` at the origin. -/
theorem cutoff_zero : cutoff 0 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)

/-- The cut-off vanishes off `(-1, 1)`. -/
theorem cutoff_of_one_le {x : ℝ} (hx : 1 ≤ |x|) : cutoff x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by nlinarith [sq_abs x, abs_nonneg x])

/-- The cut-off is nonnegative. -/
theorem cutoff_nonneg (x : ℝ) : 0 ≤ cutoff x := Real.smoothTransition.nonneg _

/-- The cut-off is at most `1`. -/
theorem cutoff_le_one (x : ℝ) : cutoff x ≤ 1 := Real.smoothTransition.le_one _

/-- The height `σ x χ(x)` of a strand that passes the origin with slope `σ` and is flat off
`(-1, 1)`; `χ` is `cutoff`. -/
noncomputable def bend (σ x : ℝ) : ℝ := σ * x * cutoff x

/-- The bent strand is smooth. -/
theorem contDiff_bend (σ : ℝ) : ContDiff ℝ ∞ (bend σ) :=
  (contDiff_const.mul contDiff_id).mul contDiff_cutoff

/-- The bent strand is flat off `(-1, 1)`. -/
theorem bend_of_one_le (σ : ℝ) {x : ℝ} (hx : 1 ≤ |x|) : bend σ x = 0 := by
  rw [bend, cutoff_of_one_le hx, mul_zero]

/-- The bent strand passes the origin. -/
theorem bend_zero (σ : ℝ) : bend σ 0 = 0 := by simp [bend]

/-- The bent strand has slope `σ` at the origin. -/
theorem hasDerivAt_bend_zero (σ : ℝ) : HasDerivAt (bend σ) σ 0 := by
  have h1 : HasDerivAt (fun x : ℝ => σ * x) σ 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul σ
  have h2 : HasDerivAt cutoff (deriv cutoff 0) 0 :=
    (contDiff_cutoff.differentiable (by simp)).differentiableAt.hasDerivAt
  exact (h1.mul h2).congr_deriv (by simp [cutoff_zero])

/-- The bent strand of slope at most `1` in size stays within the cone `|y| ≤ |x|`. -/
theorem abs_bend_le {σ : ℝ} (hσ : |σ| ≤ 1) (x : ℝ) : |bend σ x| ≤ |x| := by
  rw [bend, abs_mul, abs_mul, abs_of_nonneg (cutoff_nonneg x)]
  calc |σ| * |x| * cutoff x ≤ 1 * |x| * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_right hσ (abs_nonneg x)) (cutoff_le_one x)
          (cutoff_nonneg x) (by positivity)
    _ = |x| := by ring

/-- The bent strand lies on or below the axis where `σ x ≤ 0`. -/
theorem bend_nonpos {σ x : ℝ} (h : σ * x ≤ 0) : bend σ x ≤ 0 :=
  mul_nonpos_of_nonpos_of_nonneg h (cutoff_nonneg x)

/-- The point `(x, f x)` of the graph of `f`. -/
def graphPt (f : ℝ → ℝ) (x : ℝ) : ℂ := ⟨x, f x⟩

/-- The graph point as a complex number built from reals. -/
theorem graphPt_eq (f : ℝ → ℝ) (x : ℝ) : graphPt f x = (x : ℂ) + (f x : ℂ) * Complex.I :=
  Complex.ext (by simp [graphPt]) (by simp [graphPt])

/-- The graph of a continuous function is a continuous curve. -/
theorem continuous_graphPt {f : ℝ → ℝ} (hf : Continuous f) : Continuous (graphPt f) := by
  have : graphPt f = fun x : ℝ => (x : ℂ) + (f x : ℂ) * Complex.I := funext (graphPt_eq f)
  rw [this]; fun_prop

/-- The squared norm of a graph point. -/
theorem sq_norm_graphPt (f : ℝ → ℝ) (x : ℝ) : ‖graphPt f x‖ ^ 2 = x ^ 2 + f x ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; simp [graphPt]; ring

/-- A graph edge `t ↦ (a + ℓ t, f (a + ℓ t))` of a smooth function is smooth. -/
theorem contDiff_graphEdge {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (a ℓ : ℝ) :
    ContDiff ℝ ∞ fun t : ℝ => graphPt f (a + ℓ * t) := by
  have hof : ContDiff ℝ ∞ ((↑) : ℝ → ℂ) := Complex.ofRealCLM.contDiff
  have hx : ContDiff ℝ ∞ fun t : ℝ => a + ℓ * t := by fun_prop
  simp only [graphPt_eq]
  exact (hof.comp hx).add ((hof.comp (hf.comp hx)).mul contDiff_const)

/-- The derivative of a graph edge. -/
theorem hasDerivAt_graphEdge {f : ℝ → ℝ} {f' a ℓ t : ℝ} (hf : HasDerivAt f f' (a + ℓ * t)) :
    HasDerivAt (fun t : ℝ => graphPt f (a + ℓ * t)) (ℓ • (⟨1, f'⟩ : ℂ)) t := by
  have hx : HasDerivAt (fun t : ℝ => a + ℓ * t) ℓ t := by
    simpa using ((hasDerivAt_id t).const_mul ℓ).const_add a
  have hfx : HasDerivAt (fun t : ℝ => f (a + ℓ * t)) (f' * ℓ) t := hf.comp t hx
  simp only [graphPt_eq]
  exact (hx.ofReal_comp.add (hfx.ofReal_comp.mul_const Complex.I)).congr_deriv
    (Complex.ext (by simp) (by simp; ring))

/-- A point of a bent strand at distance at least `1` from the origin lies on the real axis. -/
theorem graphPt_bend_of_one_le (σ : ℝ) {x : ℝ} (hx : 1 ≤ |x|) : graphPt (bend σ) x = (x : ℂ) := by
  apply Complex.ext <;> simp [graphPt, bend_of_one_le σ hx]

/-- The norm of a point of a bent strand against `2`: it compares as the abscissa does. -/
theorem norm_graphPt_bend_cmp {σ : ℝ} (hσ : |σ| ≤ 1) (x : ℝ) :
    (‖graphPt (bend σ) x‖ < 2 ↔ |x| < 2) ∧ (‖graphPt (bend σ) x‖ ≤ 2 ↔ |x| ≤ 2) ∧
      (‖graphPt (bend σ) x‖ = 2 ↔ |x| = 2) := by
  have hn := sq_norm_graphPt (bend σ) x
  have h0 := norm_nonneg (graphPt (bend σ) x)
  have hax := abs_nonneg x
  have hx2 := sq_abs x
  by_cases h1 : 1 ≤ |x|
  · rw [bend_of_one_le σ h1] at hn
    refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
      <;> nlinarith
  · replace h1 := not_le.1 h1
    have hb := abs_bend_le hσ x
    have hb2 : bend σ x ^ 2 ≤ x ^ 2 := by
      rw [← sq_abs (bend σ x), ← hx2]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
    have hlt : ‖graphPt (bend σ) x‖ < 2 := by nlinarith
    exact ⟨iff_of_true hlt (by linarith), iff_of_true hlt.le (by linarith),
      iff_of_false hlt.ne (by linarith)⟩

/-! ### The lobe -/

/-- The lobe `t ↦ 3 (t - t²) ((1 - 2t) + i)`: a loop at the origin in the upper half plane, leaving
with velocity `3 (1 + i)` and returning with velocity `3 (1 - i)`. -/
def lobe (t : ℝ) : ℂ := ⟨3 * (t - t ^ 2) * (1 - 2 * t), 3 * (t - t ^ 2)⟩

/-- The velocity of the lobe. -/
def lobeDeriv (t : ℝ) : ℂ := ⟨3 * (1 - 6 * t + 6 * t ^ 2), 3 * (1 - 2 * t)⟩

/-- The lobe as a function into `ℂ` built from real polynomials. -/
theorem lobe_eq : lobe = fun t : ℝ =>
    ((3 * (t - t ^ 2) * (1 - 2 * t) : ℝ) : ℂ) + ((3 * (t - t ^ 2) : ℝ) : ℂ) * Complex.I :=
  funext fun t => Complex.ext (by
      simp only [lobe, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]; ring) (by
      simp only [lobe, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]; ring)

/-- The lobe is smooth. -/
theorem contDiff_lobe : ContDiff ℝ ∞ lobe := by
  have hof : ContDiff ℝ ∞ ((↑) : ℝ → ℂ) := Complex.ofRealCLM.contDiff
  have h1 : ContDiff ℝ ∞ fun t : ℝ => 3 * (t - t ^ 2) * (1 - 2 * t) := by fun_prop
  have h2 : ContDiff ℝ ∞ fun t : ℝ => 3 * (t - t ^ 2) := by fun_prop
  rw [lobe_eq]
  exact (hof.comp h1).add ((hof.comp h2).mul contDiff_const)

/-- The derivative of the lobe. -/
theorem hasDerivAt_lobe (t : ℝ) : HasDerivAt lobe (lobeDeriv t) t := by
  have h0 : HasDerivAt (fun t : ℝ => t - t ^ 2) (1 - 2 * t) t :=
    ((hasDerivAt_id' t).sub (hasDerivAt_pow 2 t)).congr_deriv (by norm_num)
  have h1 : HasDerivAt (fun t : ℝ => 3 * (t - t ^ 2) * (1 - 2 * t))
      (3 * (1 - 6 * t + 6 * t ^ 2)) t :=
    ((h0.const_mul 3).mul (((hasDerivAt_id' t).const_mul 2).const_sub 1)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun t : ℝ => 3 * (t - t ^ 2)) (3 * (1 - 2 * t)) t := h0.const_mul 3
  rw [lobe_eq]
  exact (h1.ofReal_comp.add (h2.ofReal_comp.mul_const Complex.I)).congr_deriv
    (Complex.ext (by
      simp only [lobeDeriv, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]; ring) (by
      simp only [lobeDeriv, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]; ring))

/-- The lobe stays inside the open disc of radius `2`. -/
theorem norm_lobe_lt {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ‖lobe t‖ < 2 := by
  have hn : ‖lobe t‖ ^ 2 = (3 * (t - t ^ 2) * (1 - 2 * t)) ^ 2 + (3 * (t - t ^ 2)) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [lobe]; ring
  have hu0 : 0 ≤ t - t ^ 2 := by nlinarith [ht.1, ht.2]
  have hu1 : t - t ^ 2 ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
  have hv : (1 - 2 * t) ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
  have hu2 : (t - t ^ 2) ^ 2 ≤ 1 / 16 := by nlinarith
  have : ‖lobe t‖ ^ 2 ≤ 9 / 8 := by
    rw [hn]; nlinarith [mul_nonneg (sq_nonneg (t - t ^ 2)) (sq_nonneg (1 - 2 * t))]
  nlinarith [norm_nonneg (lobe t)]

/-! ### The edges of the kink and of the arc -/

/-- The three edges of the kink: from `-3` into the origin, the lobe, from the origin to `3`. -/
noncomputable def kinkEdge : Fin 3 → ℝ → ℂ
  | 0 => fun t => graphPt (bend 1) (-3 + 3 * t)
  | 1 => lobe
  | 2 => fun t => graphPt (bend (-1)) (0 + 3 * t)

/-- The velocities of the edges of the kink. -/
noncomputable def kinkVel : Fin 3 → ℝ → ℂ
  | 0 => fun t => (3 : ℝ) • (⟨1, deriv (bend 1) (-3 + 3 * t)⟩ : ℂ)
  | 1 => lobeDeriv
  | 2 => fun t => (3 : ℝ) • (⟨1, deriv (bend (-1)) (0 + 3 * t)⟩ : ℂ)

/-- The straight edge from `-3` to `3`. -/
noncomputable def arcEdge (t : ℝ) : ℂ := graphPt (bend 0) (-3 + 6 * t)

/-- A bent strand is differentiable everywhere. -/
theorem hasDerivAt_bend (σ x : ℝ) : HasDerivAt (bend σ) (deriv (bend σ) x) x :=
  ((contDiff_bend σ).differentiable (by simp)).differentiableAt.hasDerivAt

/-- The edges of the kink are smooth. -/
theorem contDiff_kinkEdge (i : Fin 3) : ContDiff ℝ ∞ (kinkEdge i) := by
  fin_cases i
  · exact contDiff_graphEdge (contDiff_bend 1) _ _
  · exact contDiff_lobe
  · exact contDiff_graphEdge (contDiff_bend (-1)) _ _

/-- The velocity of each edge of the kink. -/
theorem hasDerivAt_kinkEdge (i : Fin 3) (t : ℝ) : HasDerivAt (kinkEdge i) (kinkVel i t) t := by
  fin_cases i
  · exact hasDerivAt_graphEdge (hasDerivAt_bend 1 _)
  · exact hasDerivAt_lobe t
  · exact hasDerivAt_graphEdge (hasDerivAt_bend (-1) _)

/-- The edges of the kink are immersed. -/
theorem kinkVel_ne_zero (i : Fin 3) (t : ℝ) : kinkVel i t ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  fin_cases i
  · simp [kinkVel] at hre
  · have h1 : 3 * (1 - 6 * t + 6 * t ^ 2) = 0 := hre
    have h2 : 3 * (1 - 2 * t) = 0 := him
    have ht : t = 1 / 2 := by linarith
    subst ht
    norm_num at h1
  · simp [kinkVel] at hre

/-- The velocity of the arc. -/
theorem hasDerivAt_arcEdge (t : ℝ) :
    HasDerivAt arcEdge ((6 : ℝ) • (⟨1, deriv (bend 0) (-3 + 6 * t)⟩ : ℂ)) t :=
  hasDerivAt_graphEdge (hasDerivAt_bend 0 _)

/-- The derivative along `[0, 1]` of a differentiable plane curve, applied to `1`, is its
velocity. -/
theorem mfderivWithin_apply_one {γ : ℝ → ℂ} {v : ℂ} {t : ℝ} (h : HasDerivAt γ v t)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) γ (Icc 0 1) t (1 : ℝ) : ℂ) = v := by
  rw [mfderivWithin_eq_fderivWithin]
  exact h.hasDerivWithinAt.derivWithin ((uniqueDiffOn_Icc zero_lt_one) t ht)

/-- A plane curve with nonzero velocity at `t ∈ [0, 1]` has nonzero derivative along `[0, 1]`. -/
theorem mfderivWithin_ne_zero {γ : ℝ → ℂ} {v : ℂ} {t : ℝ} (h : HasDerivAt γ v t) (hv : v ≠ 0)
    (ht : t ∈ Icc (0 : ℝ) 1) : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) γ (Icc 0 1) t ≠ 0 := by
  intro h0
  have h1 := mfderivWithin_apply_one h ht
  rw [h0] at h1
  exact hv h1.symm

/-- The outward tangent at the end `b` (`false` the start, `true` the end) of a plane curve on
`[0, 1]`: its velocity there, reversed at the end. -/
noncomputable def outTangent (γ : ℝ → ℂ) (b : Bool) : ℂ :=
  (if b then -1 else 1 : ℝ) •
    (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) γ (Icc 0 1) (if b then 1 else 0) (1 : ℝ) : ℂ)

/-- The outward tangent of a differentiable curve. -/
theorem outTangent_eq {γ : ℝ → ℂ} {v : ℂ} (b : Bool)
    (h : HasDerivAt γ v (if b then 1 else 0)) :
    outTangent γ b = (if b then -1 else 1 : ℝ) • v :=
  congrArg (fun w : ℂ => (if b then -1 else 1 : ℝ) • w)
    (mfderivWithin_apply_one h (by cases b <;> simp))

/-! ### Vertices and edge ends -/

/-- The vertices of the kink: the ends `-3`, `3` and the double point `0`. -/
def kinkVtx : Fin 3 → ℂ := ![-3, 0, 3]

/-- The vertex at each edge end of the kink. -/
def kinkEndIdx : Fin 3 × Bool → Fin 3
  | (0, false) => 0 | (2, true) => 2 | _ => 1

/-- The strand that is over at the double point: the one through the end of edge `0` and the
start of the lobe. -/
def kinkOver : Fin 3 × Bool → Bool
  | (0, _) => true | (1, false) => true | _ => false

/-- The outward tangents of the four edge ends at the double point (`0` at the two far ends). -/
def kinkOut : Fin 3 × Bool → ℂ
  | (0, true) => ⟨-3, -3⟩ | (1, false) => ⟨3, 3⟩ | (1, true) => ⟨-3, 3⟩ | (2, false) => ⟨3, -3⟩
  | _ => 0

/-- The three vertices of the kink are distinct. -/
theorem kinkVtx_injective : Function.Injective kinkVtx := by
  intro k k' h
  have h1 := congrArg Complex.re h
  fin_cases k <;> fin_cases k' <;> first | rfl | (exfalso; revert h1; norm_num [kinkVtx])

/-- The ends of the edges of the kink are the listed vertices. -/
theorem kinkEdge_end : ∀ p : Fin 3 × Bool,
    kinkEdge p.1 (if p.2 then 1 else 0) = kinkVtx (kinkEndIdx p)
  | (0, false) => by
    show graphPt (bend 1) (-3 + 3 * 0) = (-3 : ℂ)
    apply Complex.ext <;> norm_num [graphPt, bend_of_one_le 1 (x := -3) (by norm_num)]
  | (0, true) => by
    show graphPt (bend 1) (-3 + 3 * 1) = (0 : ℂ)
    apply Complex.ext <;> norm_num [graphPt, bend_zero]
  | (1, false) => by
    show lobe 0 = (0 : ℂ)
    apply Complex.ext <;> norm_num [lobe]
  | (1, true) => by
    show lobe 1 = (0 : ℂ)
    apply Complex.ext <;> norm_num [lobe]
  | (2, false) => by
    show graphPt (bend (-1)) (0 + 3 * 0) = (0 : ℂ)
    apply Complex.ext <;> norm_num [graphPt, bend_zero]
  | (2, true) => by
    show graphPt (bend (-1)) (0 + 3 * 1) = (3 : ℂ)
    apply Complex.ext <;> norm_num [graphPt, bend_of_one_le (-1) (x := 3) (by norm_num)]

/-- An edge end of the kink is at vertex `k` exactly as listed. -/
theorem kinkEnd_eq_iff (p : Fin 3 × Bool) (k : Fin 3) :
    kinkEdge p.1 (if p.2 then 1 else 0) = kinkVtx k ↔ kinkEndIdx p = k := by
  rw [kinkEdge_end]; exact kinkVtx_injective.eq_iff

/-- An edge end of the kink is at the double point exactly as listed. -/
theorem kinkEnd_eq_zero_iff (p : Fin 3 × Bool) :
    kinkEdge p.1 (if p.2 then 1 else 0) = 0 ↔ kinkEndIdx p = 1 :=
  kinkEnd_eq_iff p 1

/-- The outward tangents of the edges of the kink at the double point. -/
theorem outTangent_kinkEdge : ∀ p : Fin 3 × Bool, kinkEndIdx p = 1 →
    outTangent (kinkEdge p.1) p.2 = kinkOut p
  | (0, false) => fun hp => absurd hp (by decide)
  | (0, true) => fun _ => by
    rw [outTangent_eq true (hasDerivAt_kinkEdge 0 _)]
    show (-1 : ℝ) • (3 : ℝ) • (⟨1, deriv (bend 1) (-3 + 3 * 1)⟩ : ℂ) = ⟨-3, -3⟩
    rw [show (-3 + 3 * 1 : ℝ) = 0 by norm_num, (hasDerivAt_bend_zero 1).deriv]
    apply Complex.ext <;> norm_num
  | (1, false) => fun _ => by
    rw [outTangent_eq false (hasDerivAt_kinkEdge 1 _)]
    show (1 : ℝ) • lobeDeriv 0 = ⟨3, 3⟩
    apply Complex.ext <;> norm_num [lobeDeriv]
  | (1, true) => fun _ => by
    rw [outTangent_eq true (hasDerivAt_kinkEdge 1 _)]
    show (-1 : ℝ) • lobeDeriv 1 = ⟨-3, 3⟩
    apply Complex.ext <;> norm_num [lobeDeriv]
  | (2, false) => fun _ => by
    rw [outTangent_eq false (hasDerivAt_kinkEdge 2 _)]
    show (1 : ℝ) • (3 : ℝ) • (⟨1, deriv (bend (-1)) (0 + 3 * 0)⟩ : ℂ) = ⟨3, -3⟩
    rw [show (0 + 3 * 0 : ℝ) = 0 by norm_num, (hasDerivAt_bend_zero (-1)).deriv]
    apply Complex.ext <;> norm_num
  | (2, true) => fun hp => absurd hp (by decide)

/-- Two plane vectors with nonzero determinant are linearly independent. -/
theorem linearIndependent_of_det_ne_zero {u v : ℂ} (h : u.re * v.im - u.im * v.re ≠ 0) :
    LinearIndependent ℝ ![u, v] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have h1 := congrArg Complex.re hst
  have h2 := congrArg Complex.im hst
  simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero, Complex.zero_re,
    Complex.zero_im] at h1 h2
  have hs : s * (u.re * v.im - u.im * v.re) = 0 := by linear_combination v.im * h1 - v.re * h2
  have ht : t * (u.re * v.im - u.im * v.re) = 0 := by linear_combination u.re * h2 - u.im * h1
  exact ⟨(mul_eq_zero.1 hs).resolve_right h, (mul_eq_zero.1 ht).resolve_right h⟩

/-- The two ends of one strand at the double point have opposite outward tangents. -/
theorem kink_opposite (p q : Fin 3 × Bool) (hpq : p ≠ q) (hp : kinkEndIdx p = 1)
    (hq : kinkEndIdx q = 1) (ho : kinkOver q = kinkOver p) :
    ∃ c : ℝ, c < 0 ∧ outTangent (kinkEdge q.1) q.2 = c • outTangent (kinkEdge p.1) p.2 := by
  refine ⟨-1, by norm_num, ?_⟩
  rw [outTangent_kinkEdge p hp, outTangent_kinkEdge q hq]
  have key : ∀ p q : Fin 3 × Bool, p ≠ q → kinkEndIdx p = 1 → kinkEndIdx q = 1 →
      kinkOver q = kinkOver p →
      (p = (0, true) ∧ q = (1, false)) ∨ (p = (1, false) ∧ q = (0, true)) ∨
        (p = (1, true) ∧ q = (2, false)) ∨ (p = (2, false) ∧ q = (1, true)) := by decide
  rcases key p q hpq hp hq ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    apply Complex.ext <;> norm_num [kinkOut]

/-- The two strands at the double point are transverse. -/
theorem kink_transverse (p q : Fin 3 × Bool) (hp : kinkEndIdx p = 1) (hq : kinkEndIdx q = 1)
    (ho : kinkOver q ≠ kinkOver p) :
    LinearIndependent ℝ ![outTangent (kinkEdge p.1) p.2, outTangent (kinkEdge q.1) q.2] := by
  rw [outTangent_kinkEdge p hp, outTangent_kinkEdge q hq]
  have key : ∀ p q : Fin 3 × Bool, kinkEndIdx p = 1 → kinkEndIdx q = 1 →
      kinkOver q ≠ kinkOver p →
      (p = (0, true) ∨ p = (1, false)) ∧ (q = (1, true) ∨ q = (2, false)) ∨
        (p = (1, true) ∨ p = (2, false)) ∧ (q = (0, true) ∨ q = (1, false)) := by decide
  apply linearIndependent_of_det_ne_zero
  rcases key p q hp hq ho with ⟨rfl | rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl | rfl⟩ <;>
    norm_num [kinkOut]

/-- Each strand passes the double point once: two edge ends there are over, two are under. -/
theorem kink_card_strand (b : Bool) :
    Nat.card {p : Fin 3 × Bool //
      kinkEdge p.1 (if p.2 then 1 else 0) = 0 ∧ kinkOver p = b} = 2 := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight fun p => and_congr_left' (kinkEnd_eq_zero_iff p)),
    Nat.card_eq_fintype_card, Fintype.card_subtype]
  cases b <;> decide

/-- The region that the interior of each edge of the kink lies in: the open upper half plane for
the lobe, and below it the left and the right half plane. -/
noncomputable def kinkRegion (z : ℂ) : Fin 3 := if 0 < z.im then 1 else if z.re < 0 then 0 else 2

/-- The interior of each edge of the kink lies in its region. -/
theorem kinkRegion_kinkEdge : ∀ (i : Fin 3) {s : ℝ}, s ∈ Ioo (0 : ℝ) 1 →
    kinkRegion (kinkEdge i s) = i
  | 0, s, hs => by
    have him : ¬ (0 : ℝ) < bend 1 (-3 + 3 * s) := not_lt.2 (bend_nonpos (by linarith [hs.2]))
    have hre : -3 + 3 * s < 0 := by linarith [hs.2]
    show (if 0 < bend 1 (-3 + 3 * s) then (1 : Fin 3) else if -3 + 3 * s < 0 then 0 else 2) = 0
    rw [if_neg him, if_pos hre]
  | 1, s, hs => by
    have him : (0 : ℝ) < 3 * (s - s ^ 2) := by nlinarith [hs.1, hs.2]
    show (if 0 < 3 * (s - s ^ 2) then (1 : Fin 3) else _) = 1
    rw [if_pos him]
  | 2, s, hs => by
    have him : ¬ (0 : ℝ) < bend (-1) (0 + 3 * s) := not_lt.2 (bend_nonpos (by linarith [hs.1]))
    have hre : ¬ (0 + 3 * s < 0) := by linarith [hs.1]
    show (if 0 < bend (-1) (0 + 3 * s) then (1 : Fin 3) else if 0 + 3 * s < 0 then 0 else 2) = 2
    rw [if_neg him, if_neg hre]

/-- The open edges of the kink are disjoint and embedded. -/
theorem kinkEdge_inj {i i' : Fin 3} {s s' : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (hs' : s' ∈ Ioo (0 : ℝ) 1) (h : kinkEdge i s = kinkEdge i' s') : i = i' ∧ s = s' := by
  have hi : i = i' := by rw [← kinkRegion_kinkEdge i hs, ← kinkRegion_kinkEdge i' hs', h]
  subst hi
  refine ⟨rfl, ?_⟩
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  match i, hre, him with
  | 0, hre, _ =>
    have : -3 + 3 * s = -3 + 3 * s' := hre
    linarith
  | 1, hre, him =>
    have h1 : 3 * (s - s ^ 2) * (1 - 2 * s) = 3 * (s' - s' ^ 2) * (1 - 2 * s') := hre
    have h2 : 3 * (s - s ^ 2) = 3 * (s' - s' ^ 2) := him
    have hu : 0 < s - s ^ 2 := by nlinarith [hs.1, hs.2]
    have key : (s - s ^ 2) * (s' - s) = 0 := by
      linear_combination (1 / 6) * h1 - (1 / 6) * (1 - 2 * s') * h2
    linarith [(mul_eq_zero.1 key).resolve_left hu.ne']
  | 2, hre, _ =>
    have : 0 + 3 * s = 0 + 3 * s' := hre
    linarith

/-- The open edges of the kink avoid its vertices. -/
theorem kinkEdge_notMem_V {i : Fin 3} {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    kinkEdge i s ∉ range kinkVtx := by
  rintro ⟨k, hk⟩
  have hre := congrArg Complex.re hk
  have him := congrArg Complex.im hk
  have hk0 : (kinkVtx k).im = 0 := by fin_cases k <;> simp [kinkVtx]
  have hkr : (kinkVtx k).re = -3 ∨ (kinkVtx k).re = 0 ∨ (kinkVtx k).re = 3 := by
    fin_cases k <;> simp [kinkVtx]
  rw [hk0] at him
  match i, hre, him with
  | 0, hre, _ =>
    have : (kinkVtx k).re = -3 + 3 * s := hre
    rcases hkr with h | h | h <;> linarith [hs.1, hs.2]
  | 1, _, him =>
    have : (0 : ℝ) = 3 * (s - s ^ 2) := him
    nlinarith [hs.1, hs.2]
  | 2, hre, _ =>
    have : (kinkVtx k).re = 0 + 3 * s := hre
    rcases hkr with h | h | h <;> linarith [hs.1, hs.2]

/-! ### The two graphs -/

/-- The kink as a labelled graph in the plane: three edges, the ends `-3` and `3` of valence one
and the double point `0` of valence four; every label is the point of `Unit`. -/
noncomputable def kinkGraph : LabeledManifoldGraph 𝓘(ℝ, ℂ) ℂ Unit id where
  V := range kinkVtx
  finite_V := finite_range _
  nE := 3
  nC := 0
  edge := kinkEdge
  loop j := j.elim0
  contMDiffOn_edge i := contMDiffOn_iff_contDiffOn.2 (contDiff_kinkEdge i).contDiffOn
  mfderivWithin_edge_ne_zero i t ht :=
    mfderivWithin_ne_zero (hasDerivAt_kinkEdge i t) (kinkVel_ne_zero i t) ht
  contMDiff_loop j := j.elim0
  mfderiv_loop_ne_zero j := j.elim0
  periodic_loop j := j.elim0
  edge_end_mem i b := ⟨_, (kinkEdge_end (i, b)).symm⟩
  cell_notMem c s hs := by
    rcases c with i | j
    · rw [ModelWithCorners.Boundaryless.boundary_eq_empty, union_empty]
      exact kinkEdge_notMem_V hs
    · exact j.elim0
  cell_inj c c' s s' hs hs' h := by
    rcases c with i | j
    · rcases c' with i' | j'
      · exact (kinkEdge_inj hs hs' h).imp (congrArg Sum.inl) id
      · exact j'.elim0
    · exact j.elim0
  valence_ne_two v hv := by
    obtain ⟨k, rfl⟩ := hv
    rw [Nat.card_congr (Equiv.subtypeEquivRight fun p => kinkEnd_eq_iff p k),
      Nat.card_eq_fintype_card, Fintype.card_subtype]
    fin_cases k <;> decide
  valence_ext v _ hv := by simp [ModelWithCorners.Boundaryless.boundary_eq_empty] at hv
  label _ _ := ()
  involutive _ := rfl
  label_not _ _ := rfl

/-- The vertices of the arc: its ends `-3` and `3`. -/
def arcVtx : Fin 2 → ℂ := ![-3, 3]

/-- The arc is the segment `t ↦ -3 + 6 t` of the real axis. -/
theorem arcEdge_eq (t : ℝ) : arcEdge t = ((-3 + 6 * t : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [arcEdge, graphPt, bend]

/-- An end of the arc is at the vertex of the same index. -/
theorem arcEnd_eq_iff (p : Fin 1 × Bool) (k : Fin 2) :
    arcEdge (if p.2 then 1 else 0) = arcVtx k ↔ (if p.2 then (1 : Fin 2) else 0) = k := by
  obtain ⟨i, b⟩ := p
  rw [arcEdge_eq]
  cases b <;> fin_cases k <;> simp [arcVtx, Complex.ext_iff] <;> norm_num

/-- The straight arc as a labelled graph in the plane: one edge from `-3` to `3`, both ends of
valence one; every label is the point of `Unit`. -/
noncomputable def arcGraph : LabeledManifoldGraph 𝓘(ℝ, ℂ) ℂ Unit id where
  V := range arcVtx
  finite_V := finite_range _
  nE := 1
  nC := 0
  edge _ := arcEdge
  loop j := j.elim0
  contMDiffOn_edge _ :=
    contMDiffOn_iff_contDiffOn.2 (contDiff_graphEdge (contDiff_bend 0) _ _).contDiffOn
  mfderivWithin_edge_ne_zero _ t ht :=
    mfderivWithin_ne_zero (hasDerivAt_arcEdge t) (fun h => by simpa using congrArg Complex.re h) ht
  contMDiff_loop j := j.elim0
  mfderiv_loop_ne_zero j := j.elim0
  periodic_loop j := j.elim0
  edge_end_mem _ b := ⟨if b then 1 else 0, ((arcEnd_eq_iff (0, b) _).2 rfl).symm⟩
  cell_notMem c s hs := by
    rcases c with i | j
    · rw [ModelWithCorners.Boundaryless.boundary_eq_empty, union_empty]
      rintro ⟨k, hk⟩
      have hre := congrArg Complex.re hk
      rw [show Sum.elim (fun _ : Fin 1 => arcEdge) (fun j : Fin 0 => j.elim0) (Sum.inl i) s =
        arcEdge s from rfl, arcEdge_eq] at hre
      fin_cases k <;> simp [arcVtx] at hre <;> linarith [hs.1, hs.2]
    · exact j.elim0
  cell_inj c c' s s' _ _ h := by
    rcases c with i | j
    · rcases c' with i' | j'
      · have hre : (arcEdge s).re = (arcEdge s').re := congrArg Complex.re h
        rw [arcEdge_eq, arcEdge_eq] at hre
        simp only [Complex.ofReal_re] at hre
        exact ⟨congrArg Sum.inl (Subsingleton.elim i i'), by linarith⟩
      · exact j'.elim0
    · exact j.elim0
  valence_ne_two v hv := by
    obtain ⟨k, rfl⟩ := hv
    rw [Nat.card_congr (Equiv.subtypeEquivRight fun p => arcEnd_eq_iff p k),
      Nat.card_eq_fintype_card, Fintype.card_subtype]
    fin_cases k <;> decide
  valence_ext v _ hv := by simp [ModelWithCorners.Boundaryless.boundary_eq_empty] at hv
  label _ _ := ()
  involutive _ := rfl
  label_not _ _ := rfl

/-! ### The disc of radius `2` -/

/-- The scaling `z ↦ 2 z`: it carries the closed unit disc onto the closed disc of radius `2`
about the origin. -/
noncomputable def kinkPhi (z : ℂ) : ℂ := 2 * z

/-- The inverse scaling `z ↦ 2⁻¹ z`, the chart in which `kinkPhi` reads as the identity. -/
noncomputable def kinkPhiInv : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ (2 : ℂ)⁻¹ (inv_ne_zero two_ne_zero)

/-- `kinkPhiInv` is a chart of `ℂ` in the maximal atlas. -/
theorem kinkPhiInv_mem_maximalAtlas :
    kinkPhiInv.toOpenPartialHomeomorph ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ ℂ := by
  apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn <;>
    simp only [kinkPhiInv, Homeomorph.toOpenPartialHomeomorph_apply,
      Homeomorph.toOpenPartialHomeomorph_symm_apply, Homeomorph.coe_mulLeft₀,
      Homeomorph.mulLeft₀_symm_apply, contMDiffOn_iff_contDiffOn] <;>
    exact (contDiff_const.mul contDiff_id).contDiffOn

/-- The scaling `kinkPhi` is a smooth embedding of the plane. -/
theorem isSmoothEmbedding_kinkPhi : Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ kinkPhi := by
  refine ⟨Manifold.IsImmersionOfComplement.isImmersion (F := Unit) fun x => ?_,
    (Homeomorph.mulLeft₀ (2 : ℂ) two_ne_zero).isEmbedding⟩
  refine Manifold.IsImmersionAtOfComplement.mk_of_continuousAt
    (Homeomorph.mulLeft₀ (2 : ℂ) two_ne_zero).continuous.continuousAt (.prodUnique ℝ ℂ Unit)
    (chartAt ℂ x) kinkPhiInv.toOpenPartialHomeomorph (mem_chart_source ℂ x) (by simp)
    (IsManifold.chart_mem_maximalAtlas x) kinkPhiInv_mem_maximalAtlas ?_
  intro y _
  simp [chartAt_self_eq, kinkPhiInv, kinkPhi]

/-- Membership in the image of a set under `kinkPhi`. -/
theorem mem_kinkPhi_image (y : ℂ) (S : Set ℂ) : y ∈ kinkPhi '' S ↔ y / 2 ∈ S :=
  ⟨by rintro ⟨w, hw, rfl⟩; simpa [kinkPhi] using hw, fun h => ⟨y / 2, h, by
    show 2 * (y / 2) = y; ring⟩⟩

/-- The image of the closed unit disc is the closed disc of radius `2`. -/
theorem mem_kinkPhi_closedBall (y : ℂ) : y ∈ kinkPhi '' closedBall 0 1 ↔ ‖y‖ ≤ 2 := by
  rw [mem_kinkPhi_image, mem_closedBall_zero_iff, norm_div]; simp [div_le_iff₀]

/-- The image of the open unit disc is the open disc of radius `2`. -/
theorem mem_kinkPhi_ball (y : ℂ) : y ∈ kinkPhi '' ball 0 1 ↔ ‖y‖ < 2 := by
  rw [mem_kinkPhi_image, mem_ball_zero_iff, norm_div]; simp [div_lt_iff₀]

/-- The image of the unit circle is the circle of radius `2`. -/
theorem mem_kinkPhi_sphere (y : ℂ) : y ∈ kinkPhi '' sphere 0 1 ↔ ‖y‖ = 2 := by
  rw [mem_kinkPhi_image, mem_sphere_zero_iff_norm, norm_div]; simp [div_eq_one_iff_eq]

/-- Edge `0` of the kink against the disc, in terms of its abscissa. -/
theorem norm_kinkEdge_zero (t : ℝ) :
    (‖kinkEdge 0 t‖ < 2 ↔ |-3 + 3 * t| < 2) ∧ (‖kinkEdge 0 t‖ ≤ 2 ↔ |-3 + 3 * t| ≤ 2) ∧
      (‖kinkEdge 0 t‖ = 2 ↔ |-3 + 3 * t| = 2) :=
  norm_graphPt_bend_cmp (by norm_num) _

/-- Edge `2` of the kink against the disc, in terms of its abscissa. -/
theorem norm_kinkEdge_two (t : ℝ) :
    (‖kinkEdge 2 t‖ < 2 ↔ |0 + 3 * t| < 2) ∧ (‖kinkEdge 2 t‖ ≤ 2 ↔ |0 + 3 * t| ≤ 2) ∧
      (‖kinkEdge 2 t‖ = 2 ↔ |0 + 3 * t| = 2) :=
  norm_graphPt_bend_cmp (by norm_num) _

/-- The arc against the disc, in terms of its abscissa. -/
theorem norm_arcEdge (t : ℝ) :
    (‖arcEdge t‖ < 2 ↔ |-3 + 6 * t| < 2) ∧ (‖arcEdge t‖ ≤ 2 ↔ |-3 + 6 * t| ≤ 2) ∧
      (‖arcEdge t‖ = 2 ↔ |-3 + 6 * t| = 2) :=
  norm_graphPt_bend_cmp (by norm_num) _

/-- Edge `0` of the kink meets the circle at `-2`, at the parameter `1/3`. -/
theorem kinkEdge_zero_third : kinkEdge 0 (1 / 3) = -2 := by
  show graphPt (bend 1) (-3 + 3 * (1 / 3)) = -2
  rw [graphPt_bend_of_one_le 1 (by norm_num)]; norm_num

/-- Edge `2` of the kink meets the circle at `2`, at the parameter `2/3`. -/
theorem kinkEdge_two_two_thirds : kinkEdge 2 (2 / 3) = 2 := by
  show graphPt (bend (-1)) (0 + 3 * (2 / 3)) = 2
  rw [graphPt_bend_of_one_le (-1) (by norm_num)]; norm_num

/-- The arc meets the circle at `-2`, at the parameter `1/6`. -/
theorem arcEdge_sixth : arcEdge (1 / 6) = -2 := by
  rw [arcEdge_eq]; norm_num

/-- The arc meets the circle at `2`, at the parameter `5/6`. -/
theorem arcEdge_five_sixths : arcEdge (5 / 6) = 2 := by
  rw [arcEdge_eq]; norm_num

/-- A point of an edge of the kink on the circle of radius `2` is `-2` or `2`. -/
theorem kinkEdge_rim : ∀ (i : Fin 3) {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → ‖kinkEdge i t‖ = 2 →
    kinkEdge i t ∈ ({-2, 2} : Set ℂ)
  | 0, t, ht, h => by
    have hx : -3 + 3 * t = -2 := by
      rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 2)).1 ((norm_kinkEdge_zero t).2.2.1 h) with h | h
      · linarith [ht.2]
      · exact h
    left
    show graphPt (bend 1) (-3 + 3 * t) = -2
    rw [hx, graphPt_bend_of_one_le 1 (by norm_num)]; norm_num
  | 1, t, ht, h => absurd h (norm_lobe_lt ht).ne
  | 2, t, ht, h => by
    have hx : 0 + 3 * t = 2 := by
      rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 2)).1 ((norm_kinkEdge_two t).2.2.1 h) with h | h
      · exact h
      · linarith [ht.1]
    right
    show graphPt (bend (-1)) (0 + 3 * t) = 2
    rw [hx, graphPt_bend_of_one_le (-1) (by norm_num)]; norm_num

/-- A point of the arc on the circle of radius `2` is `-2` or `2`. -/
theorem arcEdge_rim {t : ℝ} (h : ‖arcEdge t‖ = 2) : arcEdge t ∈ ({-2, 2} : Set ℂ) := by
  rw [arcEdge_eq]
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 2)).1 ((norm_arcEdge t).2.2.1 h) with h | h
  · right; rw [h]; norm_num
  · left; rw [h]; norm_num

/-- The two points `-2` and `2` of the circle are distinct. -/
theorem ncard_rim : ({-2, 2} : Set ℂ).ncard = 2 :=
  ncard_pair (by norm_num)

/-- A point of an edge of the kink is on the kink. -/
theorem kinkEdge_mem_support {i : Fin 3} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    kinkEdge i t ∈ kinkGraph.support :=
  Or.inr (mem_iUnion.2 ⟨.inl i, t, ht, rfl⟩)

/-- A point of the arc is on the arc. -/
theorem arcEdge_mem_support {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : arcEdge t ∈ arcGraph.support :=
  Or.inr (mem_iUnion.2 ⟨.inl (0 : Fin 1), t, ht, rfl⟩)

/-- The vertices of the kink have norm `3`, but for the double point `0`. -/
theorem norm_kinkVtx (k : Fin 3) : ‖kinkVtx k‖ = 3 ∧ k ≠ 1 ∨ kinkVtx k = 0 ∧ k = 1 := by
  fin_cases k <;> simp [kinkVtx]

/-- The vertices of the arc have norm `3`. -/
theorem norm_arcVtx (k : Fin 2) : ‖arcVtx k‖ = 3 := by
  fin_cases k <;> simp [arcVtx]

/-- The kink meets the circle of radius `2` in the two points `-2` and `2`. -/
theorem kinkGraph_support_rim : kinkGraph.support ∩ kinkPhi '' sphere 0 1 = {-2, 2} := by
  ext y
  rw [mem_inter_iff, mem_kinkPhi_sphere]
  constructor
  · rintro ⟨⟨k, rfl⟩ | hy, hn⟩
    · rcases norm_kinkVtx k with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] at hn <;> norm_num at hn
    · obtain ⟨c, t, ht, rfl⟩ := mem_iUnion.1 hy
      rcases c with i | j
      · exact kinkEdge_rim i ht hn
      · exact j.elim0
  · rintro (rfl | rfl)
    · refine ⟨?_, by simp⟩
      have := kinkEdge_mem_support (i := 0) (t := 1 / 3) ⟨by norm_num, by norm_num⟩
      rwa [kinkEdge_zero_third] at this
    · refine ⟨?_, by simp⟩
      have := kinkEdge_mem_support (i := 2) (t := 2 / 3) ⟨by norm_num, by norm_num⟩
      rwa [kinkEdge_two_two_thirds] at this

/-- The kink meets the circle of radius `2` in exactly two points. -/
theorem ncard_kinkGraph_support_rim : (kinkGraph.support ∩ kinkPhi '' sphere 0 1).ncard = 2 := by
  rw [kinkGraph_support_rim, ncard_rim]

/-- The only vertex of the kink in the closed disc is the double point. -/
theorem kinkGraph_V_inter_disc : kinkGraph.V ∩ kinkPhi '' closedBall 0 1 = {0} := by
  ext y
  rw [mem_inter_iff, mem_kinkPhi_closedBall, mem_singleton_iff]
  constructor
  · rintro ⟨⟨k, rfl⟩, hn⟩
    rcases norm_kinkVtx k with ⟨h, -⟩ | ⟨h, -⟩
    · rw [h] at hn; norm_num at hn
    · exact h
  · rintro rfl
    exact ⟨⟨1, by simp [kinkVtx]⟩, by simp⟩

/-- No vertex of the arc lies in the closed disc. -/
theorem arcGraph_V_inter_disc : arcGraph.V ∩ kinkPhi '' closedBall 0 1 = ∅ := by
  refine eq_empty_iff_forall_notMem.2 ?_
  rintro _ ⟨⟨k, rfl⟩, hn⟩
  rw [mem_kinkPhi_closedBall, norm_arcVtx] at hn
  norm_num at hn

/-- No vertex of the kink lies on the circle of radius `2`. -/
theorem disjoint_kinkGraph_V_rim : Disjoint kinkGraph.V (kinkPhi '' sphere 0 1) := by
  rw [Set.disjoint_left]
  rintro _ ⟨k, rfl⟩ hk
  rw [mem_kinkPhi_sphere] at hk
  rcases norm_kinkVtx k with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] at hk <;> norm_num at hk

/-- A point of an edge of the kink in the closed disc lies on the inner part of an outer edge or
on the lobe. -/
theorem kinkEdge_disc_subset : ∀ (i : Fin 3) {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → ‖kinkEdge i t‖ ≤ 2 →
    kinkEdge i t ∈
      kinkEdge 0 '' Icc (1 / 3) 1 ∪ kinkEdge 1 '' Icc 0 1 ∪ kinkEdge 2 '' Icc 0 (2 / 3)
  | 0, t, ht, hn => by
    have := abs_le.1 ((norm_kinkEdge_zero t).2.1.1 hn)
    exact Or.inl (Or.inl ⟨t, ⟨by linarith [this.1], ht.2⟩, rfl⟩)
  | 1, t, ht, _ => Or.inl (Or.inr ⟨t, ht, rfl⟩)
  | 2, t, ht, hn => by
    have := abs_le.1 ((norm_kinkEdge_two t).2.1.1 hn)
    exact Or.inr ⟨t, ⟨ht.1, by linarith [this.2]⟩, rfl⟩

/-- The part of the kink in the closed disc: the inner parts of the two outer edges and the
lobe. -/
theorem kinkGraph_support_disc : kinkGraph.support ∩ kinkPhi '' closedBall 0 1 =
    kinkEdge 0 '' Icc (1 / 3) 1 ∪ kinkEdge 1 '' Icc 0 1 ∪ kinkEdge 2 '' Icc 0 (2 / 3) := by
  ext y
  rw [mem_inter_iff, mem_kinkPhi_closedBall]
  constructor
  · rintro ⟨⟨k, rfl⟩ | hy, hn⟩
    · rcases norm_kinkVtx k with ⟨h, -⟩ | ⟨h, -⟩
      · rw [h] at hn; norm_num at hn
      · exact Or.inl (Or.inr ⟨0, ⟨le_rfl, zero_le_one⟩, (kinkEdge_end (1, false)).trans
          (by rw [h]; simp [kinkVtx, kinkEndIdx])⟩)
    · obtain ⟨c, t, ht, rfl⟩ := mem_iUnion.1 hy
      rcases c with i | j
      · exact kinkEdge_disc_subset i ht hn
      · exact j.elim0
  · rintro ((⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩)
    · exact ⟨kinkEdge_mem_support ⟨by linarith [ht.1], ht.2⟩, (norm_kinkEdge_zero t).2.1.2
        (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)⟩
    · exact ⟨kinkEdge_mem_support ht, (norm_lobe_lt ht).le⟩
    · exact ⟨kinkEdge_mem_support ⟨ht.1, by linarith [ht.2]⟩, (norm_kinkEdge_two t).2.1.2
        (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)⟩

/-- The part of the kink in the closed disc is connected. -/
theorem isConnected_kinkGraph_disc :
    IsConnected (kinkGraph.support ∩ kinkPhi '' closedBall 0 1) := by
  rw [kinkGraph_support_disc]
  have h0 : kinkEdge 0 1 = 0 := kinkEdge_end (0, true)
  have h1 : kinkEdge 1 0 = 0 := kinkEdge_end (1, false)
  have h2 : kinkEdge 2 0 = 0 := kinkEdge_end (2, false)
  have c0 : IsConnected (kinkEdge 0 '' Icc (1 / 3) 1) :=
    (isConnected_Icc (by norm_num)).image _ (contDiff_kinkEdge 0).continuous.continuousOn
  have c1 : IsConnected (kinkEdge 1 '' Icc 0 1) :=
    (isConnected_Icc zero_le_one).image _ (contDiff_kinkEdge 1).continuous.continuousOn
  have c2 : IsConnected (kinkEdge 2 '' Icc 0 (2 / 3)) :=
    (isConnected_Icc (by norm_num)).image _ (contDiff_kinkEdge 2).continuous.continuousOn
  exact IsConnected.union ⟨0, Or.inr ⟨0, ⟨le_rfl, zero_le_one⟩, h1⟩,
    ⟨0, ⟨le_rfl, by norm_num⟩, h2⟩⟩
    (IsConnected.union ⟨0, ⟨1, ⟨by norm_num, le_rfl⟩, h0⟩, ⟨0, ⟨le_rfl, zero_le_one⟩, h1⟩⟩ c0 c1)
    c2

/-- The part of the arc in the closed disc is the segment from `-2` to `2`. -/
theorem arcGraph_support_disc :
    arcGraph.support ∩ kinkPhi '' closedBall 0 1 = arcEdge '' Icc (1 / 6) (5 / 6) := by
  ext y
  rw [mem_inter_iff, mem_kinkPhi_closedBall]
  constructor
  · rintro ⟨⟨k, rfl⟩ | hy, hn⟩
    · rw [norm_arcVtx] at hn; norm_num at hn
    · obtain ⟨c, t, ht, rfl⟩ := mem_iUnion.1 hy
      rcases c with i | j
      · change ‖arcEdge t‖ ≤ 2 at hn
        have := abs_le.1 ((norm_arcEdge t).2.1.1 hn)
        exact ⟨t, ⟨by linarith [this.1], by linarith [this.2]⟩, rfl⟩
      · exact j.elim0
  · rintro ⟨t, ht, rfl⟩
    exact ⟨arcEdge_mem_support ⟨by linarith [ht.1], by linarith [ht.2]⟩, (norm_arcEdge t).2.1.2
      (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)⟩

/-- The part of the arc in the closed disc is connected. -/
theorem isConnected_arcGraph_disc :
    IsConnected (arcGraph.support ∩ kinkPhi '' closedBall 0 1) := by
  rw [arcGraph_support_disc]
  exact (isConnected_Icc (by norm_num)).image _
    (contDiff_graphEdge (contDiff_bend 0) _ _).continuous.continuousOn

/-- The inner part of edge `0` of the kink lies in the closed disc. -/
theorem kinkEdge_zero_mem_disc {t : ℝ} (ht : t ∈ Icc (1 / 3 : ℝ) 1) :
    kinkEdge 0 t ∈ kinkPhi '' closedBall 0 1 :=
  (mem_kinkPhi_closedBall _).2 ((norm_kinkEdge_zero t).2.1.2
    (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩))

/-- The lobe lies in the closed disc. -/
theorem kinkEdge_one_mem_disc {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    kinkEdge 1 t ∈ kinkPhi '' closedBall 0 1 :=
  (mem_kinkPhi_closedBall _).2 (norm_lobe_lt ht).le

/-- The inner part of edge `2` of the kink lies in the closed disc. -/
theorem kinkEdge_two_mem_disc {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (2 / 3)) :
    kinkEdge 2 t ∈ kinkPhi '' closedBall 0 1 :=
  (mem_kinkPhi_closedBall _).2 ((norm_kinkEdge_two t).2.1.2
    (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩))

/-- The inner part of the arc lies in the closed disc. -/
theorem arcEdge_mem_disc {t : ℝ} (ht : t ∈ Icc (1 / 6 : ℝ) (5 / 6)) :
    arcEdge t ∈ kinkPhi '' closedBall 0 1 :=
  (mem_kinkPhi_closedBall _).2 ((norm_arcEdge t).2.1.2
    (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩))

/-! ### Agreement off the open disc -/

section Agree

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {Λ : Type*} {τ : Λ → Λ}

open LabeledManifoldGraph

/-- The third clause of `AgreesOff`: off `S`, each cell of `Γ` runs along one of `Γ'`, with the
same label. -/
def CellsAgreeOff (S : Set M) (Γ Γ' : LabeledManifoldGraph I M Λ τ) : Prop :=
  ∀ i, ∀ u ∈ Γ.dom i, Γ.path i u ∉ S → ∃ j rev, ∃ θ : ℝ → ℝ, ∃ δ > 0,
    (if rev then StrictAntiOn θ (Γ.dom i ∩ Ioo (u - δ) (u + δ))
      else StrictMonoOn θ (Γ.dom i ∩ Ioo (u - δ) (u + δ))) ∧
    MapsTo θ (Γ.dom i ∩ Ioo (u - δ) (u + δ)) (Γ'.dom j) ∧
    (∀ v ∈ Γ.dom i ∩ Ioo (u - δ) (u + δ), Γ.path i v = Γ'.path j (θ v)) ∧
    ∀ a, Γ'.label j (a ^^ rev) = Γ.label i a

/-- Off `S`, a graph whose cells run along those of `Γ'` lies in `Γ'`. -/
theorem support_sdiff_subset {S : Set M} {Γ Γ' : LabeledManifoldGraph I M Λ τ}
    (hV : Γ.V \ S ⊆ Γ'.V) (hc : CellsAgreeOff S Γ Γ') : Γ.support \ S ⊆ Γ'.support := by
  rintro x ⟨hx | hx, hxS⟩
  · exact Or.inl (hV ⟨hx, hxS⟩)
  · obtain ⟨c, s, hs, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨c', -, ψ, ε, hε, -, hmap, hpath, -⟩ := hc c s hs hxS
    have hs' : s ∈ Γ.dom c ∩ Ioo (s - ε) (s + ε) := ⟨hs, by simp [hε]⟩
    exact Or.inr (mem_iUnion.2 ⟨c', ψ s, hmap hs', (hpath s hs').symm⟩)

/-- Two graphs agree off `S`, each way, when they have the same vertices off `S` and the cells
of each run along those of the other off `S`. -/
theorem agreesOff_of {S : Set M} {Γ Γ' : LabeledManifoldGraph I M Λ τ}
    (hV : Γ.V \ S = Γ'.V \ S) (h₁ : CellsAgreeOff S Γ Γ') (h₂ : CellsAgreeOff S Γ' Γ) :
    AgreesOff S Γ Γ' ∧ AgreesOff S Γ' Γ := by
  have hs : Γ.support \ S = Γ'.support \ S :=
    Subset.antisymm
      (fun x hx => ⟨support_sdiff_subset (hV.subset.trans sdiff_subset) h₁ hx, hx.2⟩)
      (fun x hx => ⟨support_sdiff_subset (hV.symm.subset.trans sdiff_subset) h₂ hx, hx.2⟩)
  exact ⟨⟨hs, hV, h₁⟩, ⟨hs.symm, hV.symm, h₂⟩⟩

/-- A labelled graph agrees with itself off any set. -/
theorem agreesOff_self (S : Set M) (Γ : LabeledManifoldGraph I M Λ τ) : AgreesOff S Γ Γ :=
  ⟨rfl, rfl, fun c _ _ _ => ⟨c, false, id, 1, one_pos, fun _ _ _ _ h => h, fun _ ht => ht.1,
    fun _ _ => rfl, fun b => congrArg (Γ.label c) (Bool.xor_false b)⟩⟩

end Agree

/-- A graph edge runs along another graph edge near `s` when, for parameters near `s`, its
abscissa stays in the range of the other and the heights agree. -/
theorem graph_agree {f g : ℝ → ℝ} {a ℓ a' ℓ' s ε : ℝ} (hℓ : 0 < ℓ) (hℓ' : 0 < ℓ')
    (h : ∀ t ∈ Icc (0 : ℝ) 1 ∩ Ioo (s - ε) (s + ε),
      a' ≤ a + ℓ * t ∧ a + ℓ * t ≤ a' + ℓ' ∧ f (a + ℓ * t) = g (a + ℓ * t)) :
    StrictMonoOn (fun t => (a + ℓ * t - a') / ℓ') (Icc 0 1 ∩ Ioo (s - ε) (s + ε)) ∧
      MapsTo (fun t => (a + ℓ * t - a') / ℓ') (Icc 0 1 ∩ Ioo (s - ε) (s + ε)) (Icc 0 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1 ∩ Ioo (s - ε) (s + ε),
        graphPt f (a + ℓ * t) = graphPt g (a' + ℓ' * ((a + ℓ * t - a') / ℓ')) := by
  refine ⟨fun t _ t' _ htt' => div_lt_div_of_pos_right (by nlinarith) hℓ', fun t ht => ?_,
    fun t ht => ?_⟩
  · obtain ⟨h1, h2, -⟩ := h t ht
    exact ⟨div_nonneg (by linarith) hℓ'.le, (div_le_one hℓ').2 (by linarith)⟩
  · rw [mul_div_cancel₀ _ hℓ'.ne', add_sub_cancel]
    exact Complex.ext rfl (h t ht).2.2

/-- Off the open disc, each edge of the kink runs along the arc. -/
theorem kinkEdge_agree : ∀ (i : Fin 3) {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → 2 ≤ ‖kinkEdge i s‖ →
    ∃ ψ : ℝ → ℝ, ∃ ε > 0, StrictMonoOn ψ (Icc 0 1 ∩ Ioo (s - ε) (s + ε)) ∧
      MapsTo ψ (Icc 0 1 ∩ Ioo (s - ε) (s + ε)) (Icc 0 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1 ∩ Ioo (s - ε) (s + ε), kinkEdge i t = arcEdge (ψ t)
  | 0, s, hs, hn => by
    have hx : 2 ≤ |-3 + 3 * s| := not_lt.1 fun h => not_lt.2 hn ((norm_kinkEdge_zero s).1.2 h)
    have hs3 : s ≤ 1 / 3 := by rcases le_abs.1 hx with h | h <;> linarith [hs.2]
    have key := graph_agree (f := bend 1) (g := bend 0) (a := -3) (ℓ := 3) (a' := -3) (ℓ' := 6)
      (s := s) (ε := 1 / 6) (by norm_num) (by norm_num) fun t ht => by
        obtain ⟨⟨ht0, ht1⟩, hts1, hts2⟩ := ht
        have h1 : 1 ≤ |-3 + 3 * t| := by rw [abs_of_neg (by linarith)]; linarith
        exact ⟨by linarith, by linarith, by rw [bend_of_one_le 1 h1, bend_of_one_le 0 h1]⟩
    exact ⟨_, 1 / 6, by norm_num, key.1, key.2.1, key.2.2⟩
  | 1, s, hs, hn => absurd hn (not_le.2 (norm_lobe_lt hs))
  | 2, s, hs, hn => by
    have hx : 2 ≤ |0 + 3 * s| := not_lt.1 fun h => not_lt.2 hn ((norm_kinkEdge_two s).1.2 h)
    have hs3 : 2 / 3 ≤ s := by rcases le_abs.1 hx with h | h <;> linarith [hs.1]
    have key := graph_agree (f := bend (-1)) (g := bend 0) (a := 0) (ℓ := 3) (a' := -3) (ℓ' := 6)
      (s := s) (ε := 1 / 6) (by norm_num) (by norm_num) fun t ht => by
        obtain ⟨⟨ht0, ht1⟩, hts1, hts2⟩ := ht
        have h1 : 1 ≤ |0 + 3 * t| := by rw [abs_of_pos (by linarith)]; linarith
        exact ⟨by linarith, by linarith, by rw [bend_of_one_le (-1) h1, bend_of_one_le 0 h1]⟩
    exact ⟨_, 1 / 6, by norm_num, key.1, key.2.1, key.2.2⟩

/-- Off the open disc, the arc runs along an outer edge of the kink. -/
theorem arcEdge_agree {s : ℝ} (hn : 2 ≤ ‖arcEdge s‖) :
    ∃ i : Fin 3, ∃ ψ : ℝ → ℝ, ∃ ε > 0, StrictMonoOn ψ (Icc 0 1 ∩ Ioo (s - ε) (s + ε)) ∧
      MapsTo ψ (Icc 0 1 ∩ Ioo (s - ε) (s + ε)) (Icc 0 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1 ∩ Ioo (s - ε) (s + ε), arcEdge t = kinkEdge i (ψ t) := by
  have hx : 2 ≤ |-3 + 6 * s| := not_lt.1 fun h => not_lt.2 hn ((norm_arcEdge s).1.2 h)
  rcases le_abs.1 hx with hpos | hneg
  · have key := graph_agree (f := bend 0) (g := bend (-1)) (a := -3) (ℓ := 6) (a' := 0) (ℓ' := 3)
      (s := s) (ε := 1 / 12) (by norm_num) (by norm_num) fun t ht => by
        obtain ⟨⟨ht0, ht1⟩, hts1, hts2⟩ := ht
        have h1 : 1 ≤ |-3 + 6 * t| := by rw [abs_of_pos (by linarith)]; linarith
        exact ⟨by linarith, by linarith, by rw [bend_of_one_le (-1) h1, bend_of_one_le 0 h1]⟩
    exact ⟨2, _, 1 / 12, by norm_num, key.1, key.2.1, key.2.2⟩
  · have key := graph_agree (f := bend 0) (g := bend 1) (a := -3) (ℓ := 6) (a' := -3) (ℓ' := 3)
      (s := s) (ε := 1 / 12) (by norm_num) (by norm_num) fun t ht => by
        obtain ⟨⟨ht0, ht1⟩, hts1, hts2⟩ := ht
        have h1 : 1 ≤ |-3 + 6 * t| := by rw [abs_of_neg (by linarith)]; linarith
        exact ⟨by linarith, by linarith, by rw [bend_of_one_le 1 h1, bend_of_one_le 0 h1]⟩
    exact ⟨0, _, 1 / 12, by norm_num, key.1, key.2.1, key.2.2⟩

/-- Off the open disc, the cells of the kink run along the arc. -/
theorem kink_cellsAgree : CellsAgreeOff (kinkPhi '' ball 0 1) kinkGraph arcGraph := by
  rintro (i | j) s hs hS
  · change s ∈ Icc (0 : ℝ) 1 at hs
    change kinkEdge i s ∉ _ at hS
    rw [mem_kinkPhi_ball, not_lt] at hS
    obtain ⟨ψ, ε, hε, h1, h2, h3⟩ := kinkEdge_agree i hs hS
    exact ⟨.inl (0 : Fin 1), false, ψ, ε, hε, h1, h2, h3, fun _ => rfl⟩
  · exact j.elim0

/-- Off the open disc, the arc runs along the cells of the kink. -/
theorem arc_cellsAgree : CellsAgreeOff (kinkPhi '' ball 0 1) arcGraph kinkGraph := by
  rintro (i | j) s - hS
  · change arcEdge s ∉ _ at hS
    rw [mem_kinkPhi_ball, not_lt] at hS
    obtain ⟨k, ψ, ε, hε, h1, h2, h3⟩ := arcEdge_agree hS
    exact ⟨.inl k, false, ψ, ε, hε, h1, h2, h3, fun _ => rfl⟩
  · exact j.elim0

/-- Off the open disc, the kink and the arc have the same vertices, `-3` and `3`. -/
theorem kink_V_sdiff : kinkGraph.V \ kinkPhi '' ball 0 1 = arcGraph.V \ kinkPhi '' ball 0 1 := by
  ext y
  constructor
  · rintro ⟨⟨k, rfl⟩, hk⟩
    refine ⟨?_, hk⟩
    rw [mem_kinkPhi_ball] at hk
    fin_cases k
    · exact ⟨0, by simp [arcVtx, kinkVtx]⟩
    · exact absurd (by simp [kinkVtx]) hk
    · exact ⟨1, by simp [arcVtx, kinkVtx]⟩
  · rintro ⟨⟨k, rfl⟩, hk⟩
    refine ⟨?_, hk⟩
    fin_cases k
    · exact ⟨0, by simp [arcVtx, kinkVtx]⟩
    · exact ⟨2, by simp [arcVtx, kinkVtx]⟩

/-- The kink and the arc agree off the open disc of radius `2`, each way. -/
theorem agreesOff_kink_arc :
    LabeledManifoldGraph.AgreesOff (kinkPhi '' ball 0 1) kinkGraph arcGraph ∧
      LabeledManifoldGraph.AgreesOff (kinkPhi '' ball 0 1) arcGraph kinkGraph :=
  agreesOff_of kink_V_sdiff kink_cellsAgree arc_cellsAgree

/-- Each point where the kink meets the circle of radius `2` is a limit of points of the kink
outside the closed disc. -/
theorem kinkGraph_crosses : ∀ y ∈ kinkGraph.support ∩ kinkPhi '' sphere 0 1,
    y ∈ closure (kinkGraph.support \ kinkPhi '' closedBall 0 1) := by
  intro y hy
  rw [kinkGraph_support_rim] at hy
  have cover : ∀ x : ℝ, 2 < |x| → |x| ≤ 3 → (x : ℂ) ∈ kinkGraph.support := by
    intro x h2 h3
    rcases lt_or_ge x 0 with hneg | hpos
    · rw [abs_of_neg hneg] at h2 h3
      have := kinkEdge_mem_support (i := 0) (t := (x + 3) / 3)
        ⟨by linarith, by linarith⟩
      have he : kinkEdge 0 ((x + 3) / 3) = (x : ℂ) := by
        show graphPt (bend 1) (-3 + 3 * ((x + 3) / 3)) = (x : ℂ)
        rw [show -3 + 3 * ((x + 3) / 3) = x by ring,
          graphPt_bend_of_one_le 1 (by rw [abs_of_neg hneg]; linarith)]
      rwa [he] at this
    · rw [abs_of_nonneg hpos] at h2 h3
      have := kinkEdge_mem_support (i := 2) (t := x / 3) ⟨by linarith, by linarith⟩
      have he : kinkEdge 2 (x / 3) = (x : ℂ) := by
        show graphPt (bend (-1)) (0 + 3 * (x / 3)) = (x : ℂ)
        rw [show 0 + 3 * (x / 3) = x by ring,
          graphPt_bend_of_one_le (-1) (by rw [abs_of_nonneg hpos]; linarith)]
      rwa [he] at this
  have key : ∀ a : ℝ, |a| = 2 →
      (a : ℂ) ∈ closure (kinkGraph.support \ kinkPhi '' closedBall 0 1) := by
    intro a ha
    have hcont : Continuous (fun x : ℝ => ((a * x : ℝ) : ℂ)) := by fun_prop
    have ht : Filter.Tendsto (fun x : ℝ => ((a * x : ℝ) : ℂ)) (nhdsWithin 1 (Ioi 1))
        (nhds (a : ℂ)) := by
      have h1 := (hcont.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Ioi (1 : ℝ)))
      simpa using h1
    refine mem_closure_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsGT (show (1 : ℝ) < 3 / 2 by norm_num)] with x hx
    have hax : |a * x| = 2 * x := by rw [abs_mul, ha, abs_of_pos (by linarith [hx.1])]
    refine ⟨cover _ (by rw [hax]; linarith [hx.1]) (by rw [hax]; linarith [hx.2]), fun hm => ?_⟩
    rw [mem_kinkPhi_closedBall, Complex.norm_real, Real.norm_eq_abs, hax] at hm
    linarith [hx.1]
  rcases hy with rfl | rfl
  · simpa using key (-2) (by norm_num)
  · simpa using key 2 (by norm_num)

end ManifoldGraph.KinkModel
