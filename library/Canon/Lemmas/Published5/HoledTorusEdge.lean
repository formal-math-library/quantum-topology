/-
The boundary circle of the torus with one hole.
-/
import Canon.Knot.Basic
import Canon.Lemmas.Manifold.Orientation.Transport
import Canon.Lemmas.PlanarDomain.Polar
import Canon.Lemmas.Published5.HoledTorus
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# The boundary circle of the torus with one hole

The boundary of the torus with one hole has a smooth parametrisation by the angle, with nonzero
derivative.  Hence an embedding of the product of the torus with one hole and an interval carries
it to a knot.

## Main results

* `Published5.HoledTorus.range_edge`: the parametrisation of the boundary circle.
* `Published5.HoledTorus.exists_knot`: the knot.
-/

open Set Metric Topology
open scoped Manifold ContDiff

namespace Published5.HoledTorus

/-- The boundary circle of the torus with one hole. -/
noncomputable def edge (s : ℝ) : Circle × Circle := (arcPoint (Real.cos s), arcPoint (Real.sin s))

/-- The square of a cosine is less than two. -/
theorem cos_sq_lt (s : ℝ) : Real.cos s ^ 2 < 2 := by nlinarith [Real.cos_sq_le_one s]

/-- The square of a sine is less than two. -/
theorem sin_sq_lt (s : ℝ) : Real.sin s ^ 2 < 2 := by nlinarith [Real.sin_sq_le_one s]

/-- The map `arcPoint` is smooth between its ends. -/
theorem contMDiffAt_arcPoint {x : ℝ} (hx : x ^ 2 < 2) :
    ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 1) ∞ arcPoint x := by
  have h : |x / √2| < 1 := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < √2), div_lt_one (by positivity)]
    exact (Real.lt_sqrt (abs_nonneg x)).2 (by rwa [sq_abs])
  have h1 : ContDiffAt ℝ ∞ (Real.arcsin ∘ fun x => x / √2) x :=
    (Real.contDiffAt_arcsin (abs_lt.1 h).1.ne' (abs_lt.1 h).2.ne).comp x
      (contDiffAt_id.div_const _)
  exact contMDiff_circleExp.contMDiffAt.comp x (contDiffAt_const.mul h1).contMDiffAt

/-- The boundary circle is smooth. -/
theorem contMDiff_edge : ContMDiff 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) ∞ edge := fun s =>
  ((contMDiffAt_arcPoint (cos_sq_lt s)).comp s Real.contDiff_cos.contMDiff.contMDiffAt).prodMk
    ((contMDiffAt_arcPoint (sin_sq_lt s)).comp s Real.contDiff_sin.contMDiff.contMDiffAt)

/-- The coordinates of a point of the boundary circle. -/
theorem arcCoord_edge (s : ℝ) :
    arcCoord (edge s).1 = Real.cos s ∧ arcCoord (edge s).2 = Real.sin s :=
  ⟨arcCoord_arcPoint (cos_sq_lt s), arcCoord_arcPoint (sin_sq_lt s)⟩

/-- The boundary circle is passed once in a period. -/
theorem exists_of_edge_eq {s t : ℝ} (h : edge s = edge t) : ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have h1 : Circle.exp s = Circle.exp t := by
    refine Circle.ext (Complex.ext ?_ ?_)
    · simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
      rw [← (arcCoord_edge s).1, h, (arcCoord_edge t).1]
    · simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
      rw [← (arcCoord_edge s).2, h, (arcCoord_edge t).2]
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h1
  exact ⟨k, by rw [hk]; ring⟩

/-- The image of the boundary circle. -/
theorem range_edge : range edge = {p | (p.1 : ℂ).re + (p.2 : ℂ).re = 1} := by
  ext p
  constructor
  · rintro ⟨s, rfl⟩
    change (arcPoint (Real.cos s) : ℂ).re + (arcPoint (Real.sin s) : ℂ).re = 1
    rw [re_arcPoint (cos_sq_lt s).le, re_arcPoint (sin_sq_lt s).le]
    linarith [Real.sin_sq_add_cos_sq s]
  · intro hp
    have hp : (p.1 : ℂ).re + (p.2 : ℂ).re = 1 := hp
    have h₁ := (Complex.abs_re_le_norm (p.1 : ℂ)).trans_eq (Circle.norm_coe _)
    have h₂ := (Complex.abs_re_le_norm (p.2 : ℂ)).trans_eq (Circle.norm_coe _)
    have h₁' : -1 < (p.1 : ℂ).re := by linarith [(abs_le.1 h₂).2]
    have h₂' : -1 < (p.2 : ℂ).re := by linarith [(abs_le.1 h₁).2]
    have hn : ‖(⟨arcCoord p.1, arcCoord p.2⟩ : ℂ)‖ = 1 := by
      rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, Complex.sq_norm,
        Complex.normSq_mk, ← sq, ← sq, arcCoord_sq h₁', arcCoord_sq h₂']
      linarith
    obtain ⟨s, hs⟩ := Circle.exp_surjective ⟨⟨arcCoord p.1, arcCoord p.2⟩,
      mem_sphere_zero_iff_norm.2 hn⟩
    have hs : (Circle.exp s : ℂ) = ⟨arcCoord p.1, arcCoord p.2⟩ := congrArg Subtype.val hs
    have hc := congrArg Complex.re hs
    have hs := congrArg Complex.im hs
    simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] at hc hs
    refine ⟨s, ?_⟩
    rw [edge, hc, hs, arcPoint_arcCoord h₁', arcPoint_arcCoord h₂']

/-- The coordinate `arcCoord` is smooth away from `-1`. -/
theorem contMDiffAt_arcCoord {z : Circle} (hz : -1 < (z : ℂ).re) :
    ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ arcCoord z := by
  have h : ContDiffAt ℝ ∞ (fun w : ℂ => w.im / √(1 + w.re)) (z : ℂ) :=
    Complex.imCLM.contDiff.contDiffAt.div ((contDiffAt_const.add
      Complex.reCLM.contDiff.contDiffAt).sqrt (neg_lt_iff_pos_add'.1 hz).ne')
      (Real.sqrt_pos.2 (neg_lt_iff_pos_add'.1 hz)).ne'
  exact h.contMDiffAt.comp z PlanarDomain.contMDiff_coe_circle.contMDiffAt

/-- The derivative of the boundary circle vanishes nowhere. -/
theorem mfderiv_edge_ne_zero (s : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) edge s ≠ 0 := by
  intro h
  have key : ∀ f : Circle × Circle → ℝ, MDifferentiableAt ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, ℝ) f (edge s) →
      ∀ a, HasDerivAt (f ∘ edge) a s → a = 0 := by
    intro f hf a ha
    have := mfderiv_comp s hf (contMDiff_edge.mdifferentiableAt (by simp))
    rw [h, mfderiv_eq_fderiv, ha.hasFDerivAt.fderiv] at this
    exact (one_smul ℝ a).symm.trans ((DFunLike.congr_fun this (1 : ℝ)).trans
      (map_zero (mfderiv ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, ℝ) f (edge s))))
  have hcoord : -1 < ((edge s).1 : ℂ).re ∧ -1 < ((edge s).2 : ℂ).re := by
    rw [edge, re_arcPoint (cos_sq_lt s).le, re_arcPoint (sin_sq_lt s).le]
    constructor <;> linarith [cos_sq_lt s, sin_sq_lt s]
  have hsin := key (fun p => arcCoord p.1) (((contMDiffAt_arcCoord hcoord.1).mdifferentiableAt
    (by simp)).comp (edge s) mdifferentiableAt_fst) (-Real.sin s) (by
      convert Real.hasDerivAt_cos s using 1
      exact funext fun t => (arcCoord_edge t).1)
  have hcos := key (fun p => arcCoord p.2) (((contMDiffAt_arcCoord hcoord.2).mdifferentiableAt
    (by simp)).comp (edge s) mdifferentiableAt_snd) (Real.cos s) (by
      convert Real.hasDerivAt_sin s using 1
      exact funext fun t => (arcCoord_edge t).2)
  have := Real.sin_sq_add_cos_sq s
  rw [neg_eq_zero.1 hsin, hcos] at this
  norm_num at this

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- An embedding of the product of the torus with one hole and an interval carries the boundary of
the middle level to a knot. -/
theorem exists_knot {e : (Circle × Circle) × ℝ → M}
    (hinj : InjOn e ({p | (p.1 : ℂ).re + (p.2 : ℂ).re = 1} ×ˢ {0}))
    (he : ∀ q ∈ {p : Circle × Circle | (p.1 : ℂ).re + (p.2 : ℂ).re = 1} ×ˢ {(0 : ℝ)},
      IsLocalDiffeomorphAt (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ e q) :
    ∃ K : Knot.Link (𝓡 3) M 1,
      K.carrier = e '' ({p | (p.1 : ℂ).re + (p.2 : ℂ).re = 1} ×ˢ {0}) := by
  have h0 : ∀ s, (edge s, (0 : ℝ)) ∈
      {p : Circle × Circle | (p.1 : ℂ).re + (p.2 : ℂ).re = 1} ×ˢ {(0 : ℝ)} :=
    fun s => ⟨range_edge ▸ mem_range_self s, rfl⟩
  refine ⟨⟨fun _ s => e (edge s, 0), fun _ s => ?_, fun _ s => ?_, fun _ s => ?_,
    fun i j s t h => ⟨Subsingleton.elim i j, ?_⟩⟩, ?_⟩
  · exact (he _ (h0 s)).contMDiffAt.comp s ((contMDiff_edge s).prodMk contMDiffAt_const)
  · simp [edge]
  · intro h
    have hi : MDifferentiableAt 𝓘(ℝ, ℝ) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
        (fun s => (edge s, (0 : ℝ))) s :=
      (contMDiff_edge.mdifferentiableAt (by simp)).prodMk mdifferentiableAt_const
    have hc := mfderiv_comp s ((he _ (h0 s)).mdifferentiableAt (by simp)) hi
    refine mfderiv_edge_ne_zero s (ContinuousLinearMap.ext fun v => ?_)
    have hv : mfderiv 𝓘(ℝ, ℝ) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
        (fun s => (edge s, (0 : ℝ))) s v = 0 :=
      ((he _ (h0 s)).bijective_mfderiv (by simp)).1 (by
        rw [map_zero]
        exact (DFunLike.congr_fun hc v).symm.trans (DFunLike.congr_fun h v))
    rw [mfderiv_prodMk (contMDiff_edge.mdifferentiableAt (by simp)) mdifferentiableAt_const] at hv
    exact congrArg Prod.fst hv
  · exact exists_of_edge_eq (congrArg Prod.fst (hinj (h0 s) (h0 t) h))
  · refine (iUnion_const (ι := Fin 1) (range fun s => e (edge s, 0))).trans ?_
    rw [← range_edge, prod_singleton, image_image, ← range_comp]
    rfl

end Published5.HoledTorus
