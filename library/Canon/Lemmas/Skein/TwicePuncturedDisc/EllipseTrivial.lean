/-
The knot over an ellipse that bounds a disc in the twice-punctured disc is a trivial knot.
-/
import Canon.Lemmas.Analysis.ThinTube
import Canon.Lemmas.Skein.CurveLink
import Canon.Lemmas.Skein.TrivialKnot
import Canon.Lemmas.Skein.TwicePuncturedDisc.PhiArcKnots
import Canon.Lemmas.Skein.TwicePuncturedDisc.PlaneFamily

/-!
# Knots over ellipses that bound discs

A vertically framed knot in the thickened twice-punctured disc whose projection is an ellipse
with centre on the first axis, and such that the whole region bounded by the ellipse avoids the
two holes and the outer circle, is a trivial knot: its class in the skein module is
`-(A² + A⁻²) [∅]`, whatever its height function.

The proof has two steps.  First the ellipse is deformed, through smaller ellipses with the same
centre, to a small round circle, while the height is flattened to `0` and the band is made
taller; all the intermediate knots are embedded because their projections are, so threading
along them gives a constant element of the skein module.  Then the vertical band over the small
round circle is the image of the standard vertical cylinder of `ℝ³` under a coordinate ball of
the thickened disc: the plane is shrunk onto an open round disc inside the ellipse by Mathlib's
diffeomorphism `OpenPartialHomeomorph.univBall`, and the heights are doubled.  The image of the
standard cylinder under such a chart is a trivial knot.

## Main results

* `Skein.TwicePuncturedDisc.mk_ellipseKnot`: the class of the knot over an ellipse that bounds a
  disc.
* `Skein.TwicePuncturedDisc.mk_phiZeroBand`, `mk_phiOneBand`, `mk_phiThreeBand`: the pushed-in
  curves `Φ₀`, `Φ₁`, `Φ₃` are trivial knots.
-/

open scoped Manifold ContDiff
open Set Real Function TopologicalSpace

noncomputable section

namespace Skein.TwicePuncturedDisc

/-! ### Maps of the plane into the interior of the disc -/

section PlaneMaps

variable {g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}

/-- A smooth map of the plane with values in the interior of the twice-punctured disc is smooth
as a map into the interior. -/
theorem contMDiff_toDisc_of_mem (hg : ContDiff ℝ ∞ g)
    (hmem : ∀ v, g v ∈ Opens.interior twicePuncturedDisc) :
    ContMDiff (𝓡 2) (𝓡 2) ∞ fun v => toDisc (g v) := by
  refine (ContMDiff.subtypeVal_comp_iff (Opens.interior twicePuncturedDisc) _).1 ?_
  have e : (Subtype.val ∘ fun v => toDisc (g v)) = g := funext fun v => coe_toDisc (hmem v)
  rw [e]
  exact hg.contMDiff

/-- A smooth map of the plane with values in the interior of the twice-punctured disc whose
differential in the plane is injective at a point has an invertible differential there as a map
into the interior. -/
theorem bijective_mfderiv_toDisc_of_mem (hg : ContDiff ℝ ∞ g)
    (hmem : ∀ v, g v ∈ Opens.interior twicePuncturedDisc) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : Injective (fderiv ℝ g x)) :
    Bijective (mfderiv (𝓡 2) (𝓡 2) (fun v => toDisc (g v)) x) := by
  have hψ : MDifferentiableAt (𝓡 2) (𝓡 2) (fun v => toDisc (g v)) x :=
    (contMDiff_toDisc_of_mem hg hmem).mdifferentiableAt (by simp)
  have e : (fun v => (toDisc (g v) : EuclideanSpace ℝ (Fin 2))) = g :=
    funext fun v => coe_toDisc (hmem v)
  have hm : mfderiv (𝓡 2) (𝓡 2) (fun v => toDisc (g v)) x =
      fderiv ℝ (fun v => (toDisc (g v) : EuclideanSpace ℝ (Fin 2))) x := by
    rw [hψ.mfderiv, modelWithCornersSelf_coe, range_id, fderivWithin_univ]
    rfl
  rw [hm, e]
  exact ⟨hx, (LinearMap.injective_iff_surjective
    (f := (fderiv ℝ g x : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)))).1 hx⟩

end PlaneMaps

/-! ### The plane shrunk onto a round disc -/

/-- The diffeomorphism of the plane onto the open disc of radius `κ` about `(a, 0)`, in
coordinates. -/
theorem univBall_euclidean_two {a κ : ℝ} (hκ : 0 < κ) (v : EuclideanSpace ℝ (Fin 2)) :
    OpenPartialHomeomorph.univBall (!₂[a, 0] : EuclideanSpace ℝ (Fin 2)) κ v =
      !₂[a + κ * ((√(1 + ‖v‖ ^ 2))⁻¹ * v 0), κ * ((√(1 + ‖v‖ ^ 2))⁻¹ * v 1)] := by
  have h : OpenPartialHomeomorph.univBall (!₂[a, 0] : EuclideanSpace ℝ (Fin 2)) κ v =
      κ • ((√(1 + ‖v‖ ^ 2))⁻¹ • v) +ᵥ (!₂[a, 0] : EuclideanSpace ℝ (Fin 2)) := by
    rw [OpenPartialHomeomorph.univBall, dif_pos hκ]
    rfl
  rw [h]
  ext i
  fin_cases i <;> simp [add_comm]

/-- The diffeomorphism of the plane onto the open disc of radius `κ` about `(a, 0)` maps the
circle of radius `3 / 2` about the origin onto the circle of radius `3 κ / √13` about `(a, 0)`,
compatibly with the angles. -/
theorem univBall_circle {a κ : ℝ} (hκ : 0 < κ) (θ : ℝ) :
    OpenPartialHomeomorph.univBall (!₂[a, 0] : EuclideanSpace ℝ (Fin 2)) κ
        !₂[3 / 2 * cos θ, 3 / 2 * sin θ] =
      !₂[a + κ * ((√(1 + (3 / 2) ^ 2))⁻¹ * (3 / 2)) * cos θ,
        κ * ((√(1 + (3 / 2) ^ 2))⁻¹ * (3 / 2)) * sin θ] := by
  have hn : ‖(!₂[3 / 2 * cos θ, 3 / 2 * sin θ] : EuclideanSpace ℝ (Fin 2))‖ = 3 / 2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have h1 : ‖(!₂[3 / 2 * cos θ, 3 / 2 * sin θ] : EuclideanSpace ℝ (Fin 2)) 0‖ ^ 2 +
        ‖(!₂[3 / 2 * cos θ, 3 / 2 * sin θ] : EuclideanSpace ℝ (Fin 2)) 1‖ ^ 2 = (3 / 2) ^ 2 := by
      simp only [Real.norm_eq_abs, sq_abs]
      simp
      nlinarith [sin_sq_add_cos_sq θ]
    rw [h1]
    exact Real.sqrt_sq (by norm_num)
  rw [univBall_euclidean_two hκ, hn, euclidean_two_eq_iff]
  constructor <;> simp <;> ring

/-! ### Ellipses inside an ellipse -/

section Ellipse

variable {a p q : ℝ}

/-- If the region bounded by the ellipse with centre `(a, 0)` and half-axes `p`, `q` lies in the
interior of the twice-punctured disc, so does every ellipse with the same centre and smaller
half-axes. -/
theorem ellipse_mem_of_le (hp : 0 < p) (hq : 0 < q)
    (hmem : ∀ x y : ℝ, (x / p) ^ 2 + (y / q) ^ 2 ≤ 1 →
      !₂[a + x, y] ∈ Opens.interior twicePuncturedDisc)
    {p' q' : ℝ} (hp₀ : 0 ≤ p') (hp' : p' ≤ p) (hq₀ : 0 ≤ q') (hq' : q' ≤ q) (θ : ℝ) :
    !₂[a + p' * cos θ, q' * sin θ] ∈ Opens.interior twicePuncturedDisc := by
  refine hmem _ _ ?_
  have h1 : (p' * cos θ / p) ^ 2 ≤ cos θ ^ 2 := by
    have e : p' * cos θ / p = p' / p * cos θ := by ring
    rw [e, mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _)
      (pow_le_one₀ (div_nonneg hp₀ hp.le) ((div_le_one hp).2 hp'))
  have h2 : (q' * sin θ / q) ^ 2 ≤ sin θ ^ 2 := by
    have e : q' * sin θ / q = q' / q * sin θ := by ring
    rw [e, mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _)
      (pow_le_one₀ (div_nonneg hq₀ hq.le) ((div_le_one hq).2 hq'))
  linarith [cos_sq_add_sin_sq θ]

/-- If the region bounded by the ellipse with centre `(a, 0)` and half-axes `p`, `q` lies in the
interior of the twice-punctured disc, then the diffeomorphism of the plane onto the open disc of
radius `min p q` about `(a, 0)` takes its values in this interior. -/
theorem univBall_mem_interior (hp : 0 < p) (hq : 0 < q)
    (hmem : ∀ x y : ℝ, (x / p) ^ 2 + (y / q) ^ 2 ≤ 1 →
      !₂[a + x, y] ∈ Opens.interior twicePuncturedDisc)
    (v : EuclideanSpace ℝ (Fin 2)) :
    OpenPartialHomeomorph.univBall (!₂[a, 0] : EuclideanSpace ℝ (Fin 2)) (min p q) v ∈
      Opens.interior twicePuncturedDisc := by
  have hκ : 0 < min p q := lt_min hp hq
  set g := OpenPartialHomeomorph.univBall (!₂[a, 0] : EuclideanSpace ℝ (Fin 2)) (min p q)
  have hball : g v ∈ Metric.ball (!₂[a, 0] : EuclideanSpace ℝ (Fin 2)) (min p q) :=
    ThinTube.univBall_mem_ball hκ v
  rw [Metric.mem_ball, ← euclidean_two_eta (g v), dist_euclidean_two,
    Real.sqrt_lt' hκ] at hball
  have e : g v = !₂[a + (g v 0 - a), g v 1] := by
    rw [← euclidean_two_eta (g v), euclidean_two_eq_iff]
    constructor <;> simp
  rw [e]
  refine hmem _ _ ?_
  have h1 : ((g v 0 - a) / p) ^ 2 ≤ ((g v 0 - a) / min p q) ^ 2 := by
    rw [div_pow, div_pow]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (pow_le_pow_left₀ hκ.le (min_le_left p q) 2)
  have h2 : (g v 1 / q) ^ 2 ≤ (g v 1 / min p q) ^ 2 := by
    rw [div_pow, div_pow]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (pow_le_pow_left₀ hκ.le (min_le_right p q) 2)
  have h3 : ((g v 0 - a) / min p q) ^ 2 + (g v 1 / min p q) ^ 2 < 1 := by
    rw [div_pow, div_pow, ← add_div, div_lt_one (by positivity)]
    simpa using hball
  linarith

/-- **The round circle inside the ellipse is trivial.**  If the region bounded by the ellipse
with centre `(a, 0)` and half-axes `p`, `q` lies in the interior of the twice-punctured disc,
then threading `X` along the vertical band of half-height `1` at the height `0` over the circle
of radius `3 κ / √13` about `(a, 0)`, where `κ = min p q`, gives `-(A² + A⁻²) [∅]`: this band is
the image of the standard vertical cylinder under a coordinate ball of the thickened disc. -/
theorem thread_roundBand (R : Type*) [CommRing R] (A : Rˣ) (hp : 0 < p) (hq : 0 < q)
    (hmem : ∀ x y : ℝ, (x / p) ^ 2 + (y / q) ^ 2 ≤ 1 →
      !₂[a + x, y] ∈ Opens.interior twicePuncturedDisc) :
    threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => (Polynomial.X : Polynomial R))
        (fun _ => verticalBand
          (fun t => toDisc !₂[a + min p q * ((√(1 + (3 / 2) ^ 2))⁻¹ * (3 / 2)) * cos (angle t),
            min p q * ((√(1 + (3 / 2) ^ 2))⁻¹ * (3 / 2)) * sin (angle t)])
          (fun _ => 0) 1) =
      -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) •
        SkeinModule.mk (thickenedOrientation orientation) R A ∅) := by
  have hκ : 0 < min p q := lt_min hp hq
  have hgmem := univBall_mem_interior hp hq hmem
  have hg : ContDiff ℝ ∞
      (OpenPartialHomeomorph.univBall (!₂[a, 0] : EuclideanSpace ℝ (Fin 2)) (min p q)) :=
    OpenPartialHomeomorph.contDiff_univBall
  have hψ := contMDiff_toDisc_of_mem hg hgmem
  have hbij : ∀ x, Bijective (mfderiv (𝓡 2) (𝓡 2) (fun v => toDisc
      (OpenPartialHomeomorph.univBall (!₂[a, 0] : EuclideanSpace ℝ (Fin 2)) (min p q) v)) x) :=
    fun x => bijective_mfderiv_toDisc_of_mem hg hgmem (ThinTube.injective_fderiv_univBall hκ x)
  have hinj : InjOn (fun v => toDisc
      (OpenPartialHomeomorph.univBall (!₂[a, 0] : EuclideanSpace ℝ (Fin 2)) (min p q) v))
      {x | ∀ k, |x k| ≤ 3} := by
    intro v _ w _ hvw
    have h1 : OpenPartialHomeomorph.univBall (!₂[a, 0] : EuclideanSpace ℝ (Fin 2)) (min p q) v =
        OpenPartialHomeomorph.univBall (!₂[a, 0] : EuclideanSpace ℝ (Fin 2)) (min p q) w := by
      rw [← coe_toDisc (hgmem v), ← coe_toDisc (hgmem w)]
      exact congrArg Subtype.val hvw
    exact ThinTube.injective_univBall h1
  have hφ := contMDiff_thickChart hψ
  have hφbij := bijective_mfderiv_thickChart hψ hbij
  have hφinj := injOn_thickChart hinj
  have hb := SkeinModule.isBandFamily_comp_tiltedBand_of_bijective hφ hφbij hφinj (π / 2)
  have hround : (fun x : ℝ × ℝ => thickChart (fun v => toDisc
      (OpenPartialHomeomorph.univBall (!₂[a, 0] : EuclideanSpace ℝ (Fin 2)) (min p q) v))
        (tiltedBand (π / 2) x)) =
      verticalBand
        (fun t => toDisc !₂[a + min p q * ((√(1 + (3 / 2) ^ 2))⁻¹ * (3 / 2)) * cos (angle t),
          min p q * ((√(1 + (3 / 2) ^ 2))⁻¹ * (3 / 2)) * sin (angle t)])
        (fun _ => 0) 1 := by
    funext x
    have e1 : planePart (tiltedBand (π / 2) x) =
        !₂[3 / 2 * cos (2 * π * x.1), 3 / 2 * sin (2 * π * x.1)] := by
      rw [tiltedBand_pi_div_two, planePart_apply]
      simp
    have e2 : (tiltedBand (π / 2) x) 2 = x.2 / 2 := by
      rw [tiltedBand_pi_div_two]
      simp
    refine Prod.ext ?_ ?_
    · show toDisc (OpenPartialHomeomorph.univBall (!₂[a, 0] : EuclideanSpace ℝ (Fin 2))
        (min p q) (planePart (tiltedBand (π / 2) x))) = _
      rw [e1, univBall_circle hκ]
      rfl
    · show 2 * (tiltedBand (π / 2) x) 2 = 0 + 1 * x.2
      rw [e2]
      ring
  rw [← hround,
    thread_X (thickenedOrientation orientation) A hb ⟨bandSet _, 1, _, hb, rfl⟩ rfl]
  exact SkeinModule.mk_tiltedBand_of_bijective (thickenedOrientation orientation) R A hφ hφbij
    hφinj (π / 2) rfl

end Ellipse

/-! ### The knot over an ellipse -/

/-- **The knot over an ellipse that bounds a disc is trivial.**  If the ellipse with centre
`(a, 0)` and half-axes `p`, `q` lies with its inside in the interior of the twice-punctured
disc, then a framed link swept out by the vertically framed knot over it, at any smooth height
of period `1`, has the class `-(A² + A⁻²) [∅]` in the skein module of the thickened disc. -/
theorem mk_ellipseKnot (R : Type*) [CommRing R] (A : Rˣ) {a p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (hhp : Function.Periodic h 1)
    (hmem : ∀ x y : ℝ, (x / p) ^ 2 + (y / q) ^ 2 ≤ 1 →
      !₂[a + x, y] ∈ Opens.interior twicePuncturedDisc)
    {K : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Opens.interior twicePuncturedDisc × ℝ)}
    (hK : (K : Set (Opens.interior twicePuncturedDisc × ℝ)) =
      bandSet fun _ : Fin 1 => ellipseKnot a p q h) :
    SkeinModule.mk (thickenedOrientation orientation) R A K =
      -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) •
        SkeinModule.mk (thickenedOrientation orientation) R A ∅) := by
  have hκ : 0 < min p q := lt_min hp hq
  have hs₀ : 0 < (√(1 + (3 / 2 : ℝ) ^ 2))⁻¹ * (3 / 2) := by positivity
  have hs₁ : (√(1 + (3 / 2 : ℝ) ^ 2))⁻¹ * (3 / 2) ≤ 1 := by
    rw [inv_mul_le_iff₀ (by positivity), mul_one, Real.le_sqrt' (by norm_num)]
    norm_num
  have hρ₀ : 0 < min p q * ((√(1 + (3 / 2) ^ 2))⁻¹ * (3 / 2)) := mul_pos hκ hs₀
  have hρp : min p q * ((√(1 + (3 / 2) ^ 2))⁻¹ * (3 / 2)) ≤ p :=
    (mul_le_of_le_one_right hκ.le hs₁).trans (min_le_left p q)
  have hρq : min p q * ((√(1 + (3 / 2) ^ 2))⁻¹ * (3 / 2)) ≤ q :=
    (mul_le_of_le_one_right hκ.le hs₁).trans (min_le_right p q)
  rw [← thread_X (thickenedOrientation orientation) A
    (isBandFamily_ellipseKnot hp.ne' hq.ne' hh hhp
      (ellipse_mem_of_le hp hq hmem hp.le le_rfl hq.le le_rfl)) K hK,
    ← thread_roundBand R A hp hq hmem]
  generalize min p q * ((√(1 + (3 / 2) ^ 2))⁻¹ * (3 / 2)) = ρ at hρ₀ hρp hρq ⊢
  have hP : ∀ u ∈ Icc (0 : ℝ) 1, 0 < (1 - u) * p + u * ρ ∧ (1 - u) * p + u * ρ ≤ p := by
    intro u hu
    have hu0 := hu.1
    have hu1 := hu.2
    constructor <;> nlinarith
  have hQ : ∀ u ∈ Icc (0 : ℝ) 1, 0 < (1 - u) * q + u * ρ ∧ (1 - u) * q + u * ρ ≤ q := by
    intro u hu
    have hu0 := hu.1
    have hu1 := hu.2
    constructor <;> nlinarith
  have key := thread_verticalBand_eq_of_planeFamily (thickenedOrientation orientation) A
    (n := 1)
    (c := fun _ x => !₂[a + ((1 - x.1) * p + x.1 * ρ) * cos (angle x.2),
      ((1 - x.1) * q + x.1 * ρ) * sin (angle x.2)])
    (c' := fun _ u t => !₂[((1 - u) * p + u * ρ) * (-sin (2 * π * t) * (2 * π)),
      ((1 - u) * q + u * ρ) * (cos (2 * π * t) * (2 * π))])
    (h := fun _ x => (1 - x.1) * h x.2) (r := fun _ u => 1 / 4 + 3 / 4 * u)
    (fun _ => by
      rw [contDiff_euclidean]
      intro i
      fin_cases i
      · simp only [angle]
        simpa using (by fun_prop : ContDiff ℝ ∞ fun x : ℝ × ℝ =>
          a + ((1 - x.1) * p + x.1 * ρ) * cos (2 * π * x.2))
      · simp only [angle]
        simpa using (by fun_prop : ContDiff ℝ ∞ fun x : ℝ × ℝ =>
          ((1 - x.1) * q + x.1 * ρ) * sin (2 * π * x.2)))
    (fun _ => (contDiff_const.sub contDiff_fst).mul (hh.comp contDiff_snd))
    (fun _ => by fun_prop)
    (fun _ u t => by simp only [angle, mul_add, mul_one, cos_add_two_pi, sin_add_two_pi])
    (fun _ u t => by simp only [hhp t])
    (fun u hu _ => by linarith [hu.1])
    (fun u hu _ t => ellipse_mem_of_le hp hq hmem (hP u hu).1.le (hP u hu).2 (hQ u hu).1.le
      (hQ u hu).2 _)
    (fun u hu _ t => ?_) (fun u hu _ t h0 => ?_)
    (fun u hu i j t t' heq => Or.inl ⟨Subsingleton.elim _ _, ?_⟩)
    (fun _ => (Polynomial.X : Polynomial R))
  · convert key using 3
    · funext _
      simp only [ellipseKnot]
      congr 1
      · funext t
        norm_num
      · funext t
        norm_num
      · norm_num
    · funext _
      congr 1
      · funext t
        norm_num
      · funext t
        norm_num
      · norm_num
  · exact hasDerivAt_euclidean_two
      (((hasDerivAt_two_pi_mul t).cos.const_mul ((1 - u) * p + u * ρ)).const_add a)
      ((hasDerivAt_two_pi_mul t).sin.const_mul ((1 - u) * q + u * ρ))
  · have h1 := euclidean_two_eq_iff.1 (h0.trans euclidean_two_zero.symm)
    have hpi : (2 * π) ≠ 0 := by positivity
    have hs : sin (2 * π * t) = 0 := by
      have := (mul_eq_zero.1 ((mul_eq_zero.1 h1.1).resolve_left
        (hP u hu).1.ne')).resolve_right hpi
      linarith
    have hc : cos (2 * π * t) = 0 :=
      (mul_eq_zero.1 ((mul_eq_zero.1 h1.2).resolve_left (hQ u hu).1.ne')).resolve_right hpi
    have := sin_sq_add_cos_sq (2 * π * t)
    rw [hs, hc] at this
    norm_num at this
  · rw [euclidean_two_eq_iff] at heq
    simp only [angle] at heq
    exact exists_int_eq_add_of_cos_eq_of_sin_eq
      (mul_left_cancel₀ (hP u hu).1.ne' (by linarith [heq.1]))
      (mul_left_cancel₀ (hQ u hu).1.ne' heq.2)

/-! ### The three pushed-in curves -/

/-- The coordinates of a point of the region bounded by the ellipse with half-axes `p`, `q`
about the origin are at most `p` and `q` in absolute value. -/
theorem abs_le_of_ellipse {p q x y : ℝ} (hp : 0 < p) (hq : 0 < q)
    (h : (x / p) ^ 2 + (y / q) ^ 2 ≤ 1) : |x| ≤ p ∧ |y| ≤ q := by
  have hx : |x / p| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg (y / q)])
  have hy : |y / q| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg (x / p)])
  rw [abs_div, abs_of_pos hp, div_le_one hp] at hx
  rw [abs_div, abs_of_pos hq, div_le_one hq] at hy
  exact ⟨hx, hy⟩

/-- The pushed-in curve `Φ₀` is a trivial knot. -/
theorem mk_phiZeroBand (R : Type*) [CommRing R] (A : Rˣ)
    {K : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Opens.interior twicePuncturedDisc × ℝ)}
    (hK : (K : Set (Opens.interior twicePuncturedDisc × ℝ)) =
      bandSet fun _ : Fin 1 => phiZeroBand) :
    SkeinModule.mk (thickenedOrientation orientation) R A K =
      -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) •
        SkeinModule.mk (thickenedOrientation orientation) R A ∅) := by
  refine mk_ellipseKnot R A (a := 0) (p := 15 / 16) (q := 1 / 4)
    (h := fun t => 2 * sin (angle t)) (by norm_num) (by norm_num) (by unfold angle; fun_prop)
    (fun t => by simp only [angle, mul_add, mul_one, sin_add_two_pi]) (fun x y hxy => ?_) hK
  obtain ⟨hx, hy⟩ := abs_le_of_ellipse (by norm_num) (by norm_num) hxy
  rw [abs_le] at hx hy
  refine mk_mem_interior_twicePuncturedDisc ?_ ?_ ?_ <;> nlinarith

/-- The pushed-in curve `Φ₁` is a trivial knot. -/
theorem mk_phiOneBand (R : Type*) [CommRing R] (A : Rˣ)
    {K : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Opens.interior twicePuncturedDisc × ℝ)}
    (hK : (K : Set (Opens.interior twicePuncturedDisc × ℝ)) =
      bandSet fun _ : Fin 1 => phiOneBand) :
    SkeinModule.mk (thickenedOrientation orientation) R A K =
      -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) •
        SkeinModule.mk (thickenedOrientation orientation) R A ∅) := by
  refine mk_ellipseKnot R A (a := -7 / 2) (p := 7 / 16) (q := 1 / 8)
    (h := fun t => 2 * sin (angle t)) (by norm_num) (by norm_num) (by unfold angle; fun_prop)
    (fun t => by simp only [angle, mul_add, mul_one, sin_add_two_pi]) (fun x y hxy => ?_) hK
  obtain ⟨hx, hy⟩ := abs_le_of_ellipse (by norm_num) (by norm_num) hxy
  rw [abs_le] at hx hy
  refine mk_mem_interior_twicePuncturedDisc ?_ ?_ ?_ <;> nlinarith

/-- The pushed-in curve `Φ₃` is a trivial knot. -/
theorem mk_phiThreeBand (R : Type*) [CommRing R] (A : Rˣ)
    {K : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Opens.interior twicePuncturedDisc × ℝ)}
    (hK : (K : Set (Opens.interior twicePuncturedDisc × ℝ)) =
      bandSet fun _ : Fin 1 => phiThreeBand) :
    SkeinModule.mk (thickenedOrientation orientation) R A K =
      -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) •
        SkeinModule.mk (thickenedOrientation orientation) R A ∅) := by
  refine mk_ellipseKnot R A (a := 0) (p := 1 / 4) (q := 63 / 16)
    (h := fun t => 2 * cos (angle t)) (by norm_num) (by norm_num) (by unfold angle; fun_prop)
    (fun t => by simp only [angle, mul_add, mul_one, cos_add_two_pi]) (fun x y hxy => ?_) hK
  obtain ⟨hx, hy⟩ := abs_le_of_ellipse (by norm_num) (by norm_num) hxy
  rw [abs_le] at hx hy
  refine mk_mem_interior_twicePuncturedDisc ?_ ?_ ?_ <;> nlinarith

end Skein.TwicePuncturedDisc
