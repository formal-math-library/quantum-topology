/-
The five framed knots over the twice-punctured disc as families of bands, and the mirror
symmetry of the product-to-sum formula for Chebyshev-threaded curves.
-/
import Canon.Skein.TwicePuncturedDisc.Loops
import Canon.Skein.TwicePuncturedDisc.Orientation
import Canon.Lemmas.Skein.HeightMirror
import Canon.Lemmas.Skein.TwicePuncturedDisc
import Canon.Lemmas.Skein.TwicePuncturedDiscAlgebra
import Canon.Lemmas.Skein.VerticalBandFamily
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# The loops over the twice-punctured disc: bands and the mirror symmetry

The loops `x₁`, `x₂`, `y` and the figure-eight knots `γ`, `γ̄` of the thickened twice-punctured
disc are vertically framed knots over explicit plane curves.  This file proves that each of the
five bands is a family of bands, so that its cables are framed links with the expected underlying
sets, and that the reflection in the plane of height `0` fixes the three round loops and
exchanges `γ` and `γ̄`.  Hence each of the two product-to-sum formulas for Chebyshev-threaded
curves follows from the other.

## Main results

* `Skein.TwicePuncturedDisc.isBandFamily_verticalKnot_planeCurve`: the vertically framed knot
  over an immersed closed plane curve whose branches at double points are at different heights
  is a family of bands.
* `Skein.TwicePuncturedDisc.isBandFamily_firstLoop`, `isBandFamily_secondLoop`,
  `isBandFamily_outerLoop`, `isBandFamily_eightLoop`, `isBandFamily_eightLoopBar`.
* `Skein.TwicePuncturedDisc.mirror_thread_verticalKnot`: the mirror map sends a threading along
  the vertically framed knot over a curve at heights `h` to the threading along the knot over the
  same curve at heights `-h`.
* `Skein.TwicePuncturedDisc.thread_eightLoopBar_of_thread_eightLoop`: the mirror image of a
  product-to-sum formula.
* `Skein.TwicePuncturedDisc.chebyshev_eightLoopBar_of_forall`: the second formula for
  Chebyshev-threaded curves from the first.
-/

open Real Set TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace Skein.TwicePuncturedDisc

/-! ### Vertically framed knots over plane curves -/

/-- The map `toDisc` is injective on the interior of the twice-punctured disc. -/
theorem toDisc_injOn {p q : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ Opens.interior twicePuncturedDisc)
    (hq : q ∈ Opens.interior twicePuncturedDisc) (h : toDisc p = toDisc q) : p = q := by
  rw [← coe_toDisc hp, ← coe_toDisc hq, h]

/-- The vertically framed knot over a smooth closed plane curve of period `1` that stays in the
interior of the twice-punctured disc and has nowhere vanishing velocity, with a smooth height of
period `1`, is a family of bands as soon as two parameters with the same point of the curve
differ by an integer or have heights more than `1 / 2` apart. -/
theorem isBandFamily_verticalKnot_planeCurve {c c' : ℝ → EuclideanSpace ℝ (Fin 2)} {h : ℝ → ℝ}
    (hmem : ∀ t, c t ∈ Opens.interior twicePuncturedDisc) (hc : ContDiff ℝ ∞ c)
    (hh : ContDiff ℝ ∞ h) (hcp : Function.Periodic c 1) (hhp : Function.Periodic h 1)
    (hd : ∀ t, HasDerivAt c (c' t) t) (hne : ∀ t, c' t ≠ 0)
    (hsep : ∀ t t', c t = c t' → (∃ k : ℤ, t' = t + k) ∨ 1 / 2 < |h t - h t'|) :
    IsBandFamily (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, ℝ))
      fun _ : Fin 1 => verticalBand (fun t => toDisc (c t)) h (1 / 4) := by
  have e : (fun t => (toDisc (c t) : EuclideanSpace ℝ (Fin 2))) = c :=
    funext fun t => coe_toDisc (hmem t)
  have hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ fun t => toDisc (c t) :=
    contMDiff_of_contDiff_coe (by rw [e]; exact hc)
  refine isBandFamily_verticalBand (γ := fun _ t => toDisc (c t)) (h := fun _ => h)
    (r := fun _ => 1 / 4) (fun _ => by norm_num) (fun _ => hγ) (fun _ => hh)
    (fun _ t => congrArg toDisc (hcp t)) (fun _ => hhp) (fun _ t => ?_) (fun i j t t' heq => ?_)
    (fun _ _ => BoundarylessManifold.isInteriorPoint)
  · exact mfderiv_ne_zero_of_hasDerivAt_coe (hγ.mdifferentiableAt (by simp))
      (by rw [e]; exact hd t) (hne t)
  · rcases hsep t t' (toDisc_injOn (hmem t) (hmem t') heq) with hk | hlt
    · exact Or.inl ⟨Subsingleton.elim i j, hk⟩
    · exact Or.inr (by linarith)

/-- The derivative of the angle `2πt`. -/
theorem hasDerivAt_two_pi_mul (t : ℝ) : HasDerivAt (fun t : ℝ => 2 * π * t) (2 * π) t := by
  simpa using (hasDerivAt_id t).const_mul (2 * π)

/-- The vertically framed knot of height `0` over the circle of radius `r ≠ 0` about the point
`(a, 0)`, run through once at constant speed, is a family of bands when the circle lies in the
interior of the twice-punctured disc. -/
theorem isBandFamily_verticalKnot_circle {a r : ℝ} (hr : r ≠ 0)
    (hmem : ∀ θ : ℝ, !₂[a + r * cos θ, r * sin θ] ∈ Opens.interior twicePuncturedDisc) :
    IsBandFamily (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, ℝ))
      fun _ : Fin 1 => verticalBand
        (fun t => toDisc !₂[a + r * cos (2 * π * t), r * sin (2 * π * t)])
          (fun _ => 0) (1 / 4) := by
  refine isBandFamily_verticalKnot_planeCurve
    (c := fun t => !₂[a + r * cos (2 * π * t), r * sin (2 * π * t)])
    (c' := fun t => !₂[r * (-sin (2 * π * t) * (2 * π)), r * (cos (2 * π * t) * (2 * π))])
    (h := fun _ => 0) (fun _ => hmem _)
    (contDiff_euclidean_two (by fun_prop) (by fun_prop)) contDiff_const (fun t => ?_)
    (fun _ => rfl) (fun t => ?_) (fun t h0 => ?_) (fun t t' heq => Or.inl ?_)
  · simp only [mul_add, mul_one, cos_add_two_pi, sin_add_two_pi]
  · exact hasDerivAt_euclidean_two
      (((hasDerivAt_two_pi_mul t).cos.const_mul r).const_add a)
      ((hasDerivAt_two_pi_mul t).sin.const_mul r)
  · have h1 := euclidean_two_eq_iff.1 (h0.trans euclidean_two_zero.symm)
    have hpi : (2 * π) ≠ 0 := by positivity
    have hs : sin (2 * π * t) = 0 := by
      have := (mul_eq_zero.1 ((mul_eq_zero.1 h1.1).resolve_left hr)).resolve_right hpi
      linarith
    have hc : cos (2 * π * t) = 0 :=
      (mul_eq_zero.1 ((mul_eq_zero.1 h1.2).resolve_left hr)).resolve_right hpi
    have := sin_sq_add_cos_sq (2 * π * t)
    rw [hs, hc] at this
    norm_num at this
  · rw [euclidean_two_eq_iff] at heq
    exact exists_int_eq_add_of_cos_eq_of_sin_eq
      (mul_left_cancel₀ hr (by linarith [heq.1])) (mul_left_cancel₀ hr heq.2)

/-! ### The five bands -/

/-- The band `firstLoop` is a family of bands with one member. -/
theorem isBandFamily_firstLoop :
    IsBandFamily (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, ℝ)) fun _ : Fin 1 => firstLoop :=
  isBandFamily_verticalKnot_circle (a := -2) (r := 5 / 4) (by norm_num)
    circle_neg_two_mem_interior_twicePuncturedDisc

/-- The band `secondLoop` is a family of bands with one member. -/
theorem isBandFamily_secondLoop :
    IsBandFamily (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, ℝ)) fun _ : Fin 1 => secondLoop :=
  isBandFamily_verticalKnot_circle (a := 2) (r := 5 / 4) (by norm_num)
    circle_two_mem_interior_twicePuncturedDisc

/-- The band `outerLoop` is a family of bands with one member. -/
theorem isBandFamily_outerLoop :
    IsBandFamily (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, ℝ)) fun _ : Fin 1 => outerLoop := by
  have h := isBandFamily_verticalKnot_circle (a := 0) (r := 15 / 4) (by norm_num) fun θ => by
    rw [zero_add]
    exact circle_zero_mem_interior_twicePuncturedDisc θ
  simp only [zero_add] at h
  exact h

/-- Two parameters with the same point of the figure-eight curve differ by an integer, or the
values of `cos 2πt` at them differ by `2`. -/
theorem eight_separated {t t' : ℝ}
    (heq : (!₂[10 / 3 * sin (2 * π * t), 10 / 3 * sin (2 * π * t) * cos (2 * π * t)] :
        EuclideanSpace ℝ (Fin 2)) =
      !₂[10 / 3 * sin (2 * π * t'), 10 / 3 * sin (2 * π * t') * cos (2 * π * t')]) :
    (∃ k : ℤ, t' = t + k) ∨ |cos (2 * π * t) - cos (2 * π * t')| = 2 := by
  rw [euclidean_two_eq_iff] at heq
  have hs : sin (2 * π * t) = sin (2 * π * t') := by linarith [heq.1]
  by_cases hc : cos (2 * π * t) = cos (2 * π * t')
  · exact Or.inl (exists_int_eq_add_of_cos_eq_of_sin_eq hc hs)
  · right
    have h3 : sin (2 * π * t) * (cos (2 * π * t) - cos (2 * π * t')) = 0 := by
      have := heq.2
      rw [← hs] at this
      linarith
    have h0 : sin (2 * π * t) = 0 := (mul_eq_zero.1 h3).resolve_right (sub_ne_zero.2 hc)
    have ha := sin_sq_add_cos_sq (2 * π * t)
    have hb := sin_sq_add_cos_sq (2 * π * t')
    rw [← hs, h0] at hb
    rw [h0] at ha
    have h6 : (cos (2 * π * t) - cos (2 * π * t')) * (cos (2 * π * t) + cos (2 * π * t')) = 0 := by
      nlinarith
    have h7 : cos (2 * π * t) + cos (2 * π * t') = 0 :=
      (mul_eq_zero.1 h6).resolve_left (sub_ne_zero.2 hc)
    have h8 : (cos (2 * π * t) - cos (2 * π * t')) ^ 2 = 2 ^ 2 := by nlinarith
    rw [(sq_eq_sq_iff_abs_eq_abs _ _).1 h8]
    norm_num

/-- The velocity of the figure-eight curve. -/
theorem hasDerivAt_eight (t : ℝ) :
    HasDerivAt (fun t => (!₂[10 / 3 * sin (2 * π * t),
        10 / 3 * sin (2 * π * t) * cos (2 * π * t)] : EuclideanSpace ℝ (Fin 2)))
      !₂[10 / 3 * (cos (2 * π * t) * (2 * π)),
        10 / 3 * (cos (2 * π * t) * (2 * π)) * cos (2 * π * t) +
          10 / 3 * sin (2 * π * t) * (-sin (2 * π * t) * (2 * π))] t :=
  hasDerivAt_euclidean_two ((hasDerivAt_two_pi_mul t).sin.const_mul (10 / 3))
    (((hasDerivAt_two_pi_mul t).sin.const_mul (10 / 3)).mul (hasDerivAt_two_pi_mul t).cos)

/-- The velocity of the figure-eight curve vanishes nowhere. -/
theorem eight_velocity_ne_zero (t : ℝ) :
    (!₂[10 / 3 * (cos (2 * π * t) * (2 * π)),
      10 / 3 * (cos (2 * π * t) * (2 * π)) * cos (2 * π * t) +
        10 / 3 * sin (2 * π * t) * (-sin (2 * π * t) * (2 * π))] :
      EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
  intro h0
  have h1 := euclidean_two_eq_iff.1 (h0.trans euclidean_two_zero.symm)
  have hpi : (2 * π) ≠ 0 := by positivity
  have hc : cos (2 * π * t) = 0 :=
    (mul_eq_zero.1 ((mul_eq_zero.1 h1.1).resolve_left (by norm_num))).resolve_right hpi
  have h2 := h1.2
  rw [hc] at h2
  have h3 : sin (2 * π * t) * sin (2 * π * t) * (2 * π) = 0 := by linarith
  have hs : sin (2 * π * t) = 0 := by
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact mul_self_eq_zero.1 h4
    · exact absurd h4 hpi
  have := sin_sq_add_cos_sq (2 * π * t)
  rw [hs, hc] at this
  norm_num at this

/-- The band `eightLoop` is a family of bands with one member, although the curve under it has a
double point: there the two branches are at the heights `1` and `-1`. -/
theorem isBandFamily_eightLoop :
    IsBandFamily (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, ℝ)) fun _ : Fin 1 => eightLoop := by
  refine isBandFamily_verticalKnot_planeCurve
    (c := fun t => !₂[10 / 3 * sin (2 * π * t), 10 / 3 * sin (2 * π * t) * cos (2 * π * t)])
    (h := fun t => cos (2 * π * t)) (fun _ => eight_mem_interior_twicePuncturedDisc _)
    (contDiff_euclidean_two (by fun_prop) (by fun_prop)) (by fun_prop) (fun t => ?_)
    (fun t => ?_) hasDerivAt_eight eight_velocity_ne_zero (fun t t' heq => ?_)
  · simp only [mul_add, mul_one, cos_add_two_pi, sin_add_two_pi]
  · simp only [mul_add, mul_one, cos_add_two_pi]
  · rcases eight_separated heq with hk | h2
    · exact Or.inl hk
    · right
      rw [h2]
      norm_num

/-- The band `eightLoopBar` is a family of bands with one member. -/
theorem isBandFamily_eightLoopBar :
    IsBandFamily (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, ℝ))
      fun _ : Fin 1 => eightLoopBar := by
  refine isBandFamily_verticalKnot_planeCurve
    (c := fun t => !₂[10 / 3 * sin (2 * π * t), 10 / 3 * sin (2 * π * t) * cos (2 * π * t)])
    (h := fun t => -cos (2 * π * t)) (fun _ => eight_mem_interior_twicePuncturedDisc _)
    (contDiff_euclidean_two (by fun_prop) (by fun_prop)) (by fun_prop) (fun t => ?_)
    (fun t => ?_) hasDerivAt_eight eight_velocity_ne_zero (fun t t' heq => ?_)
  · simp only [mul_add, mul_one, cos_add_two_pi, sin_add_two_pi]
  · simp only [mul_add, mul_one, cos_add_two_pi]
  · rcases eight_separated heq with hk | h2
    · exact Or.inl hk
    · right
      have h3 : -cos (2 * π * t) - -cos (2 * π * t') = -(cos (2 * π * t) - cos (2 * π * t')) := by
        ring
      rw [h3, abs_neg, h2]
      norm_num

/-- The loops around the two holes lie over disjoint circles. -/
theorem firstLoop_fst_ne_secondLoop_fst (p q : ℝ × ℝ) : (firstLoop p).1 ≠ (secondLoop q).1 := by
  intro h
  have h1 := congrArg Subtype.val h
  have e1 : ((firstLoop p).1 : EuclideanSpace ℝ (Fin 2)) =
      !₂[-2 + 5 / 4 * cos (2 * π * p.1), 5 / 4 * sin (2 * π * p.1)] :=
    coe_toDisc (circle_neg_two_mem_interior_twicePuncturedDisc _)
  have e2 : ((secondLoop q).1 : EuclideanSpace ℝ (Fin 2)) =
      !₂[2 + 5 / 4 * cos (2 * π * q.1), 5 / 4 * sin (2 * π * q.1)] :=
    coe_toDisc (circle_two_mem_interior_twicePuncturedDisc _)
  rw [e1, e2, euclidean_two_eq_iff] at h1
  linarith [h1.1, cos_le_one (2 * π * p.1), neg_one_le_cos (2 * π * q.1)]

/-! ### The mirror symmetry -/

section Mirror

variable {R : Type*} [CommRing R] (A : Rˣ)

/-- The mirror map, induced by the reflection of the thickened disc in the plane of height `0`,
sends a polynomial threaded along the vertically framed knot over a curve at the heights `h`, at
the parameter `A`, to the same polynomial threaded along the vertically framed knot over the same
curve at the heights `-h`, at the parameter `A⁻¹`. -/
theorem mirror_thread_verticalKnot {γ : ℝ → Opens.interior twicePuncturedDisc} {h h' : ℝ → ℝ}
    (hb : IsBandFamily (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, ℝ))
      fun _ : Fin 1 => verticalBand γ h (1 / 4))
    (hb' : IsBandFamily (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, ℝ))
      fun _ : Fin 1 => verticalBand γ h' (1 / 4))
    (hh : ∀ t, h' t = -h t) (P : Polynomial R) :
    SkeinAlgebra.mirror orientation R A
        (threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => P)
          fun _ => verticalBand γ h (1 / 4)) =
      threadFamily (thickenedOrientation orientation) A⁻¹ (fun _ : Fin 1 => P)
        fun _ => verticalBand γ h' (1 / 4) := by
  refine SkeinAlgebra.mirror_thread_of_reflect A _ hb hb' (τ := id) Function.surjective_id
    fun _ s t => ?_
  refine Prod.ext rfl ?_
  change -(h s + 1 / 4 * t) = h' s + 1 / 4 * -t
  rw [hh]
  ring

/-- The mirror image of a product-to-sum formula: if a polynomial threaded along `γ` is the
combination `c P(y) + d P(x₁) P(x₂)` in the skein algebra with parameter `A`, then the same
polynomial threaded along `γ̄` is the combination with the same coefficients in the skein algebra
with the inverse parameter. -/
theorem thread_eightLoopBar_of_thread_eightLoop {A B : Rˣ} (hAB : A * B = 1) (P : Polynomial R)
    (c d : R)
    (h : threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => P) (fun _ => eightLoop) =
      c • threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => P) (fun _ => outerLoop) +
        d • (threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => P) (fun _ => firstLoop) *
          threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => P) fun _ => secondLoop)) :
    threadFamily (thickenedOrientation orientation) B (fun _ : Fin 1 => P) (fun _ => eightLoopBar) =
      c • threadFamily (thickenedOrientation orientation) B (fun _ : Fin 1 => P) (fun _ => outerLoop) +
        d • (threadFamily (thickenedOrientation orientation) B (fun _ : Fin 1 => P) (fun _ => firstLoop) *
          threadFamily (thickenedOrientation orientation) B (fun _ : Fin 1 => P)
            fun _ => secondLoop) := by
  obtain rfl : B = A⁻¹ := eq_inv_of_mul_eq_one_right hAB
  have h0 : ∀ t : ℝ, (0 : ℝ) = -0 := fun _ => neg_zero.symm
  have h' := congrArg (SkeinAlgebra.mirror orientation R A) h
  rw [map_add, map_smul, map_smul, SkeinAlgebra.mirror_mul] at h'
  have e8 := mirror_thread_verticalKnot A isBandFamily_eightLoop isBandFamily_eightLoopBar
    (fun _ => rfl) P
  have e1 := mirror_thread_verticalKnot A isBandFamily_firstLoop isBandFamily_firstLoop h0 P
  have e2 := mirror_thread_verticalKnot A isBandFamily_secondLoop isBandFamily_secondLoop h0 P
  have e3 := mirror_thread_verticalKnot A isBandFamily_outerLoop isBandFamily_outerLoop h0 P
  change SkeinAlgebra.mirror orientation R A
    (threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => P) fun _ => eightLoop) =
      threadFamily (thickenedOrientation orientation) A⁻¹ (fun _ : Fin 1 => P) fun _ => eightLoopBar
    at e8
  change SkeinAlgebra.mirror orientation R A
    (threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => P) fun _ => firstLoop) =
      threadFamily (thickenedOrientation orientation) A⁻¹ (fun _ : Fin 1 => P) fun _ => firstLoop at e1
  change SkeinAlgebra.mirror orientation R A
    (threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => P) fun _ => secondLoop) =
      threadFamily (thickenedOrientation orientation) A⁻¹ (fun _ : Fin 1 => P) fun _ => secondLoop at e2
  change SkeinAlgebra.mirror orientation R A
    (threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => P) fun _ => outerLoop) =
      threadFamily (thickenedOrientation orientation) A⁻¹ (fun _ : Fin 1 => P) fun _ => outerLoop at e3
  rw [e8, e1, e2, e3] at h'
  rw [h', (commute_thread_of_fst_ne orientation A⁻¹ (fun _ : Fin 1 => P) (fun _ : Fin 1 => P)
    fun _ p _ q => firstLoop_fst_ne_secondLoop_fst p q).eq]

end Mirror

/-- The two product-to-sum formulas for Chebyshev-threaded curves are mirror images of each
other: if the formula for the knot `γ` holds for every `ξ` such that `ξ ^ 4` is a primitive
`N`-th root of unity, then so does the formula for the knot `γ̄`. -/
theorem chebyshev_eightLoopBar_of_forall (N : ℕ)
    (h : ∀ ξ : ℂˣ, IsPrimitiveRoot ((ξ : ℂ) ^ 4) N →
      (threadFamily (thickenedOrientation orientation) ξ (fun _ : Fin 1 => Polynomial.Chebyshev.C ℂ N)
          fun _ => eightLoop) =
        (ξ : ℂ) ^ (-(N : ℤ) ^ 2) •
            threadFamily (thickenedOrientation orientation) ξ
              (fun _ : Fin 1 => Polynomial.Chebyshev.C ℂ N) (fun _ => outerLoop) +
          (ξ : ℂ) ^ ((N : ℤ) ^ 2) •
            (threadFamily (thickenedOrientation orientation) ξ
                (fun _ : Fin 1 => Polynomial.Chebyshev.C ℂ N) (fun _ => firstLoop) *
              threadFamily (thickenedOrientation orientation) ξ
                (fun _ : Fin 1 => Polynomial.Chebyshev.C ℂ N) fun _ => secondLoop))
    (ξ : ℂˣ) (hξ : IsPrimitiveRoot ((ξ : ℂ) ^ 4) N) :
    (threadFamily (thickenedOrientation orientation) ξ (fun _ : Fin 1 => Polynomial.Chebyshev.C ℂ N)
        fun _ => eightLoopBar) =
      (ξ : ℂ) ^ ((N : ℤ) ^ 2) •
          threadFamily (thickenedOrientation orientation) ξ
            (fun _ : Fin 1 => Polynomial.Chebyshev.C ℂ N) (fun _ => outerLoop) +
        (ξ : ℂ) ^ (-(N : ℤ) ^ 2) •
          (threadFamily (thickenedOrientation orientation) ξ
              (fun _ : Fin 1 => Polynomial.Chebyshev.C ℂ N) (fun _ => firstLoop) *
            threadFamily (thickenedOrientation orientation) ξ
              (fun _ : Fin 1 => Polynomial.Chebyshev.C ℂ N) fun _ => secondLoop) := by
  have hinv : IsPrimitiveRoot (((ξ⁻¹ : ℂˣ) : ℂ) ^ 4) N := by
    have h1 : ((ξ⁻¹ : ℂˣ) : ℂ) ^ 4 = ((ξ : ℂ) ^ 4)⁻¹ := by
      rw [Units.val_inv_eq_inv_val, inv_pow]
    rw [h1]
    exact hξ.inv
  have h2 := thread_eightLoopBar_of_thread_eightLoop (inv_mul_cancel ξ) _ _ _ (h ξ⁻¹ hinv)
  have e1 : ((ξ⁻¹ : ℂˣ) : ℂ) ^ (-(N : ℤ) ^ 2) = (ξ : ℂ) ^ ((N : ℤ) ^ 2) := by
    rw [Units.val_inv_eq_inv_val, inv_zpow, ← zpow_neg, neg_neg]
  have e2 : ((ξ⁻¹ : ℂˣ) : ℂ) ^ ((N : ℤ) ^ 2) = (ξ : ℂ) ^ (-(N : ℤ) ^ 2) := by
    rw [Units.val_inv_eq_inv_val, inv_zpow, ← zpow_neg]
  rw [e1, e2] at h2
  exact h2

end Skein.TwicePuncturedDisc
