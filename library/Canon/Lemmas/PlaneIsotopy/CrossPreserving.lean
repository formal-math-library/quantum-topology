/-
The normal form of a local diffeomorphism of the plane that preserves the cross.
-/
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# Local diffeomorphisms of the plane that preserve the cross

The cross is the union `{x | x 0 = 0 ∨ x 1 = 0}` of the two coordinate axes of the plane.  A
change of crossing charts of a link diagram on a surface is a smooth local diffeomorphism `τ` of
the plane that fixes the origin, preserves the cross and preserves the union of the open first
and third quadrants near the origin; so `τ` or `-τ` preserves the open first quadrant near the
origin.

## Main results

* `PlaneIsotopy.exists_normal_form_of_cross_preserving`: near the origin a `τ` preserving the
  cross and the first quadrant is a map `h` tangent to the identity that preserves both axes,
  followed by a positive scaling of the two axes and possibly the swap of the two coordinates.
* `PlaneIsotopy.eventually_quadrant_or_of_eventually_mul_pos`: a local homeomorphism that
  preserves the union of the first and third quadrants near the origin preserves the first
  quadrant near the origin or carries it to the third.
* `PlaneIsotopy.eventually_mul_pos_iff_or`: a smooth local diffeomorphism fixing the origin
  that preserves the cross preserves, near the origin, the union of the first and third
  quadrants, or exchanges it with the union of the second and the fourth.

## Proof

The derivative `L` of `τ` at the origin is injective, because the inverse of `τ` is
differentiable.  The curve `t ↦ τ (t • e)` along a basis vector `e` stays in the cross, so `L e`
lies in the cross (`PlaneIsotopy.apply_single_mul_eq_zero`); hence `L` is diagonal or
antidiagonal (`PlaneIsotopy.diagonal_or_antidiagonal`).  Its entries are positive because the
diagonal ray is sent into the first quadrant, and each axis is sent into an axis near the origin
because the first-order term of `τ` along it does not vanish
(`PlaneIsotopy.pos_and_eventually_axes`).
-/

open Set Topology

open scoped ContDiff

namespace PlaneIsotopy

/-- The norm of a vector of the plane is at most the sum of the absolute values of its two
coordinates. -/
theorem norm_le_abs_add_abs (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ ≤ |x 0| + |x 1| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
    sq_abs]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h0 : x 0 ^ 2 = |x 0| ^ 2 := (sq_abs _).symm
  have h1 : x 1 ^ 2 = |x 1| ^ 2 := (sq_abs _).symm
  nlinarith [abs_nonneg (x 0), abs_nonneg (x 1)]

/-- A function on the plane that vanishes at the origin and has derivative `φ` there differs
from `φ` by at most `c * ‖x‖` near the origin, for every `c > 0`. -/
theorem eventually_abs_sub_le {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {φ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ} (hf : HasFDerivAt f φ 0) (h0 : f 0 = 0) {c : ℝ}
    (hc : 0 < c) : ∀ᶠ x in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)), |f x - φ x| ≤ c * ‖x‖ := by
  have h := (hasFDerivAt_iff_isLittleO_nhds_zero.1 hf).bound hc
  filter_upwards [h] with x hx
  simpa only [zero_add, h0, sub_zero, Real.norm_eq_abs] using hx

/-- Two functions `p`, `q` on the plane vanish at the origin and have there the derivatives
`a * x 0` and `b * x 1` with `a`, `b` nonzero.  If near the origin one of them vanishes at every
point of the cross, and both are positive on the open first quadrant, then `a` and `b` are
positive, and near the origin `p` vanishes on the axis `x 0 = 0` and `q` on the axis `x 1 = 0`. -/
theorem pos_and_eventually_axes {p q : EuclideanSpace ℝ (Fin 2) → ℝ} {a b : ℝ}
    (hp : HasFDerivAt p (a • (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) 0)
    (hq : HasFDerivAt q (b • (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) 0)
    (hp0 : p 0 = 0) (hq0 : q 0 = 0)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (hcross : ∀ᶠ x in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)), (x 0 = 0 ∨ x 1 = 0) → (p x = 0 ∨ q x = 0))
    (hquad : ∀ᶠ x in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)), (0 < x 0 ∧ 0 < x 1) → (0 < p x ∧ 0 < q x)) :
    0 < a ∧ 0 < b ∧ ∀ᶠ x in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)),
      (x 0 = 0 → p x = 0) ∧ (x 1 = 0 → q x = 0) := by
  have hpφ : ∀ x : EuclideanSpace ℝ (Fin 2),
      (a • (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) x = a * x 0 :=
    fun x => rfl
  have hqφ : ∀ x : EuclideanSpace ℝ (Fin 2),
      (b • (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) x = b * x 1 :=
    fun x => rfl
  -- the diagonal point `(t, t)`
  have hdiag : ∀ t : ℝ, 0 < t → (0 < (!₂[t, t] : EuclideanSpace ℝ (Fin 2)) 0 ∧
      0 < (!₂[t, t] : EuclideanSpace ℝ (Fin 2)) 1) ∧
      ‖(!₂[t, t] : EuclideanSpace ℝ (Fin 2))‖ ≤ 2 * t ∧
      (!₂[t, t] : EuclideanSpace ℝ (Fin 2)) 0 = t ∧
      (!₂[t, t] : EuclideanSpace ℝ (Fin 2)) 1 = t := by
    intro t ht
    have e0 : (!₂[t, t] : EuclideanSpace ℝ (Fin 2)) 0 = t := rfl
    have e1 : (!₂[t, t] : EuclideanSpace ℝ (Fin 2)) 1 = t := rfl
    refine ⟨⟨by rw [e0]; exact ht, by rw [e1]; exact ht⟩, ?_, e0, e1⟩
    have := norm_le_abs_add_abs (!₂[t, t] : EuclideanSpace ℝ (Fin 2))
    rw [e0, e1, abs_of_pos ht] at this
    linarith
  have hapos : 0 < a := by
    by_contra hneg
    have ha' : a < 0 := lt_of_le_of_ne (not_lt.1 hneg) ha
    have h1 := eventually_abs_sub_le hp hp0 (c := -a / 4) (by linarith)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (h1.and hquad)
    obtain ⟨hpos, hn, e0, e1⟩ := hdiag (δ / 4) (by linarith)
    have hx : dist (!₂[δ / 4, δ / 4] : EuclideanSpace ℝ (Fin 2)) 0 < δ := by
      rw [dist_zero_right]; linarith
    obtain ⟨h2, h3⟩ := hball hx
    have h4 := (h3 hpos).1
    rw [hpφ, e0] at h2
    have h5 := (abs_le.1 h2).2
    nlinarith
  have hbpos : 0 < b := by
    by_contra hneg
    have hb' : b < 0 := lt_of_le_of_ne (not_lt.1 hneg) hb
    have h1 := eventually_abs_sub_le hq hq0 (c := -b / 4) (by linarith)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (h1.and hquad)
    obtain ⟨hpos, hn, e0, e1⟩ := hdiag (δ / 4) (by linarith)
    have hx : dist (!₂[δ / 4, δ / 4] : EuclideanSpace ℝ (Fin 2)) 0 < δ := by
      rw [dist_zero_right]; linarith
    obtain ⟨h2, h3⟩ := hball hx
    have h4 := (h3 hpos).2
    rw [hqφ, e1] at h2
    have h5 := (abs_le.1 h2).2
    nlinarith
  refine ⟨hapos, hbpos, ?_⟩
  have h1 := eventually_abs_sub_le hp hp0 (c := a / 2) (by linarith)
  have h2 := eventually_abs_sub_le hq hq0 (c := b / 2) (by linarith)
  filter_upwards [h1, h2, hcross] with x hx1 hx2 hx3
  rw [hpφ] at hx1
  rw [hqφ] at hx2
  have hn := norm_le_abs_add_abs x
  constructor
  · intro h0
    rcases hx3 (Or.inl h0) with h | h
    · exact h
    · -- `q x = 0` forces `x 1 = 0`, hence `x = 0`
      rw [h, zero_sub, abs_neg, abs_mul, abs_of_pos hbpos] at hx2
      rw [h0, abs_zero, zero_add] at hn
      have h3 : |x 1| = 0 := by nlinarith [abs_nonneg (x 1), norm_nonneg x]
      have hx0 : x = 0 := by
        ext i
        fin_cases i
        · exact h0
        · exact abs_eq_zero.1 h3
      rw [hx0, hp0]
  · intro h0
    rcases hx3 (Or.inr h0) with h | h
    · rw [h, zero_sub, abs_neg, abs_mul, abs_of_pos hapos] at hx1
      rw [h0, abs_zero, add_zero] at hn
      have h3 : |x 0| = 0 := by nlinarith [abs_nonneg (x 0), norm_nonneg x]
      have hx0 : x = 0 := by
        ext i
        fin_cases i
        · exact abs_eq_zero.1 h3
        · exact h0
      rw [hx0, hq0]
    · exact h

/-- The coordinates of the image of a vector under a linear map of the plane, in terms of the
images of the two basis vectors. -/
theorem clm_apply_coord (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (v : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) :
    L v j = v 0 * L (EuclideanSpace.single 0 1) j + v 1 * L (EuclideanSpace.single 1 1) j := by
  have hv : v = v 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      v 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    ext i
    fin_cases i <;> simp
  conv_lhs => rw [hv]
  simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

/-- An injective linear map of the plane that sends each of the two basis vectors into the cross
is diagonal or antidiagonal, with nonzero entries. -/
theorem diagonal_or_antidiagonal
    {L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)} (hinj : Function.Injective L)
    (h0 : L (EuclideanSpace.single 0 1) 0 * L (EuclideanSpace.single 0 1) 1 = 0)
    (h1 : L (EuclideanSpace.single 1 1) 0 * L (EuclideanSpace.single 1 1) 1 = 0) :
    (L (EuclideanSpace.single 0 1) 1 = 0 ∧ L (EuclideanSpace.single 1 1) 0 = 0 ∧
        L (EuclideanSpace.single 0 1) 0 ≠ 0 ∧ L (EuclideanSpace.single 1 1) 1 ≠ 0) ∨
      (L (EuclideanSpace.single 0 1) 0 = 0 ∧ L (EuclideanSpace.single 1 1) 1 = 0 ∧
        L (EuclideanSpace.single 0 1) 1 ≠ 0 ∧ L (EuclideanSpace.single 1 1) 0 ≠ 0) := by
  have key : ∀ s t : ℝ, (∀ j : Fin 2, s * L (EuclideanSpace.single 0 1) j +
      t * L (EuclideanSpace.single 1 1) j = 0) → s = 0 ∧ t = 0 := by
    intro s t hst
    have hv : L (!₂[s, t] : EuclideanSpace ℝ (Fin 2)) = L 0 := by
      rw [map_zero]
      ext j
      rw [clm_apply_coord L _ j]
      exact hst j
    have hv' := hinj hv
    exact ⟨congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hv',
      congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hv'⟩
  set u0 := L (EuclideanSpace.single 0 1) 0
  set u1 := L (EuclideanSpace.single 0 1) 1
  set w0 := L (EuclideanSpace.single 1 1) 0
  set w1 := L (EuclideanSpace.single 1 1) 1
  have hu : ¬ (u0 = 0 ∧ u1 = 0) := fun ⟨a, b⟩ => by
    have := (key 1 0 (fun j => by fin_cases j <;> simp [u0, u1] at a b ⊢ <;> assumption)).1
    exact one_ne_zero this
  have hw : ¬ (w0 = 0 ∧ w1 = 0) := fun ⟨a, b⟩ => by
    have := (key 0 1 (fun j => by fin_cases j <;> simp [w0, w1] at a b ⊢ <;> assumption)).2
    exact one_ne_zero this
  rcases mul_eq_zero.1 h0 with a | a <;> rcases mul_eq_zero.1 h1 with b | b
  · -- both images on the second axis
    exfalso
    have := key w1 (-u1) (fun j => by
      fin_cases j
      · change w1 * u0 + -u1 * w0 = 0
        rw [a, b]; ring
      · change w1 * u1 + -u1 * w1 = 0
        ring)
    exact hu ⟨a, neg_eq_zero.1 this.2⟩
  · exact Or.inr ⟨a, b, fun h => hu ⟨a, h⟩, fun h => hw ⟨h, b⟩⟩
  · exact Or.inl ⟨a, b, fun h => hu ⟨h, a⟩, fun h => hw ⟨b, h⟩⟩
  · -- both images on the first axis
    exfalso
    have := key w0 (-u0) (fun j => by
      fin_cases j
      · change w0 * u0 + -u0 * w0 = 0
        ring
      · change w0 * u1 + -u0 * w1 = 0
        rw [a, b]; ring)
    exact hu ⟨neg_eq_zero.1 this.2, a⟩

/-- If a map of the plane fixing the origin sends the cross into the cross near the origin, then
its derivative at the origin sends each basis vector into the cross. -/
theorem apply_single_mul_eq_zero {τ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)} (hL : HasFDerivAt τ L 0)
    (hτ0 : τ 0 = 0)
    (hcross : ∀ᶠ x in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)),
      (x 0 = 0 ∨ x 1 = 0) → (τ x 0 = 0 ∨ τ x 1 = 0)) (i : Fin 2) :
    L (EuclideanSpace.single i 1) 0 * L (EuclideanSpace.single i 1) 1 = 0 := by
  by_contra hne
  obtain ⟨h0, h1⟩ := mul_ne_zero_iff.1 hne
  set u := L (EuclideanSpace.single i 1) with hu
  have hcpos : 0 < min |u 0| |u 1| / 2 :=
    half_pos (lt_min (abs_pos.2 h0) (abs_pos.2 h1))
  have hp : ∀ j : Fin 2, HasFDerivAt (fun x => τ x j)
      ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).comp L) 0 :=
    fun j => (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.comp 0 hL
  have e0 := eventually_abs_sub_le (hp 0) (by rw [hτ0]; rfl) hcpos
  have e1 := eventually_abs_sub_le (hp 1) (by rw [hτ0]; rfl) hcpos
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (e0.and (e1.and hcross))
  have hxn : ‖(δ / 2) • (EuclideanSpace.single i 1 : EuclideanSpace ℝ (Fin 2))‖ = δ / 2 := by
    rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_of_nonneg (by linarith)]
  have hxd : dist ((δ / 2) • (EuclideanSpace.single i 1 : EuclideanSpace ℝ (Fin 2))) 0 < δ := by
    rw [dist_zero_right, hxn]; linarith
  obtain ⟨b0, b1, b2⟩ := hball hxd
  have hLx : ∀ j : Fin 2, ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).comp L)
      ((δ / 2) • (EuclideanSpace.single i 1 : EuclideanSpace ℝ (Fin 2))) = δ / 2 * u j := by
    intro j
    rw [ContinuousLinearMap.comp_apply, map_smul]
    rfl
  rw [hLx, hxn] at b0 b1
  have hxc : ((δ / 2) • (EuclideanSpace.single i 1 : EuclideanSpace ℝ (Fin 2))) 0 = 0 ∨
      ((δ / 2) • (EuclideanSpace.single i 1 : EuclideanSpace ℝ (Fin 2))) 1 = 0 := by
    fin_cases i
    · right; simp
    · left; simp
  have hδ2 : 0 < δ / 2 := half_pos hδ
  rcases b2 hxc with h | h
  · rw [h, zero_sub, abs_neg, abs_mul, abs_of_pos hδ2] at b0
    have h2 : min |u 0| |u 1| ≤ |u 0| := min_le_left _ _
    have h3 := abs_pos.2 h0
    nlinarith
  · rw [h, zero_sub, abs_neg, abs_mul, abs_of_pos hδ2] at b1
    have h2 : min |u 0| |u 1| ≤ |u 1| := min_le_right _ _
    have h3 := abs_pos.2 h1
    nlinarith

/-- The derivative at the origin of a local homeomorphism of the plane that fixes the origin and
has a smooth inverse is injective. -/
theorem injective_of_hasFDerivAt
    (τ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))
    (hτ' : ContDiffOn ℝ ∞ τ.symm τ.target)
    (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ τ.source) (hτ0 : τ 0 = 0)
    {L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)} (hL : HasFDerivAt τ L 0) :
    Function.Injective L := by
  have ht : (0 : EuclideanSpace ℝ (Fin 2)) ∈ τ.target := by
    rw [← hτ0]; exact τ.map_source h0
  have hd : DifferentiableAt ℝ τ.symm 0 :=
    (hτ'.contDiffAt (τ.open_target.mem_nhds ht)).differentiableAt (by simp)
  have hL' : HasFDerivAt τ.symm (fderiv ℝ τ.symm 0) (τ 0) := by
    rw [hτ0]; exact hd.hasFDerivAt
  have hcomp : HasFDerivAt (τ.symm ∘ τ) ((fderiv ℝ τ.symm 0).comp L) 0 := hL'.comp 0 hL
  have hid : HasFDerivAt (τ.symm ∘ τ)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) 0 :=
    (hasFDerivAt_id 0).congr_of_eventuallyEq (by
      filter_upwards [τ.eventually_left_inverse h0] with y hy using hy)
  have heq := hcomp.unique hid
  have e : ∀ v, (fderiv ℝ τ.symm 0) (L v) = v := fun v => DFunLike.congr_fun heq v
  intro v w hvw
  have h1 := congrArg (fderiv ℝ τ.symm 0) hvw
  rwa [e, e] at h1

/-- The map `h x = (p x / a, q x / b)` built from two functions `p`, `q` whose derivatives at
the origin are `a * x 0` and `b * x 1`: it is tangent to the identity at the origin, and it
preserves the two axes when `p` vanishes on the axis `x 0 = 0` and `q` on the axis `x 1 = 0`. -/
theorem normal_form_aux {p q : EuclideanSpace ℝ (Fin 2) → ℝ} {a b ρ : ℝ} (ha : 0 < a)
    (hb : 0 < b)
    (hp : HasFDerivAt p (a • (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) 0)
    (hq : HasFDerivAt q (b • (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) 0)
    (hp0 : p 0 = 0) (hq0 : q 0 = 0)
    (hps : ContDiffOn ℝ ∞ p (Metric.ball 0 ρ)) (hqs : ContDiffOn ℝ ∞ q (Metric.ball 0 ρ))
    (hax : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ρ,
      (x 0 = 0 → p x = 0) ∧ (x 1 = 0 → q x = 0)) :
    ∃ h : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      ContDiffOn ℝ ∞ h (Metric.ball 0 ρ) ∧ h 0 = 0 ∧
      HasFDerivAt h (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) 0 ∧
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ρ, ∀ i : Fin 2, x i = 0 → h x i = 0) ∧
      ∀ x, p x = a * h x 0 ∧ q x = b * h x 1 := by
  refine ⟨fun x => !₂[p x / a, q x / b], ?_, ?_, ?_, ?_, ?_⟩
  · rw [contDiffOn_euclidean]
    intro i
    fin_cases i
    · exact hps.div_const a
    · exact hqs.div_const b
  · ext i
    fin_cases i
    · change p 0 / a = 0
      rw [hp0, zero_div]
    · change q 0 / b = 0
      rw [hq0, zero_div]
  · rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]
    intro i
    rw [hasFDerivWithinAt_univ]
    fin_cases i
    · have h1 : HasFDerivAt (fun x => p x / a)
          (a⁻¹ • (a • (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))) 0 := by
        simp only [div_eq_inv_mul]
        exact hp.const_mul a⁻¹
      refine h1.congr_fderiv ?_
      ext v
      change a⁻¹ * (a * v 0) = v 0
      field_simp
    · have h1 : HasFDerivAt (fun x => q x / b)
          (b⁻¹ • (b • (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))) 0 := by
        simp only [div_eq_inv_mul]
        exact hq.const_mul b⁻¹
      refine h1.congr_fderiv ?_
      ext v
      change b⁻¹ * (b * v 1) = v 1
      field_simp
  · intro x hx i hi
    fin_cases i
    · change p x / a = 0
      rw [(hax x hx).1 hi, zero_div]
    · change q x / b = 0
      rw [(hax x hx).2 hi, zero_div]
  · intro x
    constructor
    · change p x = a * (p x / a)
      field_simp
    · change q x = b * (q x / b)
      field_simp

/-- **Normal form of a cross-preserving local diffeomorphism.**  A smooth local diffeomorphism
`τ` of the plane fixing the origin which preserves the cross `{x 0 = 0 or x 1 = 0}` and, near
the origin, the open first quadrant, is near the origin a map `h` tangent to the identity that
preserves both axes, followed by a positive scaling of the axes and possibly the swap of the two
coordinates. -/
theorem exists_normal_form_of_cross_preserving
    (τ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))
    (hτ : ContDiffOn ℝ ∞ τ τ.source) (hτ' : ContDiffOn ℝ ∞ τ.symm τ.target)
    (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ τ.source) (hτ0 : τ 0 = 0)
    (hcross : ∀ x ∈ τ.source, (τ x 0 = 0 ∨ τ x 1 = 0) ↔ (x 0 = 0 ∨ x 1 = 0))
    (hquad : ∀ᶠ x in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)),
      (0 < τ x 0 ∧ 0 < τ x 1) ↔ (0 < x 0 ∧ 0 < x 1)) :
    ∃ (a b ρ : ℝ) (h : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      0 < a ∧ 0 < b ∧ 0 < ρ ∧ Metric.ball 0 ρ ⊆ τ.source ∧
      ContDiffOn ℝ ∞ h (Metric.ball 0 ρ) ∧ h 0 = 0 ∧
      HasFDerivAt h (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) 0 ∧
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ρ, ∀ i : Fin 2, x i = 0 → h x i = 0) ∧
      ((∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ρ,
          τ x 0 = a * h x 0 ∧ τ x 1 = b * h x 1) ∨
        (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ρ,
          τ x 0 = b * h x 1 ∧ τ x 1 = a * h x 0)) := by
  have hsrc : τ.source ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin 2)) := τ.open_source.mem_nhds h0
  have hd : DifferentiableAt ℝ τ 0 := (hτ.contDiffAt hsrc).differentiableAt (by simp)
  have hL : HasFDerivAt τ (fderiv ℝ τ 0) 0 := hd.hasFDerivAt
  set L := fderiv ℝ τ 0
  have hinj := injective_of_hasFDerivAt τ hτ' h0 hτ0 hL
  have hcross' : ∀ᶠ x in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)),
      (x 0 = 0 ∨ x 1 = 0) → (τ x 0 = 0 ∨ τ x 1 = 0) := by
    filter_upwards [hsrc] with x hx using (hcross x hx).2
  have hquad' : ∀ᶠ x in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)),
      (0 < x 0 ∧ 0 < x 1) → (0 < τ x 0 ∧ 0 < τ x 1) := by
    filter_upwards [hquad] with x hx using hx.2
  have hz0 := apply_single_mul_eq_zero hL hτ0 hcross' 0
  have hz1 := apply_single_mul_eq_zero hL hτ0 hcross' 1
  have hp : ∀ j : Fin 2, HasFDerivAt (fun x => τ x j)
      ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).comp L) 0 :=
    fun j => (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.comp 0 hL
  have hsm : ∀ j : Fin 2, ContDiffOn ℝ ∞ (fun x => τ x j) τ.source :=
    fun j => contDiffOn_euclidean.1 hτ j
  have hτ0j : ∀ j : Fin 2, τ 0 j = 0 := fun j => by rw [hτ0]; rfl
  rcases diagonal_or_antidiagonal hinj hz0 hz1 with ⟨d1, d2, d3, d4⟩ | ⟨d1, d2, d3, d4⟩
  · -- the diagonal case
    have hp0 : HasFDerivAt (fun x => τ x 0) (L (EuclideanSpace.single 0 1) 0 •
        (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) 0 := by
      convert hp 0 using 1
      ext v
      change L (EuclideanSpace.single 0 1) 0 * v 0 = L v 0
      rw [clm_apply_coord L v 0, d2]; ring
    have hp1 : HasFDerivAt (fun x => τ x 1) (L (EuclideanSpace.single 1 1) 1 •
        (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) 0 := by
      convert hp 1 using 1
      ext v
      change L (EuclideanSpace.single 1 1) 1 * v 1 = L v 1
      rw [clm_apply_coord L v 1, d1]; ring
    obtain ⟨ha, hb, hax⟩ := pos_and_eventually_axes hp0 hp1 (hτ0j 0) (hτ0j 1) d3 d4 hcross' hquad'
    obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hax.and hsrc)
    have hsub : Metric.ball 0 ρ ⊆ τ.source := fun x hx => (hball x hx).2
    obtain ⟨h, h1, h2, h3, h4, h5⟩ := normal_form_aux ha hb hp0 hp1 (hτ0j 0) (hτ0j 1)
      ((hsm 0).mono hsub) ((hsm 1).mono hsub) (fun x hx => (hball x hx).1)
    exact ⟨_, _, ρ, h, ha, hb, hρ, hsub, h1, h2, h3, h4, Or.inl fun x _ => h5 x⟩
  · -- the antidiagonal case
    have hp0 : HasFDerivAt (fun x => τ x 1) (L (EuclideanSpace.single 0 1) 1 •
        (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) 0 := by
      convert hp 1 using 1
      ext v
      change L (EuclideanSpace.single 0 1) 1 * v 0 = L v 1
      rw [clm_apply_coord L v 1, d2]; ring
    have hp1 : HasFDerivAt (fun x => τ x 0) (L (EuclideanSpace.single 1 1) 0 •
        (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) 0 := by
      convert hp 0 using 1
      ext v
      change L (EuclideanSpace.single 1 1) 0 * v 1 = L v 0
      rw [clm_apply_coord L v 0, d1]; ring
    have hcross'' : ∀ᶠ x in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)),
        (x 0 = 0 ∨ x 1 = 0) → (τ x 1 = 0 ∨ τ x 0 = 0) := by
      filter_upwards [hcross'] with x hx using fun h => (hx h).symm
    have hquad'' : ∀ᶠ x in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)),
        (0 < x 0 ∧ 0 < x 1) → (0 < τ x 1 ∧ 0 < τ x 0) := by
      filter_upwards [hquad'] with x hx using fun h => (hx h).symm
    obtain ⟨ha, hb, hax⟩ :=
      pos_and_eventually_axes hp0 hp1 (hτ0j 1) (hτ0j 0) d3 d4 hcross'' hquad''
    obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hax.and hsrc)
    have hsub : Metric.ball 0 ρ ⊆ τ.source := fun x hx => (hball x hx).2
    obtain ⟨h, h1, h2, h3, h4, h5⟩ := normal_form_aux ha hb hp0 hp1 (hτ0j 1) (hτ0j 0)
      ((hsm 1).mono hsub) ((hsm 0).mono hsub) (fun x hx => (hball x hx).1)
    exact ⟨_, _, ρ, h, ha, hb, hρ, hsub, h1, h2, h3, h4,
      Or.inr fun x _ => ⟨(h5 x).2, (h5 x).1⟩⟩

/-- A local homeomorphism of the plane fixing the origin which, near the origin, preserves the
union of the open first and third quadrants either preserves the first quadrant near the origin
or carries it to the third.  The part of the first quadrant in a small disc is connected, so its
image lies in one of the two quadrants; so does the image of the part of the third quadrant, and
it lies in the other one because both quadrants are reached. -/
theorem eventually_quadrant_or_of_eventually_mul_pos
    (τ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))
    (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ τ.source) (hτ0 : τ 0 = 0)
    (hprod : ∀ᶠ x in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)), 0 < τ x 0 * τ x 1 ↔ 0 < x 0 * x 1) :
    (∀ᶠ x in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)),
        (0 < τ x 0 ∧ 0 < τ x 1) ↔ (0 < x 0 ∧ 0 < x 1)) ∨
      (∀ᶠ x in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)),
        (τ x 0 < 0 ∧ τ x 1 < 0) ↔ (0 < x 0 ∧ 0 < x 1)) := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (hprod.and (τ.open_source.eventually_mem h0))
  -- the two open quadrants, and their parts in the small disc
  set U : Set (EuclideanSpace ℝ (Fin 2)) := {y | 0 < y 0 ∧ 0 < y 1} with hU
  set V : Set (EuclideanSpace ℝ (Fin 2)) := {y | y 0 < 0 ∧ y 1 < 0} with hV
  have hc : ∀ i : Fin 2, Continuous fun y : EuclideanSpace ℝ (Fin 2) => y i := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous
  have hUo : IsOpen U :=
    (isOpen_lt continuous_const (hc 0)).inter (isOpen_lt continuous_const (hc 1))
  have hVo : IsOpen V :=
    (isOpen_lt (hc 0) continuous_const).inter (isOpen_lt (hc 1) continuous_const)
  have hUV : Disjoint U V := Set.disjoint_left.2 fun y hy hy' => lt_asymm hy.1 hy'.1
  have hconv : ∀ W : Set (EuclideanSpace ℝ (Fin 2)), Convex ℝ W →
      τ '' (W ∩ Metric.ball 0 ε) ⊆ U ∪ V → τ '' (W ∩ Metric.ball 0 ε) ⊆ U ∨
        τ '' (W ∩ Metric.ball 0 ε) ⊆ V := by
    intro W hW hsub
    have hpre : IsPreconnected (τ '' (W ∩ Metric.ball 0 ε)) :=
      (hW.inter (convex_ball 0 ε)).isPreconnected.image _
        (τ.continuousOn.mono fun x hx => (hball x hx.2).2)
    exact hpre.subset_or_subset hUo hVo hUV hsub
  have hlin : ∀ i : Fin 2, IsLinearMap ℝ fun y : EuclideanSpace ℝ (Fin 2) => y i := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).isLinear
  have hUc : Convex ℝ U :=
    (convex_halfSpace_gt (hlin 0) 0).inter (convex_halfSpace_gt (hlin 1) 0)
  have hVc : Convex ℝ V :=
    (convex_halfSpace_lt (hlin 0) 0).inter (convex_halfSpace_lt (hlin 1) 0)
  -- in the disc, a point with positive product of coordinates lies in one of the two quadrants
  have hmul : ∀ y : EuclideanSpace ℝ (Fin 2), 0 < y 0 * y 1 ↔ y ∈ U ∪ V := fun y => mul_pos_iff
  have hsubU : τ '' (U ∩ Metric.ball 0 ε) ⊆ U ∪ V := by
    rintro _ ⟨x, ⟨hx, hxb⟩, rfl⟩
    exact (hmul _).1 ((hball x hxb).1.2 ((hmul x).2 (Or.inl hx)))
  have hsubV : τ '' (V ∩ Metric.ball 0 ε) ⊆ U ∪ V := by
    rintro _ ⟨x, ⟨hx, hxb⟩, rfl⟩
    exact (hmul _).1 ((hball x hxb).1.2 ((hmul x).2 (Or.inr hx)))
  -- both quadrants are reached from the disc
  have hreach : ∀ s : ℝ, s ≠ 0 → ∃ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ε,
      ∃ t : ℝ, 0 < t ∧ τ x = !₂[t * s, t * s] := by
    intro s hs
    have hsymm0 : τ.symm 0 = 0 := by
      have := τ.left_inv h0
      rwa [hτ0] at this
    have h0t : (0 : EuclideanSpace ℝ (Fin 2)) ∈ τ.target := hτ0 ▸ τ.map_source h0
    have hcont : ContinuousAt τ.symm 0 := τ.continuousAt_symm h0t
    have hev : ∀ᶠ y in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)),
        τ.symm y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ε ∧ y ∈ τ.target := by
      refine Filter.Eventually.and ?_ (τ.open_target.eventually_mem h0t)
      have : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ε ∈ 𝓝 (τ.symm 0) := by
        rw [hsymm0]
        exact Metric.ball_mem_nhds _ hε
      exact hcont.eventually_mem this
    have hline : Filter.Tendsto (fun t : ℝ => (!₂[t * s, t * s] : EuclideanSpace ℝ (Fin 2)))
        (𝓝[>] 0) (𝓝 0) := by
      have hcont' : Continuous fun t : ℝ => (!₂[t * s, t * s] : EuclideanSpace ℝ (Fin 2)) := by
        have : (fun t : ℝ => (!₂[t * s, t * s] : EuclideanSpace ℝ (Fin 2))) =
            fun t : ℝ => t • (!₂[s, s] : EuclideanSpace ℝ (Fin 2)) := by
          funext t
          ext i
          fin_cases i <;> simp
        rw [this]
        fun_prop
      have h := hcont'.tendsto 0
      have hz : (!₂[(0 : ℝ) * s, (0 : ℝ) * s] : EuclideanSpace ℝ (Fin 2)) = 0 := by
        ext i
        fin_cases i <;> simp
      rw [hz] at h
      exact h.mono_left nhdsWithin_le_nhds
    obtain ⟨t, ⟨ht1, ht2⟩, ht⟩ := ((hline.eventually hev).and self_mem_nhdsWithin).exists
    exact ⟨_, ht1, t, ht, τ.right_inv ht2⟩
  obtain ⟨x₁, hx₁, t₁, ht₁, hτx₁⟩ := hreach 1 one_ne_zero
  obtain ⟨x₂, hx₂, t₂, ht₂, hτx₂⟩ := hreach (-1) (by norm_num)
  have hx₁U : τ x₁ ∈ U := by
    rw [hτx₁]
    constructor <;> simpa using ht₁
  have hx₂V : τ x₂ ∈ V := by
    rw [hτx₂]
    constructor <;> simpa using ht₂
  have hx₁m : x₁ ∈ U ∪ V := (hmul x₁).1 ((hball x₁ hx₁).1.1 ((hmul _).2 (Or.inl hx₁U)))
  have hx₂m : x₂ ∈ U ∪ V := (hmul x₂).1 ((hball x₂ hx₂).1.1 ((hmul _).2 (Or.inr hx₂V)))
  have hnot : ∀ y : EuclideanSpace ℝ (Fin 2), y ∈ U → y ∉ V := fun y hy hy' =>
    Set.disjoint_left.1 hUV hy hy'
  rcases hconv U hUc hsubU with hU1 | hU1 <;> rcases hconv V hVc hsubV with hV1 | hV1
  · -- both quadrants into the first: the third is not reached
    exfalso
    rcases hx₂m with h | h
    · exact hnot _ (hU1 ⟨x₂, ⟨h, hx₂⟩, rfl⟩) hx₂V
    · exact hnot _ (hV1 ⟨x₂, ⟨h, hx₂⟩, rfl⟩) hx₂V
  · left
    refine Metric.eventually_nhds_iff_ball.2 ⟨ε, hε, fun x hx => ⟨fun hτx => ?_, fun hx' => ?_⟩⟩
    · rcases (hmul x).1 ((hball x hx).1.1 ((hmul _).2 (Or.inl hτx))) with h | h
      · exact h
      · exact absurd (hV1 ⟨x, ⟨h, hx⟩, rfl⟩) (hnot _ hτx)
    · exact hU1 ⟨x, ⟨hx', hx⟩, rfl⟩
  · right
    refine Metric.eventually_nhds_iff_ball.2 ⟨ε, hε, fun x hx => ⟨fun hτx => ?_, fun hx' => ?_⟩⟩
    · rcases (hmul x).1 ((hball x hx).1.1 ((hmul _).2 (Or.inr hτx))) with h | h
      · exact h
      · exact absurd hτx (hnot _ (hV1 ⟨x, ⟨h, hx⟩, rfl⟩))
    · exact hU1 ⟨x, ⟨hx', hx⟩, rfl⟩
  · -- both quadrants into the third: the first is not reached
    exfalso
    rcases hx₁m with h | h
    · exact hnot _ hx₁U (hU1 ⟨x₁, ⟨h, hx₁⟩, rfl⟩)
    · exact hnot _ hx₁U (hV1 ⟨x₁, ⟨h, hx₁⟩, rfl⟩)

/-- A real number within half the absolute value of a nonzero number `u` has the sign of `u`. -/
theorem mul_pos_of_abs_sub_le {v u : ℝ} (hu : u ≠ 0) (h : |v - u| ≤ |u| / 2) : 0 < v * u := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rcases lt_or_gt_of_ne hu with hneg | hpos
  · rw [abs_of_neg hneg] at h1 h2
    exact mul_pos_of_neg_of_neg (by linarith) hneg
  · rw [abs_of_pos hpos] at h1 h2
    exact mul_pos (by linarith) hpos

/-- Two functions `p`, `q` on the plane vanish at the origin and have there the derivatives
`a * x i` and `b * x j`, with `i ≠ j` and `a`, `b` nonzero.  Then near the origin, at the points
other than the origin of the two diagonals of the plane, the product `p x * q x` has the sign of
`a * b * (x 0 * x 1)`. -/
theorem eventually_mul_pos_of_abs_eq {p q : EuclideanSpace ℝ (Fin 2) → ℝ} {a b : ℝ} {i j : Fin 2}
    (hij : i ≠ j)
    (hp : HasFDerivAt p (a • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) 0)
    (hq : HasFDerivAt q (b • (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) 0)
    (hp0 : p 0 = 0) (hq0 : q 0 = 0) (ha : a ≠ 0) (hb : b ≠ 0) :
    ∀ᶠ x in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)), |x 0| = |x 1| → x ≠ 0 →
      0 < p x * q x * (a * b * (x 0 * x 1)) := by
  have hc : 0 < min |a| |b| / 4 := by
    have := lt_min (abs_pos.2 ha) (abs_pos.2 hb)
    positivity
  filter_upwards [eventually_abs_sub_le hp hp0 hc, eventually_abs_sub_le hq hq0 hc]
    with x hx1 hx2 habs hne
  change |p x - a * x i| ≤ _ at hx1
  change |q x - b * x j| ≤ _ at hx2
  have ht : 0 < |x 0| := by
    refine abs_pos.2 fun h0 => hne ?_
    have h1 : x 1 = 0 := by rwa [h0, abs_zero, eq_comm, abs_eq_zero] at habs
    ext k
    fin_cases k
    · exact h0
    · exact h1
  have hk : ∀ k : Fin 2, |x k| = |x 0| := fun k => by
    fin_cases k
    · rfl
    · exact habs.symm
  have hn : ‖x‖ ≤ 2 * |x 0| := by
    have := norm_le_abs_add_abs x
    rw [← habs] at this
    linarith
  have hma : min |a| |b| ≤ |a| := min_le_left _ _
  have hmb : min |a| |b| ≤ |b| := min_le_right _ _
  have h1 : 0 < p x * (a * x i) := by
    refine mul_pos_of_abs_sub_le (mul_ne_zero ha (abs_pos.1 (hk i ▸ ht))) (hx1.trans ?_)
    rw [abs_mul, hk]
    nlinarith
  have h2 : 0 < q x * (b * x j) := by
    refine mul_pos_of_abs_sub_le (mul_ne_zero hb (abs_pos.1 (hk j ▸ ht))) (hx2.trans ?_)
    rw [abs_mul, hk]
    nlinarith
  have h3 : x i * x j = x 0 * x 1 := by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · rfl
    · exact mul_comm _ _
    · exact absurd rfl hij
  have h4 : p x * q x * (a * b * (x 0 * x 1)) = p x * (a * x i) * (q x * (b * x j)) := by
    rw [← h3]
    ring
  rw [h4]
  exact mul_pos h1 h2

/-- **The two pairs of opposite quadrants.**  A smooth local diffeomorphism `τ` of the plane
fixing the origin which preserves the cross either preserves, near the origin, the union of the
open first and third quadrants, or exchanges it with the union of the second and the fourth.
The derivative of `τ` at the origin is diagonal or antidiagonal, which gives the behaviour of
`τ` on the diagonals near the origin; each open quadrant is connected, and on it the product of
the two coordinates of `τ` does not vanish. -/
theorem eventually_mul_pos_iff_or
    (τ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))
    (hτ : ContDiffOn ℝ ∞ τ τ.source) (hτ' : ContDiffOn ℝ ∞ τ.symm τ.target)
    (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ τ.source) (hτ0 : τ 0 = 0)
    (hcross : ∀ x ∈ τ.source, (τ x 0 = 0 ∨ τ x 1 = 0) ↔ (x 0 = 0 ∨ x 1 = 0)) :
    (∀ᶠ x in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)), 0 < τ x 0 * τ x 1 ↔ 0 < x 0 * x 1) ∨
      (∀ᶠ x in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)), 0 < τ x 0 * τ x 1 ↔ x 0 * x 1 < 0) := by
  have hsrc : τ.source ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin 2)) := τ.open_source.mem_nhds h0
  have hd : DifferentiableAt ℝ τ 0 := (hτ.contDiffAt hsrc).differentiableAt (by simp)
  have hL : HasFDerivAt τ (fderiv ℝ τ 0) 0 := hd.hasFDerivAt
  set L := fderiv ℝ τ 0
  have hinj := injective_of_hasFDerivAt τ hτ' h0 hτ0 hL
  have hcross' : ∀ᶠ x in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)),
      (x 0 = 0 ∨ x 1 = 0) → (τ x 0 = 0 ∨ τ x 1 = 0) := by
    filter_upwards [hsrc] with x hx using (hcross x hx).2
  have hz0 := apply_single_mul_eq_zero hL hτ0 hcross' 0
  have hz1 := apply_single_mul_eq_zero hL hτ0 hcross' 1
  have hp : ∀ j : Fin 2, HasFDerivAt (fun x => τ x j)
      ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).comp L) 0 :=
    fun j => (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.comp 0 hL
  have hτ0j : ∀ j : Fin 2, τ 0 j = 0 := fun j => by rw [hτ0]; rfl
  -- on the diagonals near the origin, the sign of the product of the coordinates of `τ`
  obtain ⟨κ, hκ, hdiag⟩ : ∃ κ : ℝ, κ ≠ 0 ∧ ∀ᶠ x in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)),
      |x 0| = |x 1| → x ≠ 0 → 0 < τ x 0 * τ x 1 * (κ * (x 0 * x 1)) := by
    rcases diagonal_or_antidiagonal hinj hz0 hz1 with ⟨d1, d2, d3, d4⟩ | ⟨d1, d2, d3, d4⟩
    · have hp0 : HasFDerivAt (fun x => τ x 0) (L (EuclideanSpace.single 0 1) 0 •
          (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) 0 := by
        convert hp 0 using 1
        ext v
        change L (EuclideanSpace.single 0 1) 0 * v 0 = L v 0
        rw [clm_apply_coord L v 0, d2]; ring
      have hp1 : HasFDerivAt (fun x => τ x 1) (L (EuclideanSpace.single 1 1) 1 •
          (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) 0 := by
        convert hp 1 using 1
        ext v
        change L (EuclideanSpace.single 1 1) 1 * v 1 = L v 1
        rw [clm_apply_coord L v 1, d1]; ring
      exact ⟨_, mul_ne_zero d3 d4, eventually_mul_pos_of_abs_eq (i := 0) (j := 1) (by decide)
        hp0 hp1 (hτ0j 0) (hτ0j 1) d3 d4⟩
    · have hp0 : HasFDerivAt (fun x => τ x 1) (L (EuclideanSpace.single 0 1) 1 •
          (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) 0 := by
        convert hp 1 using 1
        ext v
        change L (EuclideanSpace.single 0 1) 1 * v 0 = L v 1
        rw [clm_apply_coord L v 1, d2]; ring
      have hp1 : HasFDerivAt (fun x => τ x 0) (L (EuclideanSpace.single 1 1) 0 •
          (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) 0 := by
        convert hp 0 using 1
        ext v
        change L (EuclideanSpace.single 1 1) 0 * v 1 = L v 0
        rw [clm_apply_coord L v 0, d1]; ring
      exact ⟨_, mul_ne_zero d4 d3, eventually_mul_pos_of_abs_eq (i := 1) (j := 0) (by decide)
        hp1 hp0 (hτ0j 0) (hτ0j 1) d4 d3⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hdiag.and hsrc)
  have hc : ∀ i : Fin 2, Continuous fun y : EuclideanSpace ℝ (Fin 2) => y i := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous
  -- off the cross, the sign is the same in the whole disc: each open quadrant is connected
  have hF : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ε, x 0 ≠ 0 → x 1 ≠ 0 →
      0 < τ x 0 * τ x 1 * (κ * (x 0 * x 1)) := by
    intro x hx hx0 hx1
    set S : Set (EuclideanSpace ℝ (Fin 2)) :=
      {y | 0 < x 0 * y 0} ∩ {y | 0 < x 1 * y 1} ∩ Metric.ball 0 ε with hS
    have hlin : ∀ i : Fin 2, IsLinearMap ℝ fun y : EuclideanSpace ℝ (Fin 2) => x i * y i :=
      fun i => ((x i) • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)).isLinear
    have hSc : Convex ℝ S :=
      ((convex_halfSpace_gt (hlin 0) 0).inter (convex_halfSpace_gt (hlin 1) 0)).inter
        (convex_ball 0 ε)
    have hxS : x ∈ S := ⟨⟨mul_self_pos.2 hx0, mul_self_pos.2 hx1⟩, hx⟩
    -- a point of the diagonals in the same quadrant
    set t : ℝ := min |x 0| |x 1| / 2 with ht
    have htpos : 0 < t := by
      have := lt_min (abs_pos.2 hx0) (abs_pos.2 hx1)
      positivity
    have hu : ∀ i : Fin 2, x i ≠ 0 → abs (x i / abs (x i)) = 1 ∧
        x i * (x i / abs (x i)) = abs (x i) := by
      intro i hi
      constructor
      · rw [abs_div, abs_abs, div_self (abs_ne_zero.2 hi)]
      · rw [← mul_div_assoc, ← abs_mul_abs_self (x i), mul_div_assoc,
          div_self (abs_ne_zero.2 hi), mul_one]
    set d : EuclideanSpace ℝ (Fin 2) := !₂[t * (x 0 / abs (x 0)), t * (x 1 / abs (x 1))] with hd
    have hd0 : d 0 = t * (x 0 / abs (x 0)) := rfl
    have hd1 : d 1 = t * (x 1 / abs (x 1)) := rfl
    have hd0a : |d 0| = t := by rw [hd0, abs_mul, (hu 0 hx0).1, mul_one, abs_of_pos htpos]
    have hd1a : |d 1| = t := by rw [hd1, abs_mul, (hu 1 hx1).1, mul_one, abs_of_pos htpos]
    have hdne : d ≠ 0 := by
      intro h
      have : |d 0| = 0 := by rw [h]; simp
      rw [hd0a] at this
      exact htpos.ne' this
    have hdball : d ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ε := by
      rw [Metric.mem_ball, dist_zero_right] at hx ⊢
      have h1 := norm_le_abs_add_abs d
      rw [hd0a, hd1a] at h1
      have h2 : |x 0| ≤ ‖x‖ := by simpa using PiLp.norm_apply_le x 0
      have h3 : min |x 0| |x 1| ≤ |x 0| := min_le_left _ _
      linarith
    have hdS : d ∈ S := by
      refine ⟨⟨?_, ?_⟩, hdball⟩
      · show 0 < x 0 * d 0
        rw [hd0, mul_left_comm, (hu 0 hx0).2]
        exact mul_pos htpos (abs_pos.2 hx0)
      · show 0 < x 1 * d 1
        rw [hd1, mul_left_comm, (hu 1 hx1).2]
        exact mul_pos htpos (abs_pos.2 hx1)
    have hcont : ContinuousOn (fun y => τ y 0 * τ y 1 * (κ * (y 0 * y 1))) S := by
      have hτc : ContinuousOn τ S := τ.continuousOn.mono fun y hy => (hball y hy.2).2
      exact (((hc 0).comp_continuousOn hτc).mul ((hc 1).comp_continuousOn hτc)).mul
        (continuous_const.mul ((hc 0).mul (hc 1))).continuousOn
    have hne : ∀ y ∈ S, τ y 0 * τ y 1 * (κ * (y 0 * y 1)) ≠ 0 := by
      intro y hy
      have hy0 : y 0 ≠ 0 := fun h => by
        have := hy.1.1
        rw [mem_ofPred_eq, h, mul_zero] at this
        exact lt_irrefl _ this
      have hy1 : y 1 ≠ 0 := fun h => by
        have := hy.1.2
        rw [mem_ofPred_eq, h, mul_zero] at this
        exact lt_irrefl _ this
      have hτy : ¬ (τ y 0 = 0 ∨ τ y 1 = 0) := fun h =>
        ((hcross y (hball y hy.2).2).1 h).elim hy0 hy1
      rw [not_or] at hτy
      exact mul_ne_zero (mul_ne_zero hτy.1 hτy.2) (mul_ne_zero hκ (mul_ne_zero hy0 hy1))
    have hdpos := (hball d hdball).1 (hd0a.trans hd1a.symm) hdne
    by_contra hneg
    obtain ⟨y, hy, hy0⟩ := hSc.isPreconnected.intermediate_value hxS hdS hcont
      ⟨not_lt.1 hneg, hdpos.le⟩
    exact hne y hy hy0
  -- on the cross both products vanish
  have hzero : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ε, (x 0 = 0 ∨ x 1 = 0) →
      τ x 0 * τ x 1 = 0 ∧ x 0 * x 1 = 0 := fun x hx h =>
    ⟨mul_eq_zero.2 ((hcross x (hball x hx).2).2 h), mul_eq_zero.2 h⟩
  rcases lt_or_gt_of_ne hκ with hκn | hκp
  · right
    refine Metric.eventually_nhds_iff_ball.2 ⟨ε, hε, fun x hx => ?_⟩
    by_cases hxc : x 0 = 0 ∨ x 1 = 0
    · rw [(hzero x hx hxc).1, (hzero x hx hxc).2]
    · rw [not_or] at hxc
      have h := hF x hx hxc.1 hxc.2
      exact ⟨fun h1 => neg_of_mul_pos_right ((mul_pos_iff_of_pos_left h1).1 h) hκn.le,
        fun h1 => (mul_pos_iff_of_pos_right (mul_pos_of_neg_of_neg hκn h1)).1 h⟩
  · left
    refine Metric.eventually_nhds_iff_ball.2 ⟨ε, hε, fun x hx => ?_⟩
    by_cases hxc : x 0 = 0 ∨ x 1 = 0
    · rw [(hzero x hx hxc).1, (hzero x hx hxc).2]
    · rw [not_or] at hxc
      have h := hF x hx hxc.1 hxc.2
      exact ⟨fun h1 => (mul_pos_iff_of_pos_left hκp).1 ((mul_pos_iff_of_pos_left h1).1 h),
        fun h1 => (mul_pos_iff_of_pos_right (mul_pos hκp h1)).1 h⟩

end PlaneIsotopy
