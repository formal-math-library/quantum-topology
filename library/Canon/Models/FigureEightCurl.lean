import Canon.Topology.Knot.Khovanov.Diagram
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

open Set Real

namespace FigureEightCurl

open Khovanov.PlaneDiagram Khovanov

/-- The angle function `t ↦ 2πt` has constant derivative `2π`.

See more: Khovanov, A categorification of the Jones polynomial, Definitions 3 and 4.
Catalogue: none; auxiliary to qt-def-adequate-diagram. -/
lemma hasDerivAt_angle (t : ℝ) : HasDerivAt (fun x => 2 * π * x) (2 * π) t := by
  have h := (hasDerivAt_id' t).const_mul (2 * π)
  rw [mul_one] at h
  exact h

/-- Moving the parameter by `1` adds `2π` to the angle.

See more: Khovanov, A categorification of the Jones polynomial, Definitions 3 and 4.
Catalogue: none; auxiliary to qt-def-adequate-diagram. -/
lemma angle_add_one (t : ℝ) : 2 * π * (t + 1) = 2 * π * t + 2 * π := by
  rw [mul_add, mul_one]

/-- The parameter `1/2` corresponds to the angle `π`.

See more: Khovanov, A categorification of the Jones polynomial, Definitions 3 and 4.
Catalogue: none; auxiliary to qt-def-adequate-diagram. -/
lemma angle_half : 2 * π * (1 / 2 : ℝ) = π := by
  ring

/-- If the angles `2πa` and `2πb` agree in both sine and cosine, then `a` and `b` differ by an
integer: the cosine of the difference of the angles is `1`.

See more: Khovanov, A categorification of the Jones polynomial.
Catalogue: none; auxiliary to qt-def-adequate-diagram. -/
lemma exists_int_of_sin_cos {a b : ℝ}
    (hsin : sin (2 * π * a) = sin (2 * π * b)) (hcos : cos (2 * π * a) = cos (2 * π * b)) :
    ∃ m : ℤ, b = a + m := by
  have hdiff : cos (2 * π * b - 2 * π * a) = 1 := by
    rw [Real.cos_sub, hsin, hcos]
    linear_combination Real.sin_sq_add_cos_sq (2 * π * b)
  obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff _).1 hdiff
  refine ⟨m, mul_left_cancel₀ Real.two_pi_pos.ne' ?_⟩
  linear_combination (-1 : ℝ) * hm

/-- The figure-eight curl as a closed space curve, `τ ↦ ((sin 2πτ cos 2πτ, sin 2πτ), cos 2πτ)`;
the first factor is the plane projection and the second the height.

See more: Khovanov, A categorification of the Jones polynomial, Definitions 3 and 4.
Catalogue: none; auxiliary to qt-def-adequate-diagram. -/
noncomputable def curlFun (τ : ℝ) : (ℝ × ℝ) × ℝ :=
  ((sin (2 * π * τ) * cos (2 * π * τ), sin (2 * π * τ)), cos (2 * π * τ))

/-- The velocity vector of the plane projection of the curl.

See more: Khovanov, A categorification of the Jones polynomial, Definitions 3 and 4.
Catalogue: none; auxiliary to qt-def-adequate-diagram. -/
lemma curl_velocity (τ : ℝ) : deriv (fun u => (curlFun u).1) τ =
    (2 * π * (cos (2 * π * τ) ^ 2 - sin (2 * π * τ) ^ 2), 2 * π * cos (2 * π * τ)) := by
  have hθ := hasDerivAt_angle τ
  have hvel : HasDerivAt (fun u => (curlFun u).1)
      (cos (2 * π * τ) * (2 * π) * cos (2 * π * τ) +
        sin (2 * π * τ) * (-sin (2 * π * τ) * (2 * π)), cos (2 * π * τ) * (2 * π)) τ :=
    (hθ.sin.mul hθ.cos).prodMk hθ.sin
  rw [hvel.deriv, Prod.mk.injEq]
  constructor <;> ring

/-- When two different points of the curl project to the same point of the plane, their angles
are `0` and `π`, in one order or the other.

See more: Khovanov, A categorification of the Jones polynomial, Definitions 3 and 4.
Catalogue: none; auxiliary to qt-def-adequate-diagram. -/
lemma curl_double {s t : ℝ}
    (hproj : (curlFun s).1 = (curlFun t).1) (hdist : curlFun s ≠ curlFun t) :
    sin (2 * π * s) = 0 ∧
      sin (2 * π * t) = 0 ∧
        cos (2 * π * t) = -cos (2 * π * s) ∧ (cos (2 * π * s) = 1 ∨ cos (2 * π * s) = -1) := by
  have hx : sin (2 * π * s) * cos (2 * π * s) = sin (2 * π * t) * cos (2 * π * t) :=
    congrArg Prod.fst hproj
  have hy : sin (2 * π * s) = sin (2 * π * t) := congrArg Prod.snd hproj
  have hz : cos (2 * π * s) ≠ cos (2 * π * t) := fun e => hdist (by simp only [curlFun, hy, e])
  have hsplit : sin (2 * π * s) * (cos (2 * π * s) - cos (2 * π * t)) = 0 := by
    linear_combination hx - cos (2 * π * t) * hy
  have hzs := (mul_eq_zero.1 hsplit).resolve_right (sub_ne_zero.2 hz)
  have hzt : sin (2 * π * t) = 0 := hy.symm.trans hzs
  have hsqs : cos (2 * π * s) * cos (2 * π * s) = 1 := by
    linear_combination Real.sin_sq_add_cos_sq (2 * π * s) - sin (2 * π * s) * hzs
  have hsqt : cos (2 * π * t) * cos (2 * π * t) = 1 := by
    linear_combination Real.sin_sq_add_cos_sq (2 * π * t) - sin (2 * π * t) * hzt
  exact ⟨hzs, hzt,
    (mul_self_eq_mul_self_iff.1 (hsqt.trans hsqs.symm)).resolve_left hz.symm,
    mul_self_eq_one_iff.1 hsqs⟩

/-- The plane diagram of the figure-eight curl. It has a single component and a single crossing,
located at the origin (`curl_crossings`), and each of its crossing data has sign `-1`
(`curl_crossingSign`). So this is an honest diagram that does have a crossing.

See more: Khovanov, A categorification of the Jones polynomial, Definitions 3 and 4.
Catalogue: none; auxiliary to qt-def-adequate-diagram. -/
noncomputable def curl :
    PlaneDiagram where
  n := 1
  toFun _ := curlFun
  smooth _ := by
    unfold curlFun
    fun_prop
  periodic _ t := by
    simp only [curlFun, angle_add_one, sin_add_two_pi, cos_add_two_pi]
  eq i j s t h :=
    ⟨Subsingleton.elim _ _,
      exists_int_of_sin_cos (congrArg (fun p => p.1.2) h) (congrArg (fun p => p.2) h)⟩
  deriv_ne_zero _ t := by
    change deriv (fun u => (curlFun u).1) t ≠ 0
    rw [curl_velocity]
    intro hzero
    have hfst : 2 * π * (cos (2 * π * t) ^ 2 - sin (2 * π * t) ^ 2) = 0 :=
      congrArg Prod.fst hzero
    have hsnd : 2 * π * cos (2 * π * t) = 0 := congrArg Prod.snd hzero
    have hc : cos (2 * π * t) = 0 := (mul_eq_zero.1 hsnd).resolve_left Real.two_pi_pos.ne'
    have hd : cos (2 * π * t) ^ 2 - sin (2 * π * t) ^ 2 = 0 :=
      (mul_eq_zero.1 hfst).resolve_left Real.two_pi_pos.ne'
    have hone := Real.sin_sq_add_cos_sq (2 * π * t)
    rw [hc] at hd hone
    nlinarith
  no_triple _ _ _ s t u h h' := by
    by_contra hc
    push Not at hc
    obtain ⟨hst, hsu, htu⟩ := hc
    obtain ⟨-, ht0, ht, -⟩ := curl_double h hst
    obtain ⟨-, hu0, hu, -⟩ := curl_double h' hsu
    apply htu
    simp only [curlFun, ht0, hu0, ht, hu]
  transverse _ _ s t h hne := by
    change (deriv (fun u => (curlFun u).1) s).1 * (deriv (fun u => (curlFun u).1) t).2 -
      (deriv (fun u => (curlFun u).1) s).2 * (deriv (fun u => (curlFun u).1) t).1 ≠ 0
    obtain ⟨hzs, hzt, hflip, hunit⟩ := curl_double h hne
    rw [curl_velocity, curl_velocity]
    change 2 * π * (cos (2 * π * s) ^ 2 - sin (2 * π * s) ^ 2) * (2 * π * cos (2 * π * t)) -
      2 * π * cos (2 * π * s) * (2 * π * (cos (2 * π * t) ^ 2 - sin (2 * π * t) ^ 2)) ≠ 0
    rw [hzs, hzt, hflip]
    rcases hunit with hc | hc
    · rw [hc]
      intro e
      nlinarith [mul_pos pi_pos pi_pos]
    · rw [hc]
      intro e
      nlinarith [mul_pos pi_pos pi_pos]
  finite := by
    refine (Set.finite_singleton ((0 : ℝ), (0 : ℝ))).subset ?_
    rintro x ⟨_, _, s, t, hs, ht, hne⟩
    have hzs := (curl_double (s := s) (t := t) (hs.trans ht.symm) hne).1
    exact Set.mem_singleton_iff.2 (hs.symm.trans
      (show (curlFun s).1 = (0, 0) by simp only [curlFun, hzs, zero_mul]))

/-- In any crossing of the curl, the upper strand is at angle `0` and the lower one at angle `π`.

See more: Khovanov, A categorification of the Jones polynomial, Definitions 3 and 4.
Catalogue: none; auxiliary to qt-def-adequate-diagram. -/
lemma curl_crossing_branches {z : ℝ × ℝ} {a b : Fin curl.n} {u v : ℝ}
    (hX : curl.IsCrossing z a u b v) :
    sin (2 * π * u) = 0 ∧ sin (2 * π * v) = 0 ∧ cos (2 * π * u) = 1 ∧ cos (2 * π * v) = -1 := by
  have hu : (curlFun u).1 = z := hX.1
  have hv : (curlFun v).1 = z := hX.2.1
  have hlt : cos (2 * π * v) < cos (2 * π * u) := hX.2.2
  have hdist : curlFun u ≠ curlFun v := by
    intro e
    have e' : cos (2 * π * u) = cos (2 * π * v) := congrArg Prod.snd e
    exact hlt.ne' e'
  obtain ⟨hzu, hzv, hflip, hunit⟩ := curl_double (hu.trans hv.symm) hdist
  have htop : cos (2 * π * u) = 1 := hunit.resolve_right fun e => by linarith
  exact ⟨hzu, hzv, htop, by rw [hflip, htop]⟩

/-- The parameters `0` and `1/2` give a crossing of the curl at the origin, with the strand
through `0` on top.

See more: Khovanov, A categorification of the Jones polynomial, Definitions 3 and 4.
Catalogue: none; auxiliary to qt-def-adequate-diagram. -/
theorem curl_isCrossing :
    curl.IsCrossing (0, 0) (0 : Fin 1) 0 (0 : Fin 1) (1 / 2) := by
  refine ⟨?_, ?_, ?_⟩
  · change (curlFun 0).1 = (0, 0)
    simp only [curlFun, mul_zero, sin_zero, zero_mul]
  · change (curlFun (1 / 2)).1 = (0, 0)
    rw [curlFun, angle_half]
    simp only [sin_pi, zero_mul]
  · change cos (2 * π * (1 / 2)) < cos (2 * π * 0)
    rw [angle_half, mul_zero, cos_pi, cos_zero]
    norm_num

/-- The origin is a crossing of the curl, and there is no other.

See more: Khovanov, A categorification of the Jones polynomial.
Catalogue: none; auxiliary to qt-def-adequate-diagram. -/
theorem curl_crossings :
    curl.crossings = {((0 : ℝ), (0 : ℝ))} := by
  apply Set.Subset.antisymm
  · rintro x ⟨_, _, s, t, hs, ht, hne⟩
    have hzs := (curl_double (s := s) (t := t) (hs.trans ht.symm) hne).1
    exact Set.mem_singleton_iff.2 (hs.symm.trans
      (show (curlFun s).1 = (0, 0) by simp only [curlFun, hzs, zero_mul]))
  · refine Set.singleton_subset_iff.2 ?_
    have hover := curl_isCrossing.1
    have hunder := curl_isCrossing.2.1
    refine ⟨(0 : Fin 1), (0 : Fin 1), 0, 1 / 2, hover, hunder, fun hsame => ?_⟩
    have heights : cos (2 * π * 0) = cos (2 * π * (1 / 2)) := congrArg Prod.snd hsame
    rw [angle_half, mul_zero, cos_zero, cos_pi] at heights
    norm_num at heights

/-- As a `Finset`, the crossings of the curl are `{(0, 0)}`.

See more: Khovanov, A categorification of the Jones polynomial, Definitions 3 and 4.
Catalogue: none; auxiliary to qt-def-adequate-diagram. -/
theorem curl_crossingFinset :
    curl.crossingFinset = {((0 : ℝ), (0 : ℝ))} := by
  ext x
  have hx : x ∈ curl.crossingFinset ↔ x ∈ curl.crossings := Set.Finite.mem_toFinset _
  rw [hx, curl_crossings, Set.mem_singleton_iff, Finset.mem_singleton]

/-- The sign of every crossing datum of the curl is `-1`, since the determinant of the upper
velocity `(2π, 2π)` and the lower velocity `(2π, -2π)` is negative.

See more: Khovanov, A categorification of the Jones polynomial, Definitions 3 and 4.
Catalogue: none; auxiliary to qt-def-adequate-diagram. -/
theorem curl_crossingSign {z : ℝ × ℝ} {a b : Fin curl.n} {u v : ℝ}
    (hX : curl.IsCrossing z a u b v) :
    curl.crossingSign a u b v = -1 := by
  obtain ⟨hzu, hzv, htop, hbot⟩ := curl_crossing_branches hX
  change SignType.sign
    ((deriv (fun w => (curlFun w).1) u).1 * (deriv (fun w => (curlFun w).1) v).2 -
      (deriv (fun w => (curlFun w).1) u).2 * (deriv (fun w => (curlFun w).1) v).1) = -1
  rw [curl_velocity, curl_velocity]
  change SignType.sign
    (2 * π * (cos (2 * π * u) ^ 2 - sin (2 * π * u) ^ 2) * (2 * π * cos (2 * π * v)) -
      2 * π * cos (2 * π * u) * (2 * π * (cos (2 * π * v) ^ 2 - sin (2 * π * v) ^ 2))) = -1
  rw [hzu, hzv, htop, hbot, sign_eq_neg_one_iff]
  nlinarith [mul_pos pi_pos pi_pos]

end FigureEightCurl
