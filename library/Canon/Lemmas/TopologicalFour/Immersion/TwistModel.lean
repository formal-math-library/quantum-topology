/-
An immersed plane with one double point, standard outside the unit disc.
-/
import Canon.Lemmas.TopologicalFour.Immersion.PushProfile
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The local model of an interior twist

For the bump `φ` of the unit disc and `ε = ± 1` the map
`(x, y) ↦ (x - 2 x φ, y, φ, ε x y φ)` immerses the plane in four-space, agrees with the standard
inclusion outside the unit disc, and has exactly one double point, at which the two sheets meet
transversely.  Inserting it in a surface adds one self-intersection of a chosen sign.

## Main results

* `TopologicalFour.Immersion.twistMap_eq_iff`: the double point is the only one.
* `TopologicalFour.Immersion.injective_fderiv_twistMap`: the map is an immersion.
* `TopologicalFour.Immersion.bijective_fderiv_twistMap_halfPoint`: the sheets are transverse.
* `TopologicalFour.Immersion.det_fderiv_twistMap_halfPoint`: the sign of the double point is `-ε`.
-/

open Set Function
open scoped ContDiff

noncomputable section

namespace TopologicalFour.Immersion

/-- The twisted plane with parameter `ε`: the standard plane outside the unit disc. -/
def twistMap (ε : ℝ) (p : ℝ × ℝ) : (ℝ × ℝ) × (ℝ × ℝ) :=
  ((p.1 - 2 * p.1 * profile p, p.2), (profile p, ε * (p.1 * p.2 * profile p)))

variable {ε : ℝ}

/-- The twisted plane is smooth. -/
theorem contDiff_twistMap : ContDiff ℝ ∞ (twistMap ε) := by
  have hP := contDiff_profile
  unfold twistMap
  fun_prop

/-- Outside the unit disc the twisted plane is the standard one. -/
theorem twistMap_of_one_le {p : ℝ × ℝ} (h : 1 ≤ p.1 ^ 2 + p.2 ^ 2) :
    twistMap ε p = (p, 0) := by
  simp [twistMap, profile_eq_zero h, Prod.zero_eq_mk]

/-- **The double point is the only one.**  Two different parameters have the same image exactly
when they are the two middle points of the horizontal axis. -/
theorem twistMap_eq_iff (hε : ε ≠ 0) {p q : ℝ × ℝ} :
    (p ≠ q ∧ twistMap ε p = twistMap ε q) ↔
      (p = (halfPoint, 0) ∧ q = (-halfPoint, 0)) ∨ (p = (-halfPoint, 0) ∧ q = (halfPoint, 0)) := by
  constructor
  · rintro ⟨hne, he⟩
    obtain ⟨a, b⟩ := p
    obtain ⟨c, d⟩ := q
    simp only [twistMap, Prod.mk.injEq, mul_eq_mul_left_iff, hε, or_false] at he
    obtain ⟨⟨h1, rfl⟩, h2, h4⟩ := he
    have hac : a ≠ c := fun e => hne (Prod.ext e rfl)
    have hpos : profile (a, b) ≠ 0 := fun h0 => hac (by rw [← h2, h0] at h1; simpa using h1)
    have hb : b = 0 := by
      rw [← h2] at h4
      have : (a - c) * b * profile (a, b) = 0 := by linear_combination h4
      simpa [sub_ne_zero.2 hac, hpos] using this
    subst hb
    rw [← h2] at h1
    have hhalf : profile (a, 0) = 1 / 2 := by
      have : (a - c) * (1 - 2 * profile (a, 0)) = 0 := by linear_combination h1
      have := (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hac)
      linarith
    rcases profile_axis_eq_half_iff.1 hhalf with rfl | rfl <;>
      rcases profile_axis_eq_half_iff.1 (h2.symm.trans hhalf) with rfl | rfl
    · exact absurd rfl hac
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact absurd rfl hac
  · have h1 : profile (halfPoint, 0) = 1 / 2 := profile_axis_eq_half_iff.2 (Or.inl rfl)
    have h2 : profile (-halfPoint, 0) = 1 / 2 := profile_axis_eq_half_iff.2 (Or.inr rfl)
    have hne : halfPoint ≠ -halfPoint := fun e => by linarith [halfPoint_pos]
    have he : twistMap ε (halfPoint, 0) = twistMap ε (-halfPoint, 0) := by
      simp [twistMap, h1, h2]
      ring
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨fun e => hne (congrArg Prod.fst e), he⟩
    · exact ⟨fun e => hne (congrArg Prod.fst e).symm, he.symm⟩

/-- The differential of the twisted plane, in terms of the slope of the bump. -/
theorem fderiv_twistMap_apply (p v : ℝ × ℝ) :
    fderiv ℝ (twistMap ε) p v =
      ((v.1 - 2 * v.1 * profile p - 2 * p.1 * (profileSlope p * (p.1 * v.1 + p.2 * v.2)), v.2),
        (profileSlope p * (p.1 * v.1 + p.2 * v.2),
          ε * ((v.1 * p.2 + p.1 * v.2) * profile p +
            p.1 * p.2 * (profileSlope p * (p.1 * v.1 + p.2 * v.2))))) := by
  have hφ := hasFDerivAt_profile p
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p := hasFDerivAt_fst
  have h2 : HasFDerivAt (fun q : ℝ × ℝ => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p := hasFDerivAt_snd
  have h : HasFDerivAt (twistMap ε) _ p :=
    ((h1.sub ((h1.const_mul 2).mul hφ)).prodMk h2).prodMk
      (hφ.prodMk (((h1.mul h2).mul hφ).const_mul ε))
  rw [h.fderiv]
  simp only [ContinuousLinearMap.prod_apply, FunLike.coe_sub, Pi.sub_apply,
    add_apply, smul_apply, smul_eq_mul, Pi.mul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
  ext <;> ring

/-- **The twisted plane is immersed.** -/
theorem injective_fderiv_twistMap (hε : ε ≠ 0) (p : ℝ × ℝ) :
    Injective (fderiv ℝ (twistMap ε) p) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  obtain ⟨a, b⟩ := v
  simp only [fderiv_twistMap_apply, Prod.mk_eq_zero, mul_eq_zero, hε, false_or] at hv
  obtain ⟨⟨h1, rfl⟩, h3, h4⟩ := hv
  simp only [Prod.mk_eq_zero, and_true]
  by_contra ha
  rcases h3 with hs | hs
  · simp only [hs, zero_mul, mul_zero, sub_zero, add_zero] at h1 h4
    have hhalf : profile p = 1 / 2 := by
      have : a * (1 - 2 * profile p) = 0 := by linear_combination h1
      have := (mul_eq_zero.1 this).resolve_left ha
      linarith
    exact (profileSlope_neg (lt_one_of_profile_ne_zero (by rw [hhalf]; norm_num))).ne hs
  · have hx : p.1 = 0 := by
      have : p.1 * a = 0 := by simpa using hs
      exact (mul_eq_zero.1 this).resolve_right ha
    have hhalf : profile p = 1 / 2 := by
      simp only [hx, zero_mul, mul_zero, sub_zero] at h1
      have : a * (1 - 2 * profile p) = 0 := by linear_combination h1
      have := (mul_eq_zero.1 this).resolve_left ha
      linarith
    have hy : p.2 = 0 := by
      simp only [hx, hhalf, zero_mul, mul_zero, add_zero] at h4
      simpa [ha] using h4
    have : p = 0 := Prod.ext hx hy
    rw [this, profile_zero] at hhalf
    norm_num at hhalf

/-- **The two sheets meet transversely at the double point.** -/
theorem bijective_fderiv_twistMap_halfPoint (hε : ε ≠ 0) :
    Bijective ((fderiv ℝ (twistMap ε) (halfPoint, 0)).coprod
      (fderiv ℝ (twistMap ε) (-halfPoint, 0))) := by
  have hs : profileSlope (-halfPoint, 0) = profileSlope (halfPoint, 0) := by simp [profileSlope]
  have h1 : profile (halfPoint, 0) = 1 / 2 := profile_axis_eq_half_iff.2 (Or.inl rfl)
  have h2 : profile (-halfPoint, 0) = 1 / 2 := profile_axis_eq_half_iff.2 (Or.inr rfl)
  have hk : profileSlope (halfPoint, 0) < 0 :=
    profileSlope_neg (by simpa using halfPoint_sq_lt_one)
  have hx := halfPoint_pos
  have hi : Injective ((fderiv ℝ (twistMap ε) (halfPoint, 0)).coprod
      (fderiv ℝ (twistMap ε) (-halfPoint, 0))) := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨⟨a, b⟩, c, d⟩ h
    simp only [ContinuousLinearMap.coprod_apply, fderiv_twistMap_apply, hs, h1, h2,
      Prod.mk_add_mk, Prod.mk_eq_zero] at h
    obtain ⟨⟨e1, e2⟩, e3, e4⟩ := h
    have hc : a - c = 0 := by
      have : (halfPoint * profileSlope (halfPoint, 0)) * (a - c) = 0 := by linear_combination e3
      simpa [hx.ne', hk.ne] using this
    have hac : a + c = 0 := by
      have : (-2 * halfPoint ^ 2 * profileSlope (halfPoint, 0)) * (a + c) = 0 := by
        linear_combination e1
      simpa [hx.ne', hk.ne] using this
    have hd : b - d = 0 := by
      have : (ε * halfPoint / 2) * (b - d) = 0 := by linear_combination e4
      simpa [hx.ne', hε] using this
    simp only [Prod.mk_eq_zero]
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).1 hi⟩

/-- **The sign of the double point is the sign of `-ε`.**  In the standard coordinates the two
sheets at the double point have the determinant `-4 ε x₀⁴ s²`, for the middle point `x₀` and the
slope `s` there. -/
theorem det_fderiv_twistMap_halfPoint :
    LinearMap.det (((fderiv ℝ (twistMap ε) (halfPoint, 0)).coprod
        (fderiv ℝ (twistMap ε) (-halfPoint, 0))).toLinearMap) =
      -(4 * ε * halfPoint ^ 4 * profileSlope (halfPoint, 0) ^ 2) := by
  let e : Module.Basis (Fin 4) ℝ ((ℝ × ℝ) × (ℝ × ℝ)) :=
    ((Module.Basis.finTwoProd ℝ).prod (Module.Basis.finTwoProd ℝ)).reindex finSumFinEquiv
  have hs : profileSlope (-halfPoint, 0) = profileSlope (halfPoint, 0) := by simp [profileSlope]
  have h1 : profile (halfPoint, 0) = 1 / 2 := profile_axis_eq_half_iff.2 (Or.inl rfl)
  have h2 : profile (-halfPoint, 0) = 1 / 2 := profile_axis_eq_half_iff.2 (Or.inr rfl)
  have i0 : (finSumFinEquiv (m := 2) (n := 2)).symm 0 = Sum.inl 0 := rfl
  have i1 : (finSumFinEquiv (m := 2) (n := 2)).symm 1 = Sum.inl 1 := rfl
  have i2 : (finSumFinEquiv (m := 2) (n := 2)).symm 2 = Sum.inr 0 := rfl
  have i3 : (finSumFinEquiv (m := 2) (n := 2)).symm 3 = Sum.inr 1 := rfl
  rw [← LinearMap.det_toMatrix e]
  have hM : LinearMap.toMatrix e e ((fderiv ℝ (twistMap ε) (halfPoint, 0)).coprod
      (fderiv ℝ (twistMap ε) (-halfPoint, 0))).toLinearMap =
      !![-2 * halfPoint ^ 2 * profileSlope (halfPoint, 0), 0,
          -2 * halfPoint ^ 2 * profileSlope (halfPoint, 0), 0;
        0, 1, 0, 1;
        profileSlope (halfPoint, 0) * halfPoint, 0,
          -(profileSlope (halfPoint, 0) * halfPoint), 0;
        0, ε * halfPoint / 2, 0, -(ε * halfPoint / 2)] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [e, LinearMap.toMatrix_apply, i0, i1, i2, i3,
        fderiv_twistMap_apply, hs, h1, h2] <;> ring
  rw [hM]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

end TopologicalFour.Immersion
