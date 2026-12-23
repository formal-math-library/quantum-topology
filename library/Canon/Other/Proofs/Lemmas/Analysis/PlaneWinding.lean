import Canon.Other.Proofs.FiniteType.SingularKnot
import Canon.Other.Proofs.Lemmas.Topology.LoopWinding
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Coordinates in the plane across a vector and the winding of one vector about another

For a vector `a` of space and two vectors `b`, `d` the number `acrossCoord a b d` is, up to a
positive factor, the coordinate of the part of `d` across `a` in the oriented plane across `a`
with the part of `b` as real axis. The winding of a vector about a reference along a loop is the
winding of this coordinate; it is kept by linear maps of positive determinant.

## Main definitions

* `Canon.acrossCoord`

## Main results

* `Canon.acrossCoord_mul`, `Canon.acrossCoord_ne_zero`
* `Canon.hasLogShift_acrossCoord_map`
-/

noncomputable section

open Set Function
open scoped RealInnerProductSpace Real

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The coordinate of `d` in the plane across `a`, with the part of `b` as real axis, times a
positive number. -/
def acrossCoord (a b d : E3) : ℂ :=
  ⟨⟪a, a⟫ * ⟪b, d⟫ - ⟪a, d⟫ * ⟪a, b⟫, ‖a‖ * tripleProduct a b d⟩

lemma re_acrossCoord (a b d : E3) :
    (acrossCoord a b d).re = ⟪a, a⟫ * ⟪b, d⟫ - ⟪a, d⟫ * ⟪a, b⟫ := rfl

lemma im_acrossCoord (a b d : E3) :
    (acrossCoord a b d).im = ‖a‖ * tripleProduct a b d := rfl

lemma acrossCoord_add (a b d d' : E3) :
    acrossCoord a b (d + d') = acrossCoord a b d + acrossCoord a b d' := by
  apply Complex.ext <;>
    simp [re_acrossCoord, im_acrossCoord, tripleProduct, Matrix.det_fin_three,
      inner_add_right] <;> ring

lemma acrossCoord_smul (a b d : E3) (r : ℝ) :
    acrossCoord a b (r • d) = r * acrossCoord a b d := by
  apply Complex.ext <;>
    simp [re_acrossCoord, im_acrossCoord, tripleProduct, Matrix.det_fin_three, inner_smul_right] <;>
      ring

/-- The vector itself has no part across it. -/
lemma acrossCoord_axis (a b : E3) : acrossCoord a b a = 0 := by
  have h : tripleProduct a b a = 0 := by simp [tripleProduct, Matrix.det_fin_three]; ring
  refine Complex.ext ?_ (by simp [im_acrossCoord, h])
  rw [re_acrossCoord, real_inner_comm a b, sub_self, Complex.zero_re]

/-- The coordinate of the reference is real. -/
lemma im_acrossCoord_self (a b : E3) : (acrossCoord a b b).im = 0 := by
  have h : tripleProduct a b b = 0 := by simp [tripleProduct, Matrix.det_fin_three]; ring
  simp [im_acrossCoord, h]

lemma re_acrossCoord_self_pos {a b : E3} (h : LinearIndependent ℝ ![a, b]) :
    0 < (acrossCoord a b b).re := by
  have ha : a ≠ 0 := by simpa using h.ne_zero 0
  have hw : ⟪a, a⟫ • b - ⟪a, b⟫ • a ≠ 0 := fun e =>
    (real_inner_self_pos.2 ha).ne'
      (LinearIndependent.pair_iff.1 h (-⟪a, b⟫) ⟪a, a⟫ (by rw [← e]; module)).2
  have h0 := real_inner_self_pos.2 hw
  have e : ⟪⟪a, a⟫ • b - ⟪a, b⟫ • a, ⟪a, a⟫ • b - ⟪a, b⟫ • a⟫ =
      ⟪a, a⟫ * (acrossCoord a b b).re := by
    simp only [re_acrossCoord, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_comm a b]
    ring
  exact pos_of_mul_pos_right (e ▸ h0) (real_inner_self_pos.2 ha).le

lemma acrossCoord_self (a b : E3) : acrossCoord a b b = ((acrossCoord a b b).re : ℂ) :=
  Complex.ext (Complex.ofReal_re _).symm (by rw [im_acrossCoord_self, Complex.ofReal_im])

/-- Coordinates compose along references. -/
theorem acrossCoord_mul (a b c d : E3) :
    acrossCoord a b c * acrossCoord a c d = acrossCoord a c c * acrossCoord a b d := by
  have hi : ∀ x y : E3, ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := fun x y => by
    simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]
  have ht : ∀ x y z : E3, tripleProduct x y z = x 0 * (y 1 * z 2 - y 2 * z 1) -
      x 1 * (y 0 * z 2 - y 2 * z 0) + x 2 * (y 0 * z 1 - y 1 * z 0) := fun x y z => by
    simp [tripleProduct, Matrix.det_fin_three]
    ring
  have hn : ‖a‖ * ‖a‖ = a 0 * a 0 + a 1 * a 1 + a 2 * a 2 := by
    rw [← real_inner_self_eq_norm_mul_norm, hi]
  apply Complex.ext <;>
    simp only [Complex.mul_re, Complex.mul_im, re_acrossCoord, im_acrossCoord, hi, ht]
  · linear_combination (-(a 0 * (b 1 * c 2 - b 2 * c 1) - a 1 * (b 0 * c 2 - b 2 * c 0) +
      a 2 * (b 0 * c 1 - b 1 * c 0)) * (a 0 * (c 1 * d 2 - c 2 * d 1) -
      a 1 * (c 0 * d 2 - c 2 * d 0) + a 2 * (c 0 * d 1 - c 1 * d 0))) * hn
  · ring

theorem acrossCoord_ne_zero {a b d : E3} (hb : LinearIndependent ℝ ![a, b])
    (hd : LinearIndependent ℝ ![a, d]) : acrossCoord a b d ≠ 0 := fun e => by
  have h := acrossCoord_mul a b d b
  rw [e, zero_mul, acrossCoord_self a d, acrossCoord_self a b, ← Complex.ofReal_mul] at h
  exact (mul_pos (re_acrossCoord_self_pos hd) (re_acrossCoord_self_pos hb)).ne'
    (by exact_mod_cast h.symm)

/-- A vector with zero coordinate depends on the axis. -/
lemma exists_eq_smul_of_acrossCoord_eq_zero {a b d : E3} (hb : LinearIndependent ℝ ![a, b])
    (h : acrossCoord a b d = 0) : ∃ y : ℝ, d = y • a := by
  by_contra! hy
  exact acrossCoord_ne_zero hb
    ((LinearIndependent.pair_iff' (by simpa using hb.ne_zero 0)).2 fun y e => hy y e.symm) h

/-- A linear map of positive determinant moves the coordinate only inside a half plane about it. -/
theorem segment_acrossCoord_map_ne_zero (D : E3 →ₗ[ℝ] E3) (hD : 0 < LinearMap.det D) {a b d : E3}
    (hb : LinearIndependent ℝ ![a, b]) (hd : LinearIndependent ℝ ![a, d]) {s : ℝ}
    (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    ((1 - s : ℝ) : ℂ) * acrossCoord a b d + (s : ℂ) * acrossCoord (D a) (D b) (D d) ≠ 0 := by
  have hinj : Injective D := (LinearMap.equivOfDetNeZero D hD.ne').injective
  have hb' : LinearIndependent ℝ ![D a, D b] := LinearIndependent.pair_iff.2 fun u v e =>
    LinearIndependent.pair_iff.1 hb u v (hinj (by simpa using e))
  intro e
  have hdet : tripleProduct (D a) (D b) (D d) = LinearMap.det D * tripleProduct a b d := by
    have key : ∀ u v w : E3, (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det ![u, v, w] =
        tripleProduct u v w := fun u v w => by
      rw [Module.Basis.det_apply, tripleProduct, ← Matrix.det_transpose]
      congr 1
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Module.Basis.toMatrix_apply]
    rw [← key, ← key, ← Module.Basis.det_comp]
    congr 1
    funext i
    fin_cases i <;> rfl
  have eim := congrArg Complex.im e
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    add_zero, im_acrossCoord, hdet, Complex.zero_im] at eim
  have hpos : 0 < (1 - s) * ‖a‖ + s * (‖D a‖ * LinearMap.det D) := by
    have hna : 0 < ‖a‖ := norm_pos_iff.2 (by simpa using hb.ne_zero 0)
    have hna' : 0 < ‖D a‖ * LinearMap.det D :=
      mul_pos (norm_pos_iff.2 (by simpa using hb'.ne_zero 0)) hD
    rcases h0.eq_or_lt with rfl | hs
    · simpa using hna
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) hna.le) (mul_pos hs hna')
  have ht : tripleProduct a b d = 0 := by
    refine (mul_eq_zero.1 (?_ : ((1 - s) * ‖a‖ + s * (‖D a‖ * LinearMap.det D)) *
      tripleProduct a b d = 0)).resolve_left hpos.ne'
    linear_combination eim
  -- the vector is a combination of the axis and the reference
  set x := (acrossCoord a b d).re / (acrossCoord a b b).re with hx
  have hbb := re_acrossCoord_self_pos hb
  have hx0 : x ≠ 0 := div_ne_zero (fun h =>
    acrossCoord_ne_zero hb hd (Complex.ext h (by simp [im_acrossCoord, ht]))) hbb.ne'
  obtain ⟨y, hy⟩ := exists_eq_smul_of_acrossCoord_eq_zero hb (d := d + (-x) • b) (by
    rw [acrossCoord_add, acrossCoord_smul, acrossCoord_self a b]
    refine Complex.ext ?_ (by simp [im_acrossCoord, ht])
    simp [hx, hbb.ne'])
  have hd' : d = x • b + y • a := by rw [← hy]; module
  rw [hd', map_add, map_smul, map_smul, acrossCoord_add, acrossCoord_smul, acrossCoord_smul,
    acrossCoord_axis, acrossCoord_add, acrossCoord_smul, acrossCoord_smul, acrossCoord_axis,
    acrossCoord_self a b, acrossCoord_self (D a) (D b)] at e
  have ere := congrArg Complex.re e
  simp at ere
  refine hx0 ((mul_eq_zero.1 (?_ : x * ((1 - s) * (acrossCoord a b b).re +
    s * (acrossCoord (D a) (D b) (D b)).re) = 0)).resolve_right (ne_of_gt ?_))
  · linear_combination ere
  · rcases h0.eq_or_lt with rfl | hs
    · simpa using hbb
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) hbb.le)
        (mul_pos hs (re_acrossCoord_self_pos hb'))

/-! ### Winding -/

/-- Loops joined by segments off the origin wind equally. -/
lemma HasLogShift.of_segment {f g : ℝ → ℂ} {k : ℤ} (hk : HasLogShift f k) (hf : Continuous f)
    (hg : Continuous g) (hfp : Periodic f 1) (hgp : Periodic g 1)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, ((1 - s : ℝ) : ℂ) * f t + (s : ℂ) * g t ≠ 0) :
    HasLogShift g k := by
  let F : ℝ → ℝ → ℂ := fun s t =>
    ((1 - (projIcc 0 1 zero_le_one s : ℝ) : ℝ) : ℂ) * f t +
      ((projIcc 0 1 zero_le_one s : ℝ) : ℂ) * g t
  have h0 : F 0 = f := funext fun t => by simp [F]
  have h1 : F 1 = g := funext fun t => by simp [F]
  have hc : Continuous (Function.uncurry F) := by
    unfold F Function.uncurry
    fun_prop
  exact h1 ▸ hasLogShift_of_homotopy hc (fun s t => by simp [F, hfp t, hgp t])
    (fun s t => h _ (projIcc 0 1 zero_le_one s).2 t) (h0 ▸ hk) 1

lemma continuous_acrossCoord {X : Type*} [TopologicalSpace X] {a b d : X → E3}
    (ha : Continuous a) (hb : Continuous b) (hd : Continuous d) :
      Continuous fun t => acrossCoord (a t) (b t) (d t) := by
  have : (fun t => acrossCoord (a t) (b t) (d t)) = fun t => Complex.equivRealProdCLM.symm
      ((acrossCoord (a t) (b t) (d t)).re, (acrossCoord (a t) (b t) (d t)).im) :=
    funext fun t => by apply Complex.ext <;> simp [re_acrossCoord, im_acrossCoord]
  rw [this]
  simp only [re_acrossCoord, im_acrossCoord, tripleProduct, Matrix.det_fin_three]
  simp
  fun_prop

section Loops

variable {a b d : ℝ → E3} (ha : Continuous a) (hb : Continuous b) (hd : Continuous d)

variable (hap : Periodic a 1) (hbp : Periodic b 1) (hdp : Periodic d 1)

include ha hb hd hap hbp hdp in
/-- Linear maps of positive determinant keep windings. -/
theorem hasLogShift_acrossCoord_map {D : ℝ → E3 →L[ℝ] E3} (hD : Continuous D)
    (hDp : Periodic D 1) (hdet : ∀ t, 0 < LinearMap.det (D t : E3 →ₗ[ℝ] E3))
    (hab : ∀ t, LinearIndependent ℝ ![a t, b t]) (had : ∀ t, LinearIndependent ℝ ![a t, d t])
    {k : ℤ} (hk : HasLogShift (fun t => acrossCoord (a t) (b t) (d t)) k) :
    HasLogShift (fun t => acrossCoord (D t (a t)) (D t (b t)) (D t (d t))) k :=
  hk.of_segment (continuous_acrossCoord ha hb hd)
    (continuous_acrossCoord (hD.clm_apply ha) (hD.clm_apply hb) (hD.clm_apply hd))
    (fun t => by simp only [hap t, hbp t, hdp t])
    (fun t => by simp only [hap t, hbp t, hdp t, hDp t])
    fun _ hs t => segment_acrossCoord_map_ne_zero _ (hdet t) (hab t) (had t) hs.1 hs.2

end Loops

end Canon

end
