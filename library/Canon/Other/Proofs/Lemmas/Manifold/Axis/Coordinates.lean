import Canon.Other.Proofs.Lemmas.Manifold.CrossingClass
import Canon.Other.Proofs.Lemmas.Topology.TubeClassExtension
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Coordinates at the point of a curve nearest to the origin

At a point off the vertical axis where a regular curve is orthogonal to the radius, a twist about
the axis followed by a linear map gives coordinates of space that keep the axis, take the radius
to the segment along the first vector and the velocity to the second one. Such coordinates take
the circle round the axis to a loop of which it is a multiple in first homology.

## Main results

* `Canon.exists_axisCoordinates`
* `Canon.exists_zsmul_loopHomologyClass_axis`
-/

noncomputable section

open Set
open scoped Real Manifold ContDiff RealInnerProductSpace

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Space turned about the vertical axis by the angle `a z` at height `z`. -/
private def twist (a : ℝ) (x : E3) : E3 :=
  !₂[Real.cos (a * x 2) * x 0 - Real.sin (a * x 2) * x 1,
    Real.sin (a * x 2) * x 0 + Real.cos (a * x 2) * x 1, x 2]

private lemma contDiff_twist (a : ℝ) : ContDiff ℝ ∞ (twist a) :=
  (PiLp.contDiff_toLp (p := 2)).comp (contDiff_pi.2 fun i => by
    fin_cases i <;> simp <;> fun_prop)

private lemma twist_neg (a : ℝ) (x : E3) : twist (-a) (twist a x) = x := by
  have h := Real.sin_sq_add_cos_sq (a * x 2)
  ext i
  fin_cases i <;> simp [twist]
  · linear_combination x 0 * h
  · linear_combination x 1 * h

private lemma norm_twist (a : ℝ) (x : E3) : ‖twist a x‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  simp [Fin.sum_univ_three, twist]
  linear_combination (x 0 ^ 2 + x 1 ^ 2) * Real.sin_sq_add_cos_sq (a * x 2)

private lemma twist_mem_axisCompl (a : ℝ) (x : E3) :
    twist a x ∈ axisCompl ↔ x ∈ axisCompl := by
  constructor
  · rintro h ⟨h0, h1⟩
    exact h ⟨by simp [twist, h0, h1], by simp [twist, h0, h1]⟩
  · rintro h ⟨h0, h1⟩
    refine h ⟨?_, ?_⟩
    · conv_lhs => rw [← twist_neg a x]
      simp [twist] at h0 h1
      simp [twist, h0, h1]
    · conv_lhs => rw [← twist_neg a x]
      simp [twist] at h0 h1
      simp [twist, h0, h1]

/-- A twist as a diffeomorphism. -/
private def twistDiffeomorph (a : ℝ) : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞ where
  toFun := twist a
  invFun := twist (-a)
  left_inv := twist_neg a
  right_inv x := by simpa using twist_neg (-a) x
  contMDiff_toFun := (contDiff_twist a).contMDiff
  contMDiff_invFun := (contDiff_twist (-a)).contMDiff

/-- The linear map with given values on the first two vectors that keeps the third. -/
private def axisLinear (w v : E3) : E3 →ₗ[ℝ] E3 where
  toFun x := x 0 • w + x 1 • v + x 2 • !₂[0, 0, 1]
  map_add' x y := by simp [add_smul]; abel
  map_smul' c x := by simp [mul_smul, smul_add]

/-- The linear map as an equivalence, when the two vectors are independent about the axis. -/
private def axisLinearEquiv (w v : E3) (h : w 0 * v 1 - w 1 * v 0 ≠ 0) : E3 ≃L[ℝ] E3 :=
  (LinearEquiv.ofInjectiveEndo (axisLinear w v) <| by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    have e0 := congrArg (fun y : E3 => y 0) (LinearMap.mem_ker.1 hx)
    have e1 := congrArg (fun y : E3 => y 1) (LinearMap.mem_ker.1 hx)
    have e2 := congrArg (fun y : E3 => y 2) (LinearMap.mem_ker.1 hx)
    simp [axisLinear] at e0 e1 e2
    have hx0 : x 0 = 0 := (mul_eq_zero.1 (show x 0 * (w 0 * v 1 - w 1 * v 0) = 0 by
      linear_combination v 1 * e0 - v 0 * e1)).resolve_right h
    have hx1 : x 1 = 0 := (mul_eq_zero.1 (show x 1 * (w 0 * v 1 - w 1 * v 0) = 0 by
      linear_combination w 0 * e1 - w 1 * e0)).resolve_right h
    ext i
    fin_cases i
    · exact hx0
    · exact hx1
    · simpa [hx0, hx1] using e2).toContinuousLinearEquiv

/-- The equivalence as a diffeomorphism. -/
private def axisLinearDiffeomorph (w v : E3) (h : w 0 * v 1 - w 1 * v 0 ≠ 0) :
    Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞ :=
  (axisLinearEquiv w v h).toDiffeomorph

private lemma axisLinearDiffeomorph_apply (w v : E3) (h : w 0 * v 1 - w 1 * v 0 ≠ 0) (x : E3) :
    axisLinearDiffeomorph w v h x = x 0 • w + x 1 • v + x 2 • !₂[0, 0, 1] := rfl

private lemma axisLinearDiffeomorph_mem (w v : E3) (h : w 0 * v 1 - w 1 * v 0 ≠ 0) (x : E3) :
    axisLinearDiffeomorph w v h x ∈ axisCompl ↔ x ∈ axisCompl := by
  rw [axisLinearDiffeomorph_apply]
  refine not_congr ⟨fun hx => ?_, fun hx => by simp [hx.1, hx.2]⟩
  simp at hx
  constructor
  · exact (mul_eq_zero.1 (show x 0 * (w 0 * v 1 - w 1 * v 0) = 0 by
      linear_combination v 1 * hx.1 - v 0 * hx.2)).resolve_right h
  · exact (mul_eq_zero.1 (show x 1 * (w 0 * v 1 - w 1 * v 0) = 0 by
      linear_combination w 0 * hx.2 - w 1 * hx.1)).resolve_right h

/-- Coordinates keeping the axis in which a curve orthogonal to the radius at a point off the
axis passes the first vector in the direction of the second. -/
theorem exists_axisCoordinates {b : ℝ → E3} {t₀ : ℝ} {v : E3} (hb : HasDerivAt b v t₀)
    (hv : v ≠ 0) (hperp : ⟪b t₀, v⟫ = 0) (hne : b t₀ ∈ axisCompl) :
    ∃ D : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞,
      (∀ x, D x ∈ axisCompl ↔ x ∈ axisCompl) ∧ D !₂[1, 0, 0] = b t₀ ∧
      (∀ s : ℝ, ‖D !₂[s, 0, 0]‖ = |s| * ‖b t₀‖) ∧
      HasDerivAt (fun t => D.symm (b t)) !₂[0, 1, 0] t₀ := by
  set p := b t₀
  have hv' : ∀ a : ℝ, HasDerivAt (fun t => twist a (b t)) (fderiv ℝ (twist a) p v) t₀ := fun a =>
    (((contDiff_twist a).differentiable (by simp) p).hasFDerivAt).comp_hasDerivAt t₀ hb
  have hproj : ∀ (i : Fin 3) {f : ℝ → E3} {w : E3}, HasDerivAt f w t₀ →
      HasDerivAt (fun t => f t i) (w i) t₀ := fun i f w hf =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t₀ hf
  have hang : ∀ a : ℝ, twist a p 0 * fderiv ℝ (twist a) p v 1 -
      twist a p 1 * fderiv ℝ (twist a) p v 0 =
      p 0 * v 1 - p 1 * v 0 + a * v 2 * (p 0 ^ 2 + p 1 ^ 2) := fun a => by
    have h0 := hproj 0 hb
    have h1 := hproj 1 hb
    have h2 := (hproj 2 hb).const_mul a
    have d0 : fderiv ℝ (twist a) p v 0 = _ :=
      (hproj 0 (hv' a)).unique ((h2.cos.mul h0).sub (h2.sin.mul h1))
    have d1 : fderiv ℝ (twist a) p v 1 = _ :=
      (hproj 1 (hv' a)).unique ((h2.sin.mul h0).add (h2.cos.mul h1))
    rw [d0, d1]
    simp [twist, p]
    linear_combination (p 0 * v 1 - p 1 * v 0 + a * v 2 * (p 0 ^ 2 + p 1 ^ 2)) *
      Real.sin_sq_add_cos_sq (a * p 2)
  obtain ⟨a, ha⟩ : ∃ a : ℝ,
      p 0 * v 1 - p 1 * v 0 + a * v 2 * (p 0 ^ 2 + p 1 ^ 2) ≠ 0 := by
    by_cases hA : p 0 * v 1 - p 1 * v 0 = 0
    · refine ⟨1, ?_⟩
      have hr : 0 < p 0 ^ 2 + p 1 ^ 2 := by
        by_contra h
        exact hne ⟨by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)],
          by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]⟩
      rw [hA, zero_add, one_mul]
      refine mul_ne_zero (fun h2 => hv ?_) hr.ne'
      simp [PiLp.inner_apply, Fin.sum_univ_three, h2] at hperp
      ext i
      fin_cases i
      · show v 0 = 0
        exact (mul_eq_zero.1 (show v 0 * (p 0 ^ 2 + p 1 ^ 2) = 0 by
          linear_combination p 0 * hperp - p 1 * hA)).resolve_right hr.ne'
      · show v 1 = 0
        exact (mul_eq_zero.1 (show v 1 * (p 0 ^ 2 + p 1 ^ 2) = 0 by
          linear_combination p 1 * hperp + p 0 * hA)).resolve_right hr.ne'
      · exact h2
    · exact ⟨0, by simpa using hA⟩
  rw [← hang a] at ha
  set L := axisLinearDiffeomorph _ _ ha
  have hL : ∀ x, L x = x 0 • twist a p + x 1 • fderiv ℝ (twist a) p v + x 2 • !₂[0, 0, 1] :=
    axisLinearDiffeomorph_apply _ _ ha
  refine ⟨L.trans (twistDiffeomorph a).symm, fun x => ?_, ?_, fun s => ?_, ?_⟩
  · exact (twist_mem_axisCompl (-a) _).trans (axisLinearDiffeomorph_mem _ _ ha x)
  · show twist (-a) (L !₂[1, 0, 0]) = p
    rw [hL]
    simp [twist_neg]
  · show ‖twist (-a) (L !₂[s, 0, 0])‖ = _
    rw [norm_twist, hL]
    simp [norm_smul, norm_twist]
  · show HasDerivAt (fun t => L.symm (twist a (b t))) _ t₀
    have hlin : ∀ x, L.symm x = (axisLinearEquiv _ _ ha).symm x := fun x => rfl
    simp only [hlin]
    refine ((ContinuousLinearEquiv.hasFDerivAt _).comp_hasDerivAt t₀ (hv' a)).congr_deriv ?_
    show (axisLinearEquiv _ _ ha).symm (fderiv ℝ (twist a) p v) = _
    rw [ContinuousLinearEquiv.symm_apply_eq]
    show _ = L !₂[0, 1, 0]
    rw [hL]
    simp

/-- The circle round the axis is a multiple in first homology of its image by coordinates that
keep the axis. -/
theorem exists_zsmul_loopHomologyClass_axis (D : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞)
    (hD : ∀ x, D x ∈ axisCompl ↔ x ∈ axisCompl) {c c' : C(Circle, ↥axisCompl)}
    (hc : ∀ w : Circle, (c w : E3) = !₂[(w : ℂ).re, (w : ℂ).im, 0])
    (hc' : ∀ w, (c' w : E3) = D (c w)) :
    ∃ n : ℤ, loopHomologyClass c = n • loopHomologyClass c' := by
  let P : ↥axisCompl → ℂ := fun x => ⟨(x : E3) 0, (x : E3) 1⟩
  have hP : ∀ x, P x ≠ 0 := fun x h => x.2
    ⟨congrArg Complex.re h, congrArg Complex.im h⟩
  have hPc : Continuous P := Complex.equivRealProdCLM.symm.continuous.comp
    ((by fun_prop : Continuous fun x : ↥axisCompl => ((x : E3) 0, (x : E3) 1)))
  have hPm : ∀ x, P x / ‖P x‖ ∈ Submonoid.unitSphere ℂ := fun x => by
    simp [Submonoid.unitSphere, hP x]
  let R : C(↥axisCompl, Circle) :=
    ⟨fun x => ⟨P x / ‖P x‖, hPm x⟩,
      Continuous.subtype_mk (hPc.div₀ (by fun_prop) fun x => by simp [hP x]) hPm⟩
  let Dinv : C(↥axisCompl, ↥axisCompl) :=
    ⟨fun x => ⟨D.symm x, (hD _).1 (by rw [D.apply_symm_apply]; exact x.2)⟩,
      (D.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let D' : C(↥axisCompl, ↥axisCompl) :=
    ⟨fun x => ⟨D x, (hD _).2 x.2⟩, (D.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hR : ∀ x, (R x : ℂ) = P x / ‖P x‖ := fun x => rfl
  -- the projection to the circle retracts the complement of the axis
  have hmem : ∀ (s : unitInterval) (x : ↥axisCompl),
      (!₂[((1 - (s : ℝ)) + s / ‖P x‖) * (x : E3) 0, ((1 - (s : ℝ)) + s / ‖P x‖) * (x : E3) 1,
        (1 - (s : ℝ)) * (x : E3) 2] : E3) ∈ axisCompl := fun s x h => by
    have hk : 0 < (1 - (s : ℝ)) + s / ‖P x‖ := by
      rcases s.2.2.eq_or_lt with h1 | h1
      · rw [h1]; simp [hP x]
      · exact add_pos_of_pos_of_nonneg (by linarith) (div_nonneg s.2.1 (norm_nonneg _))
    simp [hk.ne'] at h
    exact x.2 h
  let H : ContinuousMap.Homotopy (ContinuousMap.id ↥axisCompl) (c.comp R) :=
    { toFun := fun q => ⟨_, hmem q.1 q.2⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp
          (continuous_pi fun i => ?_)) _
        have : Continuous fun q : unitInterval × ↥axisCompl => (q.1 : ℝ) / ‖P q.2‖ :=
          (by fun_prop : Continuous fun q : unitInterval × ↥axisCompl => (q.1 : ℝ)).div₀
            (hPc.comp continuous_snd).norm fun q => by simp [hP q.2]
        fin_cases i <;> simp <;> fun_prop
      map_zero_left := fun x => Subtype.ext (by ext i; fin_cases i <;> simp)
      map_one_left := fun x => Subtype.ext (by
        rw [ContinuousMap.comp_apply, hc]
        ext i
        fin_cases i <;>
          simp [hR, P, Complex.div_ofReal_re, Complex.div_ofReal_im, inv_mul_eq_div]) }
  obtain ⟨n, hn⟩ := exists_eq_zsmul_loopHomologyClass_id
    (singularHomologyMap 1 (R.comp Dinv) (loopHomologyClass c))
  refine ⟨n, ?_⟩
  have h1 : singularHomologyMap 1 c (singularHomologyMap 1 (R.comp Dinv) (loopHomologyClass c)) =
      n • loopHomologyClass c := by
    rw [hn, map_zsmul, ← loopHomologyClass_eq_map]
  rw [singularHomologyMap_loopHomologyClass, singularHomologyMap_loopHomologyClass] at h1
  have h2 : loopHomologyClass (Dinv.comp c) = n • loopHomologyClass c := by
    rw [← h1]
    exact loopHomologyClass_eq_of_homotopic
      (ContinuousMap.Homotopic.comp ⟨H⟩ (ContinuousMap.Homotopic.refl (Dinv.comp c)))
  have h3 := congrArg (singularHomologyMap 1 D') h2
  rw [map_zsmul, singularHomologyMap_loopHomologyClass, singularHomologyMap_loopHomologyClass]
    at h3
  rw [show c' = D'.comp c from ContinuousMap.ext fun w => Subtype.ext (hc' w), ← h3]
  congr 1
  ext w : 1
  exact (Subtype.ext (D.apply_symm_apply _)).symm

end Canon

end
