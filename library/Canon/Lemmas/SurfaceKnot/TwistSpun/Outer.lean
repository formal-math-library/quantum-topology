/-
The spun profile as a model of the twist-spun trefoil.
-/
import Canon.SurfaceKnot.Projection
import Canon.Lemmas.SurfaceKnot.TwistSpun.Coordinates
import Canon.Lemmas.SurfaceKnot.TwistSpun.Profile
import Canon.Lemmas.SurfaceKnot.TwistSpun.SpherePoint
import Canon.Lemmas.SurfaceKnot.TwistSpun.Spin
import Canon.Lemmas.SurfaceKnot.TwistSpun.SpinDiffeo

/-!
# The spun profile in the coordinates of the model

In the coordinates `(x, z cos θ, z sin θ, y)` the spun profile is the model formula over the
knotted part.  Over the rest it lies in the hyperplane `y = 0` and is fixed by the turn, so there
its projection is an embedding that meets nothing else.

## Main results

* `SurfaceKnot.TwistSpun.IsProfile.toFun_sheetPoint`: the formula over the knotted part.
* `SurfaceKnot.TwistSpun.IsProfile.outer`: the projection away from it.
-/

noncomputable section

open Real Set Filter Metric
open scoped Manifold ContDiff Topology

namespace SurfaceKnot.TwistSpun

private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

theorem windowParam_polarAngle (t : ℝ) : windowParam (polarAngle t) = 9 * t / 64 := by
  simp only [windowParam, polarAngle]
  field_simp
  ring

/-- The projection in the coordinates of the model. -/
def modelShadow : E4 →L[ℝ] E3 :=
  projection.comp (modelCoordinates : E4 →L[ℝ] E4)

theorem modelShadow_apply (a : E4) : modelShadow a = !₂[a 0, a 2, a 3] := by
  ext i
  fin_cases i <;> simp [modelShadow, projection, modelCoordinates_apply]

theorem modelShadow_spinPoint (θ : ℝ) (p : E3) :
    modelShadow (spinPoint θ p) = !₂[p 0, p 2 * cos θ, p 2 * sin θ] := by
  rw [modelShadow_apply]
  ext i
  fin_cases i <;> simp [spinPoint, mul_comm]

/-- Two points of the half-space at two angles with one projection have the same first coordinate
and distance from the plane, and the same angle if that is positive. -/
theorem eq_of_modelShadow_spinPoint_eq {θ θ' : ℝ} {p p' : E3} (hp : 0 ≤ p 2) (hp' : 0 ≤ p' 2)
    (h : modelShadow (spinPoint θ' p') = modelShadow (spinPoint θ p)) :
    p' 0 = p 0 ∧ p' 2 = p 2 ∧ (0 < p 2 → cos θ' = cos θ ∧ sin θ' = sin θ) := by
  rw [modelShadow_spinPoint, modelShadow_spinPoint] at h
  have h0 := congrArg (fun a : E3 => a 0) h
  have h1 := congrArg (fun a : E3 => a 1) h
  have h2 := congrArg (fun a : E3 => a 2) h
  simp at h0 h1 h2
  have hsq : p' 2 ^ 2 = p 2 ^ 2 := by
    linear_combination (p' 2 * cos θ' + p 2 * cos θ) * h1 + (p' 2 * sin θ' + p 2 * sin θ) * h2 -
      p' 2 ^ 2 * cos_sq_add_sin_sq θ' + p 2 ^ 2 * cos_sq_add_sin_sq θ
  have hz : p' 2 = p 2 := (pow_left_inj₀ hp' hp (by norm_num)).1 hsq
  rw [hz] at h1 h2
  exact ⟨h0, hz, fun hpos => ⟨mul_left_cancel₀ hpos.ne' h1, mul_left_cancel₀ hpos.ne' h2⟩⟩

theorem ballTurn_apply_zero (φ : ℝ) (p : E3) : ballTurn φ p 0 = p 0 := by
  unfold ballTurn
  split_ifs <;> simp [axisRotation]

theorem ballTurn_mem_ball (φ : ℝ) (p : E3) :
    ballTurn φ p ∈ ball twistCentre 1 ↔ p ∈ ball twistCentre 1 := by
  unfold ballTurn
  split_ifs with h
  · rw [axisRotation_mem_ball]
  · rfl

/-- A point of the plane `y = 0` below a point of the ball in the sense of `y` is in the ball. -/
theorem mem_ball_of_apply_eq {p p' : E3} (hp : p' ∈ ball twistCentre 1) (h0 : p 0 = p' 0)
    (h1 : p 1 = 0) (h2 : p 2 = p' 2) : p ∈ ball twistCentre 1 := by
  rw [mem_ball] at hp ⊢
  refine lt_of_le_of_lt ?_ hp
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  refine sqrt_le_sqrt ?_
  simp [Fin.sum_univ_three, twistCentre, Real.dist_eq, h0, h1, h2, sq_nonneg]

/-- The differential of the projection of a surface given by a spun profile. -/
theorem shadowDeriv_eq_modelShadow {γ : ℝ → E3} (hγ : IsSpinProfile γ) (L : SurfaceKnot S2)
    (hL : L.toFun = fun u => modelCoordinates (spun γ u)) (a : S2)
    (w : EuclideanSpace ℝ (Fin 2)) :
    L.shadowDeriv a w = modelShadow (mfderiv (𝓡 2) (𝓡 4) (spun γ) a w) := by
  have hs : MDifferentiableAt (𝓡 2) (𝓡 4) (spun γ) a :=
    (hγ.spunKnot L.orientation).contMDiff.mdifferentiableAt (by simp)
  have hd : DifferentiableAt ℝ (spun γ ∘ (extChartAt (𝓡 2) a).symm) (extChartAt (𝓡 2) a a) := by
    have := (mdifferentiableAt_iff _ _).1 hs |>.2
    simp only [modelWithCornersSelf_coe, range_id, differentiableWithinAt_univ] at this
    exact this
  have he : L.localShadow a = modelShadow ∘ (spun γ ∘ (extChartAt (𝓡 2) a).symm) := by
    funext x
    simp [localShadow, shadow, modelShadow, hL]
  rw [shadowDeriv, he, fderiv_comp _ modelShadow.differentiableAt hd, modelShadow.fderiv]
  rw [hs.mfderiv]
  simp only [modelWithCornersSelf_coe, range_id, fderivWithin_univ]
  rfl

/-- A point of the sphere outside the strip `|t| < 7` has a parameter away from the middle. -/
theorem le_abs_windowParam_of_forall_ne {θ v : ℝ}
    (ha : ∀ q : ℝ × ℝ, |q.2| < 7 → sheetPoint q ≠ spherePoint θ v) :
    63 / 64 ≤ |windowParam v| := by
  by_contra hlt
  refine ha (2 * θ, 64 * windowParam v / 9) ?_ ?_
  · rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 64),
      abs_of_pos (by norm_num : (0 : ℝ) < 9), div_lt_iff₀ (by norm_num)]
    linarith [not_le.1 hlt]
  · have : polarAngle (64 * windowParam v / 9) = v := by
      simp only [polarAngle, windowParam]
      field_simp
      ring
    simp [sheetPoint, this]

namespace IsProfile

variable {c : TwistSpinArc} {σ : ℝ} {γ : ℝ → E3}

/-- Near an end of the middle third a profile is on the axis. -/
theorem eventually_axial (h : IsProfile c σ γ) :
    ∀ e ∈ ({π / 3, 2 * π / 3} : Set ℝ), ∀ᶠ v in 𝓝 e, γ v 1 = 0 ∧ γ v 2 = 2 := by
  intro e he
  have hmem : e ∈ Icc (π / 3) (2 * π / 3) := windowParam_mem_Icc.1 (abs_le.1
    (windowParam_pole he).le)
  have hc : ∀ᶠ v in 𝓝 e, 27 / 64 < |windowParam v| :=
    (ContinuousAt.eventually_lt continuousAt_const (by unfold windowParam; fun_prop)
      (by rw [windowParam_pole he]; norm_num))
  filter_upwards [eventually_nhdsSet_iff_forall.1 h.eq_ballArc e hmem, hc] with v h₁ h₂
  rw [h₁, ballArc_eq_axis h₂.le]
  simp

/-- A profile is ready for twist spinning. -/
theorem isSpinProfile (h : IsProfile c σ γ) : IsSpinProfile γ where
  contDiff := h.contDiff
  deriv_ne_zero := h.deriv_ne_zero
  injOn := h.injOn
  vertical e he := by
    have hev := h.vertical e he
    have h0 : γ e 0 = c.knot 0 e 0 := by rw [hev.self_of_nhds]; simp
    rw [h0]
    exact hev
  pos := h.pos
  mem_ball_iff := h.mem_ball_iff
  axial := h.eventually_axial

theorem nonneg (h : IsProfile c σ γ) {v : ℝ} (hv : v ∈ Icc 0 π) : 0 ≤ γ v 2 := by
  rcases hv.1.eq_or_lt with rfl | h0
  · simp [(h.vertical 0 (Or.inl rfl)).self_of_nhds]
  rcases hv.2.eq_or_lt with rfl | h1
  · simp [(h.vertical π (Or.inr rfl)).self_of_nhds]
  exact (h.pos v ⟨h0, h1⟩).le

theorem ballTurn_nonneg (h : IsProfile c σ γ) (φ : ℝ) {v : ℝ} (hv : v ∈ Icc 0 π) :
    0 ≤ ballTurn φ (γ v) 2 := by
  by_cases hb : γ v ∈ ball twistCentre 1
  · by_contra hlt
    exact notMem_ball_of_le_one (le_trans (not_le.1 hlt).le zero_le_one)
      ((ballTurn_mem_ball φ _).2 hb)
  · simpa [ballTurn, hb] using h.nonneg hv

theorem apply_of_mem_window (h : IsProfile c σ γ) {v : ℝ} (hv : v ∈ window) :
    γ v = ballArc σ (windowParam v) :=
  h.eq_ballArc.self_of_nhdsSet v (Ioo_subset_Icc_self hv)

/-- Away from the middle of the knotted part a profile lies in the plane `y = 0` and is fixed by
the turn. -/
theorem fixed_of_le (h : IsProfile c σ γ) {v : ℝ} (hv : v ∈ Icc 0 π)
    (hu : 27 / 64 ≤ |windowParam v|) (φ : ℝ) :
    γ v 1 = 0 ∧ ballTurn φ (γ v) = γ v := by
  by_cases hw : v ∈ window
  · rw [h.apply_of_mem_window hw, ballArc_eq_axis hu]
    refine ⟨by simp, ?_⟩
    unfold ballTurn
    split_ifs
    · ext i
      fin_cases i <;> simp [axisRotation]
    · rfl
  · exact ⟨h.planar v ⟨hv, hw⟩, if_neg fun hb => hw ((h.mem_ball_iff v hv).1 hb)⟩

/-- Two turned points of a profile with the first coordinate and height of an outer one are the
same parameter. -/
theorem eq_of_outer (h : IsProfile c σ γ) {v w φ : ℝ} (hv : v ∈ Icc 0 π) (hw : w ∈ Icc 0 π)
    (hu : 63 / 64 ≤ |windowParam v|) (h0 : ballTurn φ (γ w) 0 = γ v 0)
    (h2 : ballTurn φ (γ w) 2 = γ v 2) : w = v := by
  obtain ⟨hy, -⟩ := h.fixed_of_le hv (by linarith) φ
  by_cases hww : w ∈ window
  · have hvw : v ∈ window := (h.mem_ball_iff v hv).1 <| mem_ball_of_apply_eq
      ((ballTurn_mem_ball φ _).2 ((h.mem_ball_iff w hw).2 hww)) h0.symm hy h2.symm
    rw [ballTurn_apply_zero, h.apply_of_mem_window hww, h.apply_of_mem_window hvw,
      ballArc_eq_axis (σ := σ) (u := windowParam v) (by linarith)] at h0
    simp [ballArc, trefoilArc, twistCentre] at h0
    set t := 64 * windowParam v / 9 with ht
    have h7 : 7 ≤ |t| := by
      rw [ht, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 64),
        abs_of_pos (by norm_num : (0 : ℝ) < 9), le_div_iff₀ (by norm_num)]
      linarith
    have hX : trefoilX t = 9 * t := by simp [trefoilX, bend_eq_zero (by linarith : 3 ≤ |t|)]
    have he : trefoilX (64 * windowParam w / 9) = trefoilX t := by
      rw [hX, ht]; linarith
    have := (eq_or_of_trefoilX_eq he).resolve_right fun hc => by linarith [hc.2.1]
    rw [ht] at this
    simp only [windowParam] at this
    field_simp at this
    linarith
  · have hb : γ w ∉ ball twistCentre 1 := fun hb => hww ((h.mem_ball_iff w hw).1 hb)
    have hfix : ballTurn φ (γ w) = γ w := if_neg hb
    rw [hfix] at h0 h2
    refine h.injOn hw hv ?_
    ext i
    fin_cases i
    · exact h0
    · exact (h.planar w ⟨hw, hww⟩).trans hy.symm
    · exact h2

/-- The velocities of the projection at an outer point between the ends are independent. -/
theorem linearIndependent_outer (h : IsProfile c σ γ) {θ v : ℝ} (hv : v ∈ Ioo 0 π)
    (hu : 63 / 64 ≤ |windowParam v|) :
    LinearIndependent ℝ ![modelShadow (deriv (fun a => spunPoint γ a v) θ),
      modelShadow (deriv (fun b => spunPoint γ θ b) v)] := by
  have hI := Ioo_subset_Icc_self hv
  have e1 : (fun a => modelShadow (spunPoint γ a v)) =
      fun a => !₂[γ v 0, γ v 2 * cos a, γ v 2 * sin a] := funext fun a => by
    rw [spunPoint, (h.fixed_of_le hI (by linarith) (2 * a)).2, modelShadow_spinPoint]
  have hev : ∀ᶠ b in 𝓝 v, γ b 1 = 0 ∧ ballTurn (2 * θ) (γ b) = γ b := by
    have hc : ∀ᶠ b in 𝓝 v, 27 / 64 < |windowParam b| :=
      ContinuousAt.eventually_lt continuousAt_const (by unfold windowParam; fun_prop)
        (by linarith)
    filter_upwards [hc, Ioo_mem_nhds hv.1 hv.2] with b h₁ h₂
    exact h.fixed_of_le (Ioo_subset_Icc_self h₂) h₁.le _
  have hγ := (h.contDiff.differentiable (by simp) v).hasDerivAt
  have hγi : ∀ i, HasDerivAt (fun b => γ b i) (deriv γ v i) v := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt v hγ
  have hy : deriv γ v 1 = 0 := (hγi 1).unique
    ((hasDerivAt_const v (0 : ℝ)).congr_of_eventuallyEq (hev.mono fun b hb => hb.1))
  have d1 : HasDerivAt (fun a => modelShadow (spunPoint γ a v))
      !₂[0, -(γ v 2 * sin θ), γ v 2 * cos θ] θ := by
    rw [e1]
    have := hasDerivAt_vec3 (hasDerivAt_const θ (γ v 0)) ((hasDerivAt_cos θ).const_mul (γ v 2))
      ((hasDerivAt_sin θ).const_mul (γ v 2))
    simpa using this
  have d2 : HasDerivAt (fun b => modelShadow (spunPoint γ θ b))
      !₂[deriv γ v 0, deriv γ v 2 * cos θ, deriv γ v 2 * sin θ] v :=
    (hasDerivAt_vec3 (hγi 0) ((hγi 2).mul_const _) ((hγi 2).mul_const _)).congr_of_eventuallyEq
      (hev.mono fun b hb => by
        simp only [spunPoint, hb.2, modelShadow_spinPoint])
  have key : ∀ (f : ℝ → E4) (x : ℝ) (d : E3), DifferentiableAt ℝ f x →
      HasDerivAt (fun a => modelShadow (f a)) d x → modelShadow (deriv f x) = d :=
    fun f x d hf hd => (modelShadow.hasFDerivAt.comp_hasDerivAt x hf.hasDerivAt).unique hd
  have f1 : DifferentiableAt ℝ (fun a => spunPoint γ a v) θ := by
    have e : (fun a => spunPoint γ a v) = fun a => spinPoint a (γ v) := funext fun a => by
      rw [spunPoint, (h.fixed_of_le hI (by linarith) (2 * a)).2]
    rw [e]
    refine differentiableAt_euclidean.2 fun i => ?_
    fin_cases i <;> simp [spinPoint]
  have f2 : DifferentiableAt ℝ (fun b => spunPoint γ θ b) v := by
    refine DifferentiableAt.congr_of_eventuallyEq (f := fun b => spinPoint θ (γ b))
      (differentiableAt_euclidean.2 fun i => ?_) (hev.mono fun b hb => by
        simp only [spunPoint, hb.2])
    fin_cases i
    · exact (hγi 0).differentiableAt
    · exact (hγi 1).differentiableAt
    · exact (hγi 2).differentiableAt.const_mul _
    · exact (hγi 2).differentiableAt.const_mul _
  rw [key _ θ _ f1 d1, key _ v _ f2 d2, LinearIndependent.pair_iff]
  intro s t he
  have g0 := congrArg (fun a : E3 => a 0) he
  have g1 := congrArg (fun a : E3 => a 1) he
  have g2 := congrArg (fun a : E3 => a 2) he
  simp at g0 g1 g2
  have hs : s * γ v 2 = 0 := by
    linear_combination (-sin θ) * g1 + cos θ * g2 - s * γ v 2 * sin_sq_add_cos_sq θ
  have hs0 : s = 0 := (mul_eq_zero.1 hs).resolve_right (h.pos v hv).ne'
  refine ⟨hs0, by_contra fun ht => h.deriv_ne_zero v hI ?_⟩
  have hz : t * deriv γ v 2 = 0 := by
    linear_combination cos θ * g1 + sin θ * g2 - t * deriv γ v 2 * sin_sq_add_cos_sq θ
  ext i
  fin_cases i
  · simpa using g0.resolve_left ht
  · simpa using hy
  · simpa using (mul_eq_zero.1 hz).resolve_left ht

variable (L : SurfaceKnot S2)

/-- Over the knotted part the spun profile is the model formula. -/
theorem toFun_sheetPoint (h : IsProfile c 1 γ) (hL : L.toFun = fun u => modelCoordinates (spun γ u))
    (q : ℝ × ℝ) (hq : |q.2| ≤ 7) : L.toFun (sheetPoint q) = sheetValue q := by
  obtain ⟨φ, t⟩ := q
  have hw : polarAngle t ∈ window := by
    obtain ⟨h₁, h₂⟩ := abs_le.1 hq
    simp only at h₁ h₂
    simp only [polarAngle, mem_Ioo]
    constructor <;> nlinarith [pi_pos]
  have hI : polarAngle t ∈ Icc 0 π :=
    ⟨by linarith [hw.1, pi_pos], by linarith [hw.2, pi_pos]⟩
  rw [hL]
  simp only [sheetPoint]
  rw [h.isSpinProfile.spun_spherePoint _ hI, spunPoint, show 2 * (φ / 2) = φ by ring, ballTurn,
    if_pos ((h.mem_ball_iff _ hI).2 hw), h.apply_of_mem_window hw, windowParam_polarAngle,
    modelCoordinates_apply]
  ext i
  fin_cases i <;>
    simp [ballArc, twistCentre, axisRotation, spinPoint, trefoilArc, sheetValue, spinRadius,
      turnedY, turnedZ, show 64 * (9 * t / 64) / 9 = t by ring] <;>
    ring

/-- Away from the knotted part the projection of the spun profile is an embedding that misses the
rest. -/
theorem outer (h : IsProfile c σ γ) (hL : L.toFun = fun u => modelCoordinates (spun γ u))
    (a : S2) (ha : ∀ q : ℝ × ℝ, |q.2| < 7 → sheetPoint q ≠ a) :
    Function.Injective (L.shadowDeriv a) ∧ ∀ b, L.shadow b = L.shadow a → b = a := by
  have hγ := h.isSpinProfile
  obtain ⟨θ, v, hv, rfl⟩ := exists_spherePoint a
  have hu := le_abs_windowParam_of_forall_ne ha
  refine ⟨?_, fun b hb => ?_⟩
  · rw [show (L.shadowDeriv (spherePoint θ v) : EuclideanSpace ℝ (Fin 2) → E3) = _ from
      funext (shadowDeriv_eq_modelShadow hγ L hL (spherePoint θ v))]
    rcases hv.1.eq_or_lt with h0 | h0
    · refine hγ.injective_comp_mfderiv_spun_pole modelShadow (Or.inl h0.symm) ?_
      simp [LinearIndependent.pair_iff, modelShadow_apply, PiLp.ext_iff,
        Fin.forall_fin_succ]
    rcases hv.2.eq_or_lt with h1 | h1
    · refine hγ.injective_comp_mfderiv_spun_pole modelShadow (Or.inr h1) ?_
      simp [LinearIndependent.pair_iff, modelShadow_apply, PiLp.ext_iff, Fin.forall_fin_succ]
    exact hγ.injective_comp_mfderiv_spun modelShadow ⟨h0, h1⟩
      (h.linearIndependent_outer ⟨h0, h1⟩ hu)
  · obtain ⟨θ', w, hw, rfl⟩ := exists_spherePoint b
    have hS : ∀ φ x, x ∈ Icc 0 π → L.shadow (spherePoint φ x) =
        modelShadow (spinPoint φ (ballTurn (2 * φ) (γ x))) := fun φ x hx => by
      simp only [shadow, hL, modelShadow, ContinuousLinearMap.comp_apply,
        hγ.spun_spherePoint φ hx, spunPoint]
      rfl
    rw [hS _ _ hw, hS _ _ hv, (h.fixed_of_le hv (by linarith) _).2] at hb
    obtain ⟨e0, e2, hang⟩ :=
      eq_of_modelShadow_spinPoint_eq (h.nonneg hv) (h.ballTurn_nonneg _ hw) hb
    have hwv : w = v := h.eq_of_outer hv hw hu e0 e2
    subst hwv
    apply Subtype.ext
    by_cases hz : 0 < γ w 2
    · obtain ⟨hc, hs⟩ := hang hz
      simp [spherePoint, hc, hs]
    · have : sin w = 0 := by
        rcases hw.1.eq_or_lt with rfl | h0
        · simp
        rcases hw.2.eq_or_lt with rfl | h1
        · simp
        exact absurd (h.pos w ⟨h0, h1⟩) hz
      simp [spherePoint, this]

end IsProfile

end SurfaceKnot.TwistSpun

end
