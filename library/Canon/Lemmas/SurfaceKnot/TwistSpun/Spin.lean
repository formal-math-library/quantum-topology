/-
Spun surfaces of profiles.
-/
import Canon.SurfaceKnot.TwistSpin
import Canon.Lemmas.SurfaceKnot.TwistSpun.Model
import Canon.Lemmas.SurfaceKnot.TwistSpun.SpinDiffeo
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# The twice twist-spun surface of a profile

A profile is a parametrised arc in the half-space that is ready for twist spinning.  Spun once
about the boundary plane with two turns of what is in the ball, it gives a surface-knot on the
sphere.

## Main definitions

* `SurfaceKnot.TwistSpun.IsSpinProfile`: profiles.
* `SurfaceKnot.TwistSpun.IsSpinProfile.spunKnot`: the surface-knot spun from a profile.
-/

noncomputable section

open Real Set Filter Metric
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace SurfaceKnot.TwistSpun

private abbrev V3 : Type := EuclideanSpace ℝ (Fin 3)
private abbrev V4 : Type := EuclideanSpace ℝ (Fin 4)

private instance finrank_V3 : Fact (Module.finrank ℝ V3 = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- The parametrised arc `γ` over `[0, π]` is ready for twist spinning: it is vertical near its
ends, inside the ball exactly over the middle third and along the axis near the poles. -/
structure IsSpinProfile (γ : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop where
  /-- The arc is smooth. -/
  contDiff : ContDiff ℝ ∞ γ
  /-- The arc is regular. -/
  deriv_ne_zero : ∀ v ∈ Icc 0 π, deriv γ v ≠ 0
  /-- The arc is injective. -/
  injOn : InjOn γ (Icc 0 π)
  /-- Near its ends the arc is vertical, with the height `sin v`. -/
  vertical : ∀ e ∈ ({0, π} : Set ℝ), ∀ᶠ v in 𝓝 e, γ v = !₂[γ e 0, 0, sin v]
  /-- Between its ends the arc is above the plane. -/
  pos : ∀ v ∈ Ioo 0 π, 0 < γ v 2
  /-- The arc is in the ball over the middle third only. -/
  mem_ball_iff : ∀ v ∈ Icc 0 π, γ v ∈ ball twistCentre 1 ↔ v ∈ Ioo (π / 3) (2 * π / 3)
  /-- Near the poles the arc runs along the axis. -/
  axial : ∀ e ∈ ({π / 3, 2 * π / 3} : Set ℝ), ∀ᶠ v in 𝓝 e, γ v 1 = 0 ∧ γ v 2 = 2

/-- The point of four-space at the angle `θ` over the parameter `v` of the profile. -/
def spunPoint (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (θ v : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  spinPoint θ (ballTurn (2 * θ) (γ v))

/-- The spun surface of a profile as a map of the sphere. -/
def spun (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    EuclideanSpace ℝ (Fin 4) :=
  spunPoint γ (Complex.arg ⟨u.1 1, u.1 2⟩) (arccos (-u.1 0))

/-! ### The turn -/

/-- The points of the axis stay. -/
theorem axisRotation_of_axis {φ : ℝ} {p : V3} (h1 : p 1 = 0) (h2 : p 2 = 2) :
    axisRotation φ p = p := by
  ext i
  fin_cases i <;> simp [axisRotation, h1, h2]

/-- The turn of what is in the ball is injective. -/
theorem injective_ballTurn (φ : ℝ) : Function.Injective (ballTurn φ) := fun p q h => by
  unfold ballTurn at h
  split_ifs at h with hp hq hq
  · simpa [axisRotation_neg_cancel] using congrArg (axisRotation (-φ)) h
  · exact absurd (h ▸ (axisRotation_mem_ball _ _).2 hp) hq
  · exact absurd (h.symm ▸ (axisRotation_mem_ball _ _).2 hq) hp
  · exact h

/-- What is above the plane stays there. -/
theorem ballTurn_pos {φ : ℝ} {p : V3} (hp : 0 < p 2) : 0 < ballTurn φ p 2 := by
  unfold ballTurn
  split_ifs with h
  · have h1 := (PiLp.norm_apply_le (axisRotation φ p - twistCentre) 2).trans_lt
      (mem_ball_iff_norm.1 ((axisRotation_mem_ball _ _).2 h))
    simp [twistCentre] at h1
    linarith [(abs_lt.1 h1).1]
  · exact hp

/-- A point of four-space spun about the plane depends on the angle through its sine and
cosine. -/
theorem spunPoint_congr (γ : ℝ → V3) {θ θ' : ℝ} (hc : cos θ = cos θ') (hs : sin θ = sin θ')
    (v : ℝ) : spunPoint γ θ v = spunPoint γ θ' v := by
  have e : axisRotation (2 * θ) = axisRotation (2 * θ') := by
    funext p
    simp only [axisRotation, cos_two_mul, sin_two_mul, hc, hs]
  simp only [spunPoint, ballTurn, spinPoint, hc, hs, e]

/-- The angle of a plane point has the cosine and sine that the point shows. -/
theorem cos_sin_arg {r θ : ℝ} (hr : 0 < r) :
    cos (Complex.arg ⟨r * cos θ, r * sin θ⟩) = cos θ ∧
      sin (Complex.arg ⟨r * cos θ, r * sin θ⟩) = sin θ := by
  set z : ℂ := ⟨r * cos θ, r * sin θ⟩
  have hz : ‖z‖ = r := by
    rw [Complex.norm_def, sqrt_eq_iff_eq_sq (Complex.normSq_nonneg _) hr.le, Complex.normSq_mk]
    linear_combination r ^ 2 * sin_sq_add_cos_sq θ
  have h1 := Complex.norm_mul_cos_arg z
  have h2 := Complex.norm_mul_sin_arg z
  rw [hz] at h1 h2
  exact ⟨mul_left_cancel₀ hr.ne' h1, mul_left_cancel₀ hr.ne' h2⟩

variable {γ : ℝ → EuclideanSpace ℝ (Fin 3)}

/-- Every point of the sphere has polar coordinates. -/
theorem exists_spherePoint (u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ θ, ∃ v ∈ Icc 0 π, spherePoint θ v = u := by
  refine ⟨Complex.arg ⟨u.1 1, u.1 2⟩, arccos (-u.1 0), ⟨arccos_nonneg _, arccos_le_pi _⟩, ?_⟩
  have hn : u.1 0 ^ 2 + u.1 1 ^ 2 + u.1 2 ^ 2 = 1 := by
    have h := mem_sphere_zero_iff_norm.1 u.2
    rw [EuclideanSpace.norm_eq, sqrt_eq_one] at h
    simpa [Fin.sum_univ_three] using h
  have hs : sin (arccos (-u.1 0)) = ‖(⟨u.1 1, u.1 2⟩ : ℂ)‖ := by
    rw [sin_arccos, Complex.norm_def, Complex.normSq_mk]
    congr 1
    linarith
  refine Subtype.ext ?_
  ext i
  fin_cases i
  · simp [spherePoint,
      cos_arccos (x := -u.1 0) (by nlinarith [sq_nonneg (u.1 1)])
        (by nlinarith [sq_nonneg (u.1 1)])]
  · simp [spherePoint, hs]
  · simp [spherePoint, hs]

/-- Near an end the arc is outside the ball. -/
theorem IsSpinProfile.ballTurn_end (h : IsSpinProfile γ) (φ : ℝ) {v : ℝ} (hv : v ∈ Icc 0 π)
    (hv' : v ∉ Ioo (π / 3) (2 * π / 3)) : ballTurn φ (γ v) = γ v :=
  if_neg fun hb => hv' ((h.mem_ball_iff v hv).1 hb)

/-- At an end the arc is on the boundary plane. -/
theorem IsSpinProfile.apply_end (h : IsSpinProfile γ) {e : ℝ} (he : e ∈ ({0, π} : Set ℝ)) :
    γ e = !₂[γ e 0, 0, 0] ∧ ∀ φ, ballTurn φ (γ e) = γ e := by
  refine ⟨?_, fun φ => ?_⟩
  · have := (h.vertical e he).self_of_nhds
    rcases he with rfl | rfl
    · simpa using this
    · simpa using this
  · have hp := pi_pos
    rcases he with rfl | rfl <;>
      exact h.ballTurn_end φ (by constructor <;> linarith) fun h => by linarith [h.1, h.2]

/-- The spun surface in polar coordinates. -/
theorem IsSpinProfile.spun_spherePoint (h : IsSpinProfile γ) (θ : ℝ) {v : ℝ} (hv : v ∈ Icc 0 π) :
    spun γ (spherePoint θ v) = spunPoint γ θ v := by
  have e : spun γ (spherePoint θ v) =
      spunPoint γ (Complex.arg ⟨sin v * cos θ, sin v * sin θ⟩) v := by
    simp [spun, spherePoint, arccos_cos hv.1 hv.2]
  rw [e]
  rcases eq_or_ne v 0 with rfl | h0
  · obtain ⟨h1, h2⟩ := h.apply_end (e := 0) (by simp)
    simp only [spunPoint, h2]
    rw [h1]
    simp [spinPoint]
  rcases eq_or_ne v π with rfl | h1
  · obtain ⟨h1, h2⟩ := h.apply_end (e := π) (by simp)
    simp only [spunPoint, h2]
    rw [h1]
    simp [spinPoint]
  obtain ⟨hc, hs⟩ := cos_sin_arg (θ := θ)
    (sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne hv.1 h0.symm) (lt_of_le_of_ne hv.2 h1))
  exact spunPoint_congr γ hc hs v

/-- The range of the spun surface. -/
theorem IsSpinProfile.range_spun (h : IsSpinProfile γ) :
    range (spun γ) = (fun q : ℝ × ℝ => spunPoint γ q.1 q.2) '' (univ ×ˢ Icc 0 π) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨u, rfl⟩
    obtain ⟨θ, v, hv, rfl⟩ := exists_spherePoint u
    exact ⟨(θ, v), ⟨mem_univ _, hv⟩, (h.spun_spherePoint θ hv).symm⟩
  · rintro _ ⟨⟨θ, v⟩, ⟨-, hv⟩, rfl⟩
    exact ⟨_, h.spun_spherePoint θ hv⟩

/-- Near a parameter the turn of the arc is the rotation or leaves the arc fixed. -/
theorem IsSpinProfile.eventually_ballTurn (h : IsSpinProfile γ) {v : ℝ} (hv : v ∈ Ioo 0 π) :
    (∀ᶠ x in 𝓝 v, ∀ φ, ballTurn φ (γ x) = axisRotation φ (γ x)) ∨
      ∀ᶠ x in 𝓝 v, ∀ φ, ballTurn φ (γ x) = γ x := by
  by_cases hin : v ∈ Ioo (π / 3) (2 * π / 3)
  · refine Or.inl ?_
    filter_upwards [isOpen_Ioo.mem_nhds hin] with x hx φ
    exact if_pos ((h.mem_ball_iff x ⟨by linarith [hx.1, pi_pos], by linarith [hx.2, pi_pos]⟩).2 hx)
  refine Or.inr ?_
  by_cases he : v ∈ ({π / 3, 2 * π / 3} : Set ℝ)
  · filter_upwards [h.axial v he] with x hx φ
    unfold ballTurn
    split_ifs
    exacts [axisRotation_of_axis hx.1 hx.2, rfl]
  · have hv' : v < π / 3 ∨ 2 * π / 3 < v := by
      simp only [mem_insert_iff, mem_singleton_iff, not_or] at he
      by_contra hc
      push Not at hc
      exact hin ⟨hc.1.lt_of_ne (Ne.symm he.1), hc.2.lt_of_ne he.2⟩
    have hout : ∀ᶠ x in 𝓝 v, x ∉ Ioo (π / 3) (2 * π / 3) := by
      rcases hv' with hv' | hv'
      · exact (eventually_lt_nhds hv').mono fun x hx h => lt_asymm hx h.1
      · exact (eventually_gt_nhds hv').mono fun x hx h => lt_asymm hx h.2
    filter_upwards [hout, isOpen_Ioo.mem_nhds hv] with x hx hx' φ
    exact h.ballTurn_end φ (Ioo_subset_Icc_self hx') hx

/-- The spun point depends smoothly on the two parameters. -/
theorem IsSpinProfile.contDiffAt_spunPoint (h : IsSpinProfile γ) {q : ℝ × ℝ}
    (hq : q.2 ∈ Ioo 0 π) : ContDiffAt ℝ ∞ (fun p => spunPoint γ p.1 p.2) q := by
  have hg := contDiff_euclidean.1 (h.contDiff.comp (contDiff_snd (E := ℝ) (F := ℝ)))
  have hg0 : ContDiff ℝ ∞ fun p : ℝ × ℝ => γ p.2 0 := hg 0
  have hg1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => γ p.2 1 := hg 1
  have hg2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => γ p.2 2 := hg 2
  have ht : Tendsto (fun p : ℝ × ℝ => p.2) (𝓝 q) (𝓝 q.2) := continuous_snd.tendsto q
  rcases h.eventually_ballTurn hq with he | he
  · refine ContDiffAt.congr_of_eventuallyEq
      (f := fun p : ℝ × ℝ => spinPoint p.1 (axisRotation (2 * p.1) (γ p.2))) ?_ ?_
    · refine ((contDiff_euclidean (𝕜 := ℝ)).2 fun i => ?_).contDiffAt
      fin_cases i <;> simp [spinPoint, axisRotation] <;> fun_prop
    · filter_upwards [ht.eventually he] with p hp using by rw [spunPoint, hp]
  · refine ContDiffAt.congr_of_eventuallyEq (f := fun p : ℝ × ℝ => spinPoint p.1 (γ p.2)) ?_ ?_
    · refine ((contDiff_euclidean (𝕜 := ℝ)).2 fun i => ?_).contDiffAt
      fin_cases i <;> simp [spinPoint] <;> fun_prop
    · filter_upwards [ht.eventually he] with p hp using by rw [spunPoint, hp]

/-- Near a point with polar angle between `0` and `π` the polar coordinates are smooth
functions. -/
theorem exists_polarSection (θ : ℝ) {v : ℝ} (hv : v ∈ Ioo 0 π) :
    ∃ Ψ : sphere (0 : V3) 1 → ℝ × ℝ,
      ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ × ℝ) ∞ Ψ (spherePoint θ v) ∧ Ψ (spherePoint θ v) = (θ, v) ∧
      ∀ᶠ u in 𝓝 (spherePoint θ v), (Ψ u).2 ∈ Ioo 0 π ∧ spherePoint (Ψ u).1 (Ψ u).2 = u := by
  set a : V3 → ℝ := fun x => x 1 * cos θ + x 2 * sin θ with ha
  set b : V3 → ℝ := fun x => -(x 1 * sin θ) + x 2 * cos θ with hb
  set w : V3 → ℂ := fun x => (a x : ℂ) + (b x : ℂ) * Complex.I with hw
  set F : V3 → ℝ × ℝ := fun x => (θ + (Complex.log (w x)).im, arccos (-x 0)) with hF
  set x₀ : V3 := (spherePoint θ v : V3) with hx₀
  have hs := sin_pos_of_pos_of_lt_pi hv.1 hv.2
  have hw0 : w x₀ = (sin v : ℂ) := by
    apply Complex.ext <;> simp [hw, ha, hb, hx₀, spherePoint, -Complex.ofReal_sin,
      -Complex.ofReal_cos]
    · linear_combination sin v * sin_sq_add_cos_sq θ
    · ring
  have hc : -x₀ 0 = cos v := by simp [hx₀, spherePoint]
  have hc1 : cos v < 1 := by
    simpa using cos_lt_cos_of_nonneg_of_le_pi le_rfl hv.2.le hv.1
  have hc2 : -1 < cos v := by
    simpa using cos_lt_cos_of_nonneg_of_le_pi hv.1.le le_rfl hv.2
  have hFs : ContDiffAt ℝ ∞ F x₀ := by
    have hcoord : ∀ i, ContDiff ℝ ∞ fun x : V3 => x i :=
      fun i => (contDiff_euclidean.1 contDiff_id) i
    have hwd : ContDiff ℝ ∞ w := by
      have hac : ContDiff ℝ ∞ a :=
        ((hcoord 1).mul contDiff_const).add ((hcoord 2).mul contDiff_const)
      have hbc : ContDiff ℝ ∞ b :=
        ((hcoord 1).mul contDiff_const).neg.add ((hcoord 2).mul contDiff_const)
      exact (Complex.ofRealCLM.contDiff.comp hac).add
        ((Complex.ofRealCLM.contDiff.comp hbc).mul contDiff_const)
    have hl : ContDiffAt ℝ ∞ Complex.log (w x₀) :=
      (Complex.contDiffAt_log
        (by rw [hw0]; exact Complex.ofReal_mem_slitPlane.2 hs)).restrict_scalars ℝ
    refine (contDiffAt_const.add
      (Complex.imCLM.contDiff.contDiffAt.comp x₀ (hl.comp x₀ hwd.contDiffAt))).prodMk ?_
    refine (contDiffAt_arccos ?_ ?_).comp x₀ (hcoord 0).neg.contDiffAt <;> rw [hc] <;> linarith
  refine ⟨fun u => F u, ContMDiffAt.comp (f := ((↑) : sphere (0 : V3) 1 → V3)) (spherePoint θ v)
    hFs.contMDiffAt (contMDiff_coe_sphere _), ?_, ?_⟩
  · simp only [hF, ← hx₀, hw0, hc]
    rw [Complex.log_im, Complex.arg_ofReal_of_nonneg hs.le, add_zero,
      arccos_cos hv.1.le hv.2.le]
  · have h0 : ∀ᶠ u : sphere (0 : V3) 1 in 𝓝 (spherePoint θ v), -1 < -u.1 0 ∧ -u.1 0 < 1 := by
      have : Continuous fun u : sphere (0 : V3) 1 => -u.1 0 :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp continuous_subtype_val).neg
      exact (this.tendsto _).eventually (Ioo_mem_nhds (hc.symm ▸ hc2) (hc.symm ▸ hc1))
    filter_upwards [h0] with u hu
    have hn : u.1 0 ^ 2 + u.1 1 ^ 2 + u.1 2 ^ 2 = 1 := by
      have h := mem_sphere_zero_iff_norm.1 u.2
      rw [EuclideanSpace.norm_eq, sqrt_eq_one] at h
      simpa [Fin.sum_univ_three] using h
    have hsin : sin (arccos (-u.1 0)) = ‖w u.1‖ := by
      rw [sin_arccos, hw, Complex.norm_add_mul_I]
      congr 1
      simp only [ha, hb]
      linear_combination (-1 : ℝ) * hn - (u.1 1 ^ 2 + u.1 2 ^ 2) * sin_sq_add_cos_sq θ
    refine ⟨⟨arccos_pos.2 hu.2, arccos_lt_pi.2 hu.1⟩, Subtype.ext ?_⟩
    have h1 := Complex.norm_mul_cos_arg (w u.1)
    have h2 := Complex.norm_mul_sin_arg (w u.1)
    rw [← hsin] at h1 h2
    simp [hw, ha, hb, -Complex.ofReal_sin, -Complex.ofReal_cos] at h1 h2
    ext i
    fin_cases i
    · simp [spherePoint, hF, cos_arccos hu.1.le hu.2.le]
    · simp [spherePoint, hF, Complex.log_im, cos_add, hw, ha, hb, -Complex.ofReal_sin,
        -Complex.ofReal_cos]
      linear_combination cos θ * h1 - sin θ * h2 + u.1 1 * sin_sq_add_cos_sq θ
    · simp [spherePoint, hF, Complex.log_im, sin_add, hw, ha, hb, -Complex.ofReal_sin,
        -Complex.ofReal_cos]
      linear_combination sin θ * h1 + cos θ * h2 + u.1 2 * sin_sq_add_cos_sq θ

/-- The spun surface near a point away from the poles is the spun point of the coordinates. -/
theorem IsSpinProfile.eventually_spun_eq (h : IsSpinProfile γ) {θ v : ℝ}
    {Ψ : sphere (0 : V3) 1 → ℝ × ℝ}
    (hΨ : ∀ᶠ u in 𝓝 (spherePoint θ v), (Ψ u).2 ∈ Ioo 0 π ∧ spherePoint (Ψ u).1 (Ψ u).2 = u) :
    spun γ =ᶠ[𝓝 (spherePoint θ v)] fun u => spunPoint γ (Ψ u).1 (Ψ u).2 :=
  hΨ.mono fun u hu => by
    have := h.spun_spherePoint (Ψ u).1 (Ioo_subset_Icc_self hu.1)
    rwa [hu.2] at this

/-- The differential of the spun surface away from the poles, in polar coordinates. -/
theorem IsSpinProfile.exists_mfderiv_spun_eq (h : IsSpinProfile γ) (θ : ℝ) {v : ℝ}
    (hv : v ∈ Ioo 0 π) (w : TangentSpace (𝓡 2) (spherePoint θ v)) :
    ∃ x : ℝ × ℝ, (x = 0 → w = 0) ∧
      (mfderiv (𝓡 2) (𝓡 4) (spun γ) (spherePoint θ v) w : V4) =
        x.1 • deriv (fun a => spunPoint γ a v) θ + x.2 • deriv (fun b => spunPoint γ θ b) v := by
  obtain ⟨Ψ, hΨs, hΨ0, hΨ⟩ := exists_polarSection θ hv
  set G : ℝ × ℝ → V4 := fun p => spunPoint γ p.1 p.2 with hG
  have hGd : DifferentiableAt ℝ G (θ, v) :=
    (h.contDiffAt_spunPoint (q := (θ, v)) hv).differentiableAt (by simp)
  set P : ℝ × ℝ → sphere (0 : V3) 1 := fun p => spherePoint p.1 p.2
  have hP : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ P := by
    have hf : ContDiff ℝ ∞ fun p : ℝ × ℝ => (P p : V3) := by
      refine (contDiff_euclidean (𝕜 := ℝ)).2 fun i => ?_
      fin_cases i <;> simp [P, spherePoint] <;> fun_prop
    exact hf.contMDiff.codRestrict_sphere (n := 2) fun p => (P p).2
  have hΨd := hΨs.mdifferentiableAt (by simp)
  set x : ℝ × ℝ := mfderiv (𝓡 2) 𝓘(ℝ, ℝ × ℝ) Ψ (spherePoint θ v) w with hx
  refine ⟨x, fun hx0 => ?_, ?_⟩
  · have hid : mfderiv (𝓡 2) (𝓡 2) (P ∘ Ψ) (spherePoint θ v) =
        mfderiv (𝓡 2) (𝓡 2) id (spherePoint θ v) :=
      Filter.EventuallyEq.mfderiv_eq (hΨ.mono fun u hu => hu.2)
    rw [mfderiv_comp _ ((hP _).mdifferentiableAt (by simp)) hΨd, mfderiv_id] at hid
    have hw := DFunLike.congr_fun hid w
    refine hw.symm.trans ?_
    show mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) P (Ψ (spherePoint θ v)) x = 0
    rw [hx0]
    exact map_zero _
  · have hsp : mfderiv (𝓡 2) (𝓡 4) (spun γ) (spherePoint θ v) =
        mfderiv (𝓡 2) (𝓡 4) (G ∘ Ψ) (spherePoint θ v) :=
      Filter.EventuallyEq.mfderiv_eq (h.eventually_spun_eq hΨ)
    rw [hsp, mfderiv_comp _ (hΨ0.symm ▸ hGd.mdifferentiableAt) hΨd]
    show mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 4) G (Ψ (spherePoint θ v)) x = _
    rw [hΨ0, mfderiv_eq_fderiv]
    have h1 : HasDerivAt (fun a => spunPoint γ a v) (fderiv ℝ G (θ, v) (1, 0)) θ :=
      hGd.hasFDerivAt.comp_hasDerivAt (f := fun a : ℝ => (a, v)) θ
        ((hasDerivAt_id' θ).prodMk (hasDerivAt_const θ v))
    have h2 : HasDerivAt (fun b => spunPoint γ θ b) (fderiv ℝ G (θ, v) (0, 1)) v :=
      hGd.hasFDerivAt.comp_hasDerivAt (f := fun b : ℝ => (θ, b)) v
        ((hasDerivAt_const v θ).prodMk (hasDerivAt_id' v))
    rw [h1.deriv, h2.deriv, ← map_smul, ← map_smul, ← map_add]
    refine congrArg (fderiv ℝ G (θ, v)) ?_
    simp

/-- Away from the poles a linear map is injective on the tangent plane of the spun surface when
it separates the velocities along the two coordinates. -/
theorem IsSpinProfile.injective_comp_mfderiv_spun (h : IsSpinProfile γ) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : EuclideanSpace ℝ (Fin 4) →L[ℝ] F) {θ v : ℝ}
    (hv : v ∈ Ioo 0 π)
    (hL : LinearIndependent ℝ ![L (deriv (fun a => spunPoint γ a v) θ),
      L (deriv (fun b => spunPoint γ θ b) v)]) :
    Function.Injective fun w => L (mfderiv (𝓡 2) (𝓡 4) (spun γ) (spherePoint θ v) w) := by
  set T : TangentSpace (𝓡 2) (spherePoint θ v) →L[ℝ] F :=
    L.comp (mfderiv (𝓡 2) (𝓡 4) (spun γ) (spherePoint θ v))
  suffices Function.Injective T from this
  refine (injective_iff_map_eq_zero T).2 fun w hw => ?_
  obtain ⟨x, hx, he⟩ := h.exists_mfderiv_spun_eq θ hv w
  refine hx ?_
  have h0 : x.1 • L (deriv (fun a => spunPoint γ a v) θ) +
      x.2 • L (deriv (fun b => spunPoint γ θ b) v) = 0 := by
    rw [← map_smul, ← map_smul, ← map_add, ← he]
    exact hw
  obtain ⟨e1, e2⟩ := LinearIndependent.pair_iff.1 hL _ _ h0
  exact Prod.ext e1 e2

/-- The linear part of the spun surface at a pole. -/
def poleMap : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => !₂[0, 0, z 1, z 2]
      map_add' := fun p q => by ext i; fin_cases i <;> simp
      map_smul' := fun c p => by ext i; fin_cases i <;> simp }

/-- Near a pole the spun surface is affine. -/
theorem IsSpinProfile.eventually_spun_pole (h : IsSpinProfile γ) {θ e : ℝ}
    (he : e ∈ ({0, π} : Set ℝ)) :
    spun γ =ᶠ[𝓝 (spherePoint θ e)]
      fun u => EuclideanSpace.single 0 (γ e 0) + poleMap u.1 := by
  have heI : e ∈ Icc 0 π := by rcases he with rfl | rfl <;> simp [pi_pos.le]
  have hout : ∀ᶠ x in 𝓝 e, x ∉ Ioo (π / 3) (2 * π / 3) := by
    have hp := pi_pos
    rcases he with rfl | rfl
    · exact (eventually_lt_nhds (by linarith : (0 : ℝ) < π / 3)).mono fun x hx h => lt_asymm hx h.1
    · exact (eventually_gt_nhds (by linarith : 2 * π / 3 < π)).mono fun x hx h => lt_asymm hx h.2
  have ht : Tendsto (fun u : sphere (0 : V3) 1 => arccos (-u.1 0)) (𝓝 (spherePoint θ e)) (𝓝 e) := by
    have hc : Continuous fun u : sphere (0 : V3) 1 => arccos (-u.1 0) := continuous_arccos.comp
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp continuous_subtype_val).neg
    have := hc.tendsto (spherePoint θ e)
    simpa [spherePoint, arccos_cos heI.1 heI.2] using this
  filter_upwards [ht.eventually ((h.vertical e he).and hout)] with u hu
  obtain ⟨θ', x, hx, rfl⟩ := exists_spherePoint u
  have hex : arccos (-(spherePoint θ' x : V3) 0) = x := by
    simp [spherePoint, arccos_cos hx.1 hx.2]
  rw [hex] at hu
  rw [h.spun_spherePoint θ' hx, spunPoint, h.ballTurn_end _ hx hu.2, hu.1]
  ext i
  fin_cases i <;> simp [spinPoint, poleMap, spherePoint, mul_comm]

/-- At a pole a linear map is injective on the tangent plane of the spun surface when it is so on
the plane that is turned. -/
theorem IsSpinProfile.injective_comp_mfderiv_spun_pole (h : IsSpinProfile γ) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : EuclideanSpace ℝ (Fin 4) →L[ℝ] F) {θ v : ℝ}
    (hv : v ∈ ({0, π} : Set ℝ))
    (hL : LinearIndependent ℝ ![L (EuclideanSpace.single 2 1), L (EuclideanSpace.single 3 1)]) :
    Function.Injective fun w => L (mfderiv (𝓡 2) (𝓡 4) (spun γ) (spherePoint θ v) w) := by
  set T : TangentSpace (𝓡 2) (spherePoint θ v) →L[ℝ] F :=
    L.comp (mfderiv (𝓡 2) (𝓡 4) (spun γ) (spherePoint θ v))
  suffices Function.Injective T from this
  refine (injective_iff_map_eq_zero T).2 fun w hw => ?_
  set G : V3 → V4 := fun x => EuclideanSpace.single 0 (γ v 0) + poleMap x
  have hG : ∀ x, HasFDerivAt G poleMap x := fun x => poleMap.hasFDerivAt.const_add _
  set z : V3 := mvfderiv (𝓡 2) ((↑) : sphere (0 : V3) 1 → V3) (spherePoint θ v) w with hz
  have hsp : mfderiv (𝓡 2) (𝓡 4) (spun γ) (spherePoint θ v) w = poleMap z := by
    rw [Filter.EventuallyEq.mfderiv_eq (show spun γ =ᶠ[𝓝 (spherePoint θ v)]
      G ∘ ((↑) : sphere (0 : V3) 1 → V3) from h.eventually_spun_pole hv),
      mfderiv_comp (spherePoint θ v) (hG _).differentiableAt.mdifferentiableAt
        ((contMDiff_coe_sphere (m := ∞) _).mdifferentiableAt (by simp))]
    show mfderiv 𝓘(ℝ, V3) (𝓡 4) G _ z = poleMap z
    rw [mfderiv_eq_fderiv, (hG _).fderiv]
    rfl
  have horth : ⟪(spherePoint θ v : V3), z⟫ = 0 := by
    refine Submodule.mem_orthogonal_singleton_iff_inner_right.1 ?_
    exact (range_mvfderiv_subtypeVal (n := 2) (spherePoint θ v)).le ⟨w, rfl⟩
  have h0 : z 1 • L (EuclideanSpace.single 2 1) + z 2 • L (EuclideanSpace.single 3 1) = 0 := by
    rw [← map_smul, ← map_smul, ← map_add,
      show (z 1 • EuclideanSpace.single 2 1 + z 2 • EuclideanSpace.single 3 1 : V4) = poleMap z by
        ext i; fin_cases i <;> simp [poleMap], ← hsp]
    exact hw
  obtain ⟨e1, e2⟩ := LinearIndependent.pair_iff.1 hL _ _ h0
  have hz0 : z = 0 := by
    have e0 : z 0 = 0 := by
      rcases hv with rfl | rfl <;>
        simpa [spherePoint, PiLp.inner_apply, Fin.sum_univ_three] using horth
    ext i
    fin_cases i
    exacts [e0, e1, e2]
  refine injective_mvfderiv_subtypeVal_sphere (spherePoint θ v) ?_
  rw [map_zero]
  exact hz0

/-- The velocities along the two coordinates are independent. -/
theorem IsSpinProfile.linearIndependent_deriv (h : IsSpinProfile γ) (θ : ℝ) {v : ℝ}
    (hv : v ∈ Ioo 0 π) : LinearIndependent ℝ
      ![deriv (fun a => spunPoint γ a v) θ, deriv (fun b => spunPoint γ θ b) v] := by
  set G : ℝ × ℝ → V4 := fun p => spunPoint γ p.1 p.2
  have hGd : DifferentiableAt ℝ G (θ, v) :=
    (h.contDiffAt_spunPoint (q := (θ, v)) hv).differentiableAt (by simp)
  have hA : DifferentiableAt ℝ (fun a => spunPoint γ a v) θ :=
    hGd.comp (f := fun a : ℝ => (a, v)) θ (differentiableAt_id.prodMk (differentiableAt_const v))
  have hB : DifferentiableAt ℝ (fun b => spunPoint γ θ b) v :=
    hGd.comp (f := fun b : ℝ => (θ, b)) v ((differentiableAt_const θ).prodMk differentiableAt_id)
  set p : ℝ → ℝ → V3 := fun a b => ballTurn (2 * a) (γ b)
  have hcoord : ∀ i, ∀ f : ℝ → V4, ∀ t, DifferentiableAt ℝ f t →
      HasDerivAt (fun s => f s i) (deriv f t i) t := fun i f t hf =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hf.hasDerivAt
  -- the height above the plane
  have hA2 := hcoord 2 _ θ hA
  have hA3 := hcoord 3 _ θ hA
  have hB0 := hcoord 0 _ v hB
  have hB1 := hcoord 1 _ v hB
  have hB2 := hcoord 2 _ v hB
  have hB3 := hcoord 3 _ v hB
  generalize hAdef : deriv (fun a => spunPoint γ a v) θ = A at hA2 hA3
  generalize hBdef : deriv (fun b => spunPoint γ θ b) v = B at hB0 hB1 hB2 hB3
  simp only [spunPoint, spinPoint, Matrix.cons_val] at hA2 hA3 hB0 hB1 hB2 hB3
  have keyA : -sin θ * A 2 + cos θ * A 3 = p θ v 2 := by
    have hh := (hA3.mul (hasDerivAt_cos θ)).sub (hA2.mul (hasDerivAt_sin θ))
    have he : (fun s => sin s * p s v 2 * cos s) - (fun s => cos s * p s v 2 * sin s) =
        fun _ => 0 := by
      funext s; simp only [Pi.sub_apply]; ring
    have := hh.unique (he ▸ hasDerivAt_const θ (0 : ℝ))
    linear_combination this + p θ v 2 * sin_sq_add_cos_sq θ
  have keyB : -sin θ * B 2 + cos θ * B 3 = 0 := by
    have hh := (hB3.const_mul (cos θ)).sub (hB2.const_mul (sin θ))
    have he : (fun s => cos θ * (sin θ * p θ s 2)) - (fun s => sin θ * (cos θ * p θ s 2)) =
        fun _ => 0 := by
      funext s; simp only [Pi.sub_apply]; ring
    have := hh.unique (he ▸ hasDerivAt_const v (0 : ℝ))
    linarith
  refine LinearIndependent.pair_iff.2 fun a b hab => ?_
  have e := fun i => congrArg (fun q : V4 => q i) hab
  have e0 := e 0; have e1 := e 1; have e2 := e 2; have e3 := e 3
  simp at e0 e1 e2 e3
  have ha : a = 0 := by
    have hp : 0 < p θ v 2 := ballTurn_pos (h.pos v hv)
    have : a * p θ v 2 = 0 := by
      rw [← keyA]
      linear_combination -sin θ * e2 + cos θ * e3 - b * keyB
    exact (mul_eq_zero.1 this).resolve_right hp.ne'
  refine ⟨ha, ?_⟩
  by_contra hb
  simp [ha, hb] at e0 e1 e2 e3
  -- the velocity of the turned arc vanishes
  have h2' : HasDerivAt (fun s => p θ s 2) 0 v := by
    have hh := (hB2.const_mul (cos θ)).add (hB3.const_mul (sin θ))
    rw [e2, e3, mul_zero, mul_zero, add_zero] at hh
    refine hh.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    simp only [Pi.add_apply]
    linear_combination (-(p θ s 2)) * sin_sq_add_cos_sq θ
  rw [e0] at hB0
  rw [e1] at hB1
  have hp0 : HasDerivAt (fun s => p θ s) 0 v := by
    have hpi : HasDerivAt (fun s => ![p θ s 0, p θ s 1, p θ s 2]) ![0, 0, 0] v :=
      hasDerivAt_pi.2 fun i => by fin_cases i; exacts [hB0, hB1, h2']
    have h' := (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.hasFDerivAt.comp_hasDerivAt
      v hpi
    refine (h'.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)).congr_deriv ?_
    · ext i; fin_cases i <;> simp
    · ext i; fin_cases i <;> simp
  refine h.deriv_ne_zero v (Ioo_subset_Icc_self hv) ?_
  rcases h.eventually_ballTurn hv with he | he
  · have hR : Differentiable ℝ (axisRotation (-(2 * θ))) := by
      have : ContDiff ℝ ∞ (axisRotation (-(2 * θ))) := by
        refine (contDiff_euclidean (𝕜 := ℝ)).2 fun i => ?_
        fin_cases i <;> simp [axisRotation] <;> fun_prop
      exact this.differentiable (by simp)
    have hc := (hR (p θ v)).hasFDerivAt.comp_hasDerivAt v hp0
    rw [map_zero] at hc
    exact (hc.congr_of_eventuallyEq (he.mono fun x hx => by
      simp [p, hx, axisRotation_neg_cancel])).deriv
  · exact (hp0.congr_of_eventuallyEq (he.mono fun x hx => (hx _).symm)).deriv

/-- The spun surface is smooth. -/
theorem IsSpinProfile.contMDiff_spun (h : IsSpinProfile γ) :
    ContMDiff (𝓡 2) (𝓡 4) ∞ (spun γ) := fun u => by
  obtain ⟨θ, v, hv, rfl⟩ := exists_spherePoint u
  by_cases he : v ∈ ({0, π} : Set ℝ)
  · refine ContMDiffAt.congr_of_eventuallyEq ?_ (h.eventually_spun_pole he)
    exact ((contDiff_const.add poleMap.contDiff).contMDiff.contMDiffAt).comp _
      (contMDiff_coe_sphere _)
  · simp only [mem_insert_iff, mem_singleton_iff, not_or] at he
    have hv' : v ∈ Ioo 0 π := ⟨hv.1.lt_of_ne (Ne.symm he.1), hv.2.lt_of_ne he.2⟩
    obtain ⟨Ψ, hΨs, hΨ0, hΨ⟩ := exists_polarSection θ hv'
    refine ContMDiffAt.congr_of_eventuallyEq ?_ (h.eventually_spun_eq hΨ)
    exact ((hΨ0.symm ▸ h.contDiffAt_spunPoint (q := (θ, v)) hv').contMDiffAt).comp _ hΨs

/-- The spun surface is injective. -/
theorem IsSpinProfile.injective_spun (h : IsSpinProfile γ) : Function.Injective (spun γ) := by
  intro u u' e
  obtain ⟨θ, v, hv, rfl⟩ := exists_spherePoint u
  obtain ⟨θ', v', hv', rfl⟩ := exists_spherePoint u'
  rw [h.spun_spherePoint θ hv, h.spun_spherePoint θ' hv'] at e
  set p := ballTurn (2 * θ) (γ v) with hp
  set p' := ballTurn (2 * θ') (γ v') with hp'
  have e0 := congrArg (fun q : V4 => q 0) e
  have e1 := congrArg (fun q : V4 => q 1) e
  have e2 := congrArg (fun q : V4 => q 2) e
  have e3 := congrArg (fun q : V4 => q 3) e
  simp [spunPoint, spinPoint, ← hp, ← hp'] at e0 e1 e2 e3
  have hnn : ∀ {φ x : ℝ}, x ∈ Icc 0 π →
      0 ≤ ballTurn φ (γ x) 2 ∧ (ballTurn φ (γ x) 2 = 0 → x = 0 ∨ x = π) := fun {φ x} hx => by
    rcases eq_or_ne x 0 with rfl | h0
    · obtain ⟨h1, h2⟩ := h.apply_end (e := 0) (by simp)
      rw [h2, h1]; simp
    rcases eq_or_ne x π with rfl | hπ
    · obtain ⟨h1, h2⟩ := h.apply_end (e := π) (by simp)
      rw [h2, h1]; simp
    have := ballTurn_pos (φ := φ) (h.pos x ⟨hx.1.lt_of_ne h0.symm, hx.2.lt_of_ne hπ⟩)
    exact ⟨this.le, fun h0 => absurd h0 this.ne'⟩
  have hz : p 2 = p' 2 := by
    have := hnn (φ := 2 * θ) hv
    have := hnn (φ := 2 * θ') hv'
    refine (sq_eq_sq₀ (hnn hv).1 (hnn hv').1).1 ?_
    linear_combination (cos θ * p 2 + cos θ' * p' 2) * e2 + (sin θ * p 2 + sin θ' * p' 2) * e3 -
      p 2 ^ 2 * sin_sq_add_cos_sq θ + p' 2 ^ 2 * sin_sq_add_cos_sq θ'
  rcases eq_or_ne (p 2) 0 with h0 | h0
  · have hvE : v = 0 ∨ v = π := (hnn hv).2 h0
    have hvE' : v' = 0 ∨ v' = π := (hnn hv').2 (hz ▸ h0)
    obtain ⟨h1, h2⟩ := h.apply_end (e := v) (by simpa using hvE)
    obtain ⟨h1', h2'⟩ := h.apply_end (e := v') (by simpa using hvE')
    obtain rfl : v = v' := h.injOn hv hv' (by
      rw [h1, h1']
      simp [hp, hp', h2, h2'] at e0
      rw [e0])
    refine Subtype.ext ?_
    ext i
    rcases hvE with rfl | rfl <;> fin_cases i <;> simp [spherePoint]
  · rw [← hz] at e2 e3
    have hc : cos θ = cos θ' := mul_right_cancel₀ h0 e2
    have hs : sin θ = sin θ' := mul_right_cancel₀ h0 e3
    have hrot : axisRotation (2 * θ) = axisRotation (2 * θ') := by
      funext q; simp only [axisRotation, cos_two_mul, sin_two_mul, hc, hs]
    have hpe : p = p' := by ext i; fin_cases i; exacts [e0, e1, hz]
    obtain rfl : v = v' := by
      refine h.injOn hv hv' (injective_ballTurn (2 * θ) ?_)
      rw [← hp, hpe, hp']
      simp only [ballTurn, hrot]
    exact Subtype.ext (by simp [spherePoint, hc, hs])

/-- The surface-knot spun from a profile, with a given orientation of the sphere. -/
def IsSpinProfile.spunKnot (h : IsSpinProfile γ)
    (o : Manifold.Orientation (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    SurfaceKnot (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) where
  orientation := o
  toFun := spun γ
  contMDiff := h.contMDiff_spun
  injective := h.injective_spun
  mfderiv_injective u := by
    obtain ⟨θ, v, hv, rfl⟩ := exists_spherePoint u
    by_cases he : v ∈ ({0, π} : Set ℝ)
    · refine h.injective_comp_mfderiv_spun_pole (ContinuousLinearMap.id ℝ V4) he ?_
      refine LinearIndependent.pair_iff.2 fun a b hab => ⟨?_, ?_⟩
      · simpa using congrArg (fun q : V4 => q 2) hab
      · simpa using congrArg (fun q : V4 => q 3) hab
    · simp only [mem_insert_iff, mem_singleton_iff, not_or] at he
      have hv' : v ∈ Ioo 0 π := ⟨hv.1.lt_of_ne (Ne.symm he.1), hv.2.lt_of_ne he.2⟩
      exact h.injective_comp_mfderiv_spun (ContinuousLinearMap.id ℝ V4) hv'
        (h.linearIndependent_deriv θ hv')

end SurfaceKnot.TwistSpun
