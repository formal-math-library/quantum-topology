/-
Motions of the plane which end in the turns of a standard sphere with holes.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.PlanarMotion
import Canon.Lemmas.Surface.HalfTwistModel
import Canon.Manifold.Models.ClosedBallHalfTwist

/-!
# Smoothed turns of the plane

The turns of a standard sphere with holes fall linearly in the radius.  A segment of profiles
joins each to a smooth one with the same rigid disc and the same support; with the smooth profile
and the angle scaled by a time the turn of a hole and the half twist of two neighbours become
motions of the plane.

## Main definitions and results

* `FarTopology.ConformalBlocks.Skein.turnProfile r s l`: the profiles.
* `FarTopology.ConformalBlocks.Skein.modelTurn c l τ`,
  `FarTopology.ConformalBlocks.Skein.modelHalfTwist c l τ`: the turns, with their values near
  the holes, far out and at the linear profile.
* `FarTopology.ConformalBlocks.Skein.exists_modelHomotopy`: families of the plane fixed far out
  as homotopies of a model of the sphere.
-/

open Set Filter Function Metric
open Surface.DiscHalfTwist (turn)
open FarTopology.ConformalBlocks.PlanarMotion
open scoped ContDiff Topology

noncomputable section

namespace FarTopology.ConformalBlocks.Skein

/-- The segment from the linear profile to a smooth one, both `1` up to the radius `r` and `0`
from the radius `s` on. -/
def turnProfile (r s l x : ℝ) : ℝ :=
  (1 - l) * Surface.Planar.profile r s x +
    l * Real.smoothTransition ((s ^ 2 - x ^ 2) / (s ^ 2 - r ^ 2))

variable {r s : ℝ}

/-- The profiles are `1` inside. -/
theorem turnProfile_of_le (hr : 0 ≤ r) (hrs : r < s) (l : ℝ) {x : ℝ} (hx : 0 ≤ x) (h : x ≤ r) :
    turnProfile r s l x = 1 := by
  rw [turnProfile, Surface.Planar.profile_eq_one hrs h, Real.smoothTransition.one_of_one_le]
  · ring
  · rw [le_div_iff₀ (by nlinarith)]
    nlinarith

/-- The profiles vanish outside. -/
theorem turnProfile_of_ge (hr : 0 ≤ r) (hrs : r < s) (l : ℝ) {x : ℝ} (h : s ≤ x) :
    turnProfile r s l x = 0 := by
  rw [turnProfile, Surface.Planar.profile_eq_zero hrs h, Real.smoothTransition.zero_of_nonpos]
  · ring
  · exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by nlinarith)

/-- Inside, a turn is rigid. -/
theorem turn_turnProfile_of_le (hr : 0 ≤ r) (hrs : r < s) (c : ℂ) (l a : ℝ) {z : ℂ}
    (h : ‖z - c‖ ≤ r) :
    turn c (turnProfile r s l) a z = c + (z - c) * Complex.exp ((a : ℂ) * Complex.I) := by
  rw [turn, turnProfile_of_le hr hrs l (norm_nonneg _) h, mul_one]

/-- Outside, a turn fixes everything. -/
theorem turn_turnProfile_of_ge (hr : 0 ≤ r) (hrs : r < s) (c : ℂ) (l a : ℝ) {z : ℂ}
    (h : s ≤ ‖z - c‖) : turn c (turnProfile r s l) a z = z := by
  simp [turn, turnProfile_of_ge hr hrs l h]

/-- With the linear profile it is the turn of the standard spheres. -/
theorem turn_turnProfile_zero (c : ℂ) (a : ℝ) (z : ℂ) :
    turn c (turnProfile r s 0) a z = Surface.Planar.turn c a r s z := by
  simp [turn, turnProfile, Surface.Planar.turn]

/-- The turns with the smooth profile are smooth in the angle and the point. -/
theorem contDiff_turn_turnProfile (c : ℂ) :
    ContDiff ℝ ∞ fun q : ℝ × ℂ => turn c (turnProfile r s 1) q.1 q.2 := by
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℂ =>
      q.1 * Real.smoothTransition ((s ^ 2 - ‖q.2 - c‖ ^ 2) / (s ^ 2 - r ^ 2)) :=
    contDiff_fst.mul (Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub
        ((contDiff_norm_sq ℝ).comp (contDiff_snd.sub contDiff_const))).div_const _))
  have h2 : ContDiff ℝ ∞ fun q : ℝ × ℂ => c + (q.2 - c) * Complex.exp
      (((q.1 * Real.smoothTransition ((s ^ 2 - ‖q.2 - c‖ ^ 2) / (s ^ 2 - r ^ 2)) : ℝ) : ℂ) *
        Complex.I) :=
    contDiff_const.add ((contDiff_snd.sub contDiff_const).mul
      ((Complex.ofRealCLM.contDiff.comp h1).mul contDiff_const).cexp)
  convert h2 using 1
  funext q
  simp [turn, turnProfile]

/-- The turns are continuous in the profile and the point. -/
theorem continuous_turn_turnProfile (c : ℂ) (a : ℝ) {T : Type*} [TopologicalSpace T]
    {u : T → ℝ} {w : T → ℂ} (hu : Continuous u) (hw : Continuous w) :
    Continuous fun x => turn c (turnProfile r s (u x)) a (w x) := by
  have h : Continuous fun x => ‖w x - c‖ := (hw.sub continuous_const).norm
  have h1 : Continuous fun x => Surface.Planar.profile r s ‖w x - c‖ :=
    (Surface.Planar.continuous_profile r s).comp h
  have h2 : Continuous fun x =>
      Real.smoothTransition ((s ^ 2 - ‖w x - c‖ ^ 2) / (s ^ 2 - r ^ 2)) :=
    Real.smoothTransition.continuous.comp ((continuous_const.sub (h.pow 2)).div_const _)
  unfold turn turnProfile
  fun_prop

/-- The turns with the smooth profile and growing angle are a motion of the plane. -/
theorem isPlaneFamily_turn (hr : 0 ≤ r) (hrs : r < s) (c : ℂ) (a : ℝ) :
    IsPlaneFamily fun τ => turn c (turnProfile r s 1) (a * τ) := by
  refine ⟨(contDiff_turn_turnProfile c).comp ((contDiff_const.mul contDiff_fst).prodMk
      contDiff_snd), ⟨fun τ => turn c (turnProfile r s 1) (-(a * τ)),
      (contDiff_turn_turnProfile c).comp ((contDiff_const.mul contDiff_fst).neg.prodMk
        contDiff_snd), fun τ z => ?_, fun τ z => ?_⟩, ‖c‖ + s, fun τ z hz =>
      turn_turnProfile_of_ge hr hrs c 1 _ (by linarith [norm_sub_norm_le z c])⟩
  · simp only [Surface.DiscHalfTwist.turn_turn, neg_add_cancel, Surface.DiscHalfTwist.turn_zero]
  · simp only [Surface.DiscHalfTwist.turn_turn, add_neg_cancel, Surface.DiscHalfTwist.turn_zero]

/-! ### The turn of a hole -/

/-- The turn of the collar of the hole at `c` by `τ` full turns, with the profile `l`. -/
def modelTurn (c : ℂ) (l τ : ℝ) : ℂ → ℂ :=
  turn c (turnProfile (1 / 2) (3 / 5) l) (2 * Real.pi * τ)

/-- The motion of the turn. -/
theorem isPlaneFamily_modelTurn (c : ℂ) : IsPlaneFamily (modelTurn c 1) :=
  isPlaneFamily_turn (by norm_num) (by norm_num) c (2 * Real.pi)

/-- Within the collar it is rigid. -/
theorem modelTurn_of_le {c : ℂ} (l τ : ℝ) {z : ℂ} (h : ‖z - c‖ ≤ 1 / 2) :
    modelTurn c l τ z = c + (z - c) * Complex.exp (((2 * Real.pi * τ : ℝ) : ℂ) * Complex.I) :=
  turn_turnProfile_of_le (by norm_num) (by norm_num) c l _ h

/-- Beyond the collar it is the identity. -/
theorem modelTurn_of_ge {c : ℂ} (l τ : ℝ) {z : ℂ} (h : 3 / 5 ≤ ‖z - c‖) :
    modelTurn c l τ z = z :=
  turn_turnProfile_of_ge (by norm_num) (by norm_num) c l _ h

/-- The full turn fixes the hole. -/
theorem modelTurn_one_of_le {c : ℂ} (l : ℝ) {z : ℂ} (h : ‖z - c‖ ≤ 1 / 2) :
    modelTurn c l 1 z = z := by
  rw [modelTurn_of_le l 1 h, mul_one]
  push_cast
  rw [Complex.exp_two_pi_mul_I, mul_one, add_sub_cancel]

/-! ### The half twist of two holes -/

/-- The half twist about `c` of the holes at `c ± 1` by the time `τ`, with the profile `l`. -/
def modelHalfTwist (c : ℂ) (l τ : ℝ) (z : ℂ) : ℂ :=
  turn c (turnProfile (8 / 5) 2 l) (Real.pi * τ)
    (turn (c - 1) (turnProfile (1 / 2) (3 / 5) l) (-Real.pi * τ)
      (turn (c + 1) (turnProfile (1 / 2) (3 / 5) l) (-Real.pi * τ) z))

/-- The motion of the half twist. -/
theorem isPlaneFamily_modelHalfTwist (c : ℂ) : IsPlaneFamily (modelHalfTwist c 1) :=
  ((isPlaneFamily_turn (by norm_num) (by norm_num) _ _).comp
    (isPlaneFamily_turn (by norm_num) (by norm_num) _ _)).comp
      (isPlaneFamily_turn (by norm_num) (by norm_num) _ _)

/-- The half twist is bijective. -/
theorem bijective_modelHalfTwist (c : ℂ) (l τ : ℝ) : Bijective (modelHalfTwist c l τ) := by
  have h : ∀ (b : ℂ) (p : ℝ → ℝ) (a : ℝ), Bijective (turn b p a) := fun b p a =>
    bijective_iff_has_inverse.2 ⟨turn b p (-a),
      fun z => by rw [Surface.DiscHalfTwist.turn_turn, neg_add_cancel,
        Surface.DiscHalfTwist.turn_zero],
      fun z => by rw [Surface.DiscHalfTwist.turn_turn, add_neg_cancel,
        Surface.DiscHalfTwist.turn_zero]⟩
  exact (h _ _ _).comp ((h _ _ _).comp (h _ _ _))

/-- Beyond the radius `2` the half twist is the identity. -/
theorem modelHalfTwist_of_ge {c : ℂ} (l τ : ℝ) {z : ℂ} (h : 2 ≤ ‖z - c‖) :
    modelHalfTwist c l τ z = z := by
  have hh : (1 / 2 : ℝ) < 3 / 5 := by norm_num
  have h1 := norm_sub_le (z - (c + 1)) (-1 : ℂ)
  rw [show z - (c + 1) - -1 = z - c by ring, norm_neg, norm_one] at h1
  have h2 := norm_sub_le (z - (c - 1)) (1 : ℂ)
  rw [show z - (c - 1) - 1 = z - c by ring, norm_one] at h2
  rw [modelHalfTwist, turn_turnProfile_of_ge (by norm_num) hh (c + 1) l _ (by linarith),
    turn_turnProfile_of_ge (by norm_num) hh (c - 1) l _ (by linarith),
    turn_turnProfile_of_ge (by norm_num) (by norm_num) c l _ h]

/-- **On each of the two holes the half twist is a translation** along the circle about the
middle. -/
theorem modelHalfTwist_add {c : ℂ} {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (l τ : ℝ) {v : ℂ}
    (hv : ‖v‖ ≤ 1 / 2) : modelHalfTwist c l τ (c + ε + v) =
      c + ε * Complex.exp (((Real.pi * τ : ℝ) : ℂ) * Complex.I) + v := by
  have hh : (1 / 2 : ℝ) < 3 / 5 := by norm_num
  set E := Complex.exp (((-Real.pi * τ : ℝ) : ℂ) * Complex.I) with hE
  set E' := Complex.exp (((Real.pi * τ : ℝ) : ℂ) * Complex.I) with hE'
  have hEE : E * E' = 1 := by
    rw [hE, hE', ← Complex.exp_add]
    simp
  have hv' : ‖v * E‖ ≤ 1 / 2 := by
    rwa [norm_mul, hE, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hfar : ∀ u : ℂ, ‖u‖ ≤ 1 / 2 → 3 / 5 ≤ ‖(2 : ℂ) + u‖ := fun u hu => by
    have := norm_sub_norm_le (2 : ℂ) (-u)
    rw [sub_neg_eq_add, norm_neg, Complex.norm_ofNat] at this
    linarith
  have hin : turn (c - 1) (turnProfile (1 / 2) (3 / 5) l) (-Real.pi * τ)
      (turn (c + 1) (turnProfile (1 / 2) (3 / 5) l) (-Real.pi * τ) (c + ε + v)) =
        c + ε + v * E := by
    rcases hε with rfl | rfl <;> push_cast
    · rw [turn_turnProfile_of_le (by norm_num) hh (c + 1) l _ (by
        rwa [add_sub_cancel_left]), add_sub_cancel_left,
        turn_turnProfile_of_ge (by norm_num) hh (c - 1) l _ (by
          rw [show c + 1 + v * E - (c - 1) = 2 + v * E by ring]
          exact hfar _ hv')]
    · rw [turn_turnProfile_of_ge (by norm_num) hh (c + 1) l _ (by
          rw [show c + -1 + v - (c + 1) = -(2 + -v) by ring, norm_neg]
          exact hfar _ (by rwa [norm_neg])),
        turn_turnProfile_of_le (by norm_num) hh (c - 1) l _ (by
          rwa [show c + -1 + v - (c - 1) = v by ring])]
      rw [show c + -1 + v - (c - 1) = v by ring]
      rfl
  rw [modelHalfTwist, hin, turn_turnProfile_of_le (by norm_num) (by norm_num) c l]
  · rw [show c + (ε : ℂ) + v * E - c = ε + v * E by ring]
    linear_combination v * hEE
  · rw [show c + (ε : ℂ) + v * E - c = ε + v * E by ring]
    have h1 : ‖(ε : ℂ)‖ = 1 := by rcases hε with rfl | rfl <;> simp
    linarith [norm_add_le (ε : ℂ) (v * E)]

/-- With the linear profile the half twist is that of the standard spheres. -/
theorem modelHalfTwist_zero_one (c z : ℂ) :
    modelHalfTwist c 0 1 z = c + Surface.Planar.halfTwist (z - c) := by
  simp only [modelHalfTwist, mul_one, turn_turnProfile_zero, Surface.Planar.halfTwist,
    Function.comp_apply]
  simp only [Surface.Planar.turn]
  ring_nf

/-! ### Families of the plane as homotopies of a model -/

/-- **A family of bijections of the plane which fixes the points far out is a homotopy of any
model of the sphere** through bijections. -/
theorem exists_modelHomotopy {X : Type*} [TopologicalSpace X] [T2Space X]
    (Φ : OnePoint ℂ ≃ₜ X) {P : unitInterval → ℂ → ℂ}
    (hP : Continuous fun q : unitInterval × ℂ => P q.1 q.2) (hb : ∀ t, Bijective (P t)) {R : ℝ}
    (hR : ∀ t z, R ≤ ‖z‖ → P t z = z) :
    ∃ H : C(unitInterval × X, X), (∀ t, Bijective fun x => H (t, x)) ∧
      (∀ t (z : ℂ), H (t, Φ (z : OnePoint ℂ)) = Φ ((P t z : ℂ) : OnePoint ℂ)) ∧
      ∀ t, H (t, Φ OnePoint.infty) = Φ OnePoint.infty := by
  let g : unitInterval × X → X := fun q => Φ (OnePoint.map (P q.1) (Φ.symm q.2))
  have hgz : ∀ t (z : ℂ), g (t, Φ (z : OnePoint ℂ)) = Φ ((P t z : ℂ) : OnePoint ℂ) :=
    fun t z => by simp [g]
  have hgi : ∀ t, g (t, Φ OnePoint.infty) = Φ OnePoint.infty := fun t => by
    simp only [g, Homeomorph.symm_apply_apply]
    rfl
  have hg : Continuous g := continuous_iff_continuousAt.2 fun ⟨t, x⟩ => by
    obtain ⟨p, rfl⟩ := Φ.surjective x
    induction p using OnePoint.rec with
    | infty =>
      have hK : IsClosed ((fun z : ℂ => Φ (z : OnePoint ℂ)) '' closedBall 0 R) :=
        ((isCompact_closedBall 0 R).image
          (Φ.continuous.comp OnePoint.continuous_coe)).isClosed
      refine continuousAt_snd.congr_of_eventuallyEq ?_
      have hnot : Φ OnePoint.infty ∉ (fun z : ℂ => Φ (z : OnePoint ℂ)) '' closedBall 0 R := by
        rintro ⟨z, -, hz⟩
        exact OnePoint.coe_ne_infty z (Φ.injective hz)
      filter_upwards [(hK.isOpen_compl.preimage continuous_snd).mem_nhds
        (x := (t, Φ OnePoint.infty)) hnot] with ⟨u, y⟩ hy
      obtain ⟨p, rfl⟩ := Φ.surjective y
      induction p using OnePoint.rec with
      | infty => exact hgi u
      | coe z =>
        refine (hgz u z).trans ?_
        rw [hR u z (le_of_not_ge fun h => hy ⟨z, mem_closedBall_zero_iff.2 h, rfl⟩)]
    | coe z =>
      have he : Topology.IsOpenEmbedding (Prod.map id fun z : ℂ => Φ (z : OnePoint ℂ) :
          unitInterval × ℂ → unitInterval × X) :=
        Topology.IsOpenEmbedding.id.prodMap
          (Φ.isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe)
      refine (he.continuousAt_iff (g := g) (x := (t, z))).1 ?_
      exact ((Φ.continuous.comp OnePoint.continuous_coe).comp hP).continuousAt.congr
        (.of_forall fun q => (hgz q.1 q.2).symm)
  refine ⟨⟨g, hg⟩, fun t => ?_, hgz, hgi⟩
  exact Φ.bijective.comp ((Equiv.optionCongr (Equiv.ofBijective _ (hb t))).bijective.comp
    Φ.symm.bijective)

end FarTopology.ConformalBlocks.Skein

end
