/-
The turn of the middle of a cube that makes its third direction upward in the surface, for the
isotopy of upright squares in a tilted cube.
-/
import Canon.Lemmas.RibbonGraph.Surface.TurnOnto
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Tilting the middle of a cube

After a cube is squeezed into a small ball about its centre, the ball is turned rigidly until its
third direction points upwards in the surface. The turn is cut off on a larger ball inside the
cube, so it is a diffeomorphism of space supported in the cube.

## Main definitions

* `RibbonGraphB.cubeCentre`: the centre of the cube.
* `RibbonGraphB.quatTurnCLM`: a rotation as a continuous linear map.
* `RibbonGraphB.cubeTilt`: the turn at a time.
* `RibbonGraphB.tiltedHomothety`: the squeezed and turned cube at the end.
-/

open Set Filter
open scoped ContDiff Quaternion Topology

noncomputable section

namespace RibbonGraphB

/-- The centre of the unit cube. -/
def cubeCentre : ℝ × ℝ × ℝ :=
  ((1 : ℝ) / 2, (1 : ℝ) / 2, (1 : ℝ) / 2)

/-- The rotation by a quaternion as a continuous linear map. -/
def quatTurnCLM (q : ℍ[ℝ]) : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := quatTurn q
      map_add' := quatTurn_add q
      map_smul' := quatTurn_smul q }

/-- The linear map of a rotation is the rotation. -/
@[simp]
theorem quatTurnCLM_apply (q : ℍ[ℝ]) (v : ℝ × ℝ × ℝ) : quatTurnCLM q v = quatTurn q v :=
  rfl

/-- The quaternions on the segment from one to `g`, run through by a smooth transition. -/
def tiltQuat (g : ℍ[ℝ]) (s : ℝ) : ℍ[ℝ] :=
  (1 - Real.smoothTransition s) • (1 : ℍ[ℝ]) + Real.smoothTransition s • g

/-- The cut-off of the turn: one for squared distances up to `1 / 64`, zero from `1 / 16` on. -/
def tiltBump (p : ℝ) : ℝ :=
  Real.smoothTransition ((1 / 16 - p) / (1 / 16 - 1 / 64))

/-- The turn about the centre of the cube at the time `σ`, which is trivial up to half time. -/
def cubeTilt (g : ℍ[ℝ]) (σ : ℝ) : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
  radialTurn (fun p => tiltQuat g ((2 * σ - 1) * tiltBump p)) cubeCentre

/-- The homothety about the centre of ratio `1 - sf` followed by the turn by `g`. -/
def tiltedHomothety (g : ℍ[ℝ]) (sf : ℝ) (x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  cubeCentre + quatTurn g ((1 - sf) • (x - cubeCentre))

/-- The quaternions of the segment are smooth. -/
theorem contDiff_tiltQuat (g : ℍ[ℝ]) : ContDiff ℝ ∞ (tiltQuat g) :=
  ((contDiff_const.sub Real.smoothTransition.contDiff).smul contDiff_const).add
    (Real.smoothTransition.contDiff.smul contDiff_const)

/-- The segment starts at one. -/
theorem tiltQuat_of_nonpos (g : ℍ[ℝ]) {s : ℝ} (hs : s ≤ 0) : tiltQuat g s = 1 := by
  simp [tiltQuat, Real.smoothTransition.zero_of_nonpos hs]

/-- The segment ends at `g`. -/
theorem tiltQuat_of_one_le (g : ℍ[ℝ]) {s : ℝ} (hs : 1 ≤ s) : tiltQuat g s = g := by
  simp [tiltQuat, Real.smoothTransition.one_of_one_le hs]

/-- The cut-off is smooth. -/
theorem contDiff_tiltBump : ContDiff ℝ ∞ tiltBump :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)

/-- The cut-off is one near the centre. -/
theorem tiltBump_eq_one {p : ℝ} (hp : p ≤ 1 / 64) : tiltBump p = 1 :=
  Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by norm_num)]; linarith)

/-- The cut-off is zero away from the centre. -/
theorem tiltBump_eq_zero {p : ℝ} (hp : 1 / 16 ≤ p) : tiltBump p = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))

variable {g : ℍ[ℝ]} (hg : ∀ r ∈ Icc (0 : ℝ) 1, (1 - r) • (1 : ℍ[ℝ]) + r • g ≠ 0)

include hg in
/-- The quaternions of the segment are nonzero. -/
theorem tiltQuat_ne_zero (s : ℝ) : tiltQuat g s ≠ 0 :=
  hg _ ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩

include hg in
/-- The turns form a smooth family. -/
theorem contDiff_cubeTilt {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {σ : P → ℝ}
    (hσ : ContDiff ℝ ∞ σ) {f : P → ℝ × ℝ × ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ fun p => cubeTilt g (σ p) (f p) :=
  contDiff_radialTurn ((contDiff_tiltQuat g).comp
      (((contDiff_const.mul (hσ.comp contDiff_fst)).sub contDiff_const).mul
        (contDiff_tiltBump.comp contDiff_snd)))
    (fun _ _ => tiltQuat_ne_zero hg _) cubeCentre hf

include hg in
/-- A turn is injective. -/
theorem cubeTilt_injective (σ : ℝ) : Function.Injective (cubeTilt g σ) :=
  radialTurn_injective fun _ => tiltQuat_ne_zero hg _

include hg in
/-- A turn keeps the orientation. -/
theorem det3_cubeTilt_pos (σ : ℝ) (x : ℝ × ℝ × ℝ) :
    0 < det3 (fderiv ℝ (cubeTilt g σ) x (1, 0, 0)) (fderiv ℝ (cubeTilt g σ) x (0, 1, 0))
      (fderiv ℝ (cubeTilt g σ) x (0, 0, 1)) := by
  have h := det3_fderiv_radialTurn_pos (c := cubeCentre)
    (F := fun s p => tiltQuat g (s * ((2 * σ - 1) * tiltBump p)))
    ((contDiff_tiltQuat g).comp
      (contDiff_fst.mul (contDiff_const.mul (contDiff_tiltBump.comp contDiff_snd))))
    (fun _ _ => tiltQuat_ne_zero hg _) (fun _ => tiltQuat_of_nonpos g (by simp)) x 1
  simp only [one_mul] at h
  exact h

/-- Up to half time the turn is trivial. -/
theorem cubeTilt_of_le_half (g : ℍ[ℝ]) {σ : ℝ} (hσ : σ ≤ 1 / 2) : cubeTilt g σ = id :=
  funext fun x => radialTurn_eq_self (tiltQuat_of_nonpos g
    (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.smoothTransition.nonneg _)))

/-- The turn is trivial outside the middle half of the cube. -/
theorem cubeTilt_eq_self (g : ℍ[ℝ]) (σ : ℝ) {x : ℝ × ℝ × ℝ}
    (hx : x ∉ Icc ((1 / 4, 1 / 4, 1 / 4) : ℝ × ℝ × ℝ) (3 / 4, 3 / 4, 3 / 4)) :
    cubeTilt g σ x = x := by
  refine radialTurn_eq_self (tiltQuat_of_nonpos g ?_)
  rw [tiltBump_eq_zero, mul_zero]
  have h := sq_le_pairing_sub (c := cubeCentre) (x := x) (ρ := 1 / 4) (by norm_num) fun hm => hx ?_
  · linarith
  · simp only [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, max_le_iff, abs_le, cubeCentre]
      at hm
    obtain ⟨⟨a1, b1⟩, ⟨a2, b2⟩, a3, b3⟩ := hm
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> simp only <;> linarith

/-- Near the centre the turn is the rotation about it. -/
theorem cubeTilt_apply (g : ℍ[ℝ]) (σ : ℝ) {w : ℝ × ℝ × ℝ} (hw : pairing w w ≤ 1 / 64) :
    cubeTilt g σ (cubeCentre + w) = cubeCentre + quatTurn (tiltQuat g (2 * σ - 1)) w := by
  rw [cubeTilt, radialTurn, add_sub_cancel_left, tiltBump_eq_one hw, mul_one]

/-- Near the centre the differential of the turn is the rotation. -/
theorem fderiv_cubeTilt (g : ℍ[ℝ]) (σ : ℝ) {x : ℝ × ℝ × ℝ}
    (hx : pairing (x - cubeCentre) (x - cubeCentre) < 1 / 64) (v : ℝ × ℝ × ℝ) :
    fderiv ℝ (cubeTilt g σ) x v = quatTurn (tiltQuat g (2 * σ - 1)) v := by
  have hc : Continuous fun y : ℝ × ℝ × ℝ => pairing (y - cubeCentre) (y - cubeCentre) := by
    unfold pairing
    fun_prop
  have hev : cubeTilt g σ =ᶠ[𝓝 x]
      fun y => cubeCentre + quatTurnCLM (tiltQuat g (2 * σ - 1)) (y - cubeCentre) :=
    ((hc.tendsto x).eventually_lt tendsto_const_nhds hx).mono fun y hy => by
      have h := cubeTilt_apply g σ hy.le
      rwa [add_sub_cancel] at h
  have hd : HasFDerivAt
      (fun y => cubeCentre + quatTurnCLM (tiltQuat g (2 * σ - 1)) (y - cubeCentre))
      (quatTurnCLM (tiltQuat g (2 * σ - 1))) x :=
    (((quatTurnCLM _).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const cubeCentre))).const_add _
  rw [(hev.hasFDerivAt_iff.2 hd).fderiv, quatTurnCLM_apply]

/-- A vector of a homothetic image of the cube about its centre is short. -/
theorem pairing_homothety_le {sf : ℝ} (hsf : sf ∈ Icc (7 / 8 : ℝ) 1) {x : ℝ × ℝ × ℝ}
    (hx : x ∈ Icc (0 : ℝ × ℝ × ℝ) 1) :
    pairing ((1 - sf) • (x - cubeCentre)) ((1 - sf) • (x - cubeCentre)) < 1 / 64 := by
  obtain ⟨⟨x1, x2, x3⟩, u1, u2, u3⟩ := hx
  simp only [Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one] at x1 x2 x3 u1 u2 u3
  have h1 : (x.1 - 1 / 2) ^ 2 ≤ 1 / 4 := by nlinarith
  have h2 : (x.2.1 - 1 / 2) ^ 2 ≤ 1 / 4 := by nlinarith
  have h3 : (x.2.2 - 1 / 2) ^ 2 ≤ 1 / 4 := by nlinarith
  have h4 : (1 - sf) ^ 2 ≤ (1 / 8) ^ 2 :=
    pow_le_pow_left₀ (by linarith [hsf.2]) (by linarith [hsf.1]) 2
  have e : pairing ((1 - sf) • (x - cubeCentre)) ((1 - sf) • (x - cubeCentre)) = (1 - sf) ^ 2 *
      ((x.1 - 1 / 2) ^ 2 + (x.2.1 - 1 / 2) ^ 2 + (x.2.2 - 1 / 2) ^ 2) := by
    simp [pairing, cubeCentre]
    ring
  rw [e]
  nlinarith [mul_le_mul h4 (add_le_add (add_le_add h1 h2) h3) (by positivity) (by norm_num)]

end RibbonGraphB

end
