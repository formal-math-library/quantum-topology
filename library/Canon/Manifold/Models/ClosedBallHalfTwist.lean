/-
Smooth half twists of the closed disc with marked points, and their homeomorphism classes.
-/
import Canon.Surface.MappingClassGroup
import Canon.Manifold.Models.ClosedBallOrientation
import Canon.Manifold3.Models.SolidTorus
import Canon.Braid.Homological.HalfTwist
import Canon.Lemmas.Braid.DiscMotion.BraidGroupHom
import Canon.Lemmas.Manifold.CollaredDomain
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Smooth half twists of the closed disc

The half twists of the disc with its standard punctures in `Braid.halfTwist` turn each circle
about their centre by an angle that is affine in the radius, so they are only homeomorphisms.
Here the affine profile is replaced by a smooth one with the same values at the punctures.  The
resulting diffeomorphisms belong to `Surface.diffeoGroup` of the closed disc marked at those
points, and a change of profile is an isotopy through `Braid.discHomeoGroup`.

## Main results

* `Surface.DiscHalfTwist.exists_monoidHom_discBraidGroup`: forgetting smoothness is a
  homomorphism from the mapping class group of the marked disc onto the braid group of the
  punctured disc, and every half twist is the image of a class.
-/

open scoped Manifold ContDiff
open Metric

noncomputable section

namespace Surface.DiscHalfTwist

/-- A smooth profile that is `1` up to the radius `ρ / 2` and `0` from the radius `ρ` on. -/
def bump (ρ r : ℝ) : ℝ :=
  Real.smoothTransition ((ρ ^ 2 - r ^ 2) / (3 * ρ ^ 2 / 4))

/-- The affine profile of a twist and the smooth one, joined by a segment. -/
def mix (ρ t r : ℝ) : ℝ :=
  (1 - t) * bump ρ r + t * DiscTwist.profile ρ r

/-- All profiles of the segment are `1` up to the radius `ρ / 2`. -/
theorem mix_of_le_half {ρ r : ℝ} (hρ : 0 < ρ) (hr : 0 ≤ r) (h : r ≤ ρ / 2) (t : ℝ) :
    mix ρ t r = 1 := by
  have h1 : 1 ≤ (ρ ^ 2 - r ^ 2) / (3 * ρ ^ 2 / 4) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  rw [mix, bump, Real.smoothTransition.one_of_one_le h1, DiscTwist.profile_of_le_half hρ h]
  ring

/-- All profiles of the segment vanish from the radius `ρ` on. -/
theorem mix_of_le {ρ r : ℝ} (hρ : 0 < ρ) (h : ρ ≤ r) (t : ℝ) : mix ρ t r = 0 := by
  have h1 : (ρ ^ 2 - r ^ 2) / (3 * ρ ^ 2 / 4) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)
  rw [mix, bump, Real.smoothTransition.zero_of_nonpos h1, DiscTwist.profile_of_le hρ h]
  ring

/-- The twist of the plane about `c` that rotates the circle of radius `r` by the angle
`a * p r`. -/
def turn (c : ℂ) (p : ℝ → ℝ) (a : ℝ) (z : ℂ) : ℂ :=
  c + (z - c) * Complex.exp ((a * p ‖z - c‖ : ℝ) * Complex.I)

/-- A twist preserves the distance to its centre. -/
theorem norm_turn_sub (c : ℂ) (p : ℝ → ℝ) (a : ℝ) (z : ℂ) : ‖turn c p a z - c‖ = ‖z - c‖ := by
  rw [turn, add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Twists with the same centre and profile compose by adding their angles. -/
theorem turn_turn (c : ℂ) (p : ℝ → ℝ) (a b : ℝ) (z : ℂ) :
    turn c p a (turn c p b z) = turn c p (a + b) z := by
  have h := norm_turn_sub c p b z
  rw [turn, h, turn, add_sub_cancel_left, turn, mul_assoc, ← Complex.exp_add]
  congr 3
  push_cast
  ring

/-- The twist by the angle zero is the identity. -/
theorem turn_zero (c : ℂ) (p : ℝ → ℝ) (z : ℂ) : turn c p 0 z = z := by
  simp [turn]

/-- At every radius at most `ρ / 2` or at least `ρ` the twists of the segment agree with
`DiscTwist.rotate`. -/
theorem turn_mix_eq_rotate {c z : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (t a : ℝ)
    (h : ‖z - c‖ ≤ ρ / 2 ∨ ρ ≤ ‖z - c‖) :
    turn c (mix ρ t) a z = DiscTwist.rotate c ρ a z := by
  rcases h with h | h
  · simp [turn, DiscTwist.rotate, mix_of_le_half hρ (norm_nonneg _) h,
      DiscTwist.profile_of_le_half hρ h]
  · simp [turn, DiscTwist.rotate, mix_of_le hρ h, DiscTwist.profile_of_le hρ h]

/-- At the time one the segment gives `DiscTwist.rotate`. -/
theorem turn_mix_one (c z : ℂ) (ρ a : ℝ) :
    turn c (mix ρ 1) a z = DiscTwist.rotate c ρ a z := by
  simp [turn, mix, DiscTwist.rotate]

/-- A twist supported in a disc inside the unit disc preserves the closed unit disc. -/
theorem norm_turn_le {c : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hc : ‖c‖ + ρ ≤ 1) (t a : ℝ) {z : ℂ}
    (hz : ‖z‖ ≤ 1) : ‖turn c (mix ρ t) a z‖ ≤ 1 := by
  by_cases h : ρ ≤ ‖z - c‖
  · simp [turn, mix_of_le hρ h, hz]
  · have h1 : ‖turn c (mix ρ t) a z - c‖ < ρ := by
      rw [norm_turn_sub]
      exact not_le.1 h
    have h2 := norm_add_le (turn c (mix ρ t) a z - c) c
    rw [sub_add_cancel] at h2
    linarith

/-- The twists of the segment are continuous in the time and the point together. -/
theorem continuous_turn_mix (c : ℂ) (ρ : ℝ) (a : ℝ) {T : Type*} [TopologicalSpace T] {u : T → ℝ}
    {w : T → ℂ} (hu : Continuous u) (hw : Continuous w) :
    Continuous fun x => turn c (mix ρ (u x)) a (w x) := by
  have h : Continuous fun x => ‖w x - c‖ := (hw.sub continuous_const).norm
  have h1 : Continuous fun x => bump ρ ‖w x - c‖ :=
    Real.smoothTransition.continuous.comp
      ((continuous_const.sub (h.pow 2)).div_const _)
  have h2 : Continuous fun x => DiscTwist.profile ρ ‖w x - c‖ := by
    unfold DiscTwist.profile
    fun_prop
  unfold turn mix
  fun_prop

/-- The twists with the smooth profile are smooth maps of the plane. -/
theorem contDiff_turn_mix_zero (c : ℂ) (ρ a : ℝ) : ContDiff ℝ ∞ (turn c (mix ρ 0) a) := by
  have h1 : ContDiff ℝ ∞ fun z : ℂ => a * bump ρ ‖z - c‖ :=
    contDiff_const.mul (Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const))).div_const
        _))
  have h2 : ContDiff ℝ ∞ fun z : ℂ => ((a * bump ρ ‖z - c‖ : ℝ) : ℂ) * Complex.I :=
    (Complex.ofRealCLM.contDiff.comp h1).mul contDiff_const
  have h3 : ContDiff ℝ ∞ fun z : ℂ =>
      c + (z - c) * Complex.exp (((a * bump ρ ‖z - c‖ : ℝ) : ℂ) * Complex.I) :=
    contDiff_const.add ((contDiff_id.sub contDiff_const).mul h2.cexp)
  convert h3 using 1
  funext z
  simp [turn, mix]

/-- The twists with the smooth profile are smooth in the angle and the point together. -/
theorem contDiff_turn_mix_zero_joint (c : ℂ) (ρ : ℝ) :
    ContDiff ℝ ∞ fun q : ℝ × ℂ => turn c (mix ρ 0) q.1 q.2 := by
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℂ => q.1 * bump ρ ‖q.2 - c‖ :=
    contDiff_fst.mul (Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub
        ((contDiff_norm_sq ℝ).comp (contDiff_snd.sub contDiff_const))).div_const _))
  have h2 : ContDiff ℝ ∞ fun q : ℝ × ℂ =>
      ((q.1 * bump ρ ‖q.2 - c‖ : ℝ) : ℂ) * Complex.I :=
    (Complex.ofRealCLM.contDiff.comp h1).mul contDiff_const
  have h3 : ContDiff ℝ ∞ fun q : ℝ × ℂ =>
      c + (q.2 - c) * Complex.exp (((q.1 * bump ρ ‖q.2 - c‖ : ℝ) : ℂ) * Complex.I) :=
    contDiff_const.add ((contDiff_snd.sub contDiff_const).mul h2.cexp)
  convert h3 using 1
  funext q
  simp [turn, mix]

/-- A twist as a homeomorphism of the closed unit disc of `ℂ`. -/
def homeo {c : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hc : ‖c‖ + ρ ≤ 1) (t a : ℝ) :
    closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1 where
  toFun z := ⟨turn c (mix ρ t) a z, mem_closedBall_zero_iff.2
    (norm_turn_le hρ hc t a (mem_closedBall_zero_iff.1 z.2))⟩
  invFun z := ⟨turn c (mix ρ t) (-a) z, mem_closedBall_zero_iff.2
    (norm_turn_le hρ hc t (-a) (mem_closedBall_zero_iff.1 z.2))⟩
  left_inv z := Subtype.ext (by simp [turn_turn, turn_zero])
  right_inv z := Subtype.ext (by simp [turn_turn, turn_zero])
  continuous_toFun := Continuous.subtype_mk
    (continuous_turn_mix c ρ a continuous_const continuous_subtype_val) _
  continuous_invFun := Continuous.subtype_mk
    (continuous_turn_mix c ρ (-a) continuous_const continuous_subtype_val) _

/-- The formula for a twist of the closed disc. -/
theorem homeo_apply {c : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hc : ‖c‖ + ρ ≤ 1) (t a : ℝ)
    (z : closedBall (0 : ℂ) 1) : (homeo hρ hc t a z : ℂ) = turn c (mix ρ t) a z :=
  rfl

/-- The inverse of a twist is the twist by the opposite angle. -/
theorem homeo_symm {c : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hc : ‖c‖ + ρ ≤ 1) (t a : ℝ) :
    (homeo hρ hc t a).symm = homeo hρ hc t (-a) :=
  Homeomorph.ext fun _ => rfl

/-- The radius of the half twists about the midpoints of neighbouring standard punctures. -/
theorem radius_pos (n : ℕ) : (0 : ℝ) < 2 / ((n : ℝ) + 1) := by positivity

/-- The disc of a half twist stays strictly inside the unit disc. -/
theorem norm_mid_add_radius_lt {n : ℕ} (i : Fin (n - 1)) :
    ‖(Braid.standardMid n i : ℂ)‖ + 2 / ((n : ℝ) + 1) < 1 := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h := Braid.norm_standardMid_add_le i.isLt (le_refl (3 / ((n : ℝ) + 1)))
  have h2 : 2 / ((n : ℝ) + 1) < 3 / ((n : ℝ) + 1) := div_lt_div_of_pos_right (by norm_num) hn
  linarith

/-- The half twist with the profile at time `t`. -/
def halfHomeo {n : ℕ} (i : Fin (n - 1)) (t a : ℝ) :
    closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1 :=
  homeo (radius_pos n) (norm_mid_add_radius_lt i).le t a

/-- A standard puncture is at distance at most half the radius or at least the radius from the
centre of a half twist. -/
theorem dist_mid_cases {n : ℕ} (i : Fin (n - 1)) (j : ℕ) :
    ‖(Braid.standardCoord n j : ℂ) - Braid.standardMid n i‖ ≤ 2 / ((n : ℝ) + 1) / 2 ∨
      2 / ((n : ℝ) + 1) ≤ ‖(Braid.standardCoord n j : ℂ) - Braid.standardMid n i‖ := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [Braid.norm_standardCoord_sub_standardMid, div_right_comm, div_le_div_iff_of_pos_right hn,
    div_le_div_iff_of_pos_right hn]
  rcases Nat.lt_trichotomy j i with h | h | h
  · right
    have h' : (j : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast h
    rw [abs_of_nonpos (by linarith)]
    linarith
  · left
    norm_num [h]
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt h) with h2 | h2
    · left
      rw [← h2]
      norm_num
    · right
      have h' : ((i : ℕ) : ℝ) + 2 ≤ (j : ℝ) := by exact_mod_cast h2
      rw [abs_of_nonneg (by linarith)]
      linarith

/-- A half twist with any profile of the segment maps every standard puncture to one. -/
theorem halfHomeo_mem_punctures {n : ℕ} (i : Fin (n - 1)) (t : ℝ) {a : ℝ}
    (ha : Complex.exp ((a : ℂ) * Complex.I) = -1) {z : closedBall (0 : ℂ) 1}
    (hz : (z : ℂ) ∈ Braid.punctures (Braid.standardPunctures n)) :
    (halfHomeo i t a z : ℂ) ∈ Braid.punctures (Braid.standardPunctures n) := by
  rw [Braid.mem_punctures_standardPunctures] at hz ⊢
  obtain ⟨j, hj⟩ := hz
  obtain ⟨k, hk⟩ := Braid.exists_rotate_standardCoord i.isLt le_rfl
    (Braid.two_div_le_three_div n) ha j
  refine ⟨k, ?_⟩
  rw [← hk, halfHomeo, homeo_apply, ← hj, turn_mix_eq_rotate (radius_pos n) t a (dist_mid_cases i j)]

/-- A half twist with any profile of the segment is a member of the group of the punctured
disc. -/
theorem halfHomeo_mem {n : ℕ} (i : Fin (n - 1)) (t : ℝ) :
    halfHomeo i t Real.pi ∈ Braid.discHomeoGroup (Braid.standardPunctures n) := by
  refine ⟨fun z hz => Subtype.ext ?_, fun z => ⟨fun h => ?_, fun h =>
    halfHomeo_mem_punctures i t Complex.exp_pi_mul_I h⟩⟩
  · have h1 := norm_sub_norm_le (z : ℂ) (Braid.standardMid n i : ℂ)
    have h2 : 2 / ((n : ℝ) + 1) ≤ ‖(z : ℂ) - Braid.standardMid n i‖ := by
      linarith [norm_mid_add_radius_lt i]
    rw [halfHomeo, homeo_apply]
    simp [turn, mix_of_le (radius_pos n) h2]
  · have h1 : Complex.exp (((-Real.pi : ℝ) : ℂ) * Complex.I) = -1 := by
      rw [Complex.ofReal_neg, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg_one]
    have h2 := halfHomeo_mem_punctures i t h1 h
    rwa [halfHomeo, ← homeo_symm, ← halfHomeo, Homeomorph.symm_apply_apply] at h2

/-- The smooth half twist is isotopic to `Braid.halfTwist` through the group of the punctured
disc: the profiles are joined by a segment. -/
theorem halfHomeo_isotopicThrough {n : ℕ} (i : Fin (n - 1)) :
    Homeomorph.IsotopicThrough (Braid.discHomeoGroup (Braid.standardPunctures n))
      (halfHomeo i 0 Real.pi) (Braid.halfTwist n i) := by
  refine Homeomorph.isotopicThrough_iff.2
    ⟨⟨fun p => halfHomeo i p.1 Real.pi p.2, ?_⟩, fun z => rfl, fun z => ?_,
      fun t => ⟨halfHomeo i t Real.pi, halfHomeo_mem i t, fun z => rfl⟩⟩
  · exact Continuous.subtype_mk (continuous_turn_mix _ _ _
      (continuous_subtype_val.comp continuous_fst) (continuous_subtype_val.comp continuous_snd)) _
  · exact Subtype.ext (turn_mix_one _ _ _ _)

/-- The coordinates `z ↦ (re z, im z)` between the two models of the closed disc. -/
abbrev coord : closedBall (0 : ℂ) 1 ≃ₜ Manifold.ClosedBall 2 :=
  Manifold3.SolidTorus.complexDisc

/-- The formula for the coordinates. -/
theorem coord_val (z : closedBall (0 : ℂ) 1) :
    (coord z).val = Complex.orthonormalBasisOneI.repr (z : ℂ) :=
  rfl

/-- The formula for the inverse coordinates. -/
theorem coord_symm_val (x : Manifold.ClosedBall 2) :
    (coord.symm x : ℂ) = Complex.orthonormalBasisOneI.repr.symm x.val :=
  rfl

/-- The standard punctures, as marked points of the smooth closed disc. -/
def marks (n : ℕ) : Set (Manifold.ClosedBall 2) :=
  {x | (coord.symm x : ℂ) ∈ Braid.punctures (Braid.standardPunctures n)}

/-- The marked points are the points `((2 j + 1 - n) / (n + 1), 0)` with `j < n`. -/
theorem mem_marks_iff {n : ℕ} {x : Manifold.ClosedBall 2} :
    x ∈ marks n ↔ ∃ j : Fin n, x.val = !₂[(2 * (j : ℝ) + 1 - n) / (n + 1), 0] := by
  change _ ∈ Braid.punctures _ ↔ _
  rw [Braid.mem_punctures_standardPunctures]
  refine exists_congr fun j => ?_
  rw [coord_symm_val, eq_comm, LinearIsometryEquiv.symm_apply_eq]
  have h : Complex.orthonormalBasisOneI.repr ((Braid.standardCoord n j : ℝ) : ℂ) =
      !₂[Braid.standardCoord n j, 0] := by
    ext k
    fin_cases k <;> simp [Complex.orthonormalBasisOneI]
  rw [h]
  rfl

/-- The marked points are finitely many. -/
theorem finite_marks (n : ℕ) : (marks n).Finite :=
  Set.Finite.preimage (fun _ _ _ _ h => coord.symm.injective (Subtype.ext h))
    ((Braid.standardPunctures n).finite_toSet.image _)

/-- The smooth half twist of the closed disc. -/
def diskTwist {n : ℕ} (i : Fin (n - 1)) (a : ℝ) :
    Manifold.ClosedBall 2 ≃ₜ Manifold.ClosedBall 2 :=
  coord.symm.trans ((halfHomeo i 0 a).trans coord)

/-- The smooth half twists are smooth maps. -/
theorem contMDiff_diskTwist {n : ℕ} (i : Fin (n - 1)) (a : ℝ) :
    ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (diskTwist i a) := by
  have h1 : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 2) => Complex.orthonormalBasisOneI.repr
      (turn (Braid.standardMid n i) (mix (2 / ((n : ℝ) + 1)) 0) a
        (Complex.orthonormalBasisOneI.repr.symm v)) :=
    Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.contDiff.comp
      ((contDiff_turn_mix_zero _ _ _).comp
        Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv.contDiff)
  have h2 := h1.comp_contMDiff (Manifold.ClosedBall.contMDiff_val (n := 2))
  exact Manifold.ClosedBall.contMDiff_mk (m := ⊤) h2
    fun x => (diskTwist i a x).norm_val_le

/-- Near a boundary point the smooth half twist is the identity. -/
theorem diskTwist_eventuallyEq_id {n : ℕ} (i : Fin (n - 1)) (a : ℝ)
    {x : Manifold.ClosedBall 2} (hx : ‖x.val‖ = 1) : diskTwist i a =ᶠ[nhds x] id := by
  have hopen : IsOpen {y : Manifold.ClosedBall 2 |
      2 / ((n : ℝ) + 1) < ‖(coord.symm y : ℂ) - Braid.standardMid n i‖} :=
    isOpen_lt continuous_const
      ((continuous_subtype_val.comp coord.symm.continuous).sub continuous_const).norm
  have hmem : x ∈ {y : Manifold.ClosedBall 2 |
      2 / ((n : ℝ) + 1) < ‖(coord.symm y : ℂ) - Braid.standardMid n i‖} := by
    have h1 := norm_sub_norm_le (coord.symm x : ℂ) (Braid.standardMid n i : ℂ)
    have h2 : ‖(coord.symm x : ℂ)‖ = 1 := by
      rw [coord_symm_val, LinearIsometryEquiv.norm_map, hx]
    show 2 / ((n : ℝ) + 1) < ‖(coord.symm x : ℂ) - Braid.standardMid n i‖
    linarith [norm_mid_add_radius_lt i]
  filter_upwards [hopen.mem_nhds hmem] with y hy
  have h : halfHomeo i 0 a (coord.symm y) = coord.symm y := by
    refine Subtype.ext ?_
    simp [halfHomeo, homeo_apply, turn, mix_of_le (radius_pos n) hy.le]
  simp [diskTwist, h]

/-- The smooth half twist preserves every orientation of the disc. -/
theorem diskTwist_preserves (o : Manifold.Orientation (𝓡∂ 2) (Manifold.ClosedBall 2)) {n : ℕ}
    (i : Fin (n - 1)) (a : ℝ) : o.Preserves o (diskTwist i a) := by
  intro x
  have hinv : ∀ (r : ℝ) (y : Manifold.ClosedBall 2), diskTwist i (-r) (diskTwist i r y) = y := by
    intro r y
    simp [diskTwist, halfHomeo, ← homeo_symm]
  have hd : ∀ (r : ℝ) (y : Manifold.ClosedBall 2),
      MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) (diskTwist i r) y :=
    fun r y => (contMDiff_diskTwist i r).mdifferentiableAt (by simp)
  have hbij : ∀ y, Function.Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) (diskTwist i a) y) := fun y =>
    Manifold.bijective_mfderiv_of_inverse (g := diskTwist i (-a)) (hd a y) (hd (-a) _)
      (Filter.Eventually.of_forall fun y => hinv a y)
      (Filter.Eventually.of_forall fun y => by simpa using hinv (-a) y)
  let e : Manifold.ClosedBall 2 := Manifold.ClosedBall.mk (EuclideanSpace.single 0 1) (by simp)
  have he : ‖e.val‖ = 1 := by simp [e]
  refine Manifold.Orientation.PreservesAt.of_isPreconnected (U := Set.univ) isPreconnected_univ
    (fun y _ => (contMDiff_diskTwist i a).contMDiffAt.of_le (by simp)) (fun y _ => hbij y)
    (Set.mem_univ e) ?_ (Set.mem_univ x)
  exact (Manifold.Orientation.preservesAt_id o _).congr_of_eventuallyEq
    (diskTwist_eventuallyEq_id i a he).symm

/-- The smooth half twist is a member of the group of the marked disc. -/
theorem diskTwist_mem (o : Manifold.Orientation (𝓡∂ 2) (Manifold.ClosedBall 2)) {n : ℕ}
    (i : Fin (n - 1)) : diskTwist i Real.pi ∈ diffeoGroup o (marks n) := by
  refine ⟨⟨⟨contMDiff_diskTwist i _, ?_, diskTwist_preserves o i _⟩, fun x hx => ?_⟩, ?_⟩
  · have h : (diskTwist i Real.pi).symm = diskTwist i (-Real.pi) := by
      ext x
      simp [diskTwist, halfHomeo, homeo_symm]
    rw [h]
    exact contMDiff_diskTwist i _
  · rw [Manifold.ClosedBall.boundary_eq] at hx
    exact (diskTwist_eventuallyEq_id i Real.pi hx).self_of_nhds
  · have h : ∀ x, diskTwist i Real.pi x ∈ marks n ↔ x ∈ marks n := fun x => by
      change (coord.symm (coord (halfHomeo i 0 Real.pi (coord.symm x))) : ℂ) ∈
        Braid.punctures (Braid.standardPunctures n) ↔ _
      rw [Homeomorph.symm_apply_apply, (halfHomeo_mem i 0).2]
      rfl
    change diskTwist i Real.pi '' marks n = marks n
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (h x).2 hx
    · intro hy
      exact ⟨(diskTwist i Real.pi).symm y, (h _).1 (by simpa using hy), by simp⟩

/-- Without marked points the smooth half twist is smoothly isotopic to the identity: the
angle is turned back to zero, and the boundary stays fixed. -/
theorem diskTwist_smoothIsotopic_one (o : Manifold.Orientation (𝓡∂ 2) (Manifold.ClosedBall 2))
    {n : ℕ} (i : Fin (n - 1)) :
    SmoothIsotopicThrough (𝓡∂ 2) (diffeoGroup o (∅ : Set (Manifold.ClosedBall 2)))
      (diskTwist i Real.pi) 1 := by
  refine ⟨fun r => diskTwist i ((1 - r) * Real.pi), fun r => ⟨⟨⟨contMDiff_diskTwist i _, ?_,
    diskTwist_preserves o i _⟩, fun x hx => ?_⟩, Set.image_empty _⟩, ?_, by simp, ?_⟩
  · have h : (diskTwist i ((1 - r) * Real.pi)).symm = diskTwist i (-((1 - r) * Real.pi)) := by
      ext x
      simp [diskTwist, halfHomeo, homeo_symm]
    rw [h]
    exact contMDiff_diskTwist i _
  · rw [Manifold.ClosedBall.boundary_eq] at hx
    exact (diskTwist_eventuallyEq_id i _ hx).self_of_nhds
  · have h1 : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 2) =>
        Complex.orthonormalBasisOneI.repr (turn (Braid.standardMid n i)
          (mix (2 / ((n : ℝ) + 1)) 0) ((1 - q.1) * Real.pi)
          (Complex.orthonormalBasisOneI.repr.symm q.2)) :=
      Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.contDiff.comp
        ((contDiff_turn_mix_zero_joint _ _).comp
          (((contDiff_const.sub contDiff_fst).mul contDiff_const).prodMk
            (Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv.contDiff.comp
              contDiff_snd)))
    have h2 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) ∞
        fun p : ℝ × Manifold.ClosedBall 2 => (p.1, p.2.val) :=
      contMDiff_fst.prodMk_space (Manifold.ClosedBall.contMDiff_val.comp contMDiff_snd)
    exact Manifold.ClosedBall.contMDiff_mk (m := ⊤) (h1.comp_contMDiff h2)
      fun p => (diskTwist i ((1 - p.1) * Real.pi) p.2).norm_val_le
  · ext x : 1
    refine Manifold.ClosedBall.ext ?_
    change Complex.orthonormalBasisOneI.repr (turn _ _ ((1 - 1) * Real.pi) _) = x.val
    rw [sub_self, zero_mul, turn_zero]
    exact Complex.orthonormalBasisOneI.repr.apply_symm_apply x.val

/-- The `j`-th marked point. -/
def markPt {n : ℕ} (j : Fin n) : Manifold.ClosedBall 2 :=
  coord ⟨(Braid.standardCoord n j : ℂ), mem_closedBall_zero_iff.2 (by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (Braid.abs_standardCoord_lt j.isLt).le)⟩

/-- The `j`-th marked point is marked. -/
theorem markPt_mem {n : ℕ} (j : Fin n) : markPt j ∈ marks n := by
  change (coord.symm (coord _) : ℂ) ∈ Braid.punctures (Braid.standardPunctures n)
  rw [Homeomorph.symm_apply_apply]
  exact Braid.mem_punctures_standardPunctures.2 ⟨j, rfl⟩

/-- The marked points are numbered by `Fin n`. -/
def markEquiv (n : ℕ) : Fin n ≃ marks n :=
  Equiv.ofBijective (fun j => ⟨markPt j, markPt_mem j⟩)
    ⟨fun j k h => by
      have h1 := congrArg (fun x : marks n => (coord.symm x.1 : ℂ)) h
      simp only [markPt, Homeomorph.symm_apply_apply, Complex.ofReal_inj,
        Braid.standardCoord] at h1
      have hn : (n : ℝ) + 1 ≠ 0 := by positivity
      rw [div_left_inj' hn] at h1
      exact Fin.ext (by exact_mod_cast (by linarith : ((j : ℕ) : ℝ) = ((k : ℕ) : ℝ))),
    fun x => by
      obtain ⟨j, hj⟩ := mem_marks_iff.1 x.2
      refine ⟨j, Subtype.ext (Manifold.ClosedBall.ext ?_)⟩
      change (markPt j).val = x.1.val
      simp only [markPt, coord_val, hj]
      ext l
      rw [show (2 * (j : ℝ) + 1 - n) / (n + 1) = Braid.standardCoord n j from rfl]
      fin_cases l <;> simp [Complex.orthonormalBasisOneI]⟩

/-- The smooth half twist exchanges the two neighbouring marked points and fixes the others. -/
theorem diskTwist_markPt {n : ℕ} (i : Fin (n - 1)) (j : Fin n) :
    diskTwist i Real.pi (markPt j) = markPt
      (Equiv.swap (⟨i, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩ : Fin n)
        ⟨i + 1, Nat.add_lt_of_lt_sub i.isLt⟩ j) := by
  simp only [diskTwist, markPt, Homeomorph.trans_apply, Homeomorph.symm_apply_apply]
  congr 1
  refine Subtype.ext ?_
  rw [halfHomeo, homeo_apply, turn_mix_eq_rotate (radius_pos n) 0 Real.pi (dist_mid_cases i j)]
  by_cases hi : (j : ℕ) = i
  · rw [show j = ⟨i, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩ from Fin.ext hi,
      Equiv.swap_apply_left]
    exact Braid.rotate_standardCoord_left n i le_rfl Complex.exp_pi_mul_I
  by_cases hi' : (j : ℕ) = i + 1
  · rw [show j = ⟨i + 1, Nat.add_lt_of_lt_sub i.isLt⟩ from Fin.ext hi', Equiv.swap_apply_right]
    exact Braid.rotate_standardCoord_right n i le_rfl Complex.exp_pi_mul_I
  · rw [Equiv.swap_apply_of_ne_of_ne (fun h => hi (congrArg Fin.val h))
      (fun h => hi' (congrArg Fin.val h))]
    exact Braid.rotate_standardCoord_of_ne n hi hi' (radius_pos n)
      (Braid.two_div_le_three_div n) Real.pi

variable (o : Manifold.Orientation (𝓡∂ 2) (Manifold.ClosedBall 2)) (n : ℕ)

/-- A member of the group of the marked disc, read in the complex model, is a member of the
group of the punctured disc. -/
theorem conj_mem {f : Manifold.ClosedBall 2 ≃ₜ Manifold.ClosedBall 2}
    (hf : f ∈ diffeoGroup o (marks n)) :
    coord.trans (f.trans coord.symm) ∈ Braid.discHomeoGroup (Braid.standardPunctures n) := by
  refine ⟨fun z hz => ?_, fun z => ?_⟩
  · have h : coord z ∈ (𝓡∂ 2).boundary (Manifold.ClosedBall 2) := by
      rw [Manifold.ClosedBall.boundary_eq]
      change ‖(coord z).val‖ = 1
      rw [coord_val, LinearIsometryEquiv.norm_map, hz]
    simp [hf.1.2 _ h]
  · have h := hf.2
    change f '' marks n = marks n at h
    have h' : f (coord z) ∈ marks n ↔ coord z ∈ marks n := by
      conv_lhs => rw [← h]
      exact f.injective.mem_set_image
    simpa [marks] using h'

/-- Reading in the complex model, as a homomorphism of groups. -/
def toHomeo : diffeoGroup o (marks n) →* Braid.discHomeoGroup (Braid.standardPunctures n) where
  toFun f := ⟨coord.trans (f.1.trans coord.symm), conj_mem o n f.2⟩
  map_one' := by
    apply Subtype.ext
    ext z
    simp
  map_mul' f g := by
    apply Subtype.ext
    ext z
    simp

/-- Forgetting smoothness is a homomorphism from the mapping class group of the closed disc with
the standard marked points onto the braid group of the punctured disc, which sends a class to
the class of the same map read in `ℂ`, and every half twist is the image of a class. -/
theorem exists_monoidHom_discBraidGroup :
    ∃ ψ : Mod o (marks n) →* Braid.DiscBraidGroup (Braid.standardPunctures n),
      Function.Surjective ψ ∧
      (∀ (f : diffeoGroup o (marks n)) (g : Braid.discHomeoGroup (Braid.standardPunctures n)),
        (∀ z, coord ((g : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1) z) =
          (f : Manifold.ClosedBall 2 ≃ₜ Manifold.ClosedBall 2) (coord z)) →
          ψ (QuotientGroup.mk f) = QuotientGroup.mk g) ∧
      ∀ i : Fin (n - 1), ∃ f : diffeoGroup o (marks n),
        ψ (QuotientGroup.mk f) = QuotientGroup.mk (Braid.halfTwist n i) := by
  have hle : smoothIsotopicToOne o (marks n) ≤
      (Homeomorph.isotopicToOne (Braid.discHomeoGroup (Braid.standardPunctures n))).comap
        (toHomeo o n) := by
    rintro f ⟨F, hF, hs, h0, h1⟩
    refine Homeomorph.mem_isotopicToOne.2 (Homeomorph.isotopicThrough_iff.2
      ⟨⟨fun p => coord.symm (F p.1 (coord p.2)), ?_⟩, fun z => ?_, fun z => ?_,
        fun t => ⟨coord.trans ((F t).trans coord.symm), conj_mem o n (hF t), fun z => rfl⟩⟩)
    · exact coord.symm.continuous.comp (hs.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk
          (coord.continuous.comp continuous_snd)))
    · simp [h0, toHomeo]
    · simp [h1]
  let ψ : Mod o (marks n) →* Braid.DiscBraidGroup (Braid.standardPunctures n) :=
    QuotientGroup.map _ _ (toHomeo o n) hle
  have hψ : ∀ f : diffeoGroup o (marks n),
      ψ (QuotientGroup.mk f) = QuotientGroup.mk (toHomeo o n f) := fun f => rfl
  have hhalf : ∀ i : Fin (n - 1), ∃ f : diffeoGroup o (marks n),
      ψ (QuotientGroup.mk f) = QuotientGroup.mk (Braid.halfTwist n i) := by
    intro i
    refine ⟨⟨diskTwist i Real.pi, diskTwist_mem o i⟩, ?_⟩
    rw [hψ]
    refine Homeomorph.mk_eq_mk_iff_isotopicThrough.2 ?_
    have he : ((toHomeo o n ⟨diskTwist i Real.pi, diskTwist_mem o i⟩ :
        Braid.discHomeoGroup (Braid.standardPunctures n)) :
          closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1) = halfHomeo i 0 Real.pi := by
      ext z
      simp [toHomeo, diskTwist]
    rw [he]
    exact halfHomeo_isotopicThrough i
  refine ⟨ψ, ?_, fun f g hfg => ?_, hhalf⟩
  · rw [← MonoidHom.range_eq_top, eq_top_iff,
      ← Braid.closure_halfTwist_eq_top_of (Braid.isRotWord_of_path n), Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    obtain ⟨f, hf⟩ := hhalf i
    exact ⟨QuotientGroup.mk f, hf⟩
  · have hg : g = toHomeo o n f := by
      apply Subtype.ext
      ext z
      rw [← coord.symm_apply_apply ((g : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1) z), hfg z]
      rfl
    rw [hψ, hg]

end Surface.DiscHalfTwist
