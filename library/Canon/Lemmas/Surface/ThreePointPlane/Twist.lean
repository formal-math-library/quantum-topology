/-
Point pushing of the origin in the thrice marked plane by two Dehn twists.
-/
import Canon.Lemmas.Surface.ThreePointPlane.Generation
import Canon.Lemmas.BordismPresentation.GenusZero.RoundBand
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold.Orientation.Basic
import Canon.Surface.DehnTwist

/-!
# The two twists that generate the kernel of forgetting the middle point

For `c = ±1` the circle of radius `3/2` about `c` encloses `c` and `0` and not `-c`.  Its twist
is the end of a family of diffeomorphisms fixing `±1` along which `0` goes once round `c`, so its
class is the transition class at `2c`.  The circles of centre `c (1 - t/2)` and radius
`3/2 - 3t/4` all enclose `c` and `0` and not `-c`, so the twists about them have one class, in
particular that about the circle of radius `3/4` about `c/2`.  By the generation theorem the two
twists generate the classes that vanish when `0` is forgotten.

## Main results

* `Surface.ThreePointPlane.mk_turn_eq_transition`: the twist is a transition class.
* `Surface.ThreePointPlane.exists_isDehnTwist_pair`: twists about the circles of radius `3/4`
  about `±1/2` generating exactly the kernel of forgetting `0`.
-/

open Complex Set Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace Surface.ThreePointPlane

open AnnulusTwist BordismPresentation.Twist

variable (o : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ)

/-- The angle profile of the circle of radius `r` about `c`: `1` well inside, `0` well outside. -/
def turnProfile (c : ℂ) (r : ℝ) (z : ℂ) : ℝ := profile ((r + 1 / 8 - ‖z - c‖) * 4)

/-- The profile is `1` inside. -/
theorem turnProfile_of_le {c z : ℂ} {r : ℝ} (h : ‖z - c‖ ≤ r - 1 / 8) : turnProfile c r z = 1 :=
  profile_of_ge (by linarith)

/-- The profile vanishes outside. -/
theorem turnProfile_of_ge {c z : ℂ} {r : ℝ} (h : r + 1 / 8 ≤ ‖z - c‖) : turnProfile c r z = 0 :=
  profile_of_le (by linarith)

/-- The map that turns the plane by `s` turns inside the circle of radius `r` about `c`. -/
def turnFun (c : ℂ) (r s : ℝ) (z : ℂ) : ℂ :=
  c + (z - c) * Complex.exp ((2 * Real.pi * s * turnProfile c r z : ℝ) * Complex.I)

/-- The turn keeps the distance to the centre. -/
theorem norm_turnFun_sub (c : ℂ) (r s : ℝ) (z : ℂ) : ‖turnFun c r s z - c‖ = ‖z - c‖ := by
  rw [turnFun, add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Turns add. -/
theorem turnFun_turnFun (c : ℂ) (r s t : ℝ) (z : ℂ) :
    turnFun c r s (turnFun c r t z) = turnFun c r (s + t) z := by
  have h : turnProfile c r (turnFun c r t z) = turnProfile c r z := by
    rw [turnProfile, norm_turnFun_sub, turnProfile]
  show c + (turnFun c r t z - c) * _ = c + (z - c) * _
  rw [h, show turnFun c r t z - c =
    (z - c) * Complex.exp ((2 * Real.pi * t * turnProfile c r z : ℝ) * Complex.I) by
      simp [turnFun], mul_assoc, ← Complex.exp_add]
  push_cast
  ring_nf

/-- The turn is smooth in the circle, the number of turns and the point together. -/
theorem contDiffAt_turnFun {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {c : X → ℂ}
    {r s : X → ℝ} {w : X → ℂ} {x : X} (hc : ContDiffAt ℝ ∞ c x) (hr : ContDiffAt ℝ ∞ r x)
    (hs : ContDiffAt ℝ ∞ s x) (hw : ContDiffAt ℝ ∞ w x) (hr0 : 1 / 8 < r x) :
    ContDiffAt ℝ ∞ (fun q => turnFun (c q) (r q) (s q) (w q)) x := by
  have hp : ContDiffAt ℝ ∞ (fun q => turnProfile (c q) (r q) (w q)) x := by
    rcases eq_or_ne (w x - c x) 0 with hz | hz
    · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
      have hcont : ContinuousAt (fun q => ‖w q - c q‖ - r q) x :=
        (hw.continuousAt.sub hc.continuousAt).norm.sub hr.continuousAt
      have hlt : ‖w x - c x‖ - r x < -(1 / 8) := by rw [hz, norm_zero]; linarith
      filter_upwards [hcont.eventually_lt continuousAt_const hlt] with q hq
      exact turnProfile_of_le (by linarith)
    · exact contDiff_profile.contDiffAt.comp x
        (((hr.add contDiffAt_const).sub ((hw.sub hc).norm ℝ hz)).mul contDiffAt_const)
  exact hc.add ((hw.sub hc).mul
    ((Complex.ofRealCLM.contDiff.contDiffAt.comp x ((contDiffAt_const.mul hs).mul hp)).mul
      contDiffAt_const).cexp)

/-- No turn is the identity. -/
theorem turnFun_zero (c : ℂ) (r : ℝ) (z : ℂ) : turnFun c r 0 z = z := by simp [turnFun]

/-- The turn is continuous. -/
theorem continuous_turnFun (c : ℂ) (r s : ℝ) : Continuous (turnFun c r s) := by
  have h : Continuous (turnProfile c r) :=
    contDiff_profile.continuous.comp
      ((continuous_const.sub (continuous_id.sub continuous_const).norm).mul continuous_const)
  unfold turnFun
  fun_prop

/-- The turn, as a homeomorphism. -/
def turn (c : ℂ) (r s : ℝ) : ℂ ≃ₜ ℂ where
  toFun := turnFun c r s
  invFun := turnFun c r (-s)
  left_inv z := by rw [turnFun_turnFun, neg_add_cancel, turnFun_zero]
  right_inv z := by rw [turnFun_turnFun, add_neg_cancel, turnFun_zero]
  continuous_toFun := continuous_turnFun c r s
  continuous_invFun := continuous_turnFun c r (-s)

variable {c : ℂ}

/-- A whole number of turns fixes the points well inside and well outside. -/
theorem turn_int_eq_self {r : ℝ} {z : ℂ} (h : ‖z - c‖ ≤ r - 1 / 8 ∨ r + 1 / 8 ≤ ‖z - c‖)
    (k : ℤ) : turn c r k z = z := by
  show turnFun c r k z = z
  rcases h with h | h
  · rw [turnFun, turnProfile_of_le h, mul_one,
      show ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I = k * (2 * Real.pi * Complex.I) by
        push_cast; ring, Complex.exp_int_mul_two_pi_mul_I, mul_one, add_sub_cancel]
  · simp [turnFun, turnProfile_of_ge h]

/-- The turns about `±1` of radius `3/2` fix `±1`. -/
theorem turn_apply_rest (hc : c ∈ restPoints) (s : ℝ) {p : ℂ} (hp : p ∈ restPoints) :
    turn c (3 / 2) s p = p := by
  show turnFun c (3 / 2) s p = p
  rcases eq_or_ne p c with rfl | hne
  · simp [turnFun]
  · have h2 : ‖p - c‖ = 2 := by
      rcases hp with rfl | rfl <;> rcases hc with rfl | rfl
      · exact absurd rfl hne
      · norm_num
      · norm_num
      · exact absurd rfl hne
    simp [turnFun,
      turnProfile_of_ge (show 3 / 2 + 1 / 8 ≤ ‖p - c‖ by rw [h2]; norm_num)]

/-- The turns about `±1` of radius `3/2` are smooth in both arguments. -/
theorem contDiff_turn (c : ℂ) : ContDiff ℝ ∞ fun p : ℝ × ℂ => turn c (3 / 2) p.1 p.2 :=
  contDiff_iff_contDiffAt.2 fun _ => contDiffAt_turnFun contDiffAt_const contDiffAt_const
    contDiffAt_fst contDiffAt_snd (by norm_num)

/-- The turns about `±1` of radius `3/2` lie in `restGroup o`. -/
theorem turn_mem (hc : c ∈ restPoints) (s : ℝ) : turn c (3 / 2) s ∈ restGroup o :=
  mem_restGroup_of_family o (F := turn c (3 / 2)) (contDiff_turn c)
    (fun t => contDiff_iff_contDiffAt.2 fun _ => contDiffAt_turnFun contDiffAt_const
      contDiffAt_const (contDiffAt_const (c := -t)) contDiffAt_id (by norm_num))
    (Homeomorph.ext (turnFun_zero c _)) (fun t _ hp => turn_apply_rest hc t hp) s

/-- The track of `0` under the turns about `±1`. -/
theorem turn_apply_zero (hc : c ∈ restPoints) (s : ℝ) :
    turn c (3 / 2) s 0 = c - c * Complex.exp ((2 * Real.pi * s : ℝ) * Complex.I) := by
  show turnFun c (3 / 2) s 0 = _
  have h : turnProfile c (3 / 2) 0 = 1 :=
    turnProfile_of_le (by rcases hc with rfl | rfl <;> norm_num)
  rw [turnFun, h, mul_one]
  ring

/-- A full turn fixes `0`. -/
theorem turn_one_zero (hc : c ∈ restPoints) : turn c (3 / 2) 1 0 = 0 := by
  rw [turn_apply_zero hc, mul_one, show ((2 * Real.pi : ℝ) : ℂ) * Complex.I =
    2 * Real.pi * Complex.I by push_cast; rfl, Complex.exp_two_pi_mul_I, mul_one, sub_self]

/-- A full turn inside a circle that stays away from the three points preserves them. -/
theorem turn_one_mem (hc : c ∈ restPoints) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    turn (c * (1 - t / 2 : ℝ)) (3 / 2 - 3 * t / 4) 1 ∈ diffeoGroup o points := by
  set m : ℂ := c * (1 - t / 2 : ℝ) with hm
  set r : ℝ := 3 / 2 - 3 * t / 4 with hr
  have hr0 : 1 / 8 < r := by simp only [hr]; linarith [ht.2]
  have hsm : ∀ k : ℝ, ContDiff ℝ ∞ (turn m r k) := fun k =>
    contDiff_iff_contDiffAt.2 fun _ => contDiffAt_turnFun contDiffAt_const contDiffAt_const
      contDiffAt_const contDiffAt_id hr0
  have hfix : ∀ p ∈ points, turn m r 1 p = p := fun p hp => by
    have h := turn_int_eq_self (c := m) (r := r) (z := p) ?_ 1
    · simpa using h
    · rw [hm, hr, Complex.norm_eq_sqrt_sq_add_sq]
      rcases hc with rfl | rfl <;> rcases hp with rfl | rfl | rfl <;>
        simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
          Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im, Complex.zero_re,
          Complex.zero_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, neg_zero, sub_zero,
          add_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          Real.sqrt_sq_eq_abs] <;>
        first
          | (left; rw [abs_le]; constructor <;> linarith [ht.1, ht.2])
          | (right; rw [le_abs]; left; linarith [ht.1, ht.2])
          | (right; rw [le_abs]; right; linarith [ht.1, ht.2])
  refine ⟨⟨⟨(hsm 1).contMDiff, (hsm (-1)).contMDiff, ?_⟩, ?_⟩, ?_⟩
  · exact preserves_of_family o (F := turn m r)
      (contDiff_iff_contDiffAt.2 fun _ => contDiffAt_turnFun contDiffAt_const contDiffAt_const
        contDiffAt_fst contDiffAt_snd hr0)
      (fun k => hsm (-k)) (Homeomorph.ext (turnFun_zero m r)) 1
  · intro x hx
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
    exact hx.elim
  · exact (image_congr hfix).trans (image_id' _)

/-- The twists about the circles of centre `c (1 - t/2)` and radius `3/2 - 3t/4` have one
class. -/
theorem mk_turn_eq (hc : c ∈ restPoints) (h₀ : turn c (3 / 2) 1 ∈ diffeoGroup o points)
    (h₁ : turn (c / 2) (3 / 4) 1 ∈ diffeoGroup o points) :
    (QuotientGroup.mk ⟨turn c (3 / 2) 1, h₀⟩ : Mod o points) =
      QuotientGroup.mk ⟨turn (c / 2) (3 / 4) 1, h₁⟩ := by
  have h := mk_eq_mk_of_family o
    (K := fun t : ℝ => turn (c * (1 - t / 2 : ℝ)) (3 / 2 - 3 * t / 4) 1) (a := 0) (b := 1)
    (fun t ht => turn_one_mem o hc (by rwa [uIcc_of_le zero_le_one] at ht)) fun t ht w =>
      contDiffAt_turnFun (X := ℝ × ℂ)
        (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp _
          (contDiffAt_const.sub (contDiffAt_fst.div_const 2))))
        (contDiffAt_const.sub ((contDiffAt_const.mul contDiffAt_fst).div_const 4))
        contDiffAt_const contDiffAt_snd
        (by rw [uIcc_of_le zero_le_one] at ht; simp only; linarith [ht.2])
  convert h using 4
  · simp
  · norm_num
  · push_cast; ring
  · norm_num

/-- The distance of a point of the band to its centre. -/
theorem norm_band_sub (p : Circle × Icc (0 : ℝ) 1) :
    ‖band c (5 / 8) (7 / 8) p - c‖ = 7 / 8 - (p.2 : ℝ) / 4 := by
  rw [band, add_sub_cancel_left, norm_smul, Circle.norm_coe, mul_one,
    Real.norm_of_nonneg (by linarith [p.2.2.2])]
  ring

/-- The band is an embedding. -/
theorem isEmbedding_band : Topology.IsEmbedding (band c (5 / 8) (7 / 8)) := by
  refine ((contMDiff_band c _ _).continuous.isClosedEmbedding ?_).isEmbedding
  intro p q h
  have h2 : (p.2 : ℝ) = q.2 := by
    have := congrArg (fun x => ‖x - c‖) h
    simp only [norm_band_sub] at this
    linarith
  have h1 : (p.1 : ℂ) = q.1 := by
    rw [band, band, h2, add_right_inj] at h
    exact smul_right_injective ℂ (by linarith [q.2.2.2] :
      7 / 8 - (7 / 8 - 5 / 8) * (q.2 : ℝ) ≠ 0) h
  exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)

/-- A turn read through the band is a twist of the annulus. -/
theorem turn_band (s : ℝ) (p : Circle × Icc (0 : ℝ) 1) :
    turn c (3 / 4) s (band c (5 / 8) (7 / 8) p) = band c (5 / 8) (7 / 8) (twist s p) := by
  show turnFun c (3 / 4) s _ = _
  have h : turnProfile c (3 / 4) (band c (5 / 8) (7 / 8) p) = profile p.2 := by
    rw [turnProfile, norm_band_sub]
    congr 1
    ring
  rw [turnFun, h, band, band, twist_apply, add_sub_cancel_left]
  push_cast [Circle.coe_mul, Circle.coe_exp, Complex.real_smul]
  ring

/-- The range of the band is the closed annulus. -/
theorem mem_range_band_iff {z : ℂ} :
    z ∈ range (band c (5 / 8) (7 / 8)) ↔ 5 / 8 ≤ ‖z - c‖ ∧ ‖z - c‖ ≤ 7 / 8 := by
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨p, rfl⟩
    rw [norm_band_sub]
    exact ⟨by linarith [p.2.2.2], by linarith [p.2.2.1]⟩
  · have hne : ‖z - c‖ ≠ 0 := by linarith
    refine ⟨(⟨(‖z - c‖⁻¹ : ℝ) • (z - c), ?_⟩,
      ⟨(7 / 8 - ‖z - c‖) * 4, by linarith, by linarith⟩), ?_⟩
    · rw [Submonoid.unitSphere, ← SetLike.mem_coe]
      simp [hne]
    · rw [band]
      show c + (7 / 8 - (7 / 8 - 5 / 8) * ((7 / 8 - ‖z - c‖) * 4)) • ((‖z - c‖⁻¹ : ℝ) • (z - c))
        = z
      rw [smul_smul, show (7 / 8 - (7 / 8 - 5 / 8) * ((7 / 8 - ‖z - c‖) * 4)) * ‖z - c‖⁻¹ = 1 by
        field_simp; ring, one_smul, add_sub_cancel]

/-- The core of the band is the circle of radius `3/4` about the centre. -/
theorem image_band_core :
    band c (5 / 8) (7 / 8) '' {p | (p.2 : ℝ) = 1 / 2} = sphere c (3 / 4) := by
  ext z
  rw [mem_sphere, dist_eq_norm]
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [norm_band_sub, hp]
    norm_num
  · intro hz
    obtain ⟨p, rfl⟩ := mem_range_band_iff.2 (⟨by rw [hz]; norm_num, by rw [hz]; norm_num⟩ :
      5 / 8 ≤ ‖z - c‖ ∧ ‖z - c‖ ≤ 7 / 8)
    refine ⟨p, ?_, rfl⟩
    rw [norm_band_sub] at hz
    show (p.2 : ℝ) = 1 / 2
    linarith

/-- The class of the full turn inside the circle of radius `3/4` about `±1/2` is, for one of the
two senses of rotation, the right-handed Dehn twist about that circle. -/
theorem exists_isDehnTwist_turn (hc : c ∈ restPoints)
    (h : turn (c / 2) (3 / 4) 1 ∈ diffeoGroup o points) :
    ∃ φ : Mod o points, IsDehnTwist o points (sphere (c / 2) (3 / 4)) φ ∧
      (φ = QuotientGroup.mk ⟨turn (c / 2) (3 / 4) 1, h⟩ ∨
        φ = (QuotientGroup.mk ⟨turn (c / 2) (3 / 4) 1, h⟩)⁻¹) := by
  set e := band (c / 2) (5 / 8) (7 / 8) with he
  have hsm : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℂ) ∞ e := contMDiff_band _ _ _
  have hd : Disjoint (range e) points := by
    rw [Set.disjoint_left]
    intro z hz hzP
    rw [he, mem_range_band_iff] at hz
    rcases hc with rfl | rfl <;> rcases hzP with rfl | rfl | rfl <;> norm_num at hz
  have hout : ∀ x, x ∉ range e → turn (c / 2) (3 / 4) 1 x = x := fun x hx => by
    have h := turn_int_eq_self (c := c / 2) (r := 3 / 4) (z := x) ?_ 1
    · simpa using h
    · by_contra hh
      rw [not_or, not_le, not_le] at hh
      exact hx (mem_range_band_iff.2 ⟨by linarith [hh.1], by linarith [hh.2]⟩)
  rcases Manifold.Orientation.eq_or_eq_neg o PlanarDomain.planeOrientation with ho | ho
  · refine ⟨QuotientGroup.mk ⟨_, h⟩, ⟨e, ⟨_, h⟩,
      isEmbedding_band, hsm, ?_, hd, image_band_core, turn_band 1, hout, rfl⟩, Or.inl rfl⟩
    rw [ho]
    exact preserves_band _ (by norm_num) (by norm_num)
  · let ι : Circle × Icc (0 : ℝ) 1 → Circle × Icc (0 : ℝ) 1 := Prod.map (fun z => z⁻¹) id
    have hιι : ∀ p, ι (ι p) = p := fun p => Prod.ext (inv_inv _) rfl
    have hιsm : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡∂ 1)) ∞ ι :=
      ((contMDiff_inv (𝓡 1) ∞).comp contMDiff_fst).prodMk contMDiff_snd
    have hιemb : Topology.IsEmbedding ι :=
      (Homeomorph.mk ⟨ι, ι, hιι, hιι⟩ hιsm.continuous hιsm.continuous).isEmbedding
    have hιor : (circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves
        (-(circleOrientation.prod (Manifold.Orientation.icc 0 1))) ι := by
      rw [← Manifold.Orientation.neg_prod]
      exact Manifold.Orientation.Preserves.prodMap reverses_circleOrientation_inv
        (fun x => Manifold.Orientation.preservesAt_id _ x)
        ((contMDiff_inv (𝓡 1) 1).mdifferentiable one_ne_zero) mdifferentiable_id
    have hor : (-(circleOrientation.prod (Manifold.Orientation.icc 0 1))).Preserves o e := by
      rw [ho, Manifold.Orientation.neg_preserves_iff, Manifold.Orientation.reverses_neg_iff]
      exact preserves_band _ (by norm_num) (by norm_num)
    have hrange : range (e ∘ ι) = range e := (Function.Involutive.surjective hιι).range_comp _
    refine ⟨(QuotientGroup.mk ⟨_, h⟩)⁻¹, ⟨e ∘ ι, ⟨_, h⟩⁻¹, isEmbedding_band.comp hιemb,
      hsm.comp hιsm, fun x => ?_, ?_, ?_, ?_, ?_, rfl⟩, Or.inr rfl⟩
    · exact Manifold.Orientation.PreservesAt.comp (hor (ι x)) (hιor x)
        (hsm.mdifferentiableAt (by simp)) (hιsm.mdifferentiableAt (by simp))
    · rw [hrange]; exact hd
    · rw [← image_band_core, image_comp]
      congr 1
      ext p
      exact ⟨fun ⟨q, hq, e⟩ => e ▸ hq, fun hp => ⟨ι p, hp, hιι p⟩⟩
    · intro p
      show (turn (c / 2) (3 / 4) 1).symm (e (ι p)) = e (ι (twist 1 p))
      rw [Homeomorph.symm_apply_eq, he, turn_band]
      congr 1
      simp only [ι, twist_apply, Prod.map_apply, id_eq]
      exact Prod.ext (by simp [mul_comm]) rfl
    · intro x hx
      rw [hrange] at hx
      show (turn (c / 2) (3 / 4) 1).symm x = x
      rw [Homeomorph.symm_apply_eq, hout x hx]

/-- The class of the full turn about `±1` is the transition class at `±2`. -/
theorem mk_turn_eq_transition (hc : c ∈ restPoints) {σ : Bool} (hσ : c = -(sign σ : ℂ)) :
    (QuotientGroup.mk ⟨turn c (3 / 2) 1, mem_diffeoGroup_points o (turn_mem o hc 1)
        (turn_one_zero hc)⟩ : Mod o points) =
      transition o (!σ) σ (2 * c) (by rcases hc with rfl | rfl <;> norm_num) := by
  have hs : sign σ * c.re = -1 ∧ c.im = 0 := by
    rw [hσ]; constructor <;> simp [sign_mul_self]
  have hz : ∀ t : ℝ, turn c (3 / 2) t 0 =
      ⟨c.re * (1 - Real.cos (2 * Real.pi * t)), -(c.re * Real.sin (2 * Real.pi * t))⟩ := fun t => by
    rw [turn_apply_zero hc]
    generalize 2 * Real.pi * t = θ
    refine Complex.ext ?_ ?_
    · simp [Complex.exp_ofReal_mul_I_re, hs.2]
      ring
    · simp [Complex.exp_ofReal_mul_I_im, hs.2]
  have hdom : ∀ (τ : Bool) (t : ℝ), 0 ≤ sign τ * sign σ * Real.sin (2 * Real.pi * t) →
      turn c (3 / 2) t 0 ∈ domain τ := fun τ t ht => by
    show 0 < sign τ * (turn c (3 / 2) t 0).im ∨ (turn c (3 / 2) t 0).re ^ 2 ≠ 1
    rw [hz]
    show 0 < sign τ * -(c.re * Real.sin (2 * Real.pi * t)) ∨
      (c.re * (1 - Real.cos (2 * Real.pi * t))) ^ 2 ≠ 1
    have hc1 : c.re = -sign σ := by rw [hσ]; simp
    rw [hc1]
    rcases ht.lt_or_eq with h | h
    · exact Or.inl (by nlinarith)
    · refine Or.inr ?_
      have h0 : Real.sin (2 * Real.pi * t) = 0 := by
        rcases mul_eq_zero.1 h.symm with h | h
        · cases τ <;> cases σ <;> simp [sign] at h
        · exact h
      rcases Real.sin_eq_zero_iff_cos_eq.1 h0 with hc | hc <;>
        rw [hc, mul_pow, neg_sq, sq (sign σ), sign_mul_self] <;> norm_num
  have hsm := contDiff_turn c
  have hF := turn_mem o hc
  have hA : ∀ t ∈ uIcc (0 : ℝ) (1 / 2), turn c (3 / 2) t 0 ∈ domain σ := fun t ht => by
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ht
    refine hdom σ t ?_
    rw [sign_mul_self, one_mul]
    exact Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos, ht.1])
      (by nlinarith [Real.pi_pos, ht.2])
  have hB : ∀ t ∈ uIcc (1 / 2 : ℝ) 1, turn c (3 / 2) t 0 ∈ domain (!σ) := fun t ht => by
    rw [uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at ht
    refine hdom (!σ) t ?_
    have h : 0 ≤ Real.sin (2 * Real.pi * t - Real.pi) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos, ht.1])
        (by nlinarith [Real.pi_pos, ht.2])
    rw [Real.sin_sub_pi] at h
    cases σ <;> simp [sign] <;> linarith
  have h00 : turn c (3 / 2) 0 0 = 0 := turnFun_zero c _ 0
  have h12 : turn c (3 / 2) (1 / 2) 0 = 2 * c := by
    rw [turn_apply_zero hc, show (2 * Real.pi * (1 / 2) : ℝ) = Real.pi by ring,
      Complex.exp_pi_mul_I]
    ring
  have hre : (turn c (3 / 2) (1 / 2) 0).re ^ 2 ≠ 1 := by
    rw [h12]; rcases hc with rfl | rfl <;> norm_num
  have e1 := correctClass_eq_of_track o hF hsm hA
  have e2 := correctClass_eq_of_track o hF hsm hB
  have e3 : correctClass o σ (turn c (3 / 2) 0) (hF 0) (hA 0 left_mem_uIcc) = 1 := by
    rw [correctClass_of_zero o (hF 0) h00, QuotientGroup.eq_one_iff]
    convert one_mem (smoothIsotopicToOne o points)
    exact Homeomorph.ext (turnFun_zero c _)
  rw [← correctClass_of_zero o (hF 1) (turn_one_zero hc) (hB 1 right_mem_uIcc), ← e2,
    correctClass_eq_transition_mul o (hF _) _ (hA _ right_mem_uIcc) hre, ← e1, e3, mul_one]
  congr 1

/-- An isotopy preserving `{-1, 1}` that ends at the identity fixes both points. -/
theorem smoothIsotopicThrough_restGroup {f : ℂ ≃ₜ ℂ}
    (h : SmoothIsotopicThrough 𝓘(ℝ, ℂ) (diffeoGroup o restPoints) f 1) :
    SmoothIsotopicThrough 𝓘(ℝ, ℂ) (restGroup o) f 1 := by
  obtain ⟨F, hF, hs, hF0, hF1⟩ := h
  refine ⟨F, fun t => ⟨hF t, fun p hp => ?_⟩, hs, hF0, hF1⟩
  have hmem : ∀ u, F u p ∈ restPoints := fun u => by
    have e : F u '' restPoints = restPoints := (hF u).2
    rw [← e]
    exact mem_image_of_mem _ hp
  have hc : Continuous fun u => F u p := hs.continuous.comp (Continuous.prodMk_left p)
  have hfin : (range fun u => F u p).Finite :=
    Set.Finite.subset (by simp) (range_subset_iff.2 hmem)
  have hsub : (range fun u => F u p).Subsingleton :=
    hfin.countable.isTotallyDisconnected _ Subset.rfl (isPreconnected_range hc)
  have h1 : F t p = F 1 p := hsub ⟨t, rfl⟩ ⟨1, rfl⟩
  rw [h1, hF1, Homeomorph.one_apply]

/-- A twist of the pair generating the kernel: one about the circle round `c` and `0` that lies
in the kernel and whose powers include the transition class at `2c`. -/
theorem exists_isDehnTwist_kernel {d : ℂ} (hd : d ∈ restPoints) :
    ∃ φ : Mod o points, IsDehnTwist o points (sphere (d / 2) (3 / 4)) φ ∧
      (∀ G : Subgroup (Mod o points), φ ∈ G → (QuotientGroup.mk ⟨turn d (3 / 2) 1,
        mem_diffeoGroup_points o (turn_mem o hd 1) (turn_one_zero hd)⟩ : Mod o points) ∈ G) ∧
      ∃ f : diffeoGroup o points, QuotientGroup.mk f = φ ∧ (f : ℂ ≃ₜ ℂ) 0 = 0 ∧
        ∃ hf : (f : ℂ ≃ₜ ℂ) ∈ diffeoGroup o restPoints,
          (QuotientGroup.mk (⟨(f : ℂ ≃ₜ ℂ), hf⟩ : diffeoGroup o restPoints) :
            Mod o restPoints) = 1 := by
  have h₀ := mem_diffeoGroup_points o (turn_mem o hd 1) (turn_one_zero hd)
  have h₁ : turn (d / 2) (3 / 4) 1 ∈ diffeoGroup o points := by
    have h := turn_one_mem o hd (t := 1) ⟨zero_le_one, le_rfl⟩
    convert h using 2
    · push_cast; ring
    · norm_num
  obtain ⟨φ, hφ, hcl⟩ := exists_isDehnTwist_turn o hd h₁
  rw [← mk_turn_eq o hd h₀ h₁] at hcl
  have hmem : turn d (3 / 2) 1 ∈ diffeoGroup o restPoints := (turn_mem o hd 1).1
  have hone : (QuotientGroup.mk (⟨turn d (3 / 2) 1, hmem⟩ : diffeoGroup o restPoints) :
      Mod o restPoints) = 1 := by
    rw [QuotientGroup.eq_one_iff, mem_smoothIsotopicToOne]
    exact SmoothIsotopicThrough.symm ⟨turn d (3 / 2), fun t => (turn_mem o hd t).1,
      contMDiff_prod_iff.2 (contDiff_turn d), Homeomorph.ext (turnFun_zero d _), rfl⟩
  refine ⟨φ, hφ, fun G hG => ?_, ?_⟩
  · rcases hcl with e | e
    · exact e ▸ hG
    · exact inv_mem_iff.1 (e ▸ hG)
  · rcases hcl with e | e
    · exact ⟨⟨_, h₀⟩, e.symm, turn_one_zero hd, hmem, hone⟩
    · refine ⟨⟨_, h₀⟩⁻¹, by rw [e]; rfl, ?_, inv_mem hmem, ?_⟩
      · show (turn d (3 / 2) 1).symm 0 = 0
        rw [Homeomorph.symm_apply_eq, turn_one_zero hd]
      · show (QuotientGroup.mk (⟨turn d (3 / 2) 1, hmem⟩⁻¹ : diffeoGroup o restPoints) :
          Mod o restPoints) = 1
        rw [QuotientGroup.mk_inv, hone, inv_one]

/-- **Point pushes of the middle point are the products of two twists.**  There are Dehn twists
about the circles of radius `3/4` about `-1/2` and about `1/2` such that the subgroup they
generate consists of the classes of the diffeomorphisms fixing `0` whose class relative to `-1`
and `1` alone is trivial. -/
theorem exists_isDehnTwist_pair :
    ∃ a b : Mod o points,
      IsDehnTwist o points (sphere (-1 / 2 : ℂ) (3 / 4)) a ∧
      IsDehnTwist o points (sphere (1 / 2 : ℂ) (3 / 4)) b ∧
      ∀ x : Mod o points, x ∈ Subgroup.closure {a, b} ↔
        ∃ f : diffeoGroup o points, QuotientGroup.mk f = x ∧ (f : ℂ ≃ₜ ℂ) 0 = 0 ∧
          ∃ hf : (f : ℂ ≃ₜ ℂ) ∈ diffeoGroup o restPoints,
            (QuotientGroup.mk (⟨(f : ℂ ≃ₜ ℂ), hf⟩ : diffeoGroup o restPoints) :
              Mod o restPoints) = 1 := by
  obtain ⟨a, ha, haG, hak⟩ := exists_isDehnTwist_kernel o (d := -1) (Or.inl rfl)
  obtain ⟨b, hb, hbG, hbk⟩ := exists_isDehnTwist_kernel o (d := 1) (Or.inr rfl)
  refine ⟨a, b, ha, hb, fun x => ⟨fun hx => ?_, ?_⟩⟩
  · induction hx using Subgroup.closure_induction with
    | mem y hy =>
      rcases hy with rfl | rfl
      exacts [hak, hbk]
    | one => exact ⟨1, rfl, rfl, one_mem _, rfl⟩
    | mul y z _ _ hy hz =>
      obtain ⟨f, rfl, hf0, hf, hf1⟩ := hy
      obtain ⟨g, rfl, hg0, hg, hg1⟩ := hz
      refine ⟨f * g, rfl, ?_, mul_mem hf hg, ?_⟩
      · show (f : ℂ ≃ₜ ℂ) ((g : ℂ ≃ₜ ℂ) 0) = 0
        rw [hg0, hf0]
      · show (QuotientGroup.mk (⟨_, hf⟩ * ⟨_, hg⟩ : diffeoGroup o restPoints) :
          Mod o restPoints) = 1
        rw [QuotientGroup.mk_mul, hf1, hg1, one_mul]
    | inv y _ hy =>
      obtain ⟨f, rfl, hf0, hf, hf1⟩ := hy
      refine ⟨f⁻¹, rfl, ?_, inv_mem hf, ?_⟩
      · show (f : ℂ ≃ₜ ℂ).symm 0 = 0
        rw [Homeomorph.symm_apply_eq, hf0]
      · show (QuotientGroup.mk (⟨_, hf⟩⁻¹ : diffeoGroup o restPoints) : Mod o restPoints) = 1
        rw [QuotientGroup.mk_inv, hf1, inv_one]
  · rintro ⟨f, rfl, h0, hf, h1⟩
    rw [QuotientGroup.eq_one_iff, mem_smoothIsotopicToOne] at h1
    obtain ⟨F, hF, hs, hF0, hF1⟩ := (smoothIsotopicThrough_restGroup o h1).symm
    have hz : F 1 0 = 0 := by rw [hF1]; exact h0
    have el := mk_turn_eq_transition o (c := -1) (Or.inl rfl) (σ := true) (by simp [sign])
    have er := mk_turn_eq_transition o (c := 1) (Or.inr rfl) (σ := false) (by simp [sign])
    have h2 : (2 : ℂ) * -1 = -2 := by norm_num
    simp only [h2, Bool.not_true] at el
    simp only [mul_one, Bool.not_false] at er
    have h := mk_mem_of_family (G := Subgroup.closure {a, b})
      (el ▸ haG _ (Subgroup.subset_closure (Or.inl rfl)))
      (er ▸ hbG _ (Subgroup.subset_closure (Or.inr rfl)))
      hF (contMDiff_prod_iff.1 hs) hF0 hz
    convert h using 2
    exact Subtype.ext hF1.symm

end Surface.ThreePointPlane

end
