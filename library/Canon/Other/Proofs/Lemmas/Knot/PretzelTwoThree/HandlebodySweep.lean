import Canon.Other.Proofs.Lemmas.Knot.Isotopy.Flow
import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.HandlebodyBand
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Sweeping compact sets off the band outside the bottom arc

Turning the two numbers in opposite senses carries the band outside the bottom arc along itself.
An isotopy that fixes the knot and turns away from the middle of the arc carries a compact set off
the outer circle, the knot and the segment above the middle of the arc off the band as well.

## Main definitions

* `Canon.PretzelTwoThree.oppositeTurn`

## Main results

* `Canon.PretzelTwoThree.exists_bandSweep`
-/

noncomputable section

open Real Set Function
open scoped ContDiff Topology
open Canon.Skein (unitLoop unitLoop_eq norm_unitLoop contDiff_unitLoop hasDerivAt_unitLoop)

namespace Canon.PretzelTwoThree

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {n : ℤ}

/-! ### The angles of the bottom arc -/

lemma antitone_capAngle : Antitone capAngle := fun a b h => by
  have : capShare a ≤ capShare b := smoothTransition.monotone (by gcongr)
  rw [capAngle, capAngle]
  linarith

lemma capShare_one_sub (θ : ℝ) : capShare (1 - θ) = 1 - capShare θ := by
  rw [capShare, capShare, step, step,
    show ((1 - θ) - 9 / 20) / (11 / 20 - 9 / 20) = 1 - (θ - 9 / 20) / (11 / 20 - 9 / 20) by ring]
  generalize (θ - 9 / 20) / (11 / 20 - 9 / 20) = x
  rw [smoothTransition, smoothTransition, sub_sub_cancel, eq_sub_iff_add_eq,
    add_comm (expNegInvGlue (1 - x)) (expNegInvGlue x), ← add_div,
    add_comm (expNegInvGlue (1 - x)) (expNegInvGlue x), div_self]
  exact (smoothTransition.pos_denom x).ne'

lemma capAngle_one_sub (θ : ℝ) : capAngle (1 - θ) = -capAngle θ := by
  rw [capAngle, capAngle, capShare_one_sub]; ring

lemma capAngle_half : capAngle (1 / 2) = 0 := by
  have := capAngle_one_sub (1 / 2)
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at this
  linarith

lemma strictAntiOn_capAngle : StrictAntiOn capAngle (Icc (9 / 20) (11 / 20)) :=
  fun a ha b hb h => by
    have : capShare a < capShare b := step_strictMonoOn (by norm_num) ha hb h
    rw [capAngle, capAngle]
    linarith

lemma exists_capAngle_eq {σ : ℝ} (h : σ ∈ Icc (-(1 / 4) : ℝ) (1 / 4)) :
    ∃ θ ∈ Icc (9 / 20 : ℝ) (11 / 20), capAngle θ = σ := by
  have e1 : capAngle (9 / 20) = 1 / 4 := by
    rw [capAngle, capShare, step_of_le (by norm_num) le_rfl]; norm_num
  have e2 : capAngle (11 / 20) = -(1 / 4) := by
    rw [capAngle, capShare, step_of_ge (by norm_num) le_rfl]; norm_num
  exact intermediate_value_Icc' (by norm_num) continuous_capAngle.continuousOn (by rwa [e1, e2])

/-- Along the bottom arc the distance grows towards the middle. -/
lemma knotRadius_le_of_cos_le {θ θ' : ℝ} (h : θ ∈ Icc (9 / 20 : ℝ) (11 / 20))
    (h' : θ' ∈ Icc (9 / 20 : ℝ) (11 / 20))
    (hc : cos (2 * π * capAngle θ) ≤ cos (2 * π * capAngle θ')) :
    knotRadius θ ≤ knotRadius θ' := by
  have key : ∀ x ∈ Icc (9 / 20 : ℝ) (11 / 20), ∃ y ∈ Icc (9 / 20 : ℝ) (1 / 2),
      knotRadius y = knotRadius x ∧ cos (2 * π * capAngle y) = cos (2 * π * capAngle x) :=
    fun x hx => by
      rcases le_total x (1 / 2) with a | a
      · exact ⟨x, ⟨hx.1, a⟩, rfl, rfl⟩
      · exact ⟨1 - x, ⟨by linarith [hx.2], by linarith⟩, knotRadius_one_sub x,
          by rw [capAngle_one_sub, mul_neg, cos_neg]⟩
  obtain ⟨y, hy, e, ec⟩ := key θ h
  obtain ⟨y', hy', e', ec'⟩ := key θ' h'
  rw [← e, ← e']
  rw [← ec, ← ec'] at hc
  refine knotRadius_le_of_le (by linarith [hy.1]) (not_lt.1 fun hlt => hc.not_gt ?_) hy'.2
  have h0 : 0 ≤ capAngle y := capAngle_half ▸ antitone_capAngle hy.2
  have h1 := (capAngle_mem y').2
  have h2 := strictAntiOn_capAngle ⟨hy'.1, by linarith [hy'.2]⟩ ⟨hy.1, by linarith [hy.2]⟩ hlt
  exact cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith [pi_pos])
    (by nlinarith [pi_pos])

/-- Outside the arc the band misses the knot. -/
lemma pairPoint_capPair_notMem {θ r : ℝ} (hθ : θ ∈ Icc (9 / 20 : ℝ) (11 / 20))
    (h : knotRadius θ < r) (h1 : r < 1) : pairPoint (capPair θ r) ∉ (modelKnot n).1.image := by
  intro hm
  obtain ⟨φ, hφ, e⟩ := mem_image_modelKnot_iff.1 hm
  have hb := knotRadius_bottom_le hθ
  have h9 := knotRadius_bottom.1
  have hr0 : 0 < r := by linarith
  have hq : 0 < √(1 - r ^ 2) := sqrt_pos.2 (by nlinarith)
  rw [spacePair_pairPoint (z := capPair θ r) (torusPair_mem hr0.le h1 _).1 (by
    simp [capPair, torusPair, norm_unitLoop, abs_of_pos hq, abs_of_pos hr0,
      sq_sqrt (show (0 : ℝ) ≤ 1 - r ^ 2 by nlinarith)]), pairCoord_modelVector] at e
  have hφ0 : 0 ≤ knotRadius φ :=
    mul_nonneg (by norm_num) (sin_nonneg_of_nonneg_of_le_pi (mul_nonneg pi_pos.le hφ.1)
      (mul_le_of_le_one_right pi_pos.le hφ.2.le))
  have e2 : r = knotRadius φ := by
    have := congrArg (fun z : ℂ × ℂ => ‖z.2‖) e
    simpa [capPair, torusPair, norm_unitLoop, abs_of_nonneg hφ0, abs_of_pos hr0] using this
  subst e2
  have hcap : φ ∈ Icc (9 / 20 : ℝ) (11 / 20) := by
    refine ⟨not_lt.1 fun hlt => ?_, not_lt.1 fun hlt => ?_⟩
    · linarith [knotRadius_le_of_le hφ.1 hlt.le (by norm_num)]
    · have := knotRadius_le_of_le (a := 1 - φ) (b := 9 / 20) (by linarith [hφ.2]) (by linarith)
        (by norm_num)
      rw [knotRadius_one_sub] at this
      linarith
  rw [torusPair_modelAngles_cap hcap] at e
  obtain ⟨-, k, l, hk⟩ := exists_int_of_torusPair_eq ⟨hr0, h1⟩ ⟨hr0, h1⟩ e
  simp only [Prod.mk_add_mk, Prod.mk.injEq] at hk
  have hlt : (k : ℝ) < ((1 : ℤ) : ℝ) ∧ ((-1 : ℤ) : ℝ) < k := by
    push_cast
    constructor <;> linarith [(capAngle_mem θ).1, (capAngle_mem θ).2, (capAngle_mem φ).1,
      (capAngle_mem φ).2, hk.1]
  have hk0 : k = 0 := by
    have := Int.cast_lt.1 hlt.1
    have := Int.cast_lt.1 hlt.2
    omega
  rw [hk0, Int.cast_zero, add_zero, add_right_inj] at hk
  exact h.ne (congrArg knotRadius (strictAntiOn_capAngle.injOn hθ hcap hk.1))

/-! ### The turn -/

/-- The velocity of the turn of the first number forwards and the second backwards. -/
def oppositeTurn (p : E) : E :=
  (2 * π) • !₂[-p 1 - p 0 * p 2, p 0 - p 1 * p 2, (p 0 ^ 2 + p 1 ^ 2 - p 2 ^ 2 - 1) / 2]

lemma contDiff_oppositeTurn : ContDiff ℝ ∞ oppositeTurn := by
  refine ContDiff.const_smul _ (contDiff_euclidean.2 fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

lemma spacePair_eq (p : E) : spacePair p =
    ((2 * ((p 0 : ℂ) + p 1 * Complex.I)) / ((sqLength p + 1 : ℝ) : ℂ),
      (2 * (p 2 : ℂ) + ((sqLength p - 1 : ℝ) : ℂ) * Complex.I) / ((sqLength p + 1 : ℝ) : ℂ)) := by
  refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;>
    simp only [Complex.div_ofReal_re, Complex.div_ofReal_im] <;>
    simp [spacePair, pairCoord, toSphereThree, SphereThree.mk']

lemma hasDerivAt_spacePair {c : ℝ → E} {t k : ℝ}
    (h : HasDerivAt c (k • oppositeTurn (c t)) t) :
    HasDerivAt (fun u => (spacePair (c u)).1)
        ((spacePair (c t)).1 * ((2 * π * k : ℝ) * Complex.I)) t ∧
      HasDerivAt (fun u => (spacePair (c u)).2)
        (-((spacePair (c t)).2 * ((2 * π * k : ℝ) * Complex.I))) t := by
  have hi : ∀ i, HasDerivAt (fun u => c u i) ((k • oppositeTurn (c t)) i) t := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t h
  have h0 : HasDerivAt (fun u => c u 0) (k * (2 * π * (-c t 1 - c t 0 * c t 2))) t :=
    (hi 0).congr_deriv (by simp [oppositeTurn])
  have h1 : HasDerivAt (fun u => c u 1) (k * (2 * π * (c t 0 - c t 1 * c t 2))) t :=
    (hi 1).congr_deriv (by simp [oppositeTurn])
  have h2 : HasDerivAt (fun u => c u 2)
      (k * (2 * π * ((c t 0 ^ 2 + c t 1 ^ 2 - c t 2 ^ 2 - 1) / 2))) t :=
    (hi 2).congr_deriv (by simp [oppositeTurn])
  have hN : HasDerivAt (fun u => sqLength (c u))
      (-(2 * π * k * c t 2 * (sqLength (c t) + 1))) t :=
    (((h0.fun_pow 2).fun_add (h1.fun_pow 2)).fun_add (h2.fun_pow 2)).congr_deriv
      (by simp [sqLength]; ring)
  have hne : ((sqLength (c t) + 1 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (sqLength_add_one_pos _).ne'
  have hI := Complex.I_mul_I
  have hsq : (sqLength (c t) : ℂ) =
      (c t 0 : ℂ) ^ 2 + (c t 1 : ℂ) ^ 2 + (c t 2 : ℂ) ^ 2 := by
    simp [sqLength]
  constructor <;> simp only [spacePair_eq]
  · refine (((h0.ofReal_comp.fun_add (h1.ofReal_comp.mul_const Complex.I)).const_mul 2).fun_div
      (hN.add_const 1).ofReal_comp hne).congr_deriv ?_
    push_cast at hne ⊢
    field_simp
    linear_combination (-(k : ℂ) * c t 1) * hI
  · refine (((h2.ofReal_comp.const_mul 2).fun_add
      ((hN.sub_const 1).ofReal_comp.mul_const Complex.I)).fun_div
      (hN.add_const 1).ofReal_comp hne).congr_deriv ?_
    push_cast at hne ⊢
    field_simp
    linear_combination (k : ℂ) * ((sqLength (c t) : ℂ) - 1) * hI - (k : ℂ) * hsq

/-- A trajectory of a multiple of the turn is a turn by the integral of the multiple. -/
lemma exists_turnAngle {c : ℝ → E} {a : E → ℝ} (ha : Continuous a)
    (h : ∀ t, HasDerivAt c (a (c t) • oppositeTurn (c t)) t) :
    ∃ Φ : ℝ → ℝ, (∀ t, HasDerivAt Φ (a (c t)) t) ∧ ∀ t,
      (spacePair (c t)).1 = (spacePair (c 0)).1 * unitLoop (Φ t) ∧
        (spacePair (c t)).2 = (spacePair (c 0)).2 * unitLoop (-Φ t) := by
  have hac : Continuous fun t => a (c t) :=
    ha.comp (continuous_iff_continuousAt.2 fun t => (h t).continuousAt)
  have hΦ : ∀ t, HasDerivAt (fun u => ∫ s in (0 : ℝ)..u, a (c s)) (a (c t)) t := fun t =>
    (hac.integral_hasStrictDerivAt 0 t).hasDerivAt
  refine ⟨_, hΦ, fun t => ?_⟩
  set Φ := fun u => ∫ s in (0 : ℝ)..u, a (c s)
  have hΦ0 : Φ 0 = 0 := intervalIntegral.integral_same
  have d1 : ∀ u, HasDerivAt (fun u => (spacePair (c u)).1 * unitLoop (-Φ u)) 0 u := fun u =>
    ((hasDerivAt_spacePair (h u)).1.fun_mul
      ((hasDerivAt_unitLoop _).scomp u (hΦ u).fun_neg)).congr_deriv
      (by simp only [Complex.real_smul, comp_apply]; push_cast; ring)
  have d2 : ∀ u, HasDerivAt (fun u => (spacePair (c u)).2 * unitLoop (Φ u)) 0 u := fun u =>
    ((hasDerivAt_spacePair (h u)).2.fun_mul
      ((hasDerivAt_unitLoop _).scomp u (hΦ u))).congr_deriv
      (by simp only [Complex.real_smul, comp_apply]; push_cast; ring)
  have e1 := is_const_of_deriv_eq_zero (fun u => (d1 u).differentiableAt)
    (fun u => (d1 u).deriv) t 0
  have e2 := is_const_of_deriv_eq_zero (fun u => (d2 u).differentiableAt)
    (fun u => (d2 u).deriv) t 0
  simp only [hΦ0, neg_zero, unitLoop_zero, mul_one] at e1 e2
  constructor
  · rw [← e1, mul_assoc, ← unitLoop_add, neg_add_cancel, unitLoop_zero, mul_one]
  · rw [← e2, mul_assoc, ← unitLoop_add, add_neg_cancel, unitLoop_zero, mul_one]

/-- The second coordinate is within one bound only on a bounded set. -/
lemma isCompact_setOf_norm_snd_le {b : ℝ} (hb : b < 1) :
    IsCompact {p : E | ‖(spacePair p).2‖ ^ 2 ≤ b} := by
  refine Metric.isCompact_of_isClosed_isBounded
    (isClosed_le (contDiff_spacePair.continuous.snd.norm.pow 2) continuous_const)
    ((Metric.isBounded_closedBall (x := (0 : E)) (r := 4 / (1 - b) + 1)).subset fun p hp => ?_)
  rw [mem_closedBall_zero_iff]
  have h1 := norm_sq_spacePair p
  have hN : ‖p‖ ^ 2 = sqLength p := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [sqLength]
  have hz : ‖(spacePair p).1‖ ^ 2 = 4 * (p 0 ^ 2 + p 1 ^ 2) / (sqLength p + 1) ^ 2 := by
    simp [spacePair, pairCoord, toSphereThree, SphereThree.mk', Complex.sq_norm,
      Complex.normSq_apply]
    field_simp
    ring
  have hpos := sqLength_add_one_pos p
  have hle : (1 - b) * (sqLength p + 1) ≤ 4 := by
    have h2 : 1 - b ≤ 4 * (p 0 ^ 2 + p 1 ^ 2) / (sqLength p + 1) ^ 2 := by
      rw [← hz]; linarith [hp.out]
    rw [le_div_iff₀ (by positivity)] at h2
    have h3 : p 0 ^ 2 + p 1 ^ 2 ≤ sqLength p + 1 := by simp [sqLength]; nlinarith [sq_nonneg (p 2)]
    refine le_of_mul_le_mul_right (le_trans (le_of_eq ?_) (h2.trans ?_)) hpos
    · ring
    · nlinarith
  have : sqLength p + 1 ≤ 4 / (1 - b) := by rw [le_div_iff₀ (by linarith)]; linarith
  nlinarith [norm_nonneg p]

/-- A compact set off the outer circle, the knot and the segment above the middle of the bottom
arc is carried off the band by an isotopy that fixes the knot and keeps the outer circle. -/
theorem exists_bandSweep (n : ℤ) {C : Set E} (hC : IsCompact C) (hCd : C ⊆ spaceDomain)
    (hCK : Disjoint C (modelKnot n).1.image)
    (hτ : ∀ p ∈ C, 19 / 20 < ‖(spacePair p).2‖ →
      spacePair p ≠ torusPair (1 / 2, 1 / 2) ‖(spacePair p).2‖) :
    ∃ φ : AmbientIsotopy, (∀ t, ∀ q ∈ (modelKnot n).1.image, φ.toFun t q = q) ∧
      (∀ t, MapsTo (φ.toFun t) spaceDomain spaceDomain) ∧
      MapsTo (φ.toFun 1) C ((spaceDomain : Set E) \ (capBand ∪ (modelKnot n).1.image)) := by
  set K := (modelKnot n).1.image
  have hKc : IsClosed K := (modelKnot n).1.isCompact_image.isClosed
  obtain ⟨G, hGs, hGd, hGr⟩ := hKc.isOpen_compl.exists_contDiff_support_eq (n := ⊤)
  obtain ⟨S₁, hS₁0, hS₁1, hS₁⟩ :
      ∃ S, 0 ≤ S ∧ S < 1 ∧ ∀ p ∈ C, ‖(spacePair p).2‖ ^ 2 ≤ S := by
    rcases C.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, le_rfl, one_pos, by simp⟩
    obtain ⟨q, hq, hmax⟩ := hC.exists_isMaxOn hne
      (contDiff_spacePair.continuous.snd.norm.pow 2).continuousOn
    refine ⟨_, sq_nonneg _, ?_, fun p hp => hmax hp⟩
    show ‖(spacePair q).2‖ ^ 2 < 1
    nlinarith [(spacePair_mem (hCd hq)).2, norm_nonneg (spacePair q).2]
  set S₂ := (1 + S₁) / 2 with hS₂
  have h12 : S₁ < S₂ := by linarith
  set χ : E → ℝ := fun p => step (18 / 25) (4 / 5) (‖(spacePair p).2‖ ^ 2) *
    (1 - step S₁ S₂ (‖(spacePair p).2‖ ^ 2)) * G p with hχ
  set a : E → ℝ := fun p => χ p * -(spacePair p).1.im with haV
  set V : E → E := fun p => a p • oppositeTurn p with hV
  have hS : ContDiff ℝ ∞ fun p : E => ‖(spacePair p).2‖ ^ 2 := by
    have := contDiff_spacePair.snd
    exact this.norm_sq ℝ
  have hGd' : ContDiff ℝ ∞ G := hGd
  have hχs : ContDiff ℝ ∞ χ :=
    (((contDiff_step _ _).comp hS).mul
      (contDiff_const.sub ((contDiff_step _ _).comp hS))).mul hGd'
  have has : ContDiff ℝ ∞ a :=
    hχs.mul (Complex.imCLM.contDiff.comp contDiff_spacePair.fst).neg
  have hVs : ContDiff ℝ ∞ V := has.smul contDiff_oppositeTurn
  have hVc : HasCompactSupport V := by
    refine HasCompactSupport.intro (isCompact_setOf_norm_snd_le (b := S₂) (by linarith))
      fun p hp => ?_
    simp [hV, haV, hχ, step_of_ge h12 (not_le.1 hp).le]
  have hχ0 : ∀ p, 0 ≤ χ p := fun p => mul_nonneg (mul_nonneg (step_nonneg _ _ _)
    (sub_nonneg.2 (step_le_one _ _ _))) (hGr ⟨p, rfl⟩).1
  obtain ⟨ψ, hψ, -⟩ := AmbientIsotopy.exists_flowsAlong hVs hVc
  have hfix : ∀ t, ∀ q ∈ K, ψ.toFun t q = q := fun t q hq => by
    refine hψ.toFun_eq_self hVs hVc ?_ t
    have : G q = 0 := notMem_support.1 (by rw [hGs]; exact not_not.2 hq)
    simp [hV, haV, hχ, this]
  have hKfix : ∀ p t, ψ.toFun t p ∈ K → p ∈ K := fun p t h => by
    have := congrArg (ψ.invFun t) (hfix t _ h)
    rw [ψ.left_inv, ψ.left_inv] at this
    rwa [this] at h
  -- the trajectories turn by an angle
  have htraj : ∀ p, ∃ Φ : ℝ → ℝ, (∀ t, HasDerivAt Φ (a (ψ.toFun t p)) t) ∧ ∀ t,
      (spacePair (ψ.toFun t p)).1 = (spacePair p).1 * unitLoop (Φ t) ∧
        (spacePair (ψ.toFun t p)).2 = (spacePair p).2 * unitLoop (-Φ t) := fun p => by
    simpa [ψ.map_zero] using exists_turnAngle has.continuous (fun t => hψ p t)
  have hdom : ∀ t, MapsTo (ψ.toFun t) spaceDomain spaceDomain := fun t p hp => by
    obtain ⟨Φ, -, h⟩ := htraj p
    show (spacePair _).1 ≠ 0
    rw [(h t).1]
    exact mul_ne_zero hp (by rw [← norm_ne_zero_iff, norm_unitLoop]; norm_num)
  -- a point of the band comes from angles near the middle of the arc
  have hband : ∀ p b, ∀ θ ∈ Icc (9 / 20 : ℝ) (11 / 20), ∀ r, 0 ≤ r →
      spacePair (ψ.toFun b p) = capPair θ r →
      ∃ σ : ℝ → ℝ, σ b = capAngle θ ∧ Continuous σ ∧
        (∀ u, spacePair (ψ.toFun u p) = torusPair (1 / 2 + σ u, 1 / 2 - σ u) r) ∧
        (∀ u, HasDerivAt (fun u => cos (2 * π * σ u))
          (-(2 * π * χ (ψ.toFun u p) * √(1 - r ^ 2) * sin (2 * π * σ u) ^ 2)) u) := by
    intro p b θ hθ r hr e
    obtain ⟨Φ, hΦ, h⟩ := htraj p
    set σ := fun u => capAngle θ + (Φ u - Φ b) with hσ
    have he : ∀ u, spacePair (ψ.toFun u p) = torusPair (1 / 2 + σ u, 1 / 2 - σ u) r := fun u => by
      have hb := h b
      rw [e] at hb
      simp only [capPair, torusPair] at hb
      have hinv : ∀ x : ℝ, unitLoop x * unitLoop (-x) = 1 := fun x => by
        rw [← unitLoop_add, add_neg_cancel, unitLoop_zero]
      refine Prod.ext ?_ ?_
      · rw [(h u).1]
        show _ = (√(1 - r ^ 2) : ℂ) * unitLoop (1 / 2 + σ u)
        rw [show 1 / 2 + σ u = (1 / 2 + capAngle θ) + (-Φ b) + Φ u by simp [σ]; ring,
          unitLoop_add, unitLoop_add, ← mul_assoc, ← mul_assoc, hb.1,
          mul_assoc (spacePair p).1 (unitLoop (Φ b)), hinv, mul_one]
      · rw [(h u).2]
        show _ = (r : ℂ) * unitLoop (1 / 2 - σ u)
        rw [show 1 / 2 - σ u = (1 / 2 - capAngle θ) + Φ b + (-Φ u) by simp [σ]; ring,
          unitLoop_add, unitLoop_add, ← mul_assoc, ← mul_assoc, hb.2,
          mul_assoc (spacePair p).2 (unitLoop (-Φ b)), mul_comm (unitLoop (-Φ b)), hinv, mul_one]
    refine ⟨σ, by simp [σ], continuous_const.add ((continuous_iff_continuousAt.2
      fun u => (hΦ u).continuousAt).sub continuous_const), he, fun u => ?_⟩
    have him : -(spacePair (ψ.toFun u p)).1.im = √(1 - r ^ 2) * sin (2 * π * σ u) := by
      rw [he]
      simp only [torusPair, unitLoop_eq, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im,
        show 2 * π * (1 / 2 + σ u) = 2 * π * σ u + π by ring, sin_add_pi]
      ring
    refine ((((hΦ u).sub_const (Φ b)).const_add (capAngle θ)).const_mul (2 * π)).cos.congr_deriv ?_
    simp only [haV, him]
    ring
  -- forwards, points do not enter the band
  have hstay : ∀ p u v, u ≤ v → ψ.toFun u p ∈ (capBand ∪ K)ᶜ → ψ.toFun v p ∈ (capBand ∪ K)ᶜ := by
    intro p u v huv hu hv
    have hpK : p ∉ K := fun h => hu (.inr (by rwa [hfix u p h]))
    have hnK : ∀ w, ψ.toFun w p ∉ K := fun w h => hpK (hKfix p w h)
    obtain ⟨θ, hθ, hθr, he⟩ := hv.resolve_right (hnK v)
    set r := ‖(spacePair (ψ.toFun v p)).2‖
    have hlt := knotRadius_lt_of_mem_capBand hθ hθr he (hnK v)
    have hr : 0 ≤ r := norm_nonneg _
    obtain ⟨σ, hσv, hσc, hσ, hσd⟩ := hband p v θ hθ r hr he
    have hanti : Antitone fun w => cos (2 * π * σ w) :=
      antitone_of_hasDerivAt_nonpos hσd fun w => by
        have := hχ0 (ψ.toFun w p)
        have := pi_pos
        simp only [Pi.zero_apply, neg_nonpos]
        positivity
    have hcθ : 0 ≤ cos (2 * π * capAngle θ) := cos_nonneg_of_neg_pi_div_two_le_of_le
      (by nlinarith [(capAngle_mem θ).1, pi_pos]) (by nlinarith [(capAngle_mem θ).2, pi_pos])
    have hmem : ∀ w, w ≤ v → σ w ∈ Icc (-(1 / 4) : ℝ) (1 / 4) := fun w hw => by
      by_contra hne
      obtain ⟨x, hx, hx'⟩ : ∃ x ∈ uIcc (σ w) (σ v), cos (2 * π * x) < 0 := by
        rw [mem_Icc, not_and_or, not_le, not_le] at hne
        rw [hσv]
        rcases hne with h | h
        · refine ⟨max (σ w) (-(3 / 8)), mem_uIcc.2 (.inl ⟨le_max_left _ _,
            max_le (by linarith [(capAngle_mem θ).1]) (by linarith [(capAngle_mem θ).1])⟩), ?_⟩
          rw [← cos_neg, ← mul_neg]
          refine cos_neg_of_pi_div_two_lt_of_lt ?_ ?_
          · nlinarith [pi_pos, max_lt h (show (-(3 / 8) : ℝ) < -(1 / 4) by norm_num)]
          · nlinarith [pi_pos, le_max_right (σ w) (-(3 / 8))]
        · refine ⟨min (σ w) (3 / 8), mem_uIcc.2 (.inr ⟨le_min (by linarith [(capAngle_mem θ).2])
            (by linarith [(capAngle_mem θ).2]), min_le_left _ _⟩), ?_⟩
          refine cos_neg_of_pi_div_two_lt_of_lt ?_ ?_
          · nlinarith [pi_pos, lt_min h (show (1 / 4 : ℝ) < 3 / 8 by norm_num)]
          · nlinarith [pi_pos, min_le_right (σ w) (3 / 8)]
      obtain ⟨y, hy, hyx⟩ := intermediate_value_uIcc hσc.continuousOn hx
      rw [uIcc_of_le hw] at hy
      have h' : cos (2 * π * σ v) ≤ cos (2 * π * σ y) := hanti hy.2
      rw [hyx, hσv] at h'
      linarith
    obtain ⟨θu, hθu, eθu⟩ := exists_capAngle_eq (hmem u huv)
    have heu : spacePair (ψ.toFun u p) = capPair θu r := by rw [hσ u, capPair, eθu]
    have hru : ‖(spacePair (ψ.toFun u p)).2‖ = r := by
      rw [heu]; simp [capPair, torusPair, norm_unitLoop, abs_of_nonneg hr]
    rcases le_or_gt (knotRadius θu) r with hle | hgt
    · exact hu (.inl ⟨θu, hθu, by rwa [hru], by rw [hru]; exact heu⟩)
    obtain ⟨x, hx, hxr⟩ := intermediate_value_uIcc (a := θ) (b := θu)
      contDiff_knotRadius.continuous.continuousOn (mem_uIcc.2 (.inl ⟨hlt.le, hgt.le⟩) :
        r ∈ uIcc (knotRadius θ) (knotRadius θu))
    have hA : capAngle x ∈ uIcc (σ u) (σ v) := by
      rw [← eθu, hσv, uIcc_comm]
      rcases mem_uIcc.1 hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact mem_uIcc.2 (.inr ⟨antitone_capAngle h2, antitone_capAngle h1⟩)
      · exact mem_uIcc.2 (.inl ⟨antitone_capAngle h2, antitone_capAngle h1⟩)
    obtain ⟨w, -, hw⟩ := intermediate_value_uIcc hσc.continuousOn hA
    refine hnK w ?_
    rw [← pairPoint_spacePair (ψ.toFun w p), hσ w, hw, ← hxr]
    exact pairPoint_capPair_mem ((uIcc_subset_Icc hθ hθu) hx)
  -- every point of the set leaves the band
  have hreach : ∀ p ∈ C, ∃ t, 0 ≤ t ∧ ψ.toFun t p ∈ (capBand ∪ K)ᶜ := by
    intro p hp
    by_contra! hin
    have hpK : p ∉ K := disjoint_left.1 hCK hp
    have hnK : ∀ w, ψ.toFun w p ∉ K := fun w h => hpK (hKfix p w h)
    have hbd : ∀ t, 0 ≤ t → ψ.toFun t p ∈ capBand := fun t ht =>
      (not_not.1 (hin t ht)).resolve_right (hnK t)
    have h0 := hbd 0 le_rfl
    rw [ψ.map_zero] at h0
    obtain ⟨θ₀, hθ₀, hle₀, he⟩ := h0
    set r := ‖(spacePair p).2‖
    have hlt := knotRadius_lt_of_mem_capBand hθ₀ hle₀ he hpK
    have hr1 : r < 1 := (spacePair_mem (hCd hp)).2
    have hb9 := (knotRadius_bottom.1).trans (knotRadius_bottom_le hθ₀)
    have hr0 : 0 < r := by linarith
    obtain ⟨σ, hσ0, hσc, hσ, hσd⟩ := hband p 0 θ₀ hθ₀ r hr0.le (by rwa [ψ.map_zero])
    have hA : capAngle θ₀ ≠ 0 := fun h => by
      have hθ : θ₀ = 1 / 2 := strictAntiOn_capAngle.injOn hθ₀ ⟨by norm_num, by norm_num⟩
        (h.trans capAngle_half.symm)
      subst hθ
      refine hτ p hp (by rwa [knotRadius_half] at hlt) ?_
      rwa [capPair, h, add_zero, sub_zero] at he
    have hs0 : sin (2 * π * capAngle θ₀) ≠ 0 := fun h => hA <| by
      have := (sin_eq_zero_iff_of_lt_of_lt (by nlinarith [(capAngle_mem θ₀).1, pi_pos])
        (by nlinarith [(capAngle_mem θ₀).2, pi_pos])).1 h
      exact (mul_eq_zero.1 this).resolve_left two_pi_pos.ne'
    have hanti : Antitone fun w => cos (2 * π * σ w) :=
      antitone_of_hasDerivAt_nonpos hσd fun w => by
        have := hχ0 (ψ.toFun w p)
        have := pi_pos
        simp only [Pi.zero_apply, neg_nonpos]
        positivity
    set J := {θ ∈ Icc (9 / 20 : ℝ) (11 / 20) |
      cos (2 * π * capAngle θ) ≤ cos (2 * π * capAngle θ₀)} with hJ
    have hJc : IsCompact J := isCompact_Icc.inter_right (isClosed_le
      (continuous_cos.comp (continuous_const.mul continuous_capAngle)) continuous_const)
    have hJP : ∀ θ : ℝ, θ ∈ J → pairPoint (capPair θ r) ∉ K := fun θ hθ =>
      pairPoint_capPair_notMem hθ.1
        ((knotRadius_le_of_cos_le hθ.1 hθ₀ hθ.2).trans_lt hlt) hr1
    obtain ⟨θm, hθm, hmin⟩ := hJc.exists_isMinOn ⟨θ₀, hθ₀, le_rfl⟩
      (f := fun θ => G (pairPoint (capPair θ r))) fun θ _ => by
      refine (hGd'.continuous.continuousAt.comp ?_).continuousWithinAt
      have hz : ContinuousAt (fun θ => capPair θ r) θ :=
        (continuous_capPair.comp (continuous_id.prodMk continuous_const)).continuousAt
      refine ContinuousAt.comp (g := pairPoint) ?_ hz
      have hm := torusPair_mem hr0.le hr1 (1 / 2 + capAngle θ, 1 / 2 - capAngle θ)
      refine (contDiffAt_pairPoint (pairVector_three_ne_one hm.1 ?_)).continuousAt
      have hq : 0 ≤ √(1 - r ^ 2) := sqrt_nonneg _
      simp [torusPair, norm_unitLoop, abs_of_nonneg hq, abs_of_pos hr0,
        sq_sqrt (show (0 : ℝ) ≤ 1 - r ^ 2 by nlinarith)]
    have hm : 0 < G (pairPoint (capPair θm r)) := by
      refine lt_of_le_of_ne (hGr ⟨_, rfl⟩).1 (Ne.symm ?_)
      exact mem_support.1 (by rw [hGs]; exact hJP _ hθm)
    have hq : 0 < √(1 - r ^ 2) := sqrt_pos.2 (by nlinarith)
    set δ := 2 * π * G (pairPoint (capPair θm r)) * √(1 - r ^ 2) *
      sin (2 * π * capAngle θ₀) ^ 2 with hδ
    have hδ0 : 0 < δ := by have := pi_pos; positivity
    have hdec : ∀ u, 0 ≤ u →
        -(2 * π * χ (ψ.toFun u p) * √(1 - r ^ 2) * sin (2 * π * σ u) ^ 2) ≤ -δ := by
      intro u hu
      obtain ⟨θ, hθ, -, e⟩ := hbd u hu
      have hru : ‖(spacePair (ψ.toFun u p)).2‖ = r := by
        rw [hσ u]; simp [torusPair, norm_unitLoop, abs_of_pos hr0]
      rw [hru] at e
      have e' := (hσ u).symm.trans e
      obtain ⟨-, k, l, hk⟩ := exists_int_of_torusPair_eq ⟨hr0, hr1⟩ ⟨hr0, hr1⟩ e'
      simp only [Prod.mk_add_mk, Prod.mk.injEq] at hk
      have hcu : cos (2 * π * σ u) = cos (2 * π * capAngle θ) := by
        rw [show 2 * π * σ u = 2 * π * capAngle θ + k * (2 * π) by
          linear_combination (2 * π) * hk.1, cos_add_int_mul_two_pi]
      have hc0 : cos (2 * π * σ u) ≤ cos (2 * π * capAngle θ₀) := hσ0 ▸ hanti hu
      have hcp : 0 ≤ cos (2 * π * σ u) := hcu ▸ cos_nonneg_of_neg_pi_div_two_le_of_le
        (by nlinarith [(capAngle_mem θ).1, pi_pos]) (by nlinarith [(capAngle_mem θ).2, pi_pos])
      have hsin : sin (2 * π * capAngle θ₀) ^ 2 ≤ sin (2 * π * σ u) ^ 2 := by
        rw [sin_sq, sin_sq]
        nlinarith
      have hG : G (pairPoint (capPair θm r)) ≤ χ (ψ.toFun u p) := by
        have h81 : (4 / 5 : ℝ) ≤ r ^ 2 := by nlinarith
        simp only [hχ, hru, step_of_ge (a := 18 / 25) (b := 4 / 5) (by norm_num) h81,
          step_of_le h12 (show r ^ 2 ≤ S₁ from hS₁ p hp), sub_zero, one_mul]
        rw [← pairPoint_spacePair (ψ.toFun u p), e]
        exact hmin (⟨hθ, hcu ▸ hc0⟩ : θ ∈ J)
      have := pi_pos
      rw [hδ, neg_le_neg_iff]
      have := hχ0 (ψ.toFun u p)
      gcongr
    have hlin := (antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici (0 : ℝ))
      (f := fun u => cos (2 * π * σ u) + δ * u)
      ((continuous_cos.comp (hσc.const_mul _)).add
        (continuous_const.mul continuous_id)).continuousOn
      (fun u _ => ((hσd u).fun_add ((hasDerivAt_id' u).const_mul δ)).hasDerivWithinAt)
      fun u hu => by
        rw [interior_Ici] at hu
        linarith [hdec u hu.le]) self_mem_Ici (show (3 / δ) ∈ Ici (0 : ℝ) by
          rw [mem_Ici]; positivity) (by positivity)
    simp only [mul_zero, add_zero, mul_div_cancel₀ _ hδ0.ne'] at hlin
    linarith [neg_one_le_cos (2 * π * σ (3 / δ)), cos_le_one (2 * π * σ 0)]
  -- one time for the whole set
  have hU : IsOpen (capBand ∪ K)ᶜ := (isClosed_capBand.union hKc).isOpen_compl
  obtain ⟨m, hm⟩ := hC.elim_directed_cover (fun m : ℕ => ψ.toFun m ⁻¹' (capBand ∪ K)ᶜ)
    (fun m => hU.preimage (ψ.smooth_at m).continuous) (fun p hp => by
      obtain ⟨t, ht, htU⟩ := hreach p hp
      obtain ⟨m, hm⟩ := exists_nat_ge t
      exact mem_iUnion.2 ⟨m, hstay p t m hm htU⟩)
    (Monotone.directed_le fun i j hij p hp => hstay p i j (by exact_mod_cast hij) hp)
  refine ⟨⟨fun t => ψ.toFun (m * t), fun t => ψ.invFun (m * t),
    ψ.smooth.comp ((contDiff_fst.const_smul (m : ℝ)).prodMk contDiff_snd),
    ψ.smooth_inv.comp ((contDiff_fst.const_smul (m : ℝ)).prodMk contDiff_snd),
    fun t => ψ.left_inv _, fun t => ψ.right_inv _, fun q => by simp [ψ.map_zero]⟩,
    fun t q hq => hfix _ q hq, fun t => hdom _, fun p hp => ⟨hdom _ (hCd hp), ?_⟩⟩
  show ψ.toFun (m * 1) p ∉ capBand ∪ K
  rw [mul_one]
  exact hm hp

end Canon.PretzelTwoThree

end
