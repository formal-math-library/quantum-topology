import Canon.Other.Proofs.Lemmas.Braid.StrandSystem.Basic
import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.ModelTurning

/-!
# The strands of the turning model knot

The turning model knot makes three turns round its axis, so it is the link of a motion of three
points. Straightened, this motion is that of three points in the unit disc, given by the distance
from the inner circle and by the angle along it.

## Main definitions

* `Canon.PretzelTwoThree.cyclicSystem`
* `Canon.PretzelTwoThree.timeOf`
* `Canon.PretzelTwoThree.discRadius`, `Canon.PretzelTwoThree.discAngle`

## Main results

* `Canon.PretzelTwoThree.isIsotopic_discSystem`
-/

noncomputable section

open Real Set Function Filter
open scoped ContDiff Topology

namespace Canon.PretzelTwoThree

/-- A plane motion of period three that has at no time the place that it has one unit later. -/
structure IsCyclicMotion (V : ℝ → ℝ × ℝ) : Prop where
  smooth : ContDiff ℝ ∞ V
  periodic : Periodic V 3
  ne : ∀ θ, V θ ≠ V (θ + 1)

namespace IsCyclicMotion

variable {V W : ℝ → ℝ × ℝ}

/-- Three points one unit of time apart are distinct. -/
lemma injective (hV : IsCyclicMotion V) (t : ℝ) :
    Injective fun p : Fin 3 => V (t + (p : ℕ)) := by
  have h01 := hV.ne t
  have h12 := hV.ne (t + 1)
  have h20 := hV.ne (t + 2)
  rw [show t + 1 + 1 = t + 2 by ring] at h12
  rw [show t + 2 + 1 = t + 3 by ring, hV.periodic t] at h20
  intro p q h
  fin_cases p <;> fin_cases q <;> norm_num at h ⊢
  · exact h01 h
  · exact h20 h.symm
  · exact h01 h.symm
  · exact h12 h
  · exact h20 h
  · exact h12 h.symm

lemma apply_succ (hV : IsCyclicMotion V) (p : Fin 3) (t : ℝ) :
    V (t + 1 + (p : ℕ)) = V (t + (finRotate 3 p : ℕ)) := by
  fin_cases p <;> simp
  · ring_nf
  · rw [show t + 1 + 2 = t + 3 by ring, hV.periodic t]

end IsCyclicMotion

/-- The strand system of three points that follow one cyclic motion. -/
def cyclicSystem (V : ℝ → ℝ × ℝ) (hV : IsCyclicMotion V) : StrandSystem 3 where
  perm := finRotate 3
  point p t := V (t + (p : ℕ))
  contDiff _ := hV.smooth.comp (contDiff_id.add contDiff_const)
  point_add_one p t := hV.apply_succ p t
  injective := hV.injective

/-- Cyclic motions joined by a smooth family give isotopic links. -/
theorem isIsotopic_cyclicSystem_of_family {V W : ℝ → ℝ × ℝ} (hV : IsCyclicMotion V)
    (hW : IsCyclicMotion W) {F : ℝ → ℝ → ℝ × ℝ} (hs : ContDiff ℝ ∞ fun x : ℝ × ℝ => F x.1 x.2)
    (hF : ∀ s ∈ Icc (0 : ℝ) 1, IsCyclicMotion (F s)) (h₀ : ∀ θ, F 0 θ = V θ)
    (h₁ : ∀ θ, F 1 θ = W θ) :
    (cyclicSystem V hV).toLink.IsIsotopic (cyclicSystem W hW).toLink :=
  StrandSystem.isIsotopic_of_family (P := cyclicSystem V hV) (Q := cyclicSystem W hW)
    (H := fun s p t => F s (t + (p : ℕ)))
    (fun _ => hs.comp (contDiff_fst.prodMk (contDiff_snd.add contDiff_const)))
    (fun s hs p t => (hF s hs).apply_succ p t) (fun s hs => (hF s hs).injective)
    (fun _ _ => h₀ _) (fun _ _ => h₁ _) rfl

/-- The link of a cyclic motion is the knot that sweeps it out. -/
theorem isIsotopic_toLink_cyclicSystem {K : Knot} {V : ℝ → ℝ × ℝ} (hV : IsCyclicMotion V)
    (hK : ∀ i t, K.1.curve i t = StrandSystem.sweep (3 * t) (V (3 * t))) :
    K.1.IsIsotopic (cyclicSystem V hV).toLink := by
  set P := cyclicSystem V hV
  have hcyc : ∀ p q : Fin 3, P.perm.SameCycle p q := fun p q => by
    refine ⟨((q : ℕ) : ℤ) - (p : ℕ), ?_⟩
    show (finRotate 3 ^ _) p = q
    fin_cases p <;> fin_cases q <;> decide
  have : Subsingleton P.Component :=
    ⟨fun a b => by rw [← Quotient.out_eq a, ← Quotient.out_eq b]; exact Quotient.sound (hcyc _ _)⟩
  have : Unique P.Component := uniqueOfSubsingleton (Quotient.mk _ (0 : Fin 3))
  have hturn : ∀ c : P.Component, P.turnCount c = 3 := fun c => by
    show minimalPeriod (finRotate 3) c.out = 3
    have hper : IsPeriodicPt (finRotate 3) 3 c.out := by
      generalize c.out = p
      fin_cases p <;> rfl
    refine hper.minimalPeriod_dvd |> (Nat.dvd_prime Nat.prime_three).1 |>.resolve_left fun h1 => ?_
    rw [minimalPeriod_eq_one_iff_isFixedPt] at h1
    revert h1
    generalize c.out = p
    fin_cases p <;> decide
  refine P.isIsotopic_toLink (L := K.1) ((Equiv.ofUnique P.Component (Fin 1)).trans
    (finCongr K.2.symm)) (fun _ => 0) (fun c => hcyc _ _) fun c t => ?_
  rw [hK, hturn]
  simp [P, cyclicSystem]

/-- The correction `g` of the turning angle: `πt + g` is the angle of `(cos πt, 2 sin πt)`. -/
def angleShift (t : ℝ) : ℝ :=
  arctan (sin (π * t) * cos (π * t) / (cos (π * t) ^ 2 + 2 * sin (π * t) ^ 2))

/-- The turns of the knot round the inner circle. -/
def knotTurns (t : ℝ) : ℝ := shortExt t - 1 / 4 + t / 2 + angleShift t / (2 * π)

lemma shift_denom_pos (t : ℝ) : 0 < cos (π * t) ^ 2 + 2 * sin (π * t) ^ 2 := by
  nlinarith [sin_sq_add_cos_sq (π * t), sq_nonneg (sin (π * t))]

lemma contDiff_knotTurns : ContDiff ℝ ∞ knotTurns := by
  have h := contDiff_shortExt
  have hg : ContDiff ℝ ∞ angleShift :=
    contDiff_arctan.comp (ContDiff.div (by fun_prop) (by fun_prop) fun t => (shift_denom_pos t).ne')
  unfold knotTurns
  fun_prop

lemma knotTurns_add_one (t : ℝ) : knotTurns (t + 1) = knotTurns t + 3 := by
  simp only [knotTurns, angleShift, shortExt_add_one, mul_add π t 1, mul_one, sin_add_pi,
    cos_add_pi,
    neg_mul_neg, neg_sq]
  ring

lemma cos_sin_turns (t : ℝ) : ∃ k : ℝ, 0 < k ∧ k ^ 2 = cos (π * t) ^ 2 + 4 * sin (π * t) ^ 2 ∧
    k * cos (2 * π * knotTurns t) =
      cos (π * t) * sin (2 * π * shortExt t) + 2 * sin (π * t) * cos (2 * π * shortExt t) ∧
    k * sin (2 * π * knotTurns t) =
      2 * sin (π * t) * sin (2 * π * shortExt t) - cos (π * t) * cos (2 * π * shortExt t) := by
  have hD := shift_denom_pos t
  have hang : 2 * π * knotTurns t = 2 * π * shortExt t + (π * t + angleShift t) - π / 2 := by
    simp only [knotTurns]; field_simp; ring
  rw [hang, cos_sub_pi_div_two, sin_sub_pi_div_two]
  simp only [sin_add, cos_add, angleShift, cos_arctan, sin_arctan]
  set s := sin (π * t)
  set c := cos (π * t)
  have hu : s ^ 2 + c ^ 2 = 1 := sin_sq_add_cos_sq _
  obtain ⟨D, hDdef⟩ : ∃ D, c ^ 2 + 2 * s ^ 2 = D := ⟨_, rfl⟩
  rw [hDdef] at hD ⊢
  have hk : 0 < √(c ^ 2 + 4 * s ^ 2) := sqrt_pos.2 (by nlinarith [sq_nonneg s])
  have hroot : √(1 + (s * c / D) ^ 2) = √(c ^ 2 + 4 * s ^ 2) / D := by
    rw [show 1 + (s * c / D) ^ 2 = (c ^ 2 + 4 * s ^ 2) / D ^ 2 by
      field_simp; subst hDdef; linear_combination (c ^ 2 + 4 * s ^ 2) * hu,
      sqrt_div (by positivity), sqrt_sq hD.le]
  refine ⟨√(c ^ 2 + 4 * s ^ 2), hk, sq_sqrt (by positivity), ?_, ?_⟩ <;>
    rw [hroot] <;> field_simp <;> subst hDdef
  · linear_combination (c * sin (2 * π * shortExt t) + 2 * s * cos (2 * π * shortExt t)) * hu
  · linear_combination (2 * s * sin (2 * π * shortExt t) - c * cos (2 * π * shortExt t)) * hu

lemma cross_eq_turns (t : ℝ) :
    crossReal 1 t = √(crossSq 1 t) * cos (2 * π * knotTurns t) ∧
      crossImag 1 t = √(crossSq 1 t) * sin (2 * π * knotTurns t) := by
  obtain ⟨k, hk, hk2, hc, hs⟩ := cos_sin_turns t
  have hroot : √(crossSq 1 t) = 19 / 40 * k := by
    rw [crossSq, show (19 / 20 : ℝ) ^ 2 * (sin (π * t) ^ 2 + 1 ^ 2 / 4 * cos (π * t) ^ 2) =
      (19 / 40 * k) ^ 2 by rw [mul_pow, hk2]; ring, sqrt_sq (by positivity)]
  rw [hroot]
  exact ⟨by simp only [crossReal]; linear_combination -(19 / 40) * hc,
    by simp only [crossImag]; linear_combination -(19 / 40) * hs⟩

lemma exists_hasDerivAt_knotTurns_pos (t : ℝ) : ∃ d, 0 < d ∧ HasDerivAt knotTurns d t := by
  have ha : HasDerivAt (fun s => π * s) π t := by simpa using (hasDerivAt_id t).const_mul π
  have hD := shift_denom_pos t
  have hw := ((contDiff_shortExt.differentiable (by simp)) t).hasDerivAt
  have hu : sin (π * t) ^ 2 + cos (π * t) ^ 2 = 1 := sin_sq_add_cos_sq _
  have hk : 0 < cos (π * t) ^ 2 + 4 * sin (π * t) ^ 2 := by nlinarith [sq_nonneg (sin (π * t))]
  refine ⟨deriv shortExt t + 1 / (cos (π * t) ^ 2 + 4 * sin (π * t) ^ 2),
    add_pos_of_nonneg_of_pos (deriv_shortExt_nonneg t) (by positivity), ?_⟩
  refine (((hw.sub_const (1 / 4)).add ((hasDerivAt_id t).div_const 2)).add
    ((((ha.sin.mul ha.cos).div ((ha.cos.pow 2).add ((ha.sin.pow 2).const_mul 2))
      hD.ne').arctan).div_const (2 * π))).congr_deriv ?_
  simp only [Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.div_apply]
  set s := sin (π * t)
  set c := cos (π * t)
  obtain ⟨D, hDdef⟩ : ∃ D, c ^ 2 + 2 * s ^ 2 = D := ⟨_, rfl⟩
  rw [hDdef] at hD ⊢
  have h1 : 1 + (s * c / D) ^ 2 = (c ^ 2 + 4 * s ^ 2) / D ^ 2 := by
    field_simp; subst hDdef; linear_combination (c ^ 2 + 4 * s ^ 2) * hu
  rw [h1, add_assoc]
  congr 1
  field_simp
  subst hDdef
  push_cast
  ring_nf
  linear_combination (c ^ 2 - 2 * s ^ 2 + 2) * hu

lemma strictMono_knotTurns : StrictMono knotTurns := strictMono_of_deriv_pos fun t => by
  obtain ⟨d, hd, h⟩ := exists_hasDerivAt_knotTurns_pos t
  rwa [h.deriv]

lemma knotTurns_intCast (k : ℤ) : knotTurns k = 3 * k := by
  simp only [knotTurns, angleShift, shortExt, Int.fract_intCast, Int.floor_intCast,
    mul_comm π (k : ℝ), sin_int_mul_pi, zero_mul, zero_div, arctan_zero]
  rw [shortAngle_of_le (by norm_num)]
  ring

lemma surjective_knotTurns : Surjective knotTurns := fun y => by
  have hk : ∀ k : ℤ, knotTurns k = 3 * k := knotTurns_intCast
  obtain ⟨a, ha⟩ : ∃ a : ℤ, knotTurns a ≤ y := ⟨⌊y / 3⌋, by
    rw [hk]; linarith [Int.floor_le (y / 3)]⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, y ≤ knotTurns b := ⟨⌈y / 3⌉, by
    rw [hk]; linarith [Int.le_ceil (y / 3)]⟩
  obtain ⟨x, -, hx⟩ := intermediate_value_Icc (strictMono_knotTurns.le_iff_le.1 (ha.trans hb))
    contDiff_knotTurns.continuous.continuousOn ⟨ha, hb⟩
  exact ⟨x, hx⟩

/-- The time at which the knot has made a given number of turns. -/
def timeOf : ℝ ≃ₜ ℝ :=
  (StrictMono.orderIsoOfSurjective knotTurns strictMono_knotTurns
    surjective_knotTurns).toHomeomorph.symm

lemma knotTurns_timeOf (θ : ℝ) : knotTurns (timeOf θ) = θ :=
  (StrictMono.orderIsoOfSurjective knotTurns strictMono_knotTurns
    surjective_knotTurns).apply_symm_apply θ

lemma timeOf_add_three (θ : ℝ) : timeOf (θ + 3) = timeOf θ + 1 :=
  strictMono_knotTurns.injective (by rw [knotTurns_timeOf, knotTurns_add_one, knotTurns_timeOf])

lemma contDiff_timeOf : ContDiff ℝ ∞ timeOf := by
  choose d hd hd' using exists_hasDerivAt_knotTurns_pos
  exact Homeomorph.contDiff_symm_deriv
    (StrictMono.orderIsoOfSurjective knotTurns strictMono_knotTurns
      surjective_knotTurns).toHomeomorph
    (fun t => (hd t).ne') hd' contDiff_knotTurns

lemma timeOf_le {t θ : ℝ} (h : θ ≤ knotTurns t) : timeOf θ ≤ t :=
  strictMono_knotTurns.le_iff_le.1 (by rwa [knotTurns_timeOf])

lemma le_timeOf {t θ : ℝ} (h : knotTurns t ≤ θ) : t ≤ timeOf θ :=
  strictMono_knotTurns.le_iff_le.1 (by rwa [knotTurns_timeOf])

lemma timeOf_lt {t θ : ℝ} (h : θ < knotTurns t) : timeOf θ < t :=
  strictMono_knotTurns.lt_iff_lt.1 (by rwa [knotTurns_timeOf])

/-- The distance from the centre of the disc after so many turns. -/
def discRadius (θ : ℝ) : ℝ := √(1 - crossSq 1 (timeOf θ))

/-- The angle in the disc after so many turns, in turns. -/
def discAngle (n : ℤ) (θ : ℝ) : ℝ := longExt n (timeOf θ) + 1 / 4

/-- The point of the plane at a distance and an angle in turns. -/
def polarPoint (r a : ℝ) : ℝ × ℝ := (r * cos (2 * π * a), r * sin (2 * π * a))

lemma polarPoint_add_int (r a : ℝ) (k : ℤ) : polarPoint r (a + k) = polarPoint r a := by
  rw [polarPoint, polarPoint, show 2 * π * (a + k) = 2 * π * a + k * (2 * π) by ring,
    cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]

lemma polarPoint_sq (r a : ℝ) : (polarPoint r a).1 ^ 2 + (polarPoint r a).2 ^ 2 = r ^ 2 := by
  simp only [polarPoint]
  linear_combination r ^ 2 * sin_sq_add_cos_sq (2 * π * a)

lemma one_le_sq : (1 : ℝ) ^ 2 ≤ 4 := by norm_num

lemma discRadius_pos (θ : ℝ) : 0 < discRadius θ := sqrt_pos.2 (one_sub_crossSq_pos one_le_sq _)

lemma discRadius_lt_one (θ : ℝ) : discRadius θ < 1 := by
  rw [discRadius, sqrt_lt' one_pos]
  linarith [crossSq_pos one_ne_zero (timeOf θ)]

lemma contDiff_discRadius : ContDiff ℝ ∞ discRadius := by
  have h := contDiff_timeOf
  exact (by unfold crossSq; fun_prop : ContDiff ℝ ∞ fun θ => 1 - crossSq 1 (timeOf θ)).sqrt
    fun θ => (one_sub_crossSq_pos one_le_sq _).ne'

lemma periodic_discRadius : Periodic discRadius 3 := fun θ => by
  rw [discRadius, discRadius, timeOf_add_three, periodic_crossSq 1 _]

lemma contDiff_discAngle (n : ℤ) : ContDiff ℝ ∞ (discAngle n) :=
  ((contDiff_longExt n).comp contDiff_timeOf).add contDiff_const

lemma discAngle_add_three (n : ℤ) (θ : ℝ) :
    discAngle n (θ + 3) = discAngle n θ + ((1 + n : ℤ) : ℝ) := by
  rw [discAngle, discAngle, timeOf_add_three, longExt_add_one]
  push_cast
  ring

/-- The motion in the disc with the angle shifted by `α` turns. -/
def discMotion (n : ℤ) (α θ : ℝ) : ℝ × ℝ := polarPoint (discRadius θ) (discAngle n θ + α)

lemma contDiff_discMotion (n : ℤ) :
    ContDiff ℝ ∞ fun x : ℝ × ℝ => discMotion n x.1 x.2 := by
  have h₁ := contDiff_discRadius
  have h₂ := contDiff_discAngle n
  unfold discMotion polarPoint
  fun_prop

lemma periodic_discMotion (n : ℤ) (α : ℝ) : Periodic (discMotion n α) 3 := fun θ => by
  rw [discMotion, discMotion, periodic_discRadius θ, discAngle_add_three, add_right_comm,
    polarPoint_add_int]

lemma discMotion_sq_lt (n : ℤ) (α θ : ℝ) :
    (discMotion n α θ).1 ^ 2 + (discMotion n α θ).2 ^ 2 < 1 := by
  rw [discMotion, polarPoint_sq]
  exact pow_lt_one₀ (discRadius_pos θ).le (discRadius_lt_one θ) two_ne_zero

lemma discMotion_ne (n : ℤ) (α θ : ℝ) : discMotion n α θ ≠ discMotion n α (θ + 1) := fun h => by
  have hsq : crossSq 1 (timeOf θ) = crossSq 1 (timeOf (θ + 1)) := by
    have := congrArg (fun z : ℝ × ℝ => z.1 ^ 2 + z.2 ^ 2) h
    simp only [discMotion, polarPoint_sq, discRadius,
      sq_sqrt (one_sub_crossSq_pos one_le_sq _).le] at this
    linarith
  have e1 := congrArg Prod.fst h
  have e2 := congrArg Prod.snd h
  simp only [discMotion, polarPoint, discRadius, hsq] at e1 e2
  have hr := sqrt_pos.2 (one_sub_crossSq_pos one_le_sq (timeOf (θ + 1)))
  obtain ⟨j, hj⟩ := exists_int_of_cos_sin (mul_left_cancel₀ hr.ne' e1)
    (mul_left_cancel₀ hr.ne' e2)
  have hu : 2 * π * longExt n (timeOf θ) =
      2 * π * longExt n (timeOf (θ + 1)) + j * (2 * π) := by
    simp only [discAngle] at hj
    linear_combination (2 * π) * hj
  have hw : 2 * π * knotTurns (timeOf (θ + 1)) =
      2 * π * knotTurns (timeOf θ) + (1 : ℤ) * (2 * π) := by
    rw [knotTurns_timeOf, knotTurns_timeOf]; push_cast; ring
  obtain ⟨k, hk⟩ := eq_imp_deformedVector zero_le_one (by norm_num) (timeOf θ) (timeOf (θ + 1))
    (show deformedVector n 1 _ = deformedVector n 1 _ by
      simp only [deformedVector, cross_eq_turns, hsq, hu, hw, cos_add_int_mul_two_pi,
        sin_add_int_mul_two_pi])
  have h3 : ∀ m : ℤ, knotTurns (timeOf θ + m) = θ + 3 * m := fun m => by
    induction m using Int.induction_on with
    | zero => simp [knotTurns_timeOf]
    | succ m ih =>
      push_cast at ih ⊢
      rw [← add_assoc, knotTurns_add_one, ih]; ring
    | pred m ih =>
      push_cast at ih ⊢
      have h' := knotTurns_add_one (timeOf θ + (-(m : ℝ) - 1))
      rw [show timeOf θ + (-(m : ℝ) - 1) + 1 = timeOf θ + -(m : ℝ) by ring, ih] at h'
      linarith
  have := knotTurns_timeOf (θ + 1)
  rw [hk, h3] at this
  have h13 : ((3 * k : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast; linarith
  have := Int.cast_injective h13
  omega

/-- The plane of a strand system at a point of the disc of the first coordinates. -/
def discToPlane (z : ℝ × ℝ) : ℝ × ℝ :=
  (log (1 - z.1) - log (1 - z.1 ^ 2 - z.2 ^ 2) / 2, -z.2 / (1 - z.1))

/-- The maps that straighten the plane to the disc turned by a half turn. -/
def straightenStep (s s' : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  ((1 - s) * (discToPlane z).1 + s * -z.1, (discToPlane z).2 * ((1 - s') + s' * (1 - z.1)))

lemma straightenStep_injOn {s s' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1)
    (hc : s' = 0 ∨ s = 1) : InjOn (straightenStep s s') {z | z.1 ^ 2 + z.2 ^ 2 < 1} := by
  intro z hz w hw h
  simp only [mem_ofPred_eq] at hz hw
  have hz1 : z.1 < 1 := by nlinarith [sq_nonneg z.2]
  have hw1 : w.1 < 1 := by nlinarith [sq_nonneg w.2]
  have e1 := congrArg Prod.fst h
  have e2 := congrArg Prod.snd h
  simp only [straightenStep, discToPlane] at e1 e2
  rcases hc with rfl | rfl
  · simp only [sub_zero, zero_mul, add_zero, mul_one] at e2
    obtain ⟨c, hc⟩ : ∃ c, -z.2 / (1 - z.1) = c := ⟨_, rfl⟩
    have ez : z.2 = -c * (1 - z.1) := by
      rw [← hc]; field_simp [(by linarith : (1 - z.1) ≠ 0)]
    have ew : w.2 = -c * (1 - w.1) := by
      rw [← hc, e2]; field_simp [(by linarith : (1 - w.1) ≠ 0)]
    have hx : z.1 = w.1 := by
      by_contra hne
      suffices key : ∀ p q : ℝ, p < q → q < 1 → p ^ 2 + (-c * (1 - p)) ^ 2 < 1 →
          q ^ 2 + (-c * (1 - q)) ^ 2 < 1 →
          (1 - s) * (log (1 - q) - log (1 - q ^ 2 - (-c * (1 - q)) ^ 2) / 2) + s * -q <
            (1 - s) * (log (1 - p) - log (1 - p ^ 2 - (-c * (1 - p)) ^ 2) / 2) + s * -p by
        rw [ez] at hz e1
        rw [ew] at hw e1
        rcases lt_or_gt_of_ne hne with hl | hl
        · exact absurd e1 (ne_of_gt (key _ _ hl hw1 hz hw))
        · exact absurd e1 (ne_of_lt (key _ _ hl hz1 hw hz))
      intro p q hpq hq1 hp hq
      have hlog : log (1 - q) - log (1 - q ^ 2 - (-c * (1 - q)) ^ 2) / 2 <
          log (1 - p) - log (1 - p ^ 2 - (-c * (1 - p)) ^ 2) / 2 := by
        have hfac : ∀ r, 1 - r ^ 2 - (-c * (1 - r)) ^ 2 =
            (1 - r) * (1 + r - c ^ 2 * (1 - r)) := fun r => by ring
        have pos : ∀ r, r < 1 → r ^ 2 + (-c * (1 - r)) ^ 2 < 1 →
            0 < 1 + r - c ^ 2 * (1 - r) := fun r hr hr' => by
          have h' : 0 < (1 - r) * (1 + r - c ^ 2 * (1 - r)) := by rw [← hfac]; linarith
          exact pos_of_mul_pos_right h' (by linarith)
        have pp := pos p (hpq.trans hq1) hp
        have pq := pos q hq1 hq
        rw [hfac, hfac, log_mul (by linarith) pp.ne', log_mul (by linarith) pq.ne']
        have l1 := log_lt_log (show 0 < 1 - q by linarith) (show 1 - q < 1 - p by linarith)
        have l2 := log_lt_log pp (show 1 + p - c ^ 2 * (1 - p) < 1 + q - c ^ 2 * (1 - q) by
          nlinarith [sq_nonneg c])
        linarith
      rcases hs.2.eq_or_lt with h1 | h1
      · subst h1; linarith
      · nlinarith [mul_lt_mul_of_pos_left hlog (sub_pos.2 h1),
          mul_le_mul_of_nonneg_left hpq.le hs.1]
    exact Prod.ext hx (by rw [ez, ew, hx])
  · simp only [sub_self, zero_mul, zero_add, one_mul, neg_inj] at e1
    refine Prod.ext e1 ?_
    rw [e1] at e2
    have hne : (1 - w.1) ≠ 0 := by linarith
    have hf : 0 < (1 - s') + s' * (1 - w.1) := by
      rcases hs'.1.eq_or_lt with h0 | h0
      · rw [← h0]; norm_num
      · nlinarith [mul_pos h0 (sub_pos.2 hw1), hs'.2]
    have := mul_right_cancel₀ hf.ne' e2
    field_simp at this
    linarith

lemma contDiff_straightened (n : ℤ) {f g : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ fun x : ℝ × ℝ => straightenStep (f x) (g x) (discMotion n (-1 / 4) x.2) := by
  have hm : ContDiff ℝ ∞ fun x : ℝ × ℝ => discMotion n (-1 / 4) x.2 :=
    (contDiff_discMotion n).comp (contDiff_const.prodMk contDiff_snd)
  have hlt : ∀ x : ℝ × ℝ, 0 < 1 - (discMotion n (-1 / 4) x.2).1 := fun x => by
    nlinarith [discMotion_sq_lt n (-1 / 4) x.2, sq_nonneg (discMotion n (-1 / 4) x.2).2]
  have hlt' : ∀ x : ℝ × ℝ,
      0 < 1 - (discMotion n (-1 / 4) x.2).1 ^ 2 - (discMotion n (-1 / 4) x.2).2 ^ 2 := fun x => by
    linarith [discMotion_sq_lt n (-1 / 4) x.2]
  have h1 := hm.fst
  have h2 := hm.snd
  have l1 : ContDiff ℝ ∞ fun x : ℝ × ℝ => log (1 - (discMotion n (-1 / 4) x.2).1) :=
    (contDiff_const.sub h1).log fun x => (hlt x).ne'
  have l2 : ContDiff ℝ ∞ fun x : ℝ × ℝ =>
      log (1 - (discMotion n (-1 / 4) x.2).1 ^ 2 - (discMotion n (-1 / 4) x.2).2 ^ 2) :=
    ((contDiff_const.sub (h1.pow 2)).sub (h2.pow 2)).log fun x => (hlt' x).ne'
  have l3 : ContDiff ℝ ∞ fun x : ℝ × ℝ =>
      -(discMotion n (-1 / 4) x.2).2 / (1 - (discMotion n (-1 / 4) x.2).1) :=
    h2.neg.div (contDiff_const.sub h1) fun x => (hlt x).ne'
  simp only [straightenStep, discToPlane]
  fun_prop

lemma isCyclicMotion_discMotion (n : ℤ) (α : ℝ) : IsCyclicMotion (discMotion n α) := by
  have hsm := (contDiff_discMotion n).comp (f := fun θ : ℝ => (α, θ)) (by fun_prop)
  simp only [comp_def] at hsm
  exact ⟨hsm, periodic_discMotion n α, discMotion_ne n α⟩

lemma isCyclicMotion_straightened (n : ℤ) {s s' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hs' : s' ∈ Icc (0 : ℝ) 1) (hc : s' = 0 ∨ s = 1) :
    IsCyclicMotion fun θ => straightenStep s s' (discMotion n (-1 / 4) θ) := by
  have hsm := (contDiff_straightened n (f := fun _ => s) (g := fun _ => s') contDiff_const
    contDiff_const).comp (f := fun θ : ℝ => ((0 : ℝ), θ)) (contDiff_const.prodMk contDiff_id)
  simp only [comp_def] at hsm
  refine ⟨hsm, fun θ => ?_, fun θ h => ?_⟩
  · show straightenStep _ _ (discMotion n _ (θ + 3)) = _
    rw [periodic_discMotion n _ θ]
  · exact discMotion_ne n _ θ (straightenStep_injOn hs hs' hc (discMotion_sq_lt n _ θ)
      (discMotion_sq_lt n _ _) h)

/-- The model knot is isotopic to the link of the motion in the disc. -/
theorem isIsotopic_discSystem (n : ℤ) :
    (modelKnot n).1.IsIsotopic
      (cyclicSystem (discMotion n 0) (isCyclicMotion_discMotion n 0)).toLink := by
  obtain ⟨K, hK, hiso⟩ := exists_knot_turningCurve n
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  set c₀ := isCyclicMotion_straightened n h0 h0 (.inl rfl)
  set c₁ := isCyclicMotion_straightened n h1 h0 (.inl rfl)
  set c₂ := isCyclicMotion_straightened n h1 h1 (.inr rfl)
  -- the knot, its turns as parameter
  let ρ : CircleReparam :=
    { toFun := fun t => timeOf (3 * t)
      smooth := contDiff_timeOf.comp (contDiff_const.mul contDiff_id)
      deriv_pos := fun t => by
        obtain ⟨d, hd, hd'⟩ := exists_hasDerivAt_knotTurns_pos (timeOf (3 * t))
        have hT : HasDerivAt timeOf d⁻¹ (3 * t) :=
          hd'.of_local_left_inverse timeOf.continuous.continuousAt hd.ne'
            (Eventually.of_forall knotTurns_timeOf)
        have hd3 : HasDerivAt (fun t => timeOf (3 * t)) (d⁻¹ * 3) t := by
          simpa [comp_def] using hT.comp t ((hasDerivAt_id t).const_mul 3)
        rw [hd3.deriv]
        positivity
      map_add_one := fun t => by rw [mul_add, mul_one, timeOf_add_three] }
  let K' : Knot := ⟨{ numComponents := K.1.numComponents
                      curve := fun i t => K.1.curve i (ρ.toFun t)
                      smooth := fun i => (K.1.smooth i).comp ρ.smooth
                      periodic := fun i t => by
                        show K.1.curve i (ρ.toFun (t + 1)) = _
                        rw [ρ.map_add_one]; exact K.1.periodic i _
                      deriv_ne_zero := fun i t h => by
                        have hd := (((K.1.smooth i).differentiable (by simp) _).hasDerivAt.scomp t
                          ((ρ.differentiable) t).hasDerivAt)
                        rw [show (fun u => K.1.curve i (ρ.toFun u)) =
                          K.1.curve i ∘ ρ.toFun from rfl, hd.deriv, smul_eq_zero] at h
                        exact h.elim (ρ.deriv_pos t).ne' (K.1.deriv_ne_zero i _)
                      eq_imp := fun i j s t h => by
                        obtain ⟨hij, k, hk⟩ := K.1.eq_imp i j _ _ h
                        refine ⟨hij, k, ρ.strictMono.injective ?_⟩
                        rw [ρ.map_add_int]; exact hk }, K.2⟩
  have hKK' : K.1.IsIsotopic K'.1 :=
    Link.IsIsotopic.symm ⟨Equiv.refl _, .refl, fun _ => ρ, fun i t => rfl⟩
  have hsweep : K'.1.IsIsotopic (cyclicSystem _ c₀).toLink := by
    refine isIsotopic_toLink_cyclicSystem c₀ fun i t => ?_
    show K.1.curve i (timeOf (3 * t)) = _
    have hrev : ∀ θ, turningCurve n (timeOf θ) = StrandSystem.sweep θ
        (straightenStep 0 0 (discMotion n (-1 / 4) θ)) := fun θ => by
      have hz := discMotion_sq_lt n (-1 / 4) θ
      set z := discMotion n (-1 / 4) θ with hzd
      have hz1 : z.1 = deformedVector n 1 (timeOf θ) 0 ∧
          z.2 = deformedVector n 1 (timeOf θ) 1 := by
        simp only [hzd, discMotion, discAngle, polarPoint, discRadius, deformedVector,
          PiLp.toLp_apply, Matrix.cons_val,
          show ∀ u : ℝ, u + 1 / 4 + -1 / 4 = u from fun u => by ring, and_self]
      have hlt : 0 < 1 - z.1 := by nlinarith [sq_nonneg z.2]
      have hsum := sq_sum_deformedVector n one_le_sq (timeOf θ)
      rw [← hz1.1, ← hz1.2] at hsum
      have hq := cross_eq_turns (timeOf θ)
      rw [knotTurns_timeOf] at hq
      have hd2 : deformedVector n 1 (timeOf θ) 2 = crossReal 1 (timeOf θ) := by
        simp [deformedVector]
      have hd3 : deformedVector n 1 (timeOf θ) 3 = crossImag 1 (timeOf θ) := by
        simp [deformedVector]
      have hR : crossSq 1 (timeOf θ) = 1 - z.1 ^ 2 - z.2 ^ 2 := by
        rw [← crossReal_sq_add_crossImag_sq, ← hd2, ← hd3]; linarith
      have hexp : exp (-(log (1 - z.1) - log (1 - z.1 ^ 2 - z.2 ^ 2) / 2)) =
          √(1 - z.1 ^ 2 - z.2 ^ 2) / (1 - z.1) := by
        rw [neg_sub, exp_sub, exp_log hlt, ← log_sqrt (by linarith),
          exp_log (sqrt_pos.2 (by linarith))]
      rw [StrandSystem.sweep, show straightenStep 0 0 z =
        (log (1 - z.1) - log (1 - z.1 ^ 2 - z.2 ^ 2) / 2, -z.2 / (1 - z.1)) by
          simp [straightenStep, discToPlane], hexp]
      ext j
      fin_cases j <;> simp [turningCurve, ← hz1.1, ← hz1.2, hd2, hd3, hq, hR] <;> ring
    rw [hK]
    exact hrev _
  have s₁ : (cyclicSystem _ c₀).toLink.IsIsotopic (cyclicSystem _ c₁).toLink :=
    isIsotopic_cyclicSystem_of_family c₀ c₁
      (F := fun s θ => straightenStep s 0 (discMotion n (-1 / 4) θ))
      (contDiff_straightened n contDiff_fst contDiff_const)
      (fun s hs => isCyclicMotion_straightened n hs h0 (.inl rfl)) (fun _ => rfl) fun _ => rfl
  have s₂ : (cyclicSystem _ c₁).toLink.IsIsotopic (cyclicSystem _ c₂).toLink :=
    isIsotopic_cyclicSystem_of_family c₁ c₂
      (F := fun s θ => straightenStep 1 s (discMotion n (-1 / 4) θ))
      (contDiff_straightened n contDiff_const contDiff_fst)
      (fun s hs => isCyclicMotion_straightened n h1 hs (.inr rfl)) (fun _ => rfl) fun _ => rfl
  have s₃ : (cyclicSystem _ c₂).toLink.IsIsotopic
      (cyclicSystem _ (isCyclicMotion_discMotion n 0)).toLink := by
    have hF := (contDiff_discMotion n).comp
      (f := fun x : ℝ × ℝ => (1 / 4 * (1 - x.1), x.2)) (by fun_prop)
    simp only [comp_def] at hF
    refine isIsotopic_cyclicSystem_of_family c₂ (isCyclicMotion_discMotion n 0)
      (F := fun s θ => discMotion n (1 / 4 * (1 - s)) θ) hF
      (fun s _ => isCyclicMotion_discMotion n _) (fun θ => ?_) (fun θ => by norm_num)
    have hz := discMotion_sq_lt n (-1 / 4) θ
    have hlt : 1 - (discMotion n (-1 / 4) θ).1 ≠ 0 := by
      nlinarith [sq_nonneg (discMotion n (-1 / 4) θ).2]
    simp only [straightenStep, discToPlane, sub_self, zero_mul, zero_add, one_mul]
    rw [div_mul_cancel₀ _ hlt]
    simp only [discMotion, polarPoint]
    rw [show 2 * π * (discAngle n θ + 1 / 4 * (1 - 0)) =
      2 * π * (discAngle n θ + -1 / 4) + π by ring, cos_add_pi, sin_add_pi]
    simp only [mul_neg]
  exact (((hiso.trans hKK').trans hsweep).trans s₁).trans (s₂.trans s₃)

end Canon.PretzelTwoThree

end
