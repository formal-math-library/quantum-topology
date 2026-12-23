import Canon.Lemmas.Topology.RibbonTangle.Bands
import Canon.Lemmas.Topology.RibbonTangle.HalfTurn

/-!
# The standard crossing and twist are ribbon tangles

Their bands run through all levels, so that the height tells the parameter along a band.

## Main definitions

* `RibbonTangle.throughStep`: the step in `stdTwistPoint` and `stdCrossPoint`.
* `RibbonTangle.stdTwistMap`, `RibbonTangle.stdCrossMap`: the bands as maps of the plane.

## Main results

* `RibbonTangle.exists_isStdCrossing`, `RibbonTangle.exists_isStdTwist`
-/

open Set Topology Real
open scoped unitInterval

noncomputable section

universe w

namespace RibbonTangle

/-- A strip that crosses the levels and is not folded within them is immersed. -/
theorem injective_fderiv_of_height {g : ℝ × ℝ → ℝ × ℝ × ℝ} {t s z : ℝ} {b : ℝ × ℝ × ℝ}
    (hg : DifferentiableAt ℝ g (t, s)) (hz : HasDerivAt (fun t' => (g (t', s)).2.2) z t)
    (hz₀ : z ≠ 0) (hb : HasDerivAt (fun s' => g (t, s')) b s) (hb₀ : b ≠ 0) (hb₂ : b.2.2 = 0) :
    Function.Injective (fderiv ℝ g (t, s)) := by
  have ha := hg.hasFDerivAt.comp_hasDerivAt t (HasDerivAt.prodMk (hasDerivAt_id t)
    (hasDerivAt_const t s))
  refine injective_fderiv_of_partial hg ha hb fun u v huv => ?_
  have h₂ : (fderiv ℝ g (t, s) (1, 0)).2.2 = z :=
    (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
      |>.comp_hasDerivAt t ha).unique hz
  have e := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) huv
  simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul, hb₂, h₂, mul_zero, add_zero,
    Prod.snd_zero] at e
  obtain rfl := (mul_eq_zero.1 e).resolve_right hz₀
  rw [zero_smul, zero_add] at huv
  exact ⟨rfl, (smul_eq_zero.1 huv).resolve_right hb₀⟩

variable {Lab : Type w}

/-- The ends of bands that run from the slots of one level to those of the other. -/
def throughSlot {n : ℕ} (f : Equiv.Perm (Fin n)) (d : Fin n → Bool) :
    Fin n × Bool ≃ Fin n ⊕ Fin n where
  toFun p := if p.2 = d p.1 then .inr (f p.1) else .inl p.1
  invFun := Sum.elim (fun b => (b, !d b)) fun k => (f.symm k, d (f.symm k))
  left_inv p := by
    obtain ⟨b, e⟩ := p
    cases e <;> cases h : d b <;> simp [h]
  right_inv k := by
    rcases k with k | k <;> simp

/-- The smooth step of the standard twist and crossing: `0` for `t ≤ 1/3` and `1` for `t ≥ 2/3`. -/
def throughStep (t : ℝ) : ℝ := Real.smoothTransition (3 * t - 1)

/-- This step is smooth. -/
theorem contDiff_throughStep {n : ℕ∞} : ContDiff ℝ n throughStep :=
  smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

/-- This step is `0` near the first end. -/
theorem throughStep_of_le {t : ℝ} (h : t ≤ 1 / 3) : throughStep t = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

/-- This step is `1` near the second end. -/
theorem throughStep_of_ge {t : ℝ} (h : 2 / 3 ≤ t) : throughStep t = 1 :=
  smoothTransition.one_of_one_le (by linarith)

/-- The band of the standard twist, as a map of the plane. -/
def stdTwistMap (p : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (cos (2 * π * throughStep p.1) * stdOffset p.2, sin (2 * π * throughStep p.1) * stdOffset p.2,
    p.1)

/-- On the square it is the standard twist. -/
theorem stdTwistMap_coe (p : I × I) :
    stdTwistMap ((p.1 : ℝ), (p.2 : ℝ)) = stdTwistPoint p := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp only [stdTwistMap, stdTwistPoint, throughStep, stdOffset] <;> ring_nf

/-- The standard twist is smooth. -/
theorem contDiff_stdTwistPoint : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) stdTwistMap := by
  have h : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun p : ℝ × ℝ => throughStep p.1 :=
    (contDiff_throughStep (n := ⊤)).comp contDiff_fst
  unfold stdTwistMap stdOffset
  fun_prop

/-- The offset has slope `1/2`. -/
theorem hasDerivAt_stdOffset (s : ℝ) : HasDerivAt stdOffset (1 / 2) s :=
  ((hasDerivAt_id s).sub_const (1 / 2)).div_const 2

/-- The standard twist is immersed. -/
theorem injective_fderiv_stdTwistPoint (t s : ℝ) :
    Function.Injective (fderiv ℝ stdTwistMap (t, s)) := by
  have h := hasDerivAt_stdOffset s
  refine injective_fderiv_of_height (contDiff_stdTwistPoint.differentiable (by simp) _)
    (hasDerivAt_id t) one_ne_zero (HasDerivAt.prodMk (h.const_mul (cos (2 * π * throughStep t)))
      (HasDerivAt.prodMk (h.const_mul (sin (2 * π * throughStep t))) (hasDerivAt_const s t))) ?_ rfl
  intro h
  have e₁ := congrArg Prod.fst h
  have e₂ := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h
  simp only [Prod.fst_zero, Prod.snd_zero] at e₁ e₂
  nlinarith [sin_sq_add_cos_sq (2 * π * throughStep t)]

/-- **The standard twist exists**, on an upward end. -/
theorem exists_isStdTwist (a : Lab) : ∃ T : RibbonTangle Lab,
    T.source = [(a, true)] ∧ T.target = [(a, true)] ∧ T.IsStdTwist := by
  refine ⟨ofBands [(a, true)] [(a, true)] (n := 1) (fun _ => stdTwistMap)
    (fun _ => contDiff_stdTwistPoint) (fun _ t s => injective_fderiv_stdTwistPoint t s)
    (fun b b' t s t' s' e => ?_) (fun _ => a) (throughSlot 1 fun _ => true)
    (fun b e => by obtain rfl := Subsingleton.elim b 0; cases e <;> rfl) (fun b e t s h => ?_)
    (fun _ t s h h' => ⟨h, h'⟩), rfl, rfl, rfl, rfl, fun _ p => stdTwistMap_coe p⟩
  · obtain rfl : t = t' := Subtype.ext (congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) e)
    have e₁ := congrArg Prod.fst e
    have e₂ := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) e
    simp only [stdTwistMap, stdOffset] at e₁ e₂
    refine ⟨Subsingleton.elim _ _, rfl, Subtype.ext ?_⟩
    linear_combination (2 * cos (2 * π * throughStep t)) * e₁ +
      (2 * sin (2 * π * throughStep t)) * e₂ -
      ((s : ℝ) - s') * sin_sq_add_cos_sq (2 * π * throughStep t)
  · have key : stdTwistMap (t, s) = ribbonEnd 0 true t s := by
      cases e
      · simp only [Bool.false_eq_true, if_false, sub_zero, abs_of_nonneg t.2.1] at h
        simp [stdTwistMap, stdOffset, ribbonEnd,
          throughStep_of_le (show (t : ℝ) ≤ 1 / 3 by linarith)]
      · simp only [if_true, abs_of_nonpos (sub_nonpos.2 t.2.2)] at h
        simp [stdTwistMap, stdOffset, ribbonEnd,
          throughStep_of_ge (show 2 / 3 ≤ (t : ℝ) by linarith)]
    obtain rfl := Subsingleton.elim b 0
    cases e
    · refine key.trans (congrArg (ribbonEnd 0 true · s) ?_)
      simp [abs_of_nonneg t.2.1]
    · refine key.trans (congrArg (ribbonEnd 0 true · s) ?_)
      simp [abs_of_nonpos (sub_nonpos.2 t.2.2)]

/-- The height of a band of the standard crossing, which points upwards if `d` is true. -/
def crossHeight (d : Bool) (t : ℝ) : ℝ := if d then t else 1 - t

/-- The angle by which the bands of the standard crossing have turned at the height `h`. -/
def crossAngle (h : ℝ) : ℝ := π * throughStep h

/-- The bands of the standard crossings, as maps of the plane. -/
def stdCrossMap (ε : Bool) (i : Fin 2) (d : Bool) (p : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2 + (if i = 0 then -1 else 1) * cos (crossAngle (crossHeight d p.1)) / 2 +
      (if d then 1 else -1) * stdOffset p.2,
    (if i = 0 then -1 else 1) * (if ε then 1 else -1) *
      sin (crossAngle (crossHeight d p.1)) / 2,
    crossHeight d p.1)

/-- On the square the bands of each standard crossing are among these maps. -/
theorem exists_stdCrossMap_coe (ε : Bool) : ∃ δ : Bool, ∀ (i : Fin 2) (d : Bool) (p : I × I),
    stdCrossMap δ i d ((p.1 : ℝ), (p.2 : ℝ)) = stdCrossPoint ε i d p := by
  first
  | (refine ⟨ε, fun i d p => ?_⟩
     cases ε <;> cases d <;> fin_cases i <;> refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
       simp only [stdCrossPoint] <;> (try simp only [stdCrossAngle]) <;>
       (try simp only [stdCrossHeight]) <;>
       simp [stdCrossMap, crossAngle, crossHeight, throughStep, stdOffset] <;> ring_nf
     done)
  | (refine ⟨!ε, fun i d p => ?_⟩
     cases ε <;> cases d <;> fin_cases i <;> refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
       simp only [stdCrossPoint] <;> (try simp only [stdCrossAngle]) <;>
       (try simp only [stdCrossHeight]) <;>
       simp [stdCrossMap, crossAngle, crossHeight, throughStep, stdOffset] <;> ring_nf
     done)

/-- The bands of the standard crossing are smooth. -/
theorem contDiff_stdCrossPoint (ε : Bool) (i : Fin 2) (d : Bool) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (stdCrossMap ε i d) := by
  have h₀ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun p : ℝ × ℝ => crossHeight d p.1 := by
    unfold crossHeight
    cases d <;> simp only [Bool.false_eq_true, if_false, if_true] <;> fun_prop
  have h : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun p : ℝ × ℝ => throughStep (crossHeight d p.1) :=
    (contDiff_throughStep (n := ⊤)).comp h₀
  unfold stdCrossMap stdOffset crossAngle
  fun_prop

/-- The height of a band has slope `1` or `-1`. -/
theorem hasDerivAt_stdCrossHeight (d : Bool) (t : ℝ) :
    HasDerivAt (crossHeight d) (if d then 1 else -1) t := by
  cases d
  · exact (hasDerivAt_id t).const_sub 1
  · exact hasDerivAt_id t

/-- The bands of the standard crossing are immersed. -/
theorem injective_fderiv_stdCrossPoint (ε : Bool) (i : Fin 2) (d : Bool) (t s : ℝ) :
    Function.Injective (fderiv ℝ (stdCrossMap ε i d) (t, s)) := by
  refine injective_fderiv_of_height ((contDiff_stdCrossPoint ε i d).differentiable (by simp) _)
    (hasDerivAt_stdCrossHeight d t) (by cases d <;> simp)
    (HasDerivAt.prodMk (((hasDerivAt_stdOffset s).const_mul (if d then 1 else -1)).const_add
      (1 / 2 + (if i = 0 then -1 else 1) * cos (crossAngle (crossHeight d t)) / 2))
      (HasDerivAt.prodMk (hasDerivAt_const s (stdCrossMap ε i d (t, s)).2.1)
        (hasDerivAt_const s (crossHeight d t)))) ?_ rfl
  intro h
  have e₁ := congrArg Prod.fst h
  cases d <;> norm_num at e₁

/-- High up a band of a crossing is straight over the other slot. -/
theorem stdCrossPoint_of_gt {ε d : Bool} {i : Fin 2} {t : ℝ} {s : I}
    (h : 7 / 8 < crossHeight d t) :
    stdCrossMap ε i d (t, s) = ribbonEnd (Equiv.swap 0 1 i : Fin 2) d (crossHeight d t) s := by
  simp only [stdCrossMap, crossAngle,
    throughStep_of_ge (show 2 / 3 ≤ crossHeight d t by linarith), ribbonEnd, stdOffset,
    mul_one, cos_pi, sin_pi, mul_zero, zero_div]
  cases d <;> fin_cases i <;> refine Prod.ext ?_ rfl <;> simp <;> ring

/-- Low down it is straight over its own slot. -/
theorem stdCrossPoint_of_lt {ε d : Bool} {i : Fin 2} {t : ℝ} {s : I}
    (h : crossHeight d t < 1 / 8) :
    stdCrossMap ε i d (t, s) = ribbonEnd i d (crossHeight d t) s := by
  simp only [stdCrossMap, crossAngle,
    throughStep_of_le (show crossHeight d t ≤ 1 / 3 by linarith), ribbonEnd, stdOffset,
    mul_zero, cos_zero, sin_zero, zero_div]
  cases d <;> fin_cases i <;> refine Prod.ext ?_ rfl <;> simp <;> ring

/-- At one height the two bands of a crossing are apart. -/
theorem stdCrossPoint_ne {ε d d' : Bool} {t t' : ℝ} {s s' : I} :
    stdCrossMap ε 0 d (t, s) ≠ stdCrossMap ε 1 d' (t', s') := by
  intro e
  have e₀ : crossHeight d t = crossHeight d' t' := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) e
  have e₁ := congrArg Prod.fst e
  have e₂ := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) e
  simp only [stdCrossMap, stdOffset, ← e₀] at e₁ e₂
  have h := sin_sq_add_cos_sq (crossAngle (crossHeight d t))
  have hs : sin (crossAngle (crossHeight d t)) = 0 := by
    cases ε <;> simp at e₂ <;> linarith
  rw [hs] at h
  have := s.2.1
  have := s.2.2
  have := s'.2.1
  have := s'.2.2
  cases d <;> cases d' <;> simp at e₁ <;> nlinarith

/-- A band of a crossing does not meet itself. -/
theorem stdCrossPoint_injective {ε d : Bool} {i : Fin 2} {t t' s s' : I}
    (e : stdCrossMap ε i d (t, s) = stdCrossMap ε i d (t', s')) : t = t' ∧ s = s' := by
  have e₀ : crossHeight d t = crossHeight d t' := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) e
  obtain rfl : t = t' := Subtype.ext (by cases d <;> simpa [crossHeight] using e₀)
  have e₁ := congrArg Prod.fst e
  simp only [stdCrossMap, stdOffset] at e₁
  exact ⟨rfl, Subtype.ext (by cases d <;> simp at e₁ <;> linarith)⟩

/-- Near an end the height of a band is its distance from the level of this end. -/
theorem stdCrossHeight_end (d e : Bool) (t : I) : crossHeight d t =
    if e = d then 1 - |(t : ℝ) - (if e then 1 else 0)| else |(t : ℝ) - (if e then 1 else 0)| := by
  cases d <;> cases e <;>
    simp [crossHeight, abs_of_nonneg t.2.1, abs_of_nonpos (sub_nonpos.2 t.2.2)]

/-- **The standard crossing exists**, for both signs and all directions. -/
theorem exists_isStdCrossing (ε d₀ d₁ : Bool) (a b : Lab) : ∃ T : RibbonTangle Lab,
    T.source = [(a, d₀), (b, d₁)] ∧ T.target = [(b, d₁), (a, d₀)] ∧ T.IsStdCrossing ε d₀ d₁ := by
  obtain ⟨δ, hδ⟩ := exists_stdCrossMap_coe ε
  refine ⟨ofBands [(a, d₀), (b, d₁)] [(b, d₁), (a, d₀)] (n := 2)
    (fun i => stdCrossMap δ i (![d₀, d₁] i)) (fun i => contDiff_stdCrossPoint δ i _)
    (fun i t s => injective_fderiv_stdCrossPoint δ i _ t s) (fun i i' t s t' s' e => ?_) ![a, b]
    (throughSlot (Equiv.swap 0 1) ![d₀, d₁]) (fun i e => ?_) (fun i e t s h => ?_)
    (fun i t s h h' => ?_), rfl, rfl, rfl, rfl, fun (i : Fin 2) p => hδ i (![d₀, d₁] i) p⟩
  · match i, i' with
    | 0, 0 => exact ⟨rfl, stdCrossPoint_injective e⟩
    | 1, 1 => exact ⟨rfl, stdCrossPoint_injective e⟩
    | 0, 1 => exact absurd e stdCrossPoint_ne
    | 1, 0 => exact absurd e.symm stdCrossPoint_ne
  · cases d₀ <;> cases d₁ <;> cases e <;> fin_cases i <;> rfl
  · have hz := stdCrossHeight_end (![d₀, d₁] i) e t
    by_cases he : e = ![d₀, d₁] i
    · rw [if_pos he] at hz
      rw [show throughSlot (Equiv.swap 0 1) ![d₀, d₁] (i, e) = .inr (Equiv.swap 0 1 i) from
        if_pos he]
      exact (stdCrossPoint_of_gt (by rw [hz]; linarith)).trans (by rw [hz, he])
    · rw [if_neg he] at hz
      rw [show throughSlot (Equiv.swap 0 1) ![d₀, d₁] (i, e) = .inl i from if_neg he]
      exact (stdCrossPoint_of_lt (by rw [hz]; exact h)).trans
        (by rw [hz, Bool.eq_not_of_ne (Ne.symm he)])
  · have : crossHeight (![d₀, d₁] i) t = t ∨ crossHeight (![d₀, d₁] i) t = 1 - t := by
      cases ![d₀, d₁] i
      exacts [Or.inr rfl, Or.inl rfl]
    change crossHeight (![d₀, d₁] i) t ∈ _
    rcases this with e | e <;> rw [e] <;> constructor <;> linarith

end RibbonTangle

end
