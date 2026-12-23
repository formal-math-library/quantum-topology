import Canon.Lemmas.Montesinos.Turning.Step
import Canon.Lemmas.Montesinos.Orientation.Lift

/-!
# The shift of a power of the product of two lifted reflections

Let `t`, `t'` lie over reflections `L`, `L'` of the line whose product has period `q` there, and
let `(t t')^q` be the translation by `s`.  Then `s / q` is twice the difference of the mean heights
of the fixed points of `t` and of `t'`, less `κ` times the value of the step seen from the base
point.  Conversely the lift with any mean height exists.

## Main results

* `FibredBoundary.shift_div_eq`: the formula.
* `FibredBoundary.exists_lift_meanHeight`: lifts of a reflection with given mean height.
* `FibredBoundary.exists_eq_translation`: a periodic product lifts to a translation.
-/

noncomputable section

open scoped LinearAlgebra.Projectivization

namespace FibredBoundary

variable {κ : ℝ} {ξ : Line}

/-- The mean height of the two fixed points of a permutation over a reflection with the fixed
pair `P`: over a fixed point `x` the fixed height is half the height of the image of `(x, 0)`. -/
def meanHeight (g : Equiv.Perm (Line × ℝ)) (P : Line × Line) : ℝ :=
  ((g (P.1, 0)).2 + (g (P.2, 0)).2) / 4

/-- Above a fixed point of a reversing transformation a lift reflects the fibre. -/
theorem IsOver.apply_of_fixed {g : Equiv.Perm (Line × ℝ)} {L : (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ}
    (h : IsOver κ ξ g L) (hd : areaFactor L < 0) {x : Line} (hx : L • x = x) (u : ℝ) :
    g (x, u) = (x, (g (x, 0)).2 - u) := by
  have e := h.2 (x, 0) (x, u)
  have h1 : ∀ v : ℝ, (g (x, v)).1 = x := fun v => (h.1 (x, v)).trans hx
  simp only [tau, h1, orientation_self_right, sgn, sign_neg hd, SignType.coe_neg_one] at e
  exact Prod.ext (h1 u) (by linarith)

/-- The point above a fixed point with half that height is fixed. -/
theorem IsOver.apply_fixedHeight {g : Equiv.Perm (Line × ℝ)} {L : (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ}
    (h : IsOver κ ξ g L) (hd : areaFactor L < 0) {x : Line} (hx : L • x = x) :
    g (x, (g (x, 0)).2 / 2) = (x, (g (x, 0)).2 / 2) := by
  rw [h.apply_of_fixed hd hx]
  exact Prod.ext rfl (by ring)

/-- Powers are over powers. -/
theorem IsOver.pow {g : Equiv.Perm (Line × ℝ)} {L : (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ}
    (h : IsOver κ ξ g L) (n : ℕ) : IsOver κ ξ (g ^ n) (L ^ n) := by
  induction n with
  | zero => simpa using isOver_one κ ξ
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul κ ξ h

/-- A lift of a reflection with any mean height. -/
theorem exists_lift_meanHeight {L : (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ} {P : Line × Line}
    (hL : IsReflection L P) (m : ℝ) : ∃ c, meanHeight (lift κ ξ L c) P = m := by
  refine ⟨2 * m + κ / 4 * (orientation ξ (L • ξ) P.1 + orientation ξ (L • ξ) P.2), ?_⟩
  simp only [meanHeight, lift_apply, hL.fst, hL.snd]
  ring

/-- The height from the first to the last point of a finite sequence. -/
theorem tau_eq_sum (κ : ℝ) (ξ : Line) (p : ℕ → Line × ℝ) (n : ℕ) :
    tau κ ξ (p 0) (p n) = ∑ i ∈ Finset.range n, tau κ ξ (p i) (p (i + 1)) -
      κ / 2 * ∑ i ∈ Finset.range n, orientation (p 0).1 (p i).1 (p (i + 1)).1 := by
  induction n with
  | zero => simp [tau, orientation_self_right]
  | succ n ih =>
    have hδ : tau κ ξ (p 0) (p (n + 1)) = tau κ ξ (p 0) (p n) + tau κ ξ (p n) (p (n + 1)) -
        κ / 2 * orientation (p 0).1 (p n).1 (p (n + 1)).1 := by
      have h := orientation_cocycle ξ (p 0).1 (p n).1 (p (n + 1)).1
      simp only [tau]
      linear_combination (κ / 2) * h
    rw [hδ, ih, Finset.sum_range_succ, Finset.sum_range_succ]
    ring

section Orbit

variable {L L' : (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ} {q : ℕ} {b : Line}

/-- The iterates of the rotation are the powers of the product. -/
theorem rotate_iterate (L L' : (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ) (i : ℕ) (x : Line) :
    (rotate L L')^[i] x = (L * L') ^ i • x := by
  induction i with
  | zero => simp
  | succ i ih => rw [Function.iterate_succ_apply', ih, pow_succ', mul_smul, mul_smul, rotate]

/-- Powers of the product of two reversing transformations preserve the orientation. -/
theorem sgn_areaFactor_pow (hL : areaFactor L < 0) (hL' : areaFactor L' < 0) (i : ℕ) :
    0 < areaFactor ((L * L') ^ i) := by
  induction i with
  | zero => rw [pow_zero, areaFactor_one]; exact one_pos
  | succ i ih =>
    rw [pow_succ, areaFactor_mul, areaFactor_mul]
    exact mul_pos ih (mul_pos_of_neg_of_neg hL hL')

/-- The iterates of the rotation keep the orientation. -/
theorem orientation_rotate_iterate (hL : areaFactor L < 0) (hL' : areaFactor L' < 0) (i : ℕ)
    (x y z : Line) : orientation ((rotate L L')^[i] x) ((rotate L L')^[i] y)
      ((rotate L L')^[i] z) = orientation x y z := by
  rw [rotate_iterate, rotate_iterate, rotate_iterate, orientation_smul, sgn,
    sign_pos (sgn_areaFactor_pow hL hL' i), SignType.coe_one, one_mul]

variable (hb : (rotate L L')^[q] b = b)

include hb in
/-- A sum along a periodic orbit may start at the next point. -/
theorem sum_orbit_succ (G : Line → ℝ) :
    ∑ i ∈ Finset.range q, G ((rotate L L')^[i + 1] b) =
      ∑ i ∈ Finset.range q, G ((rotate L L')^[i] b) := by
  have h1 := Finset.sum_range_succ (fun i => G ((rotate L L')^[i] b)) q
  have h2 := Finset.sum_range_succ' (fun i => G ((rotate L L')^[i] b)) q
  simp only [hb, Function.iterate_zero_apply] at h1 h2
  linarith

include hb in
/-- A sum along a periodic orbit may be taken backwards. -/
theorem sum_orbit_reflect (G : Line → ℝ) :
    ∑ i ∈ Finset.range q, G ((rotate L L')^[q - i] b) =
      ∑ i ∈ Finset.range q, G ((rotate L L')^[i] b) := by
  rw [← sum_orbit_succ hb, ← Finset.sum_range_reflect (fun i => G ((rotate L L')^[i + 1] b)) q]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [show q - 1 - i + 1 = q - i by omega]

include hb in
/-- The reflections reverse the orbit of a fixed point of the second. -/
theorem smul_orbit (hi : ∀ x : Line, L • L • x = x) (hi' : ∀ x : Line, L' • L' • x = x)
    (hb' : L' • b = b) : ∀ i ≤ q,
      L' • (rotate L L')^[i] b = (rotate L L')^[q - i] b ∧
        L • (rotate L L')^[i] b = (rotate L L')^[q - i + 1] b := by
  have key : ∀ x : Line, L • x = rotate L L' (L' • x) := fun x => by rw [rotate, hi']
  intro i
  induction i with
  | zero =>
    intro _
    rw [Function.iterate_zero_apply, Nat.sub_zero, Function.iterate_succ_apply', hb, hb', rotate,
      hb']
    exact ⟨rfl, rfl⟩
  | succ i ih =>
    intro hiq
    have h := (ih (by omega)).1
    have h' : L • (rotate L L')^[i + 1] b = (rotate L L')^[q - i] b := by
      rw [Function.iterate_succ_apply', rotate, hi, h]
    have hinj : Function.Injective (rotate L L') := (MulAction.injective L).comp
      (MulAction.injective L')
    refine ⟨hinj ?_, by rw [h', show q - (i + 1) + 1 = q - i by omega]⟩
    rw [← key, h', ← Function.iterate_succ_apply' (rotate L L'),
      show (q - (i + 1)).succ = q - i by omega]

end Orbit

/-- Along the orbit of a fixed point `b` of the second reflection, twice the orientations against
`b` and a fixed point `a` of the first. -/
theorem two_mul_sum_orbit {L L' : (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ} {P P' : Line × Line}
    (hL : IsReflection L P) (hL' : IsReflection L' P') {q : ℕ} {a b : Line} (ha : L • a = a)
    (hb' : L' • b = b) (hb : (rotate L L')^[q] b = b) :
    2 * ∑ i ∈ Finset.range q, orientation ((rotate L L')^[i] b) b a =
      q * orientation b a (rotate L L' b) + ∑ i ∈ Finset.range q,
        orientation b ((rotate L L')^[i] b) ((rotate L L')^[i + 1] b) := by
  set R := rotate L L' with hR
  have hLb : L • b = R b := by rw [hR, rotate, hb']
  have e1 : ∑ i ∈ Finset.range q, orientation (R^[i] b) b a =
      -∑ i ∈ Finset.range q, orientation (R^[i] b) (R b) a := by
    have h : ∀ i ∈ Finset.range q, orientation (R^[i] b) b a =
        -orientation (R (R^[q - i] b)) (R b) a := by
      intro i hi
      rw [← Function.iterate_succ_apply' R, ← hLb,
        ← (smul_orbit hb hL.involutive hL'.involutive hb' i (Finset.mem_range.1 hi).le).2]
      conv_rhs => rw [← ha]
      rw [orientation_smul, sgn, sign_neg hL.reversing, SignType.coe_neg_one]
      ring
    rw [Finset.sum_congr rfl h, Finset.sum_neg_distrib, neg_inj,
      sum_orbit_reflect hb fun x => orientation (R x) (R b) a]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
      (sum_orbit_succ hb fun x => orientation x (R b) a)
    rw [Function.iterate_succ_apply']
  have e2 : ∑ i ∈ Finset.range q, orientation b (R^[i] b) (R^[i + 1] b) =
      ∑ i ∈ Finset.range q, orientation (R^[i] b) b (R b) := by
    refine (Finset.sum_congr rfl fun i hi => ?_).trans
      (sum_orbit_reflect hb fun x => orientation x b (R b))
    rw [Finset.mem_range] at hi
    rw [← orientation_rotate_iterate hL.reversing hL'.reversing (q - i) b,
      ← Function.iterate_add_apply, ← Function.iterate_add_apply,
      show q - i + i = q by omega, show q - i + (i + 1) = q + 1 by omega,
      Function.iterate_succ_apply', hb]
  have e3 : ∀ x, orientation x b a - orientation x (R b) a =
      orientation x b (R b) + orientation b a (R b) := fun x => by
    have h := orientation_cocycle x b (R b) a
    rw [orientation_swap12 b (R b) a]
    linarith
  rw [e2, two_mul]
  conv_lhs => arg 2; rw [e1]
  rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun i _ => e3 _,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

/-- The shift through one fixed point of each reflection. -/
theorem shift_eq {t t' : Equiv.Perm (Line × ℝ)} {L L' : (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ}
    {P P' : Line × Line} (ht : IsOver κ ξ t L) (ht' : IsOver κ ξ t' L') (hL : IsReflection L P)
    (hL' : IsReflection L' P') {q : ℕ} {s : ℝ} (hs : (t * t') ^ q = translation s)
    {a b : Line × ℝ} (ha : t a = a) (hb : t' b = b) :
    s = 2 * q * tau κ ξ b a -
      κ * ∑ i ∈ Finset.range q, orientation ((rotate L L')^[i] b.1) b.1 a.1 := by
  have ha1 : L • a.1 = a.1 := by rw [← ht.1, ha]
  have hb1 : L' • b.1 = b.1 := by rw [← ht'.1, hb]
  have hz := ht.mul κ ξ ht'
  have hsg : sgn (areaFactor (L * L')) = 1 := by
    have := sgn_areaFactor_pow hL.reversing hL'.reversing 1
    rw [pow_one] at this
    rw [sgn, sign_pos this, SignType.coe_one]
  set p : ℕ → Line × ℝ := fun i => ((t * t') ^ i) b with hp
  have hp0 : p 0 = b := by simp [hp]
  have hpsucc : ∀ i, p (i + 1) = (t * t') (p i) := fun i => by
    simp only [hp, pow_succ', Equiv.Perm.mul_apply]
  have hfst : ∀ i, (p i).1 = (rotate L L')^[i] b.1 := by
    intro i
    induction i with
    | zero => rw [hp0, Function.iterate_zero_apply]
    | succ i ih => rw [hpsucc, hz.1, ih, Function.iterate_succ_apply', mul_smul, rotate]
  have hq : p q = (b.1, b.2 + s) := by simp only [hp, hs, translation_apply]
  have hper : (rotate L L')^[q] b.1 = b.1 := by rw [← hfst, hq]
  have hstep : ∀ i, tau κ ξ (p i) (p (i + 1)) = tau κ ξ (p 0) (p 1) := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => rw [hpsucc (i + 1), hpsucc i, hz.2, hsg, one_mul, ← hpsucc i, ih]
  have hfirst : tau κ ξ (p 0) (p 1) =
      2 * tau κ ξ b a - κ / 2 * orientation b.1 a.1 (rotate L L' b.1) := by
    have e1 : p 1 = t b := by rw [hpsucc, hp0, Equiv.Perm.mul_apply, hb]
    have e2 : tau κ ξ a (t b) = tau κ ξ b a := by
      conv_lhs => rw [← ha]
      rw [ht.2, sgn, sign_neg hL.reversing, SignType.coe_neg_one, tau_swap κ ξ b a]
      ring
    have e3 : (t b).1 = rotate L L' b.1 := by rw [ht.1, rotate, hb1]
    have h := orientation_cocycle ξ b.1 a.1 (t b).1
    rw [e1, hp0, ← e3]
    simp only [tau] at e2 ⊢
    linear_combination (κ / 2) * h + e2
  have hsum := tau_eq_sum κ ξ p q
  rw [hq, hp0, Finset.sum_congr rfl fun i _ => hstep i, hfirst, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul] at hsum
  simp only [hfst, tau, orientation_self_right] at hsum
  have h2 := two_mul_sum_orbit hL hL' ha1 hb1 hper
  simp only [tau] at hsum ⊢
  linear_combination hsum + (κ / 2) * h2

/-- Seen from the orbit of one fixed point, the second pair may be replaced by either of its
points. -/
theorem sum_orbit_pair {L L' : (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ} {P : Line × Line} {b b' : Line}
    (hi : ∀ x : Line, L • L • x = x) (hL' : areaFactor L' < 0)
    (hi' : ∀ x : Line, L' • L' • x = x) (hb₁ : L' • b = b) (hb₂ : L' • b' = b') {q : ℕ}
    (hb : (rotate L L')^[q] b = b)
    (hsep : orientation b b' P.1 + orientation b b' P.2 = 0) :
    ∑ i ∈ Finset.range q, (orientation ((rotate L L')^[i] b) b' P.1 +
        orientation ((rotate L L')^[i] b) b' P.2) =
      ∑ i ∈ Finset.range q, (orientation ((rotate L L')^[i] b) b P.1 +
        orientation ((rotate L L')^[i] b) b P.2) := by
  have h0 : ∑ i ∈ Finset.range q, orientation ((rotate L L')^[i] b) b b' = 0 := by
    have h : ∀ i ∈ Finset.range q, orientation ((rotate L L')^[i] b) b b' =
        -orientation ((rotate L L')^[q - i] b) b b' := by
      intro i hiq
      rw [← (smul_orbit hb hi hi' hb₁ i (Finset.mem_range.1 hiq).le).1]
      conv_rhs => arg 1; arg 2; rw [← hb₁]
      conv_rhs => arg 1; arg 3; rw [← hb₂]
      rw [orientation_smul, sgn, sign_neg hL', SignType.coe_neg_one]
      ring
    have e := Finset.sum_congr rfl h
    rw [Finset.sum_neg_distrib, sum_orbit_reflect hb fun x => orientation x b b'] at e
    linarith
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  have h : ∀ x : Line, orientation x b' P.1 + orientation x b' P.2 -
      (orientation x b P.1 + orientation x b P.2) = -2 * orientation x b b' := fun x => by
    have h₁ := orientation_cocycle x b b' P.1
    have h₂ := orientation_cocycle x b b' P.2
    linarith
  rw [Finset.sum_congr rfl fun i _ => h _, ← Finset.mul_sum, h0, mul_zero]

/-- **The shift formula.**  Let `t`, `t'` lie over reflections with the fixed pairs `P`, `P'`,
of which `P` has orientation zero on average against `P'`, and let `(t t')^q` translate by `s`.
Then `s / q` is twice the difference of the mean heights less `κ` times the value of the step at
the base point. -/
theorem shift_div_eq {t t' : Equiv.Perm (Line × ℝ)} {L L' : (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ}
    {P P' : Line × Line} (ht : IsOver κ ξ t L) (ht' : IsOver κ ξ t' L') (hL : IsReflection L P)
    (hL' : IsReflection L' P') {q : ℕ} (hq : 1 ≤ q) {s : ℝ}
    (hs : (t * t') ^ q = translation s)
    (hsep : orientation P'.1 P'.2 P.1 + orientation P'.1 P'.2 P.2 = 0) :
    s / q = 2 * (meanHeight t P - meanHeight t' P') - κ * stepValue L L' q ξ P P' := by
  have key : ∀ x y : Line, L • x = x → L' • y = y →
      s = 2 * q * ((t (x, 0)).2 / 2 - (t' (y, 0)).2 / 2 + κ / 2 * orientation ξ y x) -
        κ * ∑ i ∈ Finset.range q, orientation ((rotate L L')^[i] y) y x := fun x y hx hy =>
    shift_eq ht ht' hL hL' hs (ht.apply_fixedHeight hL.reversing hx)
      (ht'.apply_fixedHeight hL'.reversing hy)
  have hper : ∀ y : Line, L' • y = y → (rotate L L')^[q] y = y := fun y hy => by
    rw [rotate_iterate, ← ((ht.mul κ ξ ht').pow q).1 (y, 0), hs, translation_apply]
  have hsep' : orientation P'.2 P'.1 P.1 + orientation P'.2 P'.1 P.2 = 0 := by
    rw [orientation_swap01 P'.1 P'.2, orientation_swap01 P'.1 P'.2]
    linarith
  have m₁ := sum_orbit_pair hL.involutive hL'.reversing hL'.involutive hL'.fst
    hL'.snd (hper _ hL'.fst) hsep
  have m₂ := sum_orbit_pair hL.involutive hL'.reversing hL'.involutive hL'.snd
    hL'.fst (hper _ hL'.snd) hsep'
  have horb : orbitOrientation L L' q P P' * (4 * q) =
      ∑ i ∈ Finset.range q, orientation ((rotate L L')^[i] P'.1) P'.1 P.1 +
      ∑ i ∈ Finset.range q, orientation ((rotate L L')^[i] P'.1) P'.1 P.2 +
      ∑ i ∈ Finset.range q, orientation ((rotate L L')^[i] P'.2) P'.2 P.1 +
      ∑ i ∈ Finset.range q, orientation ((rotate L L')^[i] P'.2) P'.2 P.2 := by
    have hq0 : (q : ℝ) ≠ 0 := by positivity
    simp only [orbitOrientation, pairOrientation, add_div, Finset.sum_add_distrib,
      ← Finset.sum_div] at m₁ m₂ ⊢
    field_simp
    linear_combination m₁ + m₂
  have k11 := key _ _ hL.fst hL'.fst
  have k12 := key _ _ hL.snd hL'.fst
  have k21 := key _ _ hL.fst hL'.snd
  have k22 := key _ _ hL.snd hL'.snd
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  rw [div_eq_iff hq0, meanHeight, meanHeight, stepValue, pairOrientation]
  linear_combination (1 / 4 : ℝ) * (k11 + k12 + k21 + k22) + (κ / 4) * horb

/-- A product of lifts of reflections whose rotation has period `q` has a translation as its
`q`th power. -/
theorem exists_eq_translation {t t' : Equiv.Perm (Line × ℝ)} {L L' : (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ}
    (ht : IsOver κ ξ t L) (ht' : IsOver κ ξ t' L') (hL : areaFactor L < 0)
    (hL' : areaFactor L' < 0) {q : ℕ} (hR : ∀ x, (rotate L L')^[q] x = x) :
    ∃ s, (t * t') ^ q = translation s :=
  ⟨_, ((ht.mul κ ξ ht').pow q).eq_translation κ ξ (fun x => by rw [← rotate_iterate, hR])
    (sgn_areaFactor_pow hL hL' q)⟩

end FibredBoundary

end
