import Canon.Lemmas.StatementNotions.Supercohomology.Gauge
import Canon.Lemmas.StatementNotions.Supercohomology.ZeroClass

/-!
# The laws of stacks of supercohomology cocycles

Stacks are commutative and associative up to gauge transformations, and every cocycle has an
inverse.
-/

namespace StatementNotions.Supersimplex

open Supercocycle BitExpr

variable {ι : Type} {t n m l : ι → ι → ι → ZMod 2} {β γ δ : ι → ι → ι → ι → ZMod 2}

/-- The cochain whose coboundary is the difference between the phases of the two stacks of two
cocycles, up to signs. -/
def commutatorRoot (n m : ι → ι → ι → ZMod 2) (β γ : ι → ι → ι → ι → ZMod 2) (a b c d : ι) :
    ZMod 8 :=
  2 * (lift (n a b d * n b c d * m a b c) + lift (n a b d * n b c d * m a c d) +
      lift (n a c d * m a b c) + lift (n a b c * n a c d * m a b c) +
      lift (n a b c * n a c d * m a c d)) +
    2 * (2 * lift (n b c d * m a b d * m b c d + n a c d * m a b c * β a b c d +
      β a b c d * γ a b c d + n a c d * n b c d * m a b c * m a c d +
      n b c d * m a b c * γ a b c d + n a b c * n a b d * m a c d + n a b d * m a b d * m b c d +
      n a b d * m a b c * m a c d + n b c d * m a b d * β a b c d + n a b c * n a c d * m a b c +
      n a b c * n a c d * m a c d * m b c d + n a b c * m a c d * m b c d +
      n a c d * m a b d * γ a b c d + n a b d * m b c d * β a b c d +
      n a b d * m a c d * γ a b c d + n a b c * m b c d * γ a b c d +
      n a b c * m a c d * β a b c d)) -
    (lift (n a c d * m a b c) + lift (n a b d * m b c d))

set_option maxRecDepth 100000 in
/-- The phases of the two stacks of two cocycles differ by a gauge transformation. -/
theorem stackRoot_comm (ht : ∀ a b c d, t b c d + t a c d + t a b d + t a b c = 0)
    (hn : ∀ a b c d, n b c d + n a c d + n a b d + n a b c = 0)
    (hm : ∀ a b c d, m b c d + m a c d + m a b d + m a b c = 0)
    (hβ : ∀ a b c d e, β b c d e + β a c d e + β a b d e + β a b c e + β a b c d =
      fermionCoboundary t n a b c d e)
    (hγ : ∀ a b c d e, γ b c d e + γ a c d e + γ a b d e + γ a b c e + γ a b c d =
      fermionCoboundary t m a b c d e) (v : Fin 7 → ι) :
    let F := commutatorRoot n m β γ
    stackRoot t m n γ β (v 0) (v 1) (v 2) (v 3) (v 4) =
      stackRoot t n m β γ (v 0) (v 1) (v 2) (v 3) (v 4) +
      (2 * (2 * lift (gaugeSign (fun a b c => n a b c * m a b c) t (fun a b c => n a b c + m a b c)
        (fun a b c d => β a b c d + γ a b c d + cupOne m n a b c d)
        (v 0) (v 1) (v 2) (v 3) (v 4))) +
      (F (v 1) (v 2) (v 3) (v 4) - F (v 0) (v 2) (v 3) (v 4) + F (v 0) (v 1) (v 3) (v 4) -
        F (v 0) (v 1) (v 2) (v 4) + F (v 0) (v 1) (v 2) (v 3))) := by
  let x : ℕ → ι → ι → ι → ι → ZMod 2
    | 0 => fun p q r _ => t p q r
    | 1 => fun p q r _ => n p q r
    | 2 => fun p q r _ => m p q r
    | 3 => β
    | _ => γ
  have h0 := lift_triangle x v 0 ht rfl
  have h1 := lift_triangle x v 1 hn rfl
  have h2 := lift_triangle x v 2 hm rfl
  have h3 := lift_tetrahedron x v 3 hβ rfl h0 h1
  have h4 := lift_tetrahedron x v 4 hγ rfl h0 h2
  simp only [stackRoot, intCast_stackExponent, stackSign, cross, cupOne, coboundaryTwo, gaugeSign,
    commutatorRoot, fermionCoboundary, lift_add, lift_mul, h0, h1, h2, h3, h4,
    sub_eq_add_neg, eval_add, eval_mul, eval_neg, eval_two, eval_liftAdd]
  exact eval_eq_eval _ _ (by decide +kernel)

/-- The cochain whose coboundary is the difference between the phases of the two stacks of three
cocycles. -/
def associatorRoot (n m l : ι → ι → ι → ZMod 2) (β : ι → ι → ι → ι → ZMod 2) (a b c d : ι) :
    ZMod 8 :=
  2 * (lift (n b c d * m b c d * l a b d) + lift (n a b c * m a b c * l a c d)) +
    2 * (2 * lift (n b c d * m a b d * m a c d * l a c d + m a b c * l a c d * β a b c d +
      n a b c * m a c d * l a b c + n a b c * n b c d * m a b d * l a c d +
      n a b c * m a b c * m a c d * l a c d + n b c d * m a b d * l a b c +
      n a b c * m a c d * m b c d * l a b d + n b c d * m a b d * m b c d * l a b d +
      n b c d * m a b d * m b c d * l a c d + n a b c * m b c d * l a b d * l a c d +
      m b c d * l a b d * β a b c d))

set_option maxRecDepth 100000 in
/-- The phases of the two stacks of three cocycles differ by a gauge transformation. -/
theorem stackRoot_assoc (ht : ∀ a b c d, t b c d + t a c d + t a b d + t a b c = 0)
    (hn : ∀ a b c d, n b c d + n a c d + n a b d + n a b c = 0)
    (hm : ∀ a b c d, m b c d + m a c d + m a b d + m a b c = 0)
    (hl : ∀ a b c d, l b c d + l a c d + l a b d + l a b c = 0)
    (hβ : ∀ a b c d e, β b c d e + β a c d e + β a b d e + β a b c e + β a b c d =
      fermionCoboundary t n a b c d e)
    (hγ : ∀ a b c d e, γ b c d e + γ a c d e + γ a b d e + γ a b c e + γ a b c d =
      fermionCoboundary t m a b c d e)
    (hδ : ∀ a b c d e, δ b c d e + δ a c d e + δ a b d e + δ a b c e + δ a b c d =
      fermionCoboundary t l a b c d e) (v : Fin 7 → ι) :
    let F := associatorRoot n m l β
    stackRoot t n m β γ (v 0) (v 1) (v 2) (v 3) (v 4) +
        stackRoot t (fun a b c => n a b c + m a b c) l
          (fun a b c d => β a b c d + γ a b c d + cupOne m n a b c d) δ
          (v 0) (v 1) (v 2) (v 3) (v 4) =
      stackRoot t m l γ δ (v 0) (v 1) (v 2) (v 3) (v 4) +
        stackRoot t n (fun a b c => m a b c + l a b c) β
          (fun a b c d => γ a b c d + δ a b c d + cupOne l m a b c d)
          (v 0) (v 1) (v 2) (v 3) (v 4) +
        (F (v 1) (v 2) (v 3) (v 4) - F (v 0) (v 2) (v 3) (v 4) + F (v 0) (v 1) (v 3) (v 4) -
          F (v 0) (v 1) (v 2) (v 4) + F (v 0) (v 1) (v 2) (v 3)) := by
  let x : ℕ → ι → ι → ι → ι → ZMod 2
    | 0 => fun p q r _ => t p q r
    | 1 => fun p q r _ => n p q r
    | 2 => fun p q r _ => m p q r
    | 3 => fun p q r _ => l p q r
    | 4 => β
    | 5 => γ
    | _ => δ
  have h0 := lift_triangle x v 0 ht rfl
  have h1 := lift_triangle x v 1 hn rfl
  have h2 := lift_triangle x v 2 hm rfl
  have h3 := lift_triangle x v 3 hl rfl
  have h4 := lift_tetrahedron x v 4 hβ rfl h0 h1
  have h5 := lift_tetrahedron x v 5 hγ rfl h0 h2
  have h6 := lift_tetrahedron x v 6 hδ rfl h0 h3
  simp only [stackRoot, intCast_stackExponent, stackSign, cross, cupOne, associatorRoot,
    fermionCoboundary, lift_add, lift_mul, h0, h1, h2, h3, h4, h5, h6,
    sub_eq_add_neg, eval_add, eval_mul, eval_neg, eval_two, eval_liftAdd]
  exact eval_eq_eval _ _ (by decide +kernel)

/-- The products of two cocycles in the two orders differ by a coboundary. -/
theorem cupOne_comm (hn : ∀ a b c d, n b c d + n a c d + n a b d + n a b c = 0)
    (hm : ∀ a b c d, m b c d + m a c d + m a b d + m a b c = 0) (v : Fin 7 → ι) :
    cupOne n m (v 0) (v 1) (v 2) (v 3) = cupOne m n (v 0) (v 1) (v 2) (v 3) +
      coboundaryTwo (fun a b c => n a b c * m a b c) (v 0) (v 1) (v 2) (v 3) := by
  let x : ℕ → ι → ι → ι → ι → ZMod 2
    | 0 => fun p q r _ => n p q r
    | _ => fun p q r _ => m p q r
  have h0 := lift_triangle x v 0 hn rfl
  have h1 := lift_triangle x v 1 hm rfl
  refine eq_of_four_mul_lift _ _ ?_
  simp only [cupOne, coboundaryTwo, lift_add, lift_mul, h0, h1, eval_mul, eval_liftAdd]
  exact four_mul_eval_eq _ _ (by decide +kernel)

/-- The stack of two cocycles in the other order is a gauge transformation of their stack. -/
theorem stack_comm (x y : Supersimplex ι) (h : y.parity = x.parity) :
    stack y x h.symm = gauge (fun a b c => x.majorana a b c * y.majorana a b c)
      (commutatorRoot x.majorana y.majorana x.fermion y.fermion) (stack x y h) := by
  refine Supersimplex.ext h (funext fun a => funext fun b => funext fun c => add_comm _ _) ?_ ?_
  · funext a b c d
    exact (congrArg₂ (· + ·) (add_comm _ _) (cupOne_comm x.majorana_coboundary
      y.majorana_coboundary ![a, b, c, d, d, d, d])).trans (add_assoc _ _ _).symm
  · funext a b c d e
    change y.phase a b c d e * x.phase a b c d e *
      root (stackRoot (twist y.parity) _ _ _ _ a b c d e) = _
    rw [h, mul_comm (y.phase a b c d e)]
    refine (congrArg (x.phase a b c d e * y.phase a b c d e * root ·)
      (stackRoot_comm (twist_closed _) x.majorana_coboundary y.majorana_coboundary
        x.coboundary_fermion (h ▸ y.coboundary_fermion) ![a, b, c, d, e, e, e])).trans ?_
    rw [root_add, ← mul_assoc]
    rfl

/-- Without a change of the fermion layer there is no sign. -/
theorem gaugeSign_zero (a b c d e : ι) : gaugeSign 0 t n β a b c d e = 0 := by
  simp [gaugeSign, cross, coboundaryTwo]

/-- The two stacks of three cocycles differ by a gauge transformation. -/
theorem stack_assoc (x y z : Supersimplex ι) (h : y.parity = x.parity) (h' : z.parity = x.parity) :
    stack (stack x y h) z h' = gauge 0 (associatorRoot x.majorana y.majorana z.majorana x.fermion)
      (stack x (stack y z (h'.trans h.symm)) h) := by
  refine Supersimplex.ext rfl
    (funext fun a => funext fun b => funext fun c => add_assoc _ _ _) ?_ ?_
  · funext a b c d
    simp only [stack, gauge, change, coboundaryTwo, cupOne, Pi.zero_apply]
    ring
  · funext a b c d e
    have h1 := congrArg root (stackRoot_assoc (twist_closed x.parity)
      x.majorana_coboundary y.majorana_coboundary z.majorana_coboundary x.coboundary_fermion
      (h ▸ y.coboundary_fermion) (h' ▸ z.coboundary_fermion) ![a, b, c, d, e, e, e])
    have h2 {G : Type} [CommGroup G] (x y z p q r s u : G) (h : p * q = r * s * u) :
        x * y * p * z * q = x * (y * z * r) * s * u := by
      rw [mul_right_comm (x * y) p z, mul_assoc _ p q, h]
      ac_rfl
    have h3 : stackRoot (twist x.parity) y.majorana z.majorana y.fermion z.fermion =
        stackRoot (twist y.parity) y.majorana z.majorana y.fermion z.fermion := by rw [h]
    rw [root_add, root_add, root_add, h3] at h1
    refine (h2 _ _ _ _ _ _ _ _ h1).trans (congrArg (_ * root ·) ?_)
    exact ((congrArg (fun k => 2 * (2 * lift k) + _) (gaugeSign_zero a b c d e)).trans
      (zero_add _)).symm

/-- The stack with the zero cocycle. -/
theorem stack_zero (x : Supersimplex ι) : stack x (zeroWith x.parity) rfl = x := by
  ext a b c : 4
  · rfl
  · exact add_zero _
  · simp [stack, zeroWith, zero, cupOne]
  · simp [stack, zeroWith, zero, cupOne, stackRoot, stackExponent, stackSign, cross, lift, root]

/-- The inverse of a cocycle. -/
noncomputable def inverse (x : Supersimplex ι) : Supersimplex ι where
  parity := x.parity
  twistCocycle := _
  twist_coboundary := twist_closed _
  twistCocycle_eq := rfl
  majorana := x.majorana
  fermion a b c d := x.fermion a b c d + cupOne x.majorana x.majorana a b c d
  phase a b c d e := (x.phase a b c d e *
    root (stackRoot (twist x.parity) x.majorana x.majorana x.fermion
      (fun a b c d => x.fermion a b c d + cupOne x.majorana x.majorana a b c d) a b c d e))⁻¹
  majorana_coboundary := x.majorana_coboundary
  fermion_coboundary a b c d e := by
    have h := (stack x x rfl).coboundary_fermion a b c d e
    simp only [stack, CharTwo.add_self_eq_zero, zero_add, fermionCoboundary, mul_zero] at h
    linear_combination x.coboundary_fermion a b c d e + h
  phase_coboundary a b c d e f := by
    have h := (stack x x rfl).coboundary_fermion
    simp only [stack, CharTwo.add_self_eq_zero, zero_add, fermionCoboundary, mul_zero] at h
    have h1 := congrArg root (stackRoot_coboundary (twist_closed x.parity) x.majorana_coboundary
      x.majorana_coboundary x.coboundary_fermion
      (γ := fun a b c d => x.fermion a b c d + cupOne x.majorana x.majorana a b c d)
      (fun a b c d e => by linear_combination x.coboundary_fermion a b c d e + h a b c d e)
      ![a, b, c, d, e, f, f])
    have h2 (u v : ZMod 2) : u + (u + v) + v = 0 := by
      revert u v
      decide
    have h3 := coboundary_mul x.phase (fun a b c d e => root (stackRoot (twist x.parity) x.majorana
      x.majorana x.fermion (fun a b c d => x.fermion a b c d + cupOne x.majorana x.majorana a b c d)
      a b c d e)) a b c d e f
    simp only [← root_sub, ← root_add] at h3
    rw [x.coboundary_phase, phaseCoboundary_eq_root, ← root_add] at h3
    refine Eq.trans (by simp only [div_eq_mul_inv, mul_inv]) (inv_eq_of_mul_eq_one_left
      (((congrArg (_ * ·) h3).trans ?_)))
    rw [phaseCoboundary_eq_root, ← root_add, ← add_assoc, add_comm (exponent _ _ _ _ _ _ _ _ _)]
    refine h1.trans ?_
    simp [h2, CharTwo.add_self_eq_zero, exponent, cupOneSelf, cupTwo, fermionCoboundary, lift,
      root_zero]

/-- The stack with the inverse is zero. -/
theorem stack_inverse (x : Supersimplex ι) : stack x (inverse x) rfl = zeroWith x.parity := by
  have h (u v : ZMod 2) : u + (u + v) + v = 0 := by
    revert u v
    decide
  ext a b c : 4
  · rfl
  · exact CharTwo.add_self_eq_zero _
  · exact funext fun d => h _ _
  · simp [stack, inverse, zeroWith, zero]

end StatementNotions.Supersimplex
