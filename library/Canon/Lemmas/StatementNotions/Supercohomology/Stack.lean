import Canon.Lemmas.StatementNotions.Supercohomology.Extension

/-!
# Stacks of supercohomology cocycles exist

Any two cocycles with the same trivialisation of their twist have a stack.
-/

namespace StatementNotions.Supersimplex

open Supercocycle BitExpr

variable {ι : Type} {t n m : ι → ι → ι → ZMod 2} {β γ : ι → ι → ι → ι → ZMod 2}

/-- The coboundary of a product of phases. -/
theorem coboundary_mul (p q : ι → ι → ι → ι → ι → ℂˣ) (a b c d e f : ι) :
    p b c d e f * q b c d e f / (p a c d e f * q a c d e f) * (p a b d e f * q a b d e f) /
        (p a b c e f * q a b c e f) * (p a b c d f * q a b c d f) / (p a b c d e * q a b c d e) =
      p b c d e f / p a c d e f * p a b d e f / p a b c e f * p a b c d f / p a b c d e *
        (q b c d e f / q a c d e f * q a b d e f / q a b c e f * q a b c d f / q a b c d e) := by
  simp only [div_eq_mul_inv, mul_inv]
  ac_rfl

/-- The exponent of the phase of a stack. -/
def stackRoot (t n m : ι → ι → ι → ZMod 2) (β γ : ι → ι → ι → ι → ZMod 2) (a b c d e : ι) :
    ZMod 8 :=
  (stackExponent t n m a b c d e : ZMod 8) + 2 * (2 * lift (stackSign t n m β γ a b c d e))

theorem intCast_stackExponent (a b c d e : ι) : (stackExponent t n m a b c d e : ZMod 8) =
    lift (n a b c) * lift (m c d e) -
      lift (m a d e) * (lift (n b c d) - lift (n a c d) + lift (n a b d) - lift (n a b c)) -
      lift (m a b e) * (lift (n c d e) - lift (n b d e) + lift (n b c e) - lift (n b c d)) +
      2 * (lift (n a b c) + lift (m a b c) - lift (t a b c)) *
        (lift (n c d e) * lift (m c d e)) := by
  simp only [stackExponent, lift]
  push_cast
  rfl

set_option maxRecDepth 100000 in
/-- The exponents of the phases of a stack have the right coboundary. -/
theorem stackRoot_coboundary (ht : ∀ a b c d, t b c d + t a c d + t a b d + t a b c = 0)
    (hn : ∀ a b c d, n b c d + n a c d + n a b d + n a b c = 0)
    (hm : ∀ a b c d, m b c d + m a c d + m a b d + m a b c = 0)
    (hβ : ∀ a b c d e, β b c d e + β a c d e + β a b d e + β a b c e + β a b c d =
      fermionCoboundary t n a b c d e)
    (hγ : ∀ a b c d e, γ b c d e + γ a c d e + γ a b d e + γ a b c e + γ a b c d =
      fermionCoboundary t m a b c d e) (v : Fin 7 → ι) :
    let N := stackRoot t n m β γ
    exponent t β (fermionCoboundary t n) (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) +
      exponent t γ (fermionCoboundary t m) (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) +
      (N (v 1) (v 2) (v 3) (v 4) (v 5) - N (v 0) (v 2) (v 3) (v 4) (v 5) +
        N (v 0) (v 1) (v 3) (v 4) (v 5) - N (v 0) (v 1) (v 2) (v 4) (v 5) +
        N (v 0) (v 1) (v 2) (v 3) (v 5) - N (v 0) (v 1) (v 2) (v 3) (v 4)) =
      exponent t (fun a b c d => β a b c d + γ a b c d + cupOne m n a b c d)
        (fermionCoboundary t fun a b c => n a b c + m a b c) (v 0) (v 1) (v 2) (v 3) (v 4)
        (v 5) := by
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
  simp only [stackRoot, intCast_stackExponent, stackSign, cross, cupOne, exponent, cupOneSelf,
    cupTwo, fermionCoboundary, lift_add, lift_mul, h0, h1, h2, h3, h4,
    sub_eq_add_neg, eval_add, eval_mul, eval_neg, eval_two, eval_liftAdd]
  exact eval_eq_eval _ _ (by decide +kernel)

/-- The fermion layer of a stack has the right coboundary. -/
theorem stack_fermion_coboundary (ht : ∀ a b c d, t b c d + t a c d + t a b d + t a b c = 0)
    (hn : ∀ a b c d, n b c d + n a c d + n a b d + n a b c = 0)
    (hm : ∀ a b c d, m b c d + m a c d + m a b d + m a b c = 0)
    (hβ : ∀ a b c d e, β b c d e + β a c d e + β a b d e + β a b c e + β a b c d =
      fermionCoboundary t n a b c d e)
    (hγ : ∀ a b c d e, γ b c d e + γ a c d e + γ a b d e + γ a b c e + γ a b c d =
      fermionCoboundary t m a b c d e) (v : Fin 7 → ι) :
    let k a b c d := β a b c d + γ a b c d + cupOne m n a b c d
    k (v 1) (v 2) (v 3) (v 4) + k (v 0) (v 2) (v 3) (v 4) + k (v 0) (v 1) (v 3) (v 4) +
        k (v 0) (v 1) (v 2) (v 4) + k (v 0) (v 1) (v 2) (v 3) =
      fermionCoboundary t (fun a b c => n a b c + m a b c) (v 0) (v 1) (v 2) (v 3) (v 4) := by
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
  refine eq_of_four_mul_lift _ _ ?_
  simp only [cupOne, fermionCoboundary, lift_add, lift_mul, h0, h1, h2, h3, h4, eval_mul,
    eval_liftAdd]
  exact four_mul_eval_eq _ _ (by decide +kernel)

/-- The stack of two cocycles with the same trivialisation of their twist. -/
noncomputable def stack (x y : Supersimplex ι) (h : y.parity = x.parity) : Supersimplex ι where
  parity := x.parity
  twistCocycle := _
  twist_coboundary := twist_closed _
  twistCocycle_eq := rfl
  majorana a b c := x.majorana a b c + y.majorana a b c
  fermion a b c d := x.fermion a b c d + y.fermion a b c d + cupOne y.majorana x.majorana a b c d
  phase a b c d e := x.phase a b c d e * y.phase a b c d e *
    root (stackRoot (twist x.parity) x.majorana y.majorana x.fermion y.fermion a b c d e)
  majorana_coboundary a b c d := by
    linear_combination x.majorana_coboundary a b c d + y.majorana_coboundary a b c d
  fermion_coboundary a b c d e := stack_fermion_coboundary (twist_closed _) x.majorana_coboundary
    y.majorana_coboundary x.coboundary_fermion (h ▸ y.coboundary_fermion) ![a, b, c, d, e, e, e]
  phase_coboundary a b c d e f := by
    refine (coboundary_mul (fun a b c d e => x.phase a b c d e * y.phase a b c d e)
      (fun a b c d e => root _) a b c d e f).trans ?_
    rw [coboundary_mul x.phase y.phase, x.coboundary_phase, y.coboundary_phase, h,
      phaseCoboundary_eq_root, phaseCoboundary_eq_root, phaseCoboundary_eq_root]
    simp only [← root_sub, ← root_add]
    exact congrArg root (stackRoot_coboundary (twist_closed _) x.majorana_coboundary
      y.majorana_coboundary x.coboundary_fermion (h ▸ y.coboundary_fermion) ![a, b, c, d, e, f, f])

end StatementNotions.Supersimplex
