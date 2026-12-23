import Canon.Lemmas.StatementNotions.Supercohomology.Stack

/-!
# Gauge transformations of supercohomology cocycles

A cochain of degree one moves the trivialisation of the twist of a cocycle.  Cochains of the degrees
two and three change the fermion layer and the phases of a cocycle by coboundaries.
-/

namespace StatementNotions.Supersimplex

open Supercocycle BitExpr

variable {ι : Type} {t n : ι → ι → ι → ZMod 2} {β : ι → ι → ι → ι → ZMod 2}

/-- A cocycle with another trivialisation of the twist and another fermion layer. -/
noncomputable def change (x : Supersimplex ι) (γ : ι → ι → ZMod 2) (β : ι → ι → ι → ι → ZMod 2)
    (N : ι → ι → ι → ι → ι → ZMod 8)
    (hβ : ∀ v : Fin 7 → ι, β (v 1) (v 2) (v 3) (v 4) + β (v 0) (v 2) (v 3) (v 4) +
        β (v 0) (v 1) (v 3) (v 4) + β (v 0) (v 1) (v 2) (v 4) + β (v 0) (v 1) (v 2) (v 3) =
      fermionCoboundary (twist γ) x.majorana (v 0) (v 1) (v 2) (v 3) (v 4))
    (hN : ∀ v : Fin 7 → ι, exponent (twist x.parity) x.fermion
        (fermionCoboundary (twist x.parity) x.majorana) (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) +
        (N (v 1) (v 2) (v 3) (v 4) (v 5) - N (v 0) (v 2) (v 3) (v 4) (v 5) +
        N (v 0) (v 1) (v 3) (v 4) (v 5) - N (v 0) (v 1) (v 2) (v 4) (v 5) +
        N (v 0) (v 1) (v 2) (v 3) (v 5) - N (v 0) (v 1) (v 2) (v 3) (v 4)) =
      exponent (twist γ) β (fermionCoboundary (twist γ) x.majorana) (v 0) (v 1) (v 2) (v 3) (v 4)
        (v 5)) : Supersimplex ι where
  parity := γ
  twistCocycle := _
  twist_coboundary := twist_closed _
  twistCocycle_eq := rfl
  majorana := x.majorana
  fermion := β
  phase a b c d e := x.phase a b c d e * root (N a b c d e)
  majorana_coboundary := x.majorana_coboundary
  fermion_coboundary a b c d e := hβ ![a, b, c, d, e, e, e]
  phase_coboundary a b c d e f := by
    refine (coboundary_mul x.phase (fun a b c d e => root (N a b c d e)) a b c d e f).trans ?_
    rw [x.coboundary_phase, phaseCoboundary_eq_root, phaseCoboundary_eq_root]
    simp only [← root_sub, ← root_add]
    exact congrArg root (hN ![a, b, c, d, e, f, f])

/-- The exponent of the phases by which a change of the twist multiplies the phases. -/
def retwistRoot (r : ι → ι → ZMod 2) (t n : ι → ι → ι → ZMod 2) (β : ι → ι → ι → ι → ZMod 2)
    (a b c d e : ι) : ZMod 8 :=
  2 * (2 * lift (n c d e * ((r b c + r a c + r a b) * (n a b c + r a c) + r a c * t a b c) +
      r a b * r b c * n b c e * n c d e + r a b * β b c d e +
      cross (fermionCoboundary t n) β (fun a b c d => r a b * n b c d) a b c d e)) -
    lift (r a b) * (lift (n c d e) - lift (n b d e) + lift (n b c e) - lift (n b c d))

set_option maxRecDepth 100000 in
/-- The exponents of the phases of a cocycle with another twist have the right coboundary. -/
theorem retwistRoot_coboundary (r : ι → ι → ZMod 2)
    (ht : ∀ a b c d, t b c d + t a c d + t a b d + t a b c = 0)
    (hn : ∀ a b c d, n b c d + n a c d + n a b d + n a b c = 0)
    (hβ : ∀ a b c d e, β b c d e + β a c d e + β a b d e + β a b c e + β a b c d =
      fermionCoboundary t n a b c d e) (v : Fin 7 → ι) :
    let N := retwistRoot r t n β
    exponent t β (fermionCoboundary t n) (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) +
      (N (v 1) (v 2) (v 3) (v 4) (v 5) - N (v 0) (v 2) (v 3) (v 4) (v 5) +
        N (v 0) (v 1) (v 3) (v 4) (v 5) - N (v 0) (v 1) (v 2) (v 4) (v 5) +
        N (v 0) (v 1) (v 2) (v 3) (v 5) - N (v 0) (v 1) (v 2) (v 3) (v 4)) =
      exponent (fun a b c => t a b c + (r b c + r a c + r a b))
        (fun a b c d => β a b c d + r a b * n b c d)
        (fermionCoboundary (fun a b c => t a b c + (r b c + r a c + r a b)) n)
        (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) := by
  let x : ℕ → ι → ι → ι → ι → ZMod 2
    | 0 => fun p q r _ => t p q r
    | 1 => fun p q r _ => n p q r
    | 2 => fun _ p q _ => r p q
    | _ => β
  have h0 := lift_triangle x v 0 ht rfl
  have h1 := lift_triangle x v 1 hn rfl
  have h2 (i j : Fin 7) : lift (r (v i) (v j)) = eval (values x v) (tuple 2 i j 0) :=
    lift_tuple x v 2 i j 0
  have h3 := lift_tetrahedron x v 3 hβ rfl h0 h1
  simp only [retwistRoot, cross, exponent, cupOneSelf, cupTwo, fermionCoboundary, lift_add,
    lift_mul, h0, h1, h2, h3, sub_eq_add_neg, eval_add, eval_mul, eval_neg, eval_two, eval_liftAdd]
  exact eval_eq_eval _ _ (by decide +kernel)

/-- The cocycle with the trivialisation of its twist moved by a cochain of degree one. -/
noncomputable def retwist (r : ι → ι → ZMod 2) (x : Supersimplex ι) : Supersimplex ι :=
  have h : twist (fun a b => x.parity a b + r a b) =
      fun a b c => twist x.parity a b c + (r b c + r a c + r a b) := by
    funext a b c
    unfold twist
    ring
  x.change (fun a b => x.parity a b + r a b)
    (fun a b c d => x.fermion a b c d + r a b * x.majorana b c d)
    (retwistRoot r (twist x.parity) x.majorana x.fermion)
    (fun v => by
      have h2 : (2 : ZMod 2) = 0 := rfl
      have h3 := x.coboundary_fermion (v 0) (v 1) (v 2) (v 3) (v 4)
      rw [h]
      simp only [fermionCoboundary] at *
      linear_combination h3 + r (v 0) (v 1) * x.majorana_coboundary (v 1) (v 2) (v 3) (v 4) -
        r (v 0) (v 1) * x.majorana (v 2) (v 3) (v 4) * h2)
    (fun v => h ▸ retwistRoot_coboundary r (twist_closed _) x.majorana_coboundary
      x.coboundary_fermion v)

/-- The coboundary of a cochain of degree two. -/
def coboundaryTwo (k : ι → ι → ι → ZMod 2) (a b c d : ι) : ZMod 2 :=
  k b c d + k a c d + k a b d + k a b c

/-- The exponent of the signs by which a change of the fermion layer by the coboundary of a cochain
`k` multiplies the phases. -/
def gaugeSign (k t n : ι → ι → ι → ZMod 2) (β : ι → ι → ι → ι → ZMod 2) (a b c d e : ι) : ZMod 2 :=
  cross (fermionCoboundary t n) β (coboundaryTwo k) a b c d e + (t a b c + k a b c) * k c d e +
    k a d e * coboundaryTwo k a b c d + k a b e * coboundaryTwo k b c d e

set_option maxRecDepth 100000 in
/-- The exponents of the phases of a cocycle with another fermion layer have the right
coboundary. -/
theorem gaugeSign_coboundary (k : ι → ι → ι → ZMod 2)
    (ht : ∀ a b c d, t b c d + t a c d + t a b d + t a b c = 0)
    (hn : ∀ a b c d, n b c d + n a c d + n a b d + n a b c = 0)
    (hβ : ∀ a b c d e, β b c d e + β a c d e + β a b d e + β a b c e + β a b c d =
      fermionCoboundary t n a b c d e) (v : Fin 7 → ι) :
    let N a b c d e := 2 * (2 * lift (gaugeSign k t n β a b c d e))
    exponent t β (fermionCoboundary t n) (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) +
      (N (v 1) (v 2) (v 3) (v 4) (v 5) - N (v 0) (v 2) (v 3) (v 4) (v 5) +
        N (v 0) (v 1) (v 3) (v 4) (v 5) - N (v 0) (v 1) (v 2) (v 4) (v 5) +
        N (v 0) (v 1) (v 2) (v 3) (v 5) - N (v 0) (v 1) (v 2) (v 3) (v 4)) =
      exponent t (fun a b c d => β a b c d + coboundaryTwo k a b c d)
        (fermionCoboundary t n) (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) := by
  let x : ℕ → ι → ι → ι → ι → ZMod 2
    | 0 => fun p q r _ => t p q r
    | 1 => fun p q r _ => n p q r
    | 2 => β
    | _ => fun _ => k
  have h0 := lift_triangle x v 0 ht rfl
  have h1 := lift_triangle x v 1 hn rfl
  have h2 := lift_tetrahedron x v 2 hβ rfl h0 h1
  have h3 (i j l : Fin 7) : lift (k (v i) (v j) (v l)) = eval (values x v) (tuple 3 i j l) :=
    lift_tuple x v 3 i j l
  simp only [gaugeSign, cross, coboundaryTwo, exponent, cupOneSelf, cupTwo, fermionCoboundary,
    lift_add, lift_mul, h0, h1, h2, h3, sub_eq_add_neg, eval_add, eval_mul, eval_neg, eval_two,
    eval_liftAdd]
  exact eval_eq_eval _ _ (by decide +kernel)

/-- The cocycle with the fermion layer changed by the coboundary of a cochain `k` and the phases by
the coboundary of a cochain `F`. -/
noncomputable def gauge (k : ι → ι → ι → ZMod 2) (F : ι → ι → ι → ι → ZMod 8)
    (x : Supersimplex ι) : Supersimplex ι :=
  x.change x.parity (fun a b c d => x.fermion a b c d + coboundaryTwo k a b c d)
    (fun a b c d e => 2 * (2 * lift (gaugeSign k (twist x.parity) x.majorana x.fermion a b c d e)) +
      (F b c d e - F a c d e + F a b d e - F a b c e + F a b c d))
    (fun v => by
      have h2 : (2 : ZMod 2) = 0 := rfl
      have h := x.coboundary_fermion (v 0) (v 1) (v 2) (v 3) (v 4)
      simp only [coboundaryTwo]
      linear_combination h + (k (v 0) (v 1) (v 2) + k (v 0) (v 1) (v 3) + k (v 0) (v 1) (v 4) +
        k (v 0) (v 2) (v 3) + k (v 0) (v 2) (v 4) + k (v 0) (v 3) (v 4) + k (v 1) (v 2) (v 3) +
        k (v 1) (v 2) (v 4) + k (v 1) (v 3) (v 4) + k (v 2) (v 3) (v 4)) * h2)
    (fun v => by
      have h := gaugeSign_coboundary k (twist_closed _) x.majorana_coboundary x.coboundary_fermion v
      linear_combination h)

end StatementNotions.Supersimplex
