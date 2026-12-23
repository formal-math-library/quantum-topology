import Canon.Lemmas.FurtherProofs.EmergentFermions.Matching.Datum
import Canon.Lemmas.StatementNotions.Supercohomology.Stack

/-!
# Cocycles of Gu and Wen

A cocycle of Gu and Wen consists of a cocycle `a` of degree three with values in `ℤ/2` and of phases
that bound the sign of `a ∪₁ a`.  A supercohomology cocycle and a cochain `i` of degree one whose
coboundary is the Majorana layer are the same as two cochains of degree one and a cocycle of Gu and
Wen: the trivialisation `γ` of the twist, the sum `u` of `γ` and `i`, and the fermion layer and the
phases, corrected by `i`.

A cocycle of degree one can be added to `i`, and fermion parity translates `γ` by the coboundary of
a function of the vertices.  Both change the cocycle of Gu and Wen by explicit formulas.

## Main definitions

* `StatementNotions.GuWenCocycle`: the cocycles of Gu and Wen.
* `StatementNotions.Supersimplex.guWen`: that of a supercohomology cocycle.
* `StatementNotions.GuWenCocycle.toSupersimplex`: the supercohomology cocycle.

## Main results

* `StatementNotions.GuWenCocycle.guWen_toSupersimplex`,
  `StatementNotions.Supersimplex.toSupersimplex_guWen`: the two are inverse to each other.
* `StatementNotions.GuWenCocycle.toSupersimplex_shift`: the change under cocycles of degree one.
* `StatementNotions.GuWenCocycle.toSupersimplex_translate`: the change under fermion parity.
-/

namespace StatementNotions

open Supercocycle Supersimplex
open FurtherProofs.EmergentFermions

variable {ι : Type}

namespace BitExpr

/-- The value of a cocycle of degree three on a tetrahedron. -/
def closedTetrahedron (c : ℕ) : Fin 7 → Fin 7 → Fin 7 → Fin 7 → BitExpr
  | 0, j, k, l => tuple c j k l
  | i, j, k, l => liftAdd (tuple c j k l) (liftAdd (tuple c i k l)
      (liftAdd (tuple c i j l) (tuple c i j k)))

theorem lift_closedTetrahedron (y : ℕ → ι → ι → ι → ι → ZMod 2) (v : Fin 7 → ι) (c : ℕ)
    {x : ι → ι → ι → ι → ZMod 2}
    (hx : ∀ a b c d e, x b c d e + x a c d e + x a b d e + x a b c e + x a b c d = 0) (hy : y c = x)
    (i j k l : Fin 7) :
    lift (x (v i) (v j) (v k) (v l)) = eval (values y v) (closedTetrahedron c i j k l) := by
  subst hy
  unfold closedTetrahedron
  split
  · exact lift_tuple y v c j k l
  · have h := hx (v 0) (v i) (v j) (v k) (v l)
    rw [add_assoc, add_assoc, add_assoc, CharTwo.add_eq_zero] at h
    simp only [h, lift_add, lift_tuple]
    rfl

end BitExpr

open BitExpr

/-- The fermion layer `x + du ∪ u` of the supercohomology cocycle without twist that belongs to a
cochain `u` of degree one and a cocycle `x` of degree three. -/
def untwistedFermion (u : ι → ι → ZMod 2) (x : ι → ι → ι → ι → ZMod 2) (a b c d : ι) : ZMod 2 :=
  x a b c d + twist u a b c * u c d

/-- The exponent of a fourth root of unity whose coboundary is the sign of `du ∪ x`. -/
def productRoot (u : ι → ι → ZMod 2) (x : ι → ι → ι → ι → ZMod 2) (a b c d e : ι) : ZMod 8 :=
  let n := untwistedFermion u x
  let t := twist u
  2 * (2 * lift (u d e * n a b c d + t a d e * n a b c d + t a b e * n b c d e +
      t a c e * t a b c * t c d e + (t b d e * n b c d e + t a d e * n a c d e +
      t a d e * n a b d e + t a c e * n a b c e + t a c d * n a b c d))) +
    2 * lift (t a b c * t c d e) +
    2 * (lift (n b c d e) - lift (n a c d e) + lift (n a b d e) - lift (n a b c e) +
      lift (n a b c d))

variable {u u' : ι → ι → ZMod 2} {x x' : ι → ι → ι → ι → ZMod 2}

set_option maxRecDepth 100000 in
theorem productRoot_coboundary
    (hx : ∀ a b c d e, x b c d e + x a c d e + x a b d e + x a b c e + x a b c d = 0)
    (v : Fin 7 → ι) :
    let N := productRoot u x
    N (v 1) (v 2) (v 3) (v 4) (v 5) - N (v 0) (v 2) (v 3) (v 4) (v 5) +
        N (v 0) (v 1) (v 3) (v 4) (v 5) - N (v 0) (v 1) (v 2) (v 4) (v 5) +
        N (v 0) (v 1) (v 2) (v 3) (v 5) - N (v 0) (v 1) (v 2) (v 3) (v 4) =
      2 * (2 * lift (twist u (v 0) (v 1) (v 2) * x (v 2) (v 3) (v 4) (v 5))) := by
  let y : ℕ → ι → ι → ι → ι → ZMod 2
    | 0 => fun _ p q _ => u p q
    | _ => x
  have h0 (i j : Fin 7) : lift (u (v i) (v j)) = eval (values y v) (tuple 0 i j 0) :=
    lift_tuple y v 0 i j 0
  have h1 := lift_closedTetrahedron y v 1 hx rfl
  simp only [productRoot, untwistedFermion, twist, lift_add, lift_mul, h0, h1, sub_eq_add_neg,
    eval_add, eval_mul, eval_neg, eval_two, eval_liftAdd]
  exact eval_eq_eval _ _ (by decide +kernel)

/-- The exponent of the fourth root of unity by which the phases of a cocycle of Gu and Wen change
when a cocycle `z` of degree one is added to the cochain `u`. -/
def shiftRoot (z u : ι → ι → ZMod 2) (x : ι → ι → ι → ι → ZMod 2) (a b c d e : ι) : ZMod 8 :=
  let t := twist u
  2 * (2 * lift (z c e * t a b c * (x a c d e + z d e * t a c d) +
      z d e * (t a b c + t a c d) * x a b c d + z d e * t a b d * t b c d +
      z d e * t b c d * x a b d e + z d e * t a b c * u c d)) -
    2 * (lift (z d e * t b c d * t a b d) - lift (z d e * t a b c * t a c d))

set_option maxRecDepth 100000 in
theorem productRoot_shift (f : ι → ZMod 2)
    (hx : ∀ a b c d e, x b c d e + x a c d e + x a b d e + x a b c e + x a b c d = 0)
    (hu : ∀ a b, u' a b = u a b + (f a + f b))
    (hx' : ∀ a b c d, x' a b c d = x a b c d + twist u a b c * (f c + f d)) (v : Fin 7 → ι) :
    let b := twist u
    let e := f (v 2) + f (v 3)
    let e' := f (v 3) + f (v 4)
    let a := x (v 0) (v 1) (v 2) (v 3) + b (v 0) (v 1) (v 2) * e
    productRoot u' x' (v 0) (v 1) (v 2) (v 3) (v 4) +
        shiftRoot (fun a b => f a + f b) u x (v 0) (v 1) (v 2) (v 3) (v 4) +
        (2 * (2 * lift (e' * a)) +
          pairRoot e' (x (v 0) (v 1) (v 3) (v 4)) (b (v 0) (v 1) (v 3)) (b (v 1) (v 2) (v 3)) +
          2 * (2 * lift (e' * a * (b (v 0) (v 1) (v 3) + b (v 1) (v 2) (v 3))))) =
      productRoot u x (v 0) (v 1) (v 2) (v 3) (v 4) +
        (2 * (2 * lift (e * x (v 0) (v 2) (v 3) (v 4) * b (v 0) (v 1) (v 2))) +
          pairRoot e' (x (v 0) (v 2) (v 3) (v 4)) (b (v 0) (v 2) (v 3)) (b (v 0) (v 1) (v 2))) := by
  let y : ℕ → ι → ι → ι → ι → ZMod 2
    | 0 => fun _ p q _ => u p q
    | 1 => x
    | _ => fun _ p _ _ => f p
  have h0 (i j : Fin 7) : lift (u (v i) (v j)) = eval (values y v) (tuple 0 i j 0) :=
    lift_tuple y v 0 i j 0
  have h1 := lift_closedTetrahedron y v 1 hx rfl
  have h2 (i : Fin 7) : lift (f (v i)) = eval (values y v) (tuple 2 i 0 0) :=
    lift_tuple y v 2 i 0 0
  simp only [productRoot, shiftRoot, pairRoot, untwistedFermion, twist, hu, hx', lift_add, lift_mul,
    h0, h1, h2, sub_eq_add_neg, eval_add, eval_mul, eval_neg, eval_two, eval_liftAdd]
  exact eval_eq_eval _ _ (by decide +kernel)

/-- The sign on a tetrahedron whose coboundary multiplies the phases of a cocycle of Gu and Wen when
fermion parity acts through a function `p` of the vertices. -/
def paritySign (p : ι → ZMod 2) (u : ι → ι → ZMod 2) (x : ι → ι → ι → ι → ZMod 2) (a b c d : ι) :
    ZMod 2 :=
  x a b c d * (p d + twist u a b c * (p c + p d))

set_option maxRecDepth 100000 in
theorem productRoot_parity (p : ι → ZMod 2)
    (hx : ∀ a b c d e, x b c d e + x a c d e + x a b d e + x a b c e + x a b c d = 0)
    (hu : ∀ a b, u' a b = u a b + (p a + p b)) (v : Fin 7 → ι) :
    productRoot u' x (v 0) (v 1) (v 2) (v 3) (v 4) +
        2 * (2 * lift (paritySign p u x (v 1) (v 2) (v 3) (v 4) +
          paritySign p u x (v 0) (v 2) (v 3) (v 4) + paritySign p u x (v 0) (v 1) (v 3) (v 4) +
          paritySign p u x (v 0) (v 1) (v 2) (v 4) + paritySign p u x (v 0) (v 1) (v 2) (v 3))) =
      productRoot u x (v 0) (v 1) (v 2) (v 3) (v 4) := by
  let y : ℕ → ι → ι → ι → ι → ZMod 2
    | 0 => fun _ p q _ => u p q
    | 1 => x
    | _ => fun _ q _ _ => p q
  have h0 (i j : Fin 7) : lift (u (v i) (v j)) = eval (values y v) (tuple 0 i j 0) :=
    lift_tuple y v 0 i j 0
  have h1 := lift_closedTetrahedron y v 1 hx rfl
  have h2 (i : Fin 7) : lift (p (v i)) = eval (values y v) (tuple 2 i 0 0) :=
    lift_tuple y v 2 i 0 0
  simp only [productRoot, paritySign, untwistedFermion, twist, hu, lift_add, lift_mul, h0, h1, h2,
    sub_eq_add_neg, eval_add, eval_mul, eval_neg, eval_two, eval_liftAdd]
  exact eval_eq_eval _ _ (by decide +kernel)

/-- A cocycle of Gu and Wen on the simplex with vertices `ι`: a cocycle of degree three with values
in `ℤ/2`, and phases that bound the sign of its product `∪₁` with itself. -/
@[ext]
structure GuWenCocycle (ι : Type) where
  /-- The cocycle of degree three. -/
  line : ι → ι → ι → ι → ZMod 2
  /-- The phases. -/
  phase : ι → ι → ι → ι → ι → ℂˣ
  /-- It is a cocycle. -/
  line_coboundary (a b c d e : ι) :
    line b c d e + line a c d e + line a b d e + line a b c e + line a b c d = 0
  /-- The coboundary of the phases. -/
  phase_coboundary (a b c d e f : ι) :
    phase b c d e f / phase a c d e f * phase a b d e f / phase a b c e f * phase a b c d f /
      phase a b c d e = (-1) ^ (cupOneSelf line a b c d e f).val

section

variable {t n : ι → ι → ι → ZMod 2} {β : ι → ι → ι → ι → ZMod 2} {i i' : ι → ι → ZMod 2}

variable (u t n β i) in
/-- The exponent of the eighth root of unity by which the phases of a supercohomology cocycle and of
its cocycle of Gu and Wen differ. -/
def guWenRoot (a b c d e : ι) : ZMod 8 :=
  trivialisationRoot i t n β a b c d e - productRoot u (closedFermion i t n β) a b c d e

theorem guWenRoot_coboundary (ht : ∀ a b c d, t b c d + t a c d + t a b d + t a b c = 0)
    (hi : n = twist i)
    (hβ : ∀ a b c d e, β b c d e + β a c d e + β a b d e + β a b c e + β a b c d =
      fermionCoboundary t n a b c d e) (hu : ∀ a b c, twist u a b c = t a b c + n a b c)
    (v : Fin 7 → ι) :
    let N := guWenRoot u t n β i
    exponent t β (fermionCoboundary t n) (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) +
      (N (v 1) (v 2) (v 3) (v 4) (v 5) - N (v 0) (v 2) (v 3) (v 4) (v 5) +
        N (v 0) (v 1) (v 3) (v 4) (v 5) - N (v 0) (v 1) (v 2) (v 4) (v 5) +
        N (v 0) (v 1) (v 2) (v 3) (v 5) - N (v 0) (v 1) (v 2) (v 3) (v 4)) =
      2 * (2 * lift (cupOneSelf (closedFermion i t n β) (v 0) (v 1) (v 2) (v 3) (v 4) (v 5))) := by
  have h8 : (8 : ZMod 8) = 0 := rfl
  have h (p q : ZMod 2) : 2 * (2 * lift (p + q)) = 2 * (2 * lift p) + 2 * (2 * lift q) := by
    rw [lift_add, StatementNotions.liftAdd]
    linear_combination -(lift p * lift q) * h8
  have hi' p q r : n p q r = i q r + i p r + i p q := by rw [hi, twist]
  have h1 := trivialisationRoot_coboundary ht hi' hβ v
  have h2 := productRoot_coboundary (u := u) (closedFermion_closed ht hi' hβ) v
  simp only [hu] at h2
  simp only [h] at h1
  simp only [guWenRoot]
  linear_combination h1 - h2

theorem guWenRoot_shift (f : ι → ZMod 2)
    (ht : ∀ a b c d, t b c d + t a c d + t a b d + t a b c = 0) (hi : n = twist i)
    (hβ : ∀ a b c d e, β b c d e + β a c d e + β a b d e + β a b c e + β a b c d =
      fermionCoboundary t n a b c d e) (hu : ∀ a b c, twist u a b c = t a b c + n a b c)
    (hi' : ∀ p q, i' p q = i p q + (f p + f q)) (hu' : ∀ p q, u' p q = u p q + (f p + f q))
    (v : Fin 7 → ι) : guWenRoot u' t n β i' (v 0) (v 1) (v 2) (v 3) (v 4) =
      guWenRoot u t n β i (v 0) (v 1) (v 2) (v 3) (v 4) +
        shiftRoot (fun a b => f a + f b) u (closedFermion i t n β)
          (v 0) (v 1) (v 2) (v 3) (v 4) := by
  have h p q r : n p q r = i q r + i p r + i p q := by rw [hi, twist]
  have h1 := trivialisationRoot_shift ht h hi' hβ v
  have h2 := productRoot_shift (x' := closedFermion i' t n β) f (closedFermion_closed ht h hβ) hu'
    (fun a b c d => by
      rw [closedFermion, closedFermion, hi', hu]
      ring) v
  simp only [hu] at h2
  simp only [guWenRoot]
  linear_combination h1 - h2

end

theorem twist_add_twist (γ u : ι → ι → ZMod 2) (a b c : ι) :
    twist (fun a b => γ a b + u a b) a b c = twist γ a b c + twist u a b c := by
  simp only [twist]
  ring

theorem twist_eq_add_twist (γ u : ι → ι → ZMod 2) (a b c : ι) :
    twist u a b c = twist γ a b c + twist (fun a b => γ a b + u a b) a b c := by
  rw [twist_add_twist, CharTwo.add_cancel_left]

/-- The cocycle of Gu and Wen of a supercohomology cocycle and a cochain whose coboundary is the
Majorana layer. -/
noncomputable def Supersimplex.guWen (x : Supersimplex ι) (i : ι → ι → ZMod 2)
    (hi : x.majorana = twist i) : GuWenCocycle ι where
  line := closedFermion i (twist x.parity) x.majorana x.fermion
  phase a b c d e := x.phase a b c d e * root (guWenRoot (fun a b => x.parity a b + i a b)
    (twist x.parity) x.majorana x.fermion i a b c d e)
  line_coboundary := closedFermion_closed (twist_closed _)
    (fun a b c => congrFun (congrFun (congrFun hi a) b) c) x.coboundary_fermion
  phase_coboundary a b c d e f := by
    refine (coboundary_mul x.phase (fun a b c d e => root _) a b c d e f).trans ?_
    rw [x.coboundary_phase, phaseCoboundary_eq_root, neg_one_pow_val]
    simp only [← root_sub, ← root_add]
    exact congrArg root (guWenRoot_coboundary (twist_closed _) hi x.coboundary_fermion
      (fun a b c => by rw [twist_add_twist, hi]) ![a, b, c, d, e, f, f])

namespace GuWenCocycle

variable (y : GuWenCocycle ι) (γ u : ι → ι → ZMod 2)

/-- The fermion layer of the supercohomology cocycle of a cocycle of Gu and Wen. -/
def fermion (a b c d : ι) : ZMod 2 := y.line a b c d + twist u a b c * (γ c d + u c d)

theorem closedFermion_fermion : closedFermion (fun a b => γ a b + u a b) (twist γ)
    (twist fun a b => γ a b + u a b) (y.fermion γ u) = y.line := by
  funext a b c d
  rw [closedFermion, ← twist_eq_add_twist]
  exact CharTwo.add_cancel_right _ _

theorem fermion_coboundary (a b c d e : ι) : y.fermion γ u b c d e + y.fermion γ u a c d e +
    y.fermion γ u a b d e + y.fermion γ u a b c e + y.fermion γ u a b c d =
      fermionCoboundary (twist γ) (twist fun a b => γ a b + u a b) a b c d e := by
  have h2 : (2 : ZMod 2) = 0 := rfl
  have h : twist (fun a b => γ a b + u a b) c d e = γ d e + u d e + (γ c e + u c e) +
    (γ c d + u c d) := rfl
  rw [fermionCoboundary, ← twist_eq_add_twist, h]
  unfold fermion
  linear_combination y.line_coboundary a b c d e + (γ d e + u d e) * twist_closed u a b c d -
    twist u a b c * (γ d e + u d e) * h2

/-- The exponent of the eighth root of unity by which the phases of a cocycle of Gu and Wen and of
its supercohomology cocycle differ. -/
def exponent (a b c d e : ι) : ZMod 8 :=
  -guWenRoot u (twist γ) (twist fun a b => γ a b + u a b) (y.fermion γ u) (fun a b => γ a b + u a b)
    a b c d e

theorem exponent_coboundary (v : Fin 7 → ι) :
    let N := y.exponent γ u
    2 * (2 * lift (cupOneSelf y.line (v 0) (v 1) (v 2) (v 3) (v 4) (v 5))) +
      (N (v 1) (v 2) (v 3) (v 4) (v 5) - N (v 0) (v 2) (v 3) (v 4) (v 5) +
        N (v 0) (v 1) (v 3) (v 4) (v 5) - N (v 0) (v 1) (v 2) (v 4) (v 5) +
        N (v 0) (v 1) (v 2) (v 3) (v 5) - N (v 0) (v 1) (v 2) (v 3) (v 4)) =
      Supersimplex.exponent (twist γ) (y.fermion γ u)
        (fermionCoboundary (twist γ) (twist fun a b => γ a b + u a b))
        (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) := by
  have h := guWenRoot_coboundary (i := fun a b => γ a b + u a b) (u := u) (twist_closed γ) rfl
    (y.fermion_coboundary γ u) (twist_eq_add_twist γ u) v
  rw [closedFermion_fermion] at h
  unfold exponent
  dsimp only at h ⊢
  linear_combination -h

/-- The supercohomology cocycle that belongs to a trivialisation `γ` of the twist, to a cochain `u`
of degree one and to a cocycle of Gu and Wen. -/
noncomputable def toSupersimplex : Supersimplex ι where
  parity := γ
  twistCocycle := _
  twist_coboundary := twist_closed γ
  twistCocycle_eq := rfl
  majorana := twist fun a b => γ a b + u a b
  majorana_coboundary := twist_closed _
  fermion := y.fermion γ u
  fermion_coboundary := y.fermion_coboundary γ u
  phase a b c d e := y.phase a b c d e * root (y.exponent γ u a b c d e)
  phase_coboundary a b c d e f := by
    refine (coboundary_mul y.phase (fun a b c d e => root _) a b c d e f).trans ?_
    rw [y.phase_coboundary, phaseCoboundary_eq_root, neg_one_pow_val]
    simp only [← root_sub, ← root_add]
    exact congrArg root (y.exponent_coboundary γ u ![a, b, c, d, e, f, f])

variable {y γ u}

/-- The cocycle of Gu and Wen is that of its supercohomology cocycle. -/
theorem guWen_toSupersimplex :
    (y.toSupersimplex γ u).guWen (fun a b => γ a b + u a b) rfl = y := by
  have h : (fun a b => γ a b + (γ a b + u a b)) = u :=
    funext₂ fun a b => CharTwo.add_cancel_left (γ a b) (u a b)
  refine GuWenCocycle.ext (y.closedFermion_fermion γ u) ?_
  funext a b c d e
  simp only [Supersimplex.guWen, toSupersimplex, h]
  rw [mul_assoc, ← root_add, exponent, neg_add_cancel, root_zero, mul_one]

/-- A supercohomology cocycle is that of its cocycle of Gu and Wen. -/
theorem _root_.StatementNotions.Supersimplex.toSupersimplex_guWen (x : Supersimplex ι)
    (i : ι → ι → ZMod 2) (hi : x.majorana = twist i) :
    (x.guWen i hi).toSupersimplex x.parity (fun a b => x.parity a b + i a b) = x := by
  have h : (fun a b => x.parity a b + (x.parity a b + i a b)) = i :=
    funext₂ fun a b => CharTwo.add_cancel_left (x.parity a b) (i a b)
  have h1 : (x.guWen i hi).fermion x.parity (fun a b => x.parity a b + i a b) = x.fermion := by
    funext a b c d
    rw [fermion, congrFun (congrFun h c) d, twist_add_twist, ← hi]
    exact CharTwo.add_cancel_right _ _
  refine Supersimplex.ext rfl ((congrArg twist h).trans hi.symm) h1 ?_
  funext a b c d e
  simp only [toSupersimplex, exponent, h, h1, ← hi]
  rw [Supersimplex.guWen, mul_assoc, ← root_add, add_neg_cancel, root_zero, mul_one]

/-- If a cocycle `z` of degree one is added to `u`, and the cocycle of Gu and Wen is changed by `z`,
then the supercohomology cocycle is the same. -/
theorem toSupersimplex_shift {y' : GuWenCocycle ι} {z : ι → ι → ZMod 2}
    (hz : ∀ a b c, z b c + z a c + z a b = 0)
    (hl : ∀ a b c d, y'.line a b c d = y.line a b c d + twist u a b c * z c d)
    (hp : ∀ a b c d e, y'.phase a b c d e =
      y.phase a b c d e * root (shiftRoot z u y.line a b c d e)) :
    y'.toSupersimplex γ (fun a b => u a b + z a b) = y.toSupersimplex γ u := by
  have h (a b c : ι) : twist (fun a b => u a b + z a b) a b c = twist u a b c := by
    rw [twist_add_twist]
    exact (congrArg _ (hz a b c)).trans (add_zero _)
  have h1 : y'.fermion γ (fun a b => u a b + z a b) = y.fermion γ u := by
    have h2 : (2 : ZMod 2) = 0 := rfl
    funext a b c d
    rw [fermion, fermion, h, hl]
    linear_combination twist u a b c * z c d * h2
  have h2 : twist (fun a b => γ a b + (u a b + z a b)) = twist fun a b => γ a b + u a b := by
    funext a b c
    rw [twist_add_twist, h, twist_add_twist]
  refine Supersimplex.ext rfl h2 h1 ?_
  funext a b c d e
  have h3 : z = fun b c => z a b + z a c := by
    funext b c
    rw [← CharTwo.add_eq_zero, ← hz a b c]
    ring
  have h4 := guWenRoot_shift (i := fun a b => γ a b + u a b)
    (i' := fun a b => γ a b + (u a b + z a b)) (u' := fun a b => u a b + z a b) (u := u) (z a)
    (twist_closed γ) rfl (y.fermion_coboundary γ u) (twist_eq_add_twist γ u)
    (fun b c => by rw [← congrFun (congrFun h3 b) c, add_assoc])
    (fun b c => by rw [← congrFun (congrFun h3 b) c]) ![a, b, c, d, e, e, e]
  rw [closedFermion_fermion, ← h3] at h4
  have h5 {k l m : ZMod 8} (h : k = l + m) : m + -k = -l := by
    rw [h]
    ring
  simp only [toSupersimplex, exponent, h1, h2, hp]
  rw [mul_assoc, ← root_add]
  exact congrArg (fun k => y.phase a b c d e * root k) (h5 h4)

/-- If the coboundary of a function `p` of the vertices is added to `γ` and `u`, and the phases are
multiplied by the sign of `p`, then fermion parity translates the supercohomology cocycle by `p`. -/
theorem toSupersimplex_translate {y' : GuWenCocycle ι} (p : ι → ZMod 2) (hl : y'.line = y.line)
    (hp : ∀ a b c d e, y'.phase a b c d e = y.phase a b c d e *
      (-1) ^ (paritySign p u y.line b c d e + paritySign p u y.line a c d e +
        paritySign p u y.line a b d e + paritySign p u y.line a b c e +
          paritySign p u y.line a b c d).val) :
    y'.toSupersimplex (fun a b => γ a b + (p a + p b)) (fun a b => u a b + (p a + p b)) =
      translate p (y.toSupersimplex γ u) := by
  have h : (fun a b => γ a b + (p a + p b) + (u a b + (p a + p b))) = fun a b => γ a b + u a b := by
    have h2 : (2 : ZMod 2) = 0 := rfl
    funext a b
    linear_combination (p a + p b) * h2
  have h1 : y'.fermion (fun a b => γ a b + (p a + p b)) (fun a b => u a b + (p a + p b)) =
      y.fermion γ u := by
    funext a b c d
    rw [fermion, twist_add, hl]
    exact congrArg (fun z => _ + twist u a b c * z) (congrFun (congrFun h c) d)
  refine Supersimplex.ext rfl (congrArg twist h) h1 ?_
  funext a b c d e
  have h4 := productRoot_parity (u := u) (u' := fun a b => u a b + (p a + p b)) p
    y.line_coboundary (fun _ _ => rfl) ![a, b, c, d, e, e, e]
  have h5 {k l m n : ZMod 8} (h : k + m = l) : m + -(n - k) = -(n - l) := by
    rw [← h]
    ring
  simp only [toSupersimplex, translate, exponent, h, h1, twist_add, hp, neg_one_pow_val]
  rw [mul_assoc, ← root_add]
  refine congrArg (fun k => y.phase a b c d e * root k) ?_
  simp only [guWenRoot, closedFermion_fermion]
  exact h5 h4

end GuWenCocycle

end StatementNotions
