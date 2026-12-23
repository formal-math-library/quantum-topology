import Canon.Lemmas.StatementNotions.Supercohomology.GroupLaw

/-!
# Supercohomology cochains with an anomaly

A cochain of supercohomology whose Majorana and fermion layers satisfy the laws of a cocycle has a
coboundary that consists of phases alone.  Such cochains are stacked by the formulas for cocycles,
and the coboundary of a stack is the product of the coboundaries.
-/

open StatementNotions StatementNotions.Supercocycle StatementNotions.Supersimplex StatementNotions.BitExpr

namespace AdditionalLemmas

/-- A cochain of supercohomology in degree four on the simplex with vertices `ι`. -/
@[ext]
structure Supercochain (ι : Type) where
  /-- The Majorana layer. -/
  majorana : ι → ι → ι → ZMod 2
  /-- The fermion layer. -/
  fermion : ι → ι → ι → ι → ZMod 2
  /-- The phases. -/
  phase : ι → ι → ι → ι → ι → ℂˣ

namespace Supercochain

variable {ι κ : Type}

/-- The pullback of a cochain along a map of vertices. -/
def pullback (φ : κ → ι) (x : Supercochain ι) : Supercochain κ where
  majorana a b c := x.majorana (φ a) (φ b) (φ c)
  fermion a b c d := x.fermion (φ a) (φ b) (φ c) (φ d)
  phase a b c d e := x.phase (φ a) (φ b) (φ c) (φ d) (φ e)

/-- The lower layers of a cochain satisfy the laws of a cocycle whose twist has the trivialisation
`γ`. -/
structure IsLawful (γ : ι → ι → ZMod 2) (x : Supercochain ι) : Prop where
  /-- The Majorana layer is a cocycle. -/
  majorana_coboundary (a b c d : ι) :
    x.majorana b c d + x.majorana a c d + x.majorana a b d + x.majorana a b c = 0
  /-- The coboundary of the fermion layer. -/
  fermion_coboundary (a b c d e : ι) :
    x.fermion b c d e + x.fermion a c d e + x.fermion a b d e + x.fermion a b c e +
      x.fermion a b c d = fermionCoboundary (twist γ) x.majorana a b c d e

/-- The coboundary of a cochain: the failure of the law for the phases of a cocycle. -/
noncomputable def coboundary (γ : ι → ι → ZMod 2) (x : Supercochain ι) (a b c d e f : ι) : ℂˣ :=
  x.phase b c d e f / x.phase a c d e f * x.phase a b d e f / x.phase a b c e f *
      x.phase a b c d f / x.phase a b c d e /
    phaseCoboundary (twist γ) x.fermion (fermionCoboundary (twist γ) x.majorana) a b c d e f

/-- The layers of a cocycle. -/
def ofCocycle (x : Supersimplex ι) : Supercochain ι where
  majorana := x.majorana
  fermion := x.fermion
  phase := x.phase

theorem isLawful_ofCocycle (x : Supersimplex ι) : (ofCocycle x).IsLawful x.parity :=
  ⟨x.majorana_coboundary, x.coboundary_fermion⟩

theorem coboundary_ofCocycle (x : Supersimplex ι) (a b c d e f : ι) :
    (ofCocycle x).coboundary x.parity a b c d e f = 1 :=
  div_eq_one.2 (x.coboundary_phase a b c d e f)

/-- A cochain with trivial coboundary is a cocycle. -/
def toCocycle {γ : ι → ι → ZMod 2} {x : Supercochain ι} (hx : x.IsLawful γ)
    (h : ∀ a b c d e f, x.coboundary γ a b c d e f = 1) : Supersimplex ι where
  parity := γ
  twistCocycle := _
  twist_coboundary := twist_closed _
  twistCocycle_eq := rfl
  majorana := x.majorana
  fermion := x.fermion
  phase := x.phase
  majorana_coboundary := hx.majorana_coboundary
  fermion_coboundary := hx.fermion_coboundary
  phase_coboundary a b c d e f := div_eq_one.1 (h a b c d e f)

/-- Multiplication of the phases. -/
def mulPhase (u : ι → ι → ι → ι → ι → ℂˣ) (x : Supercochain ι) : Supercochain ι :=
  { x with phase := fun a b c d e => x.phase a b c d e * u a b c d e }

/-- The stack of two cochains, by the formulas for cocycles. -/
noncomputable def stack (γ : ι → ι → ZMod 2) (x y : Supercochain ι) : Supercochain ι where
  majorana a b c := x.majorana a b c + y.majorana a b c
  fermion a b c d := x.fermion a b c d + y.fermion a b c d + cupOne y.majorana x.majorana a b c d
  phase a b c d e := x.phase a b c d e * y.phase a b c d e *
    root (stackRoot (twist γ) x.majorana y.majorana x.fermion y.fermion a b c d e)

/-- A gauge transformation of a cochain, by the formulas for cocycles. -/
noncomputable def gauge (γ : ι → ι → ZMod 2) (k : ι → ι → ι → ZMod 2)
    (F : ι → ι → ι → ι → ZMod 8) (x : Supercochain ι) : Supercochain ι where
  majorana := x.majorana
  fermion a b c d := x.fermion a b c d + coboundaryTwo k a b c d
  phase a b c d e := x.phase a b c d e *
    root (2 * (2 * lift (gaugeSign k (twist γ) x.majorana x.fermion a b c d e)) +
      (F b c d e - F a c d e + F a b d e - F a b c e + F a b c d))

/-- The inverse of a cochain, by the formulas for cocycles. -/
noncomputable def inverse (γ : ι → ι → ZMod 2) (x : Supercochain ι) : Supercochain ι where
  majorana := x.majorana
  fermion a b c d := x.fermion a b c d + cupOne x.majorana x.majorana a b c d
  phase a b c d e := (x.phase a b c d e * root (stackRoot (twist γ) x.majorana x.majorana x.fermion
    (fun a b c d => x.fermion a b c d + cupOne x.majorana x.majorana a b c d) a b c d e))⁻¹

/-- The zero cochain. -/
def zero (ι : Type) : Supercochain ι := ⟨0, 0, 1⟩

/-- The coboundary of a product of phases is the product of the coboundaries. -/
theorem coboundary_mulPhase (γ : ι → ι → ZMod 2) (u : ι → ι → ι → ι → ι → ℂˣ) (x : Supercochain ι)
    (a b c d e f : ι) : (x.mulPhase u).coboundary γ a b c d e f = x.coboundary γ a b c d e f *
      (u b c d e f / u a c d e f * u a b d e f / u a b c e f * u a b c d f / u a b c d e) := by
  have h {G : Type} [CommGroup G] (p q r : G) : p * q / r = p / r * q := mul_div_right_comm p q r
  exact (congrArg (· / _) (coboundary_mul x.phase u a b c d e f)).trans (h _ _ _)

/-- A lawful cochain on a simplex is a cocycle up to its phases. -/
theorem IsLawful.exists_cocycle [Nonempty ι] {γ : ι → ι → ZMod 2} {x : Supercochain ι}
    (hx : x.IsLawful γ) :
    ∃ (y : Supersimplex ι) (u : ι → ι → ι → ι → ι → ℂˣ),
      y.parity = γ ∧ x = (ofCocycle y).mulPhase u := by
  have hc := phaseCoboundary_closed (twist_closed γ) hx.majorana_coboundary hx.fermion_coboundary
  generalize hu : phaseCoboundary (twist γ) x.fermion (fermionCoboundary (twist γ) x.majorana) = u
    at hc
  let y (v : Fin 6 → ι) : Additive ℂˣ := .ofMul (u (v 0) (v 1) (v 2) (v 3) (v 4) (v 5))
  have hy (v : Fin 7 → ι) : Cochain.coboundary y v = 0 := by
    rw [Cochain.eta_seven v, Cochain.coboundary_five]
    exact hc (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)
  obtain ⟨k⟩ := ‹Nonempty ι›
  refine ⟨{
    parity := γ
    twistCocycle := _
    twist_coboundary := twist_closed _
    twistCocycle_eq := rfl
    majorana := x.majorana
    fermion := x.fermion
    phase := fun a b c d e => (y (Fin.cons k ![a, b, c, d, e])).toMul
    majorana_coboundary := hx.majorana_coboundary
    fermion_coboundary := hx.fermion_coboundary
    phase_coboundary := fun a b c d e f => ?_ }, fun a b c d e => x.phase a b c d e /
      (y (Fin.cons k ![a, b, c, d, e])).toMul, rfl, ?_⟩
  · have h := Cochain.coboundary_cons y k ![a, b, c, d, e, f]
    rw [hy, sub_zero, Cochain.coboundary_four] at h
    rw [hu]
    exact h
  · exact Supercochain.ext rfl rfl (funext fun a => funext fun b => funext fun c => funext fun d =>
      funext fun e => (mul_div_cancel _ _).symm)

section Laws

variable {γ : ι → ι → ZMod 2} (u v : ι → ι → ι → ι → ι → ℂˣ)

theorem coboundary_ofCocycle_mulPhase (y : Supersimplex ι) (a b c d e f : ι) :
    ((ofCocycle y).mulPhase u).coboundary y.parity a b c d e f =
      u b c d e f / u a c d e f * u a b d e f / u a b c e f * u a b c d f / u a b c d e := by
  rw [coboundary_mulPhase, coboundary_ofCocycle, one_mul]

theorem stack_mulPhase {x y : Supersimplex ι} (h : x.parity = γ) (h' : y.parity = γ) :
    stack γ ((ofCocycle x).mulPhase u) ((ofCocycle y).mulPhase v) =
      (ofCocycle (Supersimplex.stack x y (h'.trans h.symm))).mulPhase fun a b c d e =>
        u a b c d e * v a b c d e := by
  subst h
  refine Supercochain.ext rfl rfl (funext fun a => funext fun b => funext fun c => funext fun d =>
    funext fun e => ?_)
  have h' {G : Type} [CommGroup G] (p q r s t : G) : p * q * (r * s) * t = p * r * t * (q * s) := by
    rw [mul_mul_mul_comm, mul_right_comm]
  exact h' _ _ _ _ _

theorem gauge_mulPhase (k : ι → ι → ι → ZMod 2) (F : ι → ι → ι → ι → ZMod 8) (x : Supersimplex ι) :
    gauge x.parity k F ((ofCocycle x).mulPhase u) =
      (ofCocycle (Supersimplex.gauge k F x)).mulPhase u :=
  Supercochain.ext rfl rfl (funext fun _ => funext fun _ => funext fun _ => funext fun _ =>
    funext fun _ => mul_right_comm _ _ _)

theorem inverse_mulPhase (x : Supersimplex ι) : inverse x.parity ((ofCocycle x).mulPhase u) =
    (ofCocycle (Supersimplex.inverse x)).mulPhase fun a b c d e => (u a b c d e)⁻¹ :=
  Supercochain.ext rfl rfl (funext fun _ => funext fun _ => funext fun _ => funext fun _ =>
    funext fun _ => (congrArg Inv.inv (mul_right_comm _ _ _)).trans (mul_inv _ _))

variable [Nonempty ι] {x y z : Supercochain ι} (hx : x.IsLawful γ) (hy : y.IsLawful γ)
  (hz : z.IsLawful γ)

include hx hy

/-- The stack of two cochains satisfies the laws of the lower layers. -/
theorem IsLawful.stack : (stack γ x y).IsLawful γ := by
  obtain ⟨x, u, rfl, rfl⟩ := hx.exists_cocycle
  obtain ⟨y, v, h, rfl⟩ := hy.exists_cocycle
  rw [stack_mulPhase u v rfl h]
  exact ⟨(Supersimplex.stack x y h).majorana_coboundary,
    (Supersimplex.stack x y h).coboundary_fermion⟩

/-- The coboundary of a stack is the product of the coboundaries. -/
theorem coboundary_stack (a b c d e f : ι) : (stack γ x y).coboundary γ a b c d e f =
    x.coboundary γ a b c d e f * y.coboundary γ a b c d e f := by
  obtain ⟨x, u, rfl, rfl⟩ := hx.exists_cocycle
  obtain ⟨y, v, h, rfl⟩ := hy.exists_cocycle
  rw [stack_mulPhase u v rfl h]
  refine (coboundary_ofCocycle_mulPhase _ (Supersimplex.stack x y h) a b c d e f).trans ?_
  rw [coboundary_mul, coboundary_ofCocycle_mulPhase]
  rw [← h, coboundary_ofCocycle_mulPhase]

/-- Stacks are commutative up to gauge transformations. -/
theorem stack_comm : stack γ y x = gauge γ (fun a b c => x.majorana a b c * y.majorana a b c)
    (commutatorRoot x.majorana y.majorana x.fermion y.fermion) (stack γ x y) := by
  obtain ⟨x, u, rfl, rfl⟩ := hx.exists_cocycle
  obtain ⟨y, v, h, rfl⟩ := hy.exists_cocycle
  rw [stack_mulPhase u v rfl h]
  refine Eq.trans ?_ (gauge_mulPhase _ _ _ (Supersimplex.stack x y h)).symm
  refine Eq.trans ?_ (congrArg (fun w => (ofCocycle w).mulPhase _) (Supersimplex.stack_comm x y h))
  refine (stack_mulPhase v u h rfl).trans (congrArg (mulPhase · _) ?_)
  exact funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ =>
    mul_comm _ _

include hz

/-- Stacks are associative up to gauge transformations. -/
theorem stack_assoc : stack γ (stack γ x y) z = gauge γ 0
    (associatorRoot x.majorana y.majorana z.majorana x.fermion) (stack γ x (stack γ y z)) := by
  obtain ⟨x, u, rfl, rfl⟩ := hx.exists_cocycle
  obtain ⟨y, v, h, rfl⟩ := hy.exists_cocycle
  obtain ⟨z, w, h', rfl⟩ := hz.exists_cocycle
  rw [stack_mulPhase u v rfl h, stack_mulPhase v w h h']
  refine (stack_mulPhase _ w (x := Supersimplex.stack x y h) rfl h').trans ?_
  refine Eq.trans ?_ (congrArg (gauge x.parity _ _) (stack_mulPhase u _ (x := x)
    (y := Supersimplex.stack y z (h'.trans h.symm)) rfl h).symm)
  refine Eq.trans ?_ (gauge_mulPhase _ _ _
    (Supersimplex.stack x (Supersimplex.stack y z (h'.trans h.symm)) h)).symm
  refine congrArg₂ (fun q p => (ofCocycle q).mulPhase p) (Supersimplex.stack_assoc x y z h h') ?_
  exact funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ =>
    mul_assoc _ _ _

end Laws

section Neutral

variable [Nonempty ι] {γ : ι → ι → ZMod 2} {x : Supercochain ι} (hx : x.IsLawful γ)

include hx

/-- The stack with the zero cochain. -/
theorem stack_zero : stack γ x (zero ι) = x := by
  obtain ⟨x, u, rfl, rfl⟩ := hx.exists_cocycle
  have h : zero ι = (ofCocycle (zeroWith x.parity)).mulPhase fun _ _ _ _ _ => 1 :=
    Supercochain.ext rfl rfl (funext fun _ => funext fun _ => funext fun _ => funext fun _ =>
      funext fun _ => (mul_one _).symm)
  rw [h]
  refine (stack_mulPhase u _ (x := x) (y := zeroWith x.parity) rfl rfl).trans
    (congrArg₂ (fun q p => (ofCocycle q).mulPhase p) (Supersimplex.stack_zero x) ?_)
  exact funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => mul_one _

/-- The inverse satisfies the laws of the lower layers. -/
theorem IsLawful.inverse : (inverse γ x).IsLawful γ := by
  obtain ⟨x, u, rfl, rfl⟩ := hx.exists_cocycle
  rw [inverse_mulPhase]
  exact ⟨(Supersimplex.inverse x).majorana_coboundary, (Supersimplex.inverse x).coboundary_fermion⟩

/-- The stack with the inverse is zero. -/
theorem stack_inverse : stack γ x (inverse γ x) = zero ι := by
  obtain ⟨x, u, rfl, rfl⟩ := hx.exists_cocycle
  rw [inverse_mulPhase]
  refine (stack_mulPhase u _ (x := x) (y := Supersimplex.inverse x) rfl rfl).trans
    ((congrArg (fun q => (ofCocycle q).mulPhase _) (Supersimplex.stack_inverse x)).trans ?_)
  exact Supercochain.ext rfl rfl (funext fun _ => funext fun _ => funext fun _ => funext fun _ =>
    funext fun _ => (one_mul _).trans (mul_inv_cancel _))

/-- Gauge transformations keep the laws of the lower layers. -/
theorem IsLawful.gauge (k : ι → ι → ι → ZMod 2) (F : ι → ι → ι → ι → ZMod 8) :
    (gauge γ k F x).IsLawful γ := by
  obtain ⟨x, u, rfl, rfl⟩ := hx.exists_cocycle
  rw [gauge_mulPhase]
  exact ⟨(Supersimplex.gauge k F x).majorana_coboundary,
    (Supersimplex.gauge k F x).coboundary_fermion⟩

/-- Gauge transformations keep the coboundary. -/
theorem coboundary_gauge (k : ι → ι → ι → ZMod 2) (F : ι → ι → ι → ι → ZMod 8) :
    (gauge γ k F x).coboundary γ = x.coboundary γ := by
  obtain ⟨x, u, rfl, rfl⟩ := hx.exists_cocycle
  rw [gauge_mulPhase]
  funext a b c d e f
  exact (coboundary_ofCocycle_mulPhase u (Supersimplex.gauge k F x) a b c d e f).trans
    (coboundary_ofCocycle_mulPhase u x a b c d e f).symm

/-- The trivial gauge transformation. -/
theorem gauge_zero : gauge γ 0 0 x = x := by
  obtain ⟨x, u, rfl, rfl⟩ := hx.exists_cocycle
  rw [gauge_mulPhase, Supersimplex.gauge_zero]

end Neutral

end Supercochain

end AdditionalLemmas
