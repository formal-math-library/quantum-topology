import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldTwist.LegCalculus
import Mathlib.Tactic.Group

/-!
# Gauging a twisted coproduct back to the cocommutative one

An invertible series `F` in two legs twists the cocommutative coproduct of `U(g)[[ℏ]]`. If the
twisted coproduct is coassociative with universal R-matrix `R`, then carrying both back along `F`
gives an invariant associator and an invariant R-matrix for the cocommutative coproduct, which
satisfy the pentagon and both hexagons. Multiplying `F` by an invariant normalised series keeps all
hypotheses, so that these two are twisted by it.

## Main definitions

* `Canon.FiniteType.gaugedAssociator`, `Canon.FiniteType.gaugedRMatrix`
* `Canon.FiniteType.IsTrivialisedHopf`

## Main statements

* `IsTrivialisedHopf.pentagon`, `IsTrivialisedHopf.hexagonFirst`,
  `IsTrivialisedHopf.hexagonSecond`
* `IsTrivialisedHopf.mul_invariant`
-/

open scoped TensorProduct

noncomputable section

namespace Canon.FiniteType

open EnvelopingPower

variable {k : Type*} [CommRing k] {g : Type*} [LieRing g] [LieAlgebra k g] {a b c : ℕ}

/-- A map of legs on invertible series. -/
abbrev legUnit (f : Fin b → Option (Fin a)) :
    (PowerSeries (EnvelopingPower k g a))ˣ →* (PowerSeries (EnvelopingPower k g b))ˣ :=
  Units.map (legMapSeries (k := k) (g := g) f).toMonoidHom

theorem coe_legUnit (f : Fin b → Option (Fin a)) (u : (PowerSeries (EnvelopingPower k g a))ˣ) :
    (legUnit f u).val = legMapSeries f u.val :=
  rfl

/-- Maps of legs on invertible series compose. -/
theorem legUnit_legUnit {f : Fin b → Option (Fin a)} {h : Fin c → Option (Fin b)}
    {f' : Fin c → Option (Fin a)} (e : ∀ j, (h j).bind f = f' j)
    (u : (PowerSeries (EnvelopingPower k g a))ˣ) : legUnit h (legUnit f u) = legUnit f' u :=
  Units.ext ((legMapSeries_legMapSeries f h u.val).trans (by rw [funext e]; rfl))

/-- An invariant series commutes in the units with the image of a map of legs that takes in all
of its legs or none in each leg. -/
theorem commute_legUnit {u : (PowerSeries (EnvelopingPower k g a))ˣ}
    (hu : IsInvariantSeries u.val) (f : Fin c → Option (Fin a)) (h : Fin c → Option (Fin b))
    (hfh : ∀ i, (∀ j, h j = some i → f j = none) ∨ ∀ j, f j ≠ none → h j = some i)
    (v : (PowerSeries (EnvelopingPower k g b))ˣ) : Commute (legUnit f u) (legUnit h v) :=
  Units.ext (commute_legMapSeries hu f h hfh v.val).eq

/-- Invertible series in disjoint sets of legs commute. -/
theorem commute_legUnit_of_disjoint (f : Fin c → Option (Fin a)) (h : Fin c → Option (Fin b))
    (hfh : ∀ j, f j = none ∨ h j = none) (u : (PowerSeries (EnvelopingPower k g a))ˣ)
    (v : (PowerSeries (EnvelopingPower k g b))ˣ) : Commute (legUnit f u) (legUnit h v) :=
  Units.ext (commute_legMapSeries_of_disjoint f h hfh u.val v.val).eq

variable {F f : (PowerSeries (EnvelopingPower k g 2))ˣ}
  {R : (PowerSeries (EnvelopingPower k g 2))ˣ}

/-- The associator `(id ⊗ Δ)F⁻¹ · F₂₃⁻¹ · F₁₂ · (Δ ⊗ id)F` of the cocommutative coproduct obtained
from a coassociative twisted coproduct. -/
def gaugedAssociator (F : (PowerSeries (EnvelopingPower k g 2))ˣ) :
    (PowerSeries (EnvelopingPower k g 3))ˣ :=
  (legUnit ![some 0, some 1, some 1] F)⁻¹ * (legUnit ![none, some 0, some 1] F)⁻¹ *
    legUnit ![some 0, some 1, none] F * legUnit ![some 0, some 0, some 1] F

/-- The R-matrix `F₂₁⁻¹ R F` carried back along `F`. -/
def gaugedRMatrix (F R : (PowerSeries (EnvelopingPower k g 2))ˣ) :
    (PowerSeries (EnvelopingPower k g 2))ˣ :=
  (legUnit ![some 1, some 0] F)⁻¹ * R * F

/-- `R` is a universal R-matrix of the coproduct twisted from the cocommutative one by `F`, which
is coassociative: what both carry back along `F` is invariant, the two hexagons of a Hopf algebra
hold, and `F` and `R` are normalised. -/
structure IsTrivialisedHopf (F R : (PowerSeries (EnvelopingPower k g 2))ˣ) : Prop where
  invariant_associator : IsInvariantSeries (gaugedAssociator F).val
  invariant_rMatrix : IsInvariantSeries (gaugedRMatrix F R).val
  comul_first : legUnit ![some 0, some 1, none] F * legUnit ![some 0, some 0, some 1] R *
      (legUnit ![some 0, some 1, none] F)⁻¹ =
    legUnit ![some 0, none, some 1] R * legUnit ![none, some 0, some 1] R
  comul_second : legUnit ![none, some 0, some 1] F * legUnit ![some 0, some 1, some 1] R *
      (legUnit ![none, some 0, some 1] F)⁻¹ =
    legUnit ![some 0, none, some 1] R * legUnit ![some 0, some 1, none] R
  coeff_zero : PowerSeries.coeff 0 F.val = 1
  coeff_zero_rMatrix : PowerSeries.coeff 0 R.val = 1
  counit_left : legUnit ![some (1 : Fin 2)] F = 1
  counit_right : legUnit ![some (0 : Fin 2)] F = 1
  counit_left_rMatrix : legUnit ![some (1 : Fin 2)] R = 1
  counit_right_rMatrix : legUnit ![some (0 : Fin 2)] R = 1

/-- The gauged associator in other legs. -/
theorem legUnit_gaugedAssociator {h : Fin c → Option (Fin 3)}
    {f₁ f₂ f₃ f₄ : Fin c → Option (Fin 2)}
    (e₁ : ∀ j, (h j).bind ![some (0 : Fin 2), some 1, some 1] = f₁ j)
    (e₂ : ∀ j, (h j).bind ![none, some (0 : Fin 2), some 1] = f₂ j)
    (e₃ : ∀ j, (h j).bind ![some (0 : Fin 2), some 1, none] = f₃ j)
    (e₄ : ∀ j, (h j).bind ![some (0 : Fin 2), some 0, some 1] = f₄ j) :
    legUnit h (gaugedAssociator F) =
      (legUnit f₁ F)⁻¹ * (legUnit f₂ F)⁻¹ * legUnit f₃ F * legUnit f₄ F := by
  simp only [gaugedAssociator, map_mul, map_inv, legUnit_legUnit e₁, legUnit_legUnit e₂,
    legUnit_legUnit e₃, legUnit_legUnit e₄]

/-- The R-matrix in other legs, through the gauged one. -/
theorem legUnit_rMatrix (F R : (PowerSeries (EnvelopingPower k g 2))ˣ)
    (h : Fin c → Option (Fin 2)) {h' : Fin c → Option (Fin 2)}
    (e : ∀ j, (h j).bind ![some (1 : Fin 2), some 0] = h' j) :
    legUnit h R = legUnit h' F * legUnit h (gaugedRMatrix F R) * (legUnit h F)⁻¹ := by
  simp only [gaugedRMatrix, map_mul, map_inv, legUnit_legUnit e]
  group

/-- The same with the gauged associator at the identity of legs. -/
theorem gaugedAssociator_eq :
    gaugedAssociator F = (legUnit ![some 0, some 1, some 1] F)⁻¹ *
      (legUnit ![none, some 0, some 1] F)⁻¹ * legUnit ![some 0, some 1, none] F *
        legUnit ![some 0, some 0, some 1] F :=
  rfl

/-- The inverse of an invertible series that starts with one starts with one. -/
theorem coeff_zero_units_inv_eq_one {A : Type*} [Semiring A] {u : (PowerSeries A)ˣ}
    (hu : PowerSeries.coeff 0 u.val = 1) : PowerSeries.coeff 0 u⁻¹.val = 1 := by
  have := congrArg (PowerSeries.coeff 0) u.inv_mul
  rwa [PowerSeries.coeff_mul, Finset.HasAntidiagonal.antidiagonal_zero, Finset.sum_singleton, hu,
    mul_one, PowerSeries.coeff_one, if_pos rfl] at this

namespace IsTrivialisedHopf

variable (h : IsTrivialisedHopf F R)
include h

/-- The first hexagon `(Δ ⊗ id)R = Φ₃₁₂ R₁₃ Φ₁₃₂⁻¹ R₂₃ Φ` of the gauged pair. -/
theorem hexagonFirst :
    legUnit ![some 0, some 0, some 1] (gaugedRMatrix F R) =
      legUnit ![some 1, some 2, some 0] (gaugedAssociator F) *
        legUnit ![some 0, none, some 1] (gaugedRMatrix F R) *
        (legUnit ![some 0, some 2, some 1] (gaugedAssociator F))⁻¹ *
        legUnit ![none, some 0, some 1] (gaugedRMatrix F R) * gaugedAssociator F := by
  rw [legUnit_gaugedAssociator (f₁ := ![some 1, some 1, some 0])
      (f₂ := ![some 0, some 1, none]) (f₃ := ![some 1, none, some 0])
      (f₄ := ![some 0, some 1, some 0]) (by decide) (by decide) (by decide) (by decide),
    legUnit_gaugedAssociator (f₁ := ![some 0, some 1, some 1])
      (f₂ := ![none, some 1, some 0]) (f₃ := ![some 0, none, some 1])
      (f₄ := ![some 0, some 1, some 0]) (by decide) (by decide) (by decide) (by decide),
    gaugedAssociator_eq]
  have e := h.comul_first
  rw [legUnit_rMatrix F R ![some 0, some 0, some 1] (h' := ![some 1, some 1, some 0]) (by decide),
    legUnit_rMatrix F R ![some 0, none, some 1] (h' := ![some 1, none, some 0]) (by decide),
    legUnit_rMatrix F R ![none, some 0, some 1] (h' := ![none, some 1, some 0]) (by decide)] at e
  have cY := commute_legUnit h.invariant_rMatrix ![some 0, none, some 1]
    ![some (0 : Fin 2), some 1, some 0] (by decide) F
  have cZ := commute_legUnit h.invariant_rMatrix ![none, some 0, some 1]
    ![some (0 : Fin 2), some 1, some 1] (by decide) F
  generalize legUnit ![some 0, some 0, some 1] (gaugedRMatrix F R) = X at e ⊢
  generalize legUnit ![some 0, none, some 1] (gaugedRMatrix F R) = Y at e cY ⊢
  generalize legUnit ![none, some 0, some 1] (gaugedRMatrix F R) = Z at e cZ ⊢
  generalize legUnit ![some 0, some 1, none] F = a at e ⊢
  generalize legUnit ![some 1, some 1, some 0] F = A at e ⊢
  generalize legUnit ![some 0, some 0, some 1] F = B at e ⊢
  generalize legUnit ![some 0, some 1, some 0] F = C at cY ⊢
  generalize legUnit ![some 0, some 1, some 1] F = D at cZ ⊢
  generalize legUnit ![some 1, none, some 0] F = p at e ⊢
  generalize legUnit ![some 0, none, some 1] F = q at e ⊢
  generalize legUnit ![none, some 1, some 0] F = r at e ⊢
  generalize legUnit ![none, some 0, some 1] F = s at e ⊢
  calc X = A⁻¹ * a⁻¹ * (a * (A * X * B⁻¹) * a⁻¹) * a * B := by group
    _ = A⁻¹ * a⁻¹ * (p * Y * q⁻¹ * (r * Z * s⁻¹)) * a * B := by rw [e]
    _ = A⁻¹ * a⁻¹ * p * (Y * C) * C⁻¹ * q⁻¹ * r * (Z * D) * D⁻¹ * s⁻¹ * a * B := by group
    _ = _ := by rw [cY.eq, cZ.eq]; group

/-- The second hexagon `(id ⊗ Δ)R = Φ₂₃₁⁻¹ R₁₃ Φ₂₁₃ R₁₂ Φ⁻¹` of the gauged pair. -/
theorem hexagonSecond :
    legUnit ![some 2, some 0, some 1] (gaugedAssociator F) *
        legUnit ![some 0, some 1, some 1] (gaugedRMatrix F R) * gaugedAssociator F =
      legUnit ![some 0, none, some 1] (gaugedRMatrix F R) *
        legUnit ![some 1, some 0, some 2] (gaugedAssociator F) *
        legUnit ![some 0, some 1, none] (gaugedRMatrix F R) := by
  rw [legUnit_gaugedAssociator (f₁ := ![some 1, some 0, some 1])
      (f₂ := ![some 1, none, some 0]) (f₃ := ![none, some 0, some 1])
      (f₄ := ![some 1, some 0, some 0]) (by decide) (by decide) (by decide) (by decide),
    legUnit_gaugedAssociator (f₁ := ![some 1, some 0, some 1])
      (f₂ := ![some 0, none, some 1]) (f₃ := ![some 1, some 0, none])
      (f₄ := ![some 0, some 0, some 1]) (by decide) (by decide) (by decide) (by decide),
    gaugedAssociator_eq]
  have e := h.comul_second
  rw [legUnit_rMatrix F R ![some 0, some 1, some 1] (h' := ![some 1, some 0, some 0]) (by decide),
    legUnit_rMatrix F R ![some 0, none, some 1] (h' := ![some 1, none, some 0]) (by decide),
    legUnit_rMatrix F R ![some 0, some 1, none] (h' := ![some 1, some 0, none]) (by decide)] at e
  have cY := commute_legUnit h.invariant_rMatrix ![some 0, none, some 1]
    ![some (1 : Fin 2), some 0, some 1] (by decide) F
  have cW := commute_legUnit h.invariant_rMatrix ![some 0, some 1, none]
    ![some (0 : Fin 2), some 0, some 1] (by decide) F
  generalize legUnit ![some 0, some 1, some 1] (gaugedRMatrix F R) = X at e ⊢
  generalize legUnit ![some 0, none, some 1] (gaugedRMatrix F R) = Y at e cY ⊢
  generalize legUnit ![some 0, some 1, none] (gaugedRMatrix F R) = W at e cW ⊢
  generalize legUnit ![none, some 0, some 1] F = s at e ⊢
  generalize legUnit ![some 1, some 0, some 0] F = E at e ⊢
  generalize legUnit ![some 0, some 1, some 1] F = D at e ⊢
  generalize legUnit ![some 1, some 0, some 1] F = G at cY ⊢
  generalize legUnit ![some 0, some 0, some 1] F = B at cW ⊢
  generalize legUnit ![some 1, none, some 0] F = p at e ⊢
  generalize legUnit ![some 0, none, some 1] F = q at e ⊢
  generalize legUnit ![some 1, some 0, none] F = t at e ⊢
  generalize legUnit ![some 0, some 1, none] F = a at e ⊢
  calc _ = G⁻¹ * p⁻¹ * (s * (E * X * D⁻¹) * s⁻¹) * a * B := by group
    _ = G⁻¹ * p⁻¹ * (p * Y * q⁻¹ * (t * W * a⁻¹)) * a * B := by rw [e]
    _ = G⁻¹ * Y * q⁻¹ * t * (W * B) := by group
    _ = Y * G⁻¹ * q⁻¹ * t * (B * W) := by rw [cY.inv_right.eq, cW.eq]
    _ = _ := by group

/-- The pentagon of the gauged associator. -/
theorem pentagon :
    legUnit ![none, some 0, some 1, some 2] (gaugedAssociator F) *
        legUnit ![some 0, some 1, some 1, some 2] (gaugedAssociator F) *
        legUnit ![some 0, some 1, some 2, none] (gaugedAssociator F) =
      legUnit ![some 0, some 1, some 2, some 2] (gaugedAssociator F) *
        legUnit ![some 0, some 0, some 1, some 2] (gaugedAssociator F) := by
  have c₁ := commute_legUnit h.invariant_associator ![none, some 0, some 1, some 2]
    ![some (0 : Fin 2), some 1, some 1, some 1] (by decide) F
  have c₂ := commute_legUnit h.invariant_associator ![some 0, some 1, some 2, none]
    ![some (0 : Fin 2), some 0, some 0, some 1] (by decide) F
  have c₃ : Commute (legUnit (k := k) (g := g) ![some (0 : Fin 2), some 1, none, none] F)
      (legUnit ![none, none, some (0 : Fin 2), some 1] F) :=
    commute_legUnit_of_disjoint _ _ (by decide) F F
  rw [legUnit_gaugedAssociator (h := ![none, some 0, some 1, some 2])
      (f₁ := ![none, some 0, some 1, some 1])
      (f₂ := ![none, none, some 0, some 1]) (f₃ := ![none, some 0, some 1, none])
      (f₄ := ![none, some 0, some 0, some 1]) (by decide) (by decide) (by decide)
      (by decide)] at c₁ ⊢
  rw [legUnit_gaugedAssociator (h := ![some 0, some 1, some 2, none])
      (f₁ := ![some 0, some 1, some 1, none])
      (f₂ := ![none, some 0, some 1, none]) (f₃ := ![some 0, some 1, none, none])
      (f₄ := ![some 0, some 0, some 1, none]) (by decide) (by decide) (by decide)
      (by decide)] at c₂ ⊢
  rw [legUnit_gaugedAssociator (h := ![some 0, some 1, some 1, some 2])
      (f₁ := ![some 0, some 1, some 1, some 1])
      (f₂ := ![none, some 0, some 0, some 1]) (f₃ := ![some 0, some 1, some 1, none])
      (f₄ := ![some 0, some 0, some 0, some 1]) (by decide) (by decide) (by decide) (by decide),
    legUnit_gaugedAssociator (f₁ := ![some 0, some 1, some 1, some 1])
      (f₂ := ![none, some 0, some 1, some 1]) (f₃ := ![some 0, some 1, none, none])
      (f₄ := ![some 0, some 0, some 1, some 1]) (by decide) (by decide) (by decide) (by decide),
    legUnit_gaugedAssociator (f₁ := ![some 0, some 0, some 1, some 1])
      (f₂ := ![none, none, some 0, some 1]) (f₃ := ![some 0, some 0, some 1, none])
      (f₄ := ![some 0, some 0, some 0, some 1]) (by decide) (by decide) (by decide) (by decide)]
  generalize legUnit ![none, some 0, some 1, some 1] F = x at c₁ ⊢
  generalize legUnit ![none, none, some 0, some 1] F = y at c₁ c₃ ⊢
  generalize legUnit ![none, some 0, some 1, none] F = z at c₁ c₂ ⊢
  generalize legUnit ![none, some 0, some 0, some 1] F = w at c₁ ⊢
  generalize legUnit ![some 0, some 1, some 1, some 1] F = P at c₁ ⊢
  generalize legUnit ![some 0, some 1, some 1, none] F = u at c₂ ⊢
  generalize legUnit ![some 0, some 1, none, none] F = a at c₂ c₃ ⊢
  generalize legUnit ![some 0, some 0, some 1, none] F = v at c₂ ⊢
  generalize legUnit ![some 0, some 0, some 0, some 1] F = Q at c₂ ⊢
  generalize legUnit ![some 0, some 0, some 1, some 1] F = M
  calc (x⁻¹ * y⁻¹ * z * w) * (P⁻¹ * w⁻¹ * u * Q) * (u⁻¹ * z⁻¹ * a * v)
      = (x⁻¹ * y⁻¹ * z * w * P⁻¹) * w⁻¹ * u * (Q * (u⁻¹ * z⁻¹ * a * v)) := by group
    _ = (P⁻¹ * (x⁻¹ * y⁻¹ * z * w)) * w⁻¹ * u * ((u⁻¹ * z⁻¹ * a * v) * Q) := by
        rw [c₁.inv_right.eq, ← c₂.eq]
    _ = P⁻¹ * x⁻¹ * (y⁻¹ * a) * v * Q := by group
    _ = P⁻¹ * x⁻¹ * (a * y⁻¹) * v * Q := by rw [c₃.inv_right.eq]
    _ = _ := by group

/-- Every counit takes the gauged associator to one. -/
theorem counit_associator (i : Fin 3) :
    legUnit (fun j : Fin 2 ↦ some (i.succAbove j)) (gaugedAssociator F) = 1 := by
  have hl : ∀ {c : ℕ} (p : Fin c → Option (Fin 1)) {p' : Fin c → Option (Fin 2)}
      (_ : ∀ j, (p j).bind ![some (1 : Fin 2)] = p' j), legUnit p' F = 1 := fun p _ e ↦ by
    rw [← legUnit_legUnit e, h.counit_left, map_one]
  have hr : ∀ {c : ℕ} (p : Fin c → Option (Fin 1)) {p' : Fin c → Option (Fin 2)}
      (_ : ∀ j, (p j).bind ![some (0 : Fin 2)] = p' j), legUnit p' F = 1 := fun p _ e ↦ by
    rw [← legUnit_legUnit e, h.counit_right, map_one]
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  · rw [show (fun j : Fin 2 ↦ some ((0 : Fin 3).succAbove j)) = ![some 1, some 2] by decide,
      legUnit_gaugedAssociator (f₁ := ![some 1, some 1]) (f₂ := ![some 0, some 1])
        (f₃ := ![some 1, none]) (f₄ := ![some 0, some 1]) (by decide) (by decide) (by decide)
        (by decide),
      hl ![some 0, some 0] (p' := ![some 1, some 1]) (by decide),
      hl ![some 0, none] (p' := ![some 1, none]) (by decide)]
    group
  · rw [show (fun j : Fin 2 ↦ some ((1 : Fin 3).succAbove j)) = ![some 0, some 2] by decide,
      legUnit_gaugedAssociator (f₁ := ![some 0, some 1]) (f₂ := ![none, some 1])
        (f₃ := ![some 0, none]) (f₄ := ![some 0, some 1]) (by decide) (by decide) (by decide)
        (by decide),
      hl ![none, some 0] (p' := ![none, some 1]) (by decide),
      hr ![some 0, none] (p' := ![some 0, none]) (by decide)]
    group
  · rw [show (fun j : Fin 2 ↦ some ((2 : Fin 3).succAbove j)) = ![some 0, some 1] by decide,
      legUnit_gaugedAssociator (f₁ := ![some 0, some 1]) (f₂ := ![none, some 0])
        (f₃ := ![some 0, some 1]) (f₄ := ![some 0, some 0]) (by decide) (by decide) (by decide)
        (by decide),
      hr ![none, some 0] (p' := ![none, some 0]) (by decide),
      hr ![some 0, some 0] (p' := ![some 0, some 0]) (by decide)]
    group

/-- The gauged associator starts with one. -/
theorem coeff_zero_associator : PowerSeries.coeff 0 (gaugedAssociator F).val = 1 := by
  simp only [gaugedAssociator, ← map_inv, Units.val_mul, coe_legUnit, legMapSeries,
    PowerSeries.coeff_mul, Finset.HasAntidiagonal.antidiagonal_zero, Finset.sum_singleton,
    PowerSeries.coeff_map, h.coeff_zero, coeff_zero_units_inv_eq_one h.coeff_zero, map_one, mul_one]

/-- The gauged R-matrix starts with one. -/
theorem coeff_zero_gaugedRMatrix : PowerSeries.coeff 0 (gaugedRMatrix F R).val = 1 := by
  simp only [gaugedRMatrix, ← map_inv, Units.val_mul, coe_legUnit, legMapSeries,
    PowerSeries.coeff_mul, Finset.HasAntidiagonal.antidiagonal_zero, Finset.sum_singleton,
    PowerSeries.coeff_map, h.coeff_zero, h.coeff_zero_rMatrix,
    coeff_zero_units_inv_eq_one h.coeff_zero, map_one, mul_one]

/-- Both counits take the gauged R-matrix to one. -/
theorem counit_gaugedRMatrix (i : Fin 2) :
    legUnit ![some i] (gaugedRMatrix F R) = 1 := by
  have e₀ : legUnit ![some (0 : Fin 2)] (legUnit ![some 1, some 0] F) = 1 := by
    rw [legUnit_legUnit (f' := ![some 1]) (by decide), h.counit_left]
  have e₁ : legUnit ![some (1 : Fin 2)] (legUnit ![some 1, some 0] F) = 1 := by
    rw [legUnit_legUnit (f' := ![some 0]) (by decide), h.counit_right]
  fin_cases i
  · simp only [Fin.isValue, gaugedRMatrix, map_mul, map_inv]
    rw [show ((⟨0, by decide⟩ : Fin 2)) = 0 from rfl, e₀, h.counit_right_rMatrix, h.counit_right]
    group
  · simp only [Fin.isValue, gaugedRMatrix, map_mul, map_inv]
    rw [show ((⟨1, by decide⟩ : Fin 2)) = 1 from rfl, e₁, h.counit_left_rMatrix, h.counit_left]
    group

end IsTrivialisedHopf

/-- Multiplying `F` by an invariant series twists the gauged associator by it. -/
theorem gaugedAssociator_mul (hf : IsInvariantSeries f.val) :
    (gaugedAssociator (F * f)).val = twistSeries f (gaugedAssociator F).val := by
  have c₁ := commute_legUnit hf ![none, some 0, some 1] ![some (0 : Fin 2), some 1, some 1]
    (by decide) F
  have c₂ := commute_legUnit hf ![some 0, some 1, none] ![some (0 : Fin 2), some 0, some 1]
    (by decide) F
  have c₃ := commute_legUnit hf ![none, some 0, some 1] ![some (0 : Fin 2), some 1, some 1]
    (by decide) f
  have c₄ := commute_legUnit hf ![some 0, some 1, none] ![some (0 : Fin 2), some 0, some 1]
    (by decide) f
  have e : gaugedAssociator (F * f) =
      legUnit ![none, some 0, some 1] f⁻¹ * legUnit ![some 0, some 1, some 1] f⁻¹ *
        gaugedAssociator F * legUnit ![some 0, some 0, some 1] f *
        legUnit ![some 0, some 1, none] f := by
    simp only [gaugedAssociator, map_mul, map_inv, mul_inv_rev]
    generalize legUnit ![some 0, some 1, some 1] F = D at c₁ ⊢
    generalize legUnit ![some 0, some 0, some 1] F = B at c₂ ⊢
    generalize legUnit ![none, some 0, some 1] F = s
    generalize legUnit ![some 0, some 1, none] F = a
    generalize legUnit ![some 0, some 1, some 1] f = d at c₃ ⊢
    generalize legUnit ![some 0, some 0, some 1] f = b at c₄ ⊢
    generalize legUnit ![none, some 0, some 1] f = r at c₁ c₃ ⊢
    generalize legUnit ![some 0, some 1, none] f = p at c₂ c₄ ⊢
    calc _ = d⁻¹ * (D⁻¹ * r⁻¹) * s⁻¹ * a * (p * B) * b := by group
      _ = d⁻¹ * (r⁻¹ * D⁻¹) * s⁻¹ * a * (B * p) * b := by rw [c₁.inv_inv.symm.eq, c₂.eq]
      _ = (d⁻¹ * r⁻¹) * D⁻¹ * s⁻¹ * a * B * (p * b) := by group
      _ = (r⁻¹ * d⁻¹) * D⁻¹ * s⁻¹ * a * B * (b * p) := by rw [c₃.inv_inv.symm.eq, c₄.eq]
      _ = _ := by group
  rw [e]
  rfl

/-- Multiplying `F` on the right changes the gauged R-matrix by conjugation. -/
theorem gaugedRMatrix_mul :
    gaugedRMatrix (F * f) R = (legUnit ![some 1, some 0] f)⁻¹ * gaugedRMatrix F R * f := by
  simp only [gaugedRMatrix, map_mul]
  group

/-- An invariant series may be inverted without losing invariance. -/
theorem IsInvariantSeries.units_inv {n : ℕ} {u : (PowerSeries (EnvelopingPower k g n))ˣ}
    (hu : IsInvariantSeries u.val) : IsInvariantSeries u⁻¹.val := by
  intro N x
  have hc : Commute (PowerSeries.C (∑ i, leg (k := k) i x)) u.val :=
    HAdic.commute_of_coeff fun a b ↦ by
      rw [PowerSeries.coeff_C]
      split_ifs
      · exact hu b x
      · exact Commute.zero_left _
  have e := congrArg (PowerSeries.coeff N) hc.units_inv_right.eq
  rwa [PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_C] at e

/-- Products of invariant series are invariant. -/
theorem IsInvariantSeries.mul {n : ℕ} {u v : PowerSeries (EnvelopingPower k g n)}
    (hu : IsInvariantSeries u) (hv : IsInvariantSeries v) : IsInvariantSeries (u * v) := by
  intro N x
  rw [PowerSeries.coeff_mul]
  exact Commute.sum_right _ _ _ fun p _ ↦ (hu p.1 x).mul_right (hv p.2 x)

/-- Multiplying `F` by an invariant normalised series keeps the hypotheses. -/
theorem IsTrivialisedHopf.mul_invariant (h : IsTrivialisedHopf F R)
    (hf : IsInvariantSeries f.val) (h₀ : PowerSeries.coeff 0 f.val = 1)
    (hl : legUnit ![some (1 : Fin 2)] f = 1) (hr : legUnit ![some (0 : Fin 2)] f = 1) :
    IsTrivialisedHopf (F * f) R where
  invariant_associator := by
    rw [gaugedAssociator_mul hf]
    exact ((((hf.units_inv.legMapSeries _).mul (hf.units_inv.legMapSeries _)).mul
      h.invariant_associator).mul (hf.legMapSeries _)).mul (hf.legMapSeries _)
  invariant_rMatrix := by
    rw [gaugedRMatrix_mul, ← map_inv]
    exact ((hf.units_inv.legMapSeries _).mul h.invariant_rMatrix).mul hf
  comul_first := by
    have c := commute_legUnit hf ![some 0, some 1, none] ![some (0 : Fin 2), some 0, some 1]
      (by decide) R
    rw [map_mul, ← h.comul_first]
    generalize legUnit ![some 0, some 1, none] f = p at c ⊢
    generalize legUnit ![some 0, some 0, some 1] R = X at c ⊢
    calc _ = legUnit ![some 0, some 1, none] F * (p * X) * p⁻¹ *
          (legUnit ![some 0, some 1, none] F)⁻¹ := by group
      _ = _ := by rw [c.eq]; group
  comul_second := by
    have c := commute_legUnit hf ![none, some 0, some 1] ![some (0 : Fin 2), some 1, some 1]
      (by decide) R
    rw [map_mul, ← h.comul_second]
    generalize legUnit ![none, some 0, some 1] f = p at c ⊢
    generalize legUnit ![some 0, some 1, some 1] R = X at c ⊢
    calc _ = legUnit ![none, some 0, some 1] F * (p * X) * p⁻¹ *
          (legUnit ![none, some 0, some 1] F)⁻¹ := by group
      _ = _ := by rw [c.eq]; group
  coeff_zero := by
    rw [Units.val_mul, PowerSeries.coeff_mul, Finset.HasAntidiagonal.antidiagonal_zero,
      Finset.sum_singleton, h.coeff_zero, h₀, mul_one]
  coeff_zero_rMatrix := h.coeff_zero_rMatrix
  counit_left := by rw [map_mul, h.counit_left, hl, mul_one]
  counit_right := by rw [map_mul, h.counit_right, hr, mul_one]
  counit_left_rMatrix := h.counit_left_rMatrix
  counit_right_rMatrix := h.counit_right_rMatrix

end Canon.FiniteType

end
