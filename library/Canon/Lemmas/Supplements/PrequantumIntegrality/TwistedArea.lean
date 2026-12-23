/-
The pairing of Atiyah and Bott on a family of representations that are twisted on one handle.
-/
import Canon.Lemmas.FurtherNotions.PrequantumIntegrality.TwistArea

/-!
# Families of twisted representations

Let the values `p s` at the generators of a surface group depend on `s`, and let the commutator of
the values on the first handle be `exp(γ(s) L)`.  The conjugates of these two values by `exp(tX)`,
where `X` commutes with `L`, together with the other values give a family of representations with
two parameters.  The pairing of Atiyah and Bott of its two coordinate fields depends on `γ`, `L` and
`X` alone.

## Main definition

* `Supplements.PrequantumIntegrality.twisted`: the values at the generators, with any speeds of
  the twists on the handles.

## Main results

* `Supplements.PrequantumIntegrality.lift_twisted`: the value at the relator.
* `Supplements.PrequantumIntegrality.atiyahBottPairing_twisted`: the pairing.
-/

open FurtherTheory.Faithful FlatConnection Goldman Matrix QuantumRep.SUn
open FurtherNotions.PrequantumIntegrality
open scoped commutatorElement ContDiff Matrix.Norms.L2Operator Real

noncomputable section

namespace Supplements.PrequantumIntegrality

variable {g n : ℕ} {d : ZMod n}

/-- The values at the generators, those on the handle `i` conjugated by `exp(c i t X)`. -/
def twisted (p : ℝ → Tuple g n) (c : Fin g → ℝ) (X : suAlgebra n) (y : ℝ × ℝ) : Tuple g n :=
  fun x => suExp ((c x.1 * y.2) • X) * p y.1 x * (suExp ((c x.1 * y.2) • X))⁻¹

variable {p : ℝ → Tuple g n} {X L : suAlgebra n}

/-- Twists of all handles at one speed are conjugations. -/
theorem conjTuple_twisted (c : Fin g → ℝ) (r s t : ℝ) :
    conjTuple (suExp ((r * t) • X)) (twisted p c X (s, t)) =
      twisted p (fun i => c i + r) X (s, t) := by
  funext x
  have h : suExp (((c x.1 + r) * t) • X) = suExp ((r * t) • X) * suExp ((c x.1 * t) • X) := by
    rw [← suExp_add (((Commute.refl X.1).smul_left _).smul_right _), ← add_smul]
    ring_nf
  simp only [conjTuple, twisted, h, _root_.mul_inv_rev, mul_assoc]

/-- The values on a handle that is not twisted. -/
theorem twisted_of_eq_zero {c : Fin g → ℝ} {x : Fin g × Fin 2} (hx : c x.1 = 0) (y : ℝ × ℝ) :
    twisted p c X y x = p y.1 x := by
  simp [twisted, hx, suExp_zero]

/-- The twists compose. -/
theorem twisted_add {c : Fin g → ℝ} {x : Fin g × Fin 2} (hx : c x.1 = 1) (s t u : ℝ) :
    twisted p c X (s, t + u) x = suExp (u • X) * twisted p c X (s, t) x * (suExp (u • X))⁻¹ := by
  have h : suExp ((t + u) • X) = suExp (u • X) * suExp (t • X) := by
    rw [add_comm, add_smul, suExp_add (((Commute.refl X.1).smul_left _).smul_right _)]
  simp [twisted, hx, h, mul_assoc]

/-- The commutator of the values on a handle. -/
theorem commutator_twisted (c : Fin g → ℝ) {i : Fin g} {r s : ℝ}
    (hs : ⁅p s (i, 0), p s (i, 1)⁆ = suExp (r • L)) (hX : Commute X.1 L.1) (t : ℝ) :
    ⁅twisted p c X (s, t) (i, 0), twisted p c X (s, t) (i, 1)⁆ = suExp (r • L) := by
  have h1 : ∀ u p q : specialUnitaryGroup (Fin n) ℂ,
      ⁅u * p * u⁻¹, u * q * u⁻¹⁆ = u * ⁅p, q⁆ * u⁻¹ :=
    fun u p q => by simp [commutatorElement_def, mul_assoc]
  simp only [twisted, h1, hs]
  rw [(commute_suExp ((hX.smul_left (c i * t)).smul_right r)).eq, mul_inv_cancel_right]

/-- **The value at the relator** does not change under a twist of the first handle. -/
theorem lift_twisted {i : Fin g} {r s : ℝ} (hs : ⁅p s (i, 0), p s (i, 1)⁆ = suExp (r • L))
    (hX : Commute X.1 L.1) (t : ℝ) :
    FreeGroup.lift (twisted p (Pi.single i 1) X (s, t)) (FreeGroup.mk (surfaceWord g)) =
      FreeGroup.lift (p s) (FreeGroup.mk (surfaceWord g)) := by
  rw [mk_surfaceWord, commutatorPrefix_self, map_list_prod, map_list_prod, List.map_ofFn,
    List.map_ofFn]
  congr 2
  funext j
  simp only [Function.comp_apply, map_commutatorElement, FreeGroup.lift_apply_of]
  rcases eq_or_ne j i with rfl | hj
  · rw [commutator_twisted _ hs hX, hs]
  · rw [twisted_of_eq_zero (Pi.single_eq_of_ne hj _), twisted_of_eq_zero (Pi.single_eq_of_ne hj _)]

variable {i : Fin g} {F : ℝ × ℝ → IrreducibleRep g n d}
  (hF : ∀ y, tuple (F y) = twisted p (Pi.single i 1) X y)
include hF

/-- The velocity of the twists on the twisted handle. -/
theorem velocity_twisted {s t : ℝ} {x : Fin g × Fin 2} (hx : x.1 = i) :
    velocity (fun u => F (s, t + u)) (FreeGroup.of x) =
      X.1 - (F (s, t)).holonomy (FreeGroup.of x) * X.1 *
        star ((F (s, t)).holonomy (FreeGroup.of x)) := by
  set R := (F (s, t)).holonomy (FreeGroup.of x)
  have h1 : HasDerivAt (fun u : ℝ => (suExp (u • X)).1 * R * star (suExp (u • X)).1)
      (X.1 * R - R * X.1) 0 := by
    have h2 : HasDerivAt (fun u : ℝ => (suExp (u • X)).1) X.1 0 := by
      simpa using hasDerivAt_suExp_smul X (hasDerivAt_id (0 : ℝ))
    refine ((h2.mul_const R).mul h2.star).congr_deriv ?_
    simp [X.2.1, sub_eq_add_neg]
  have h2 : (fun u => (F (s, t + u)).holonomy (FreeGroup.of x)) =
      fun u : ℝ => (suExp (u • X)).1 * R * star (suExp (u • X)).1 := by
    funext u
    simp only [R, ← values_tuple, values, hF,
      twisted_add (show (Pi.single i 1 : Fin g → ℝ) x.1 = 1 by rw [hx, Pi.single_eq_same]) s t u]
    rfl
  rw [velocity_eq (h2 ▸ h1), add_zero, sub_mul, mul_assoc X.1, IrreducibleRep.holonomy_mul_star,
    mul_one]

/-- The twists do not move the values on the other handles. -/
theorem velocity_twisted_eq_zero {s t : ℝ} {x : Fin g × Fin 2} (hx : x.1 ≠ i) :
    velocity (fun u => F (s, t + u)) (FreeGroup.of x) = 0 := by
  have h : (fun u => (F (s, t + u)).holonomy (FreeGroup.of x)) =
      fun _ => (F (s, t)).holonomy (FreeGroup.of x) := by
    funext u
    simp only [← values_tuple, values, hF, twisted_of_eq_zero (p := p) (X := X)
      (Pi.single_eq_of_ne hx (1 : ℝ))]
  rw [velocity_eq (h ▸ hasDerivAt_const (0 : ℝ) _), zero_mul]

/-- **The pairing of Atiyah and Bott of the two coordinate fields** of a family of representations
that are twisted on the first handle. -/
theorem atiyahBottPairing_twisted (hg : 0 < g) (hi : i = ⟨0, hg⟩) {γ : ℝ → ℝ} {γ' : ℝ}
    (hγ : ∀ s, ⁅p s (i, 0), p s (i, 1)⁆ = suExp (γ s • L)) (hX : Commute X.1 L.1) {s t : ℝ}
    (hγ' : HasDerivAt γ γ' s) (h1 : IsSmoothRepCurve fun u => F (s + u, t))
    (h2 : IsSmoothRepCurve fun u => F (s, t + u)) :
    atiyahBottPairing (h1.velocityCocycle (ρ := F (s, t)) (by simp))
      (h2.velocityCocycle (ρ := F (s, t)) (by simp)) = γ' * suForm n L X / (8 * π ^ 2) := by
  subst hi
  set K := ⁅handleA (⟨0, hg⟩ : Fin g), handleB ⟨0, hg⟩⁆
  have hK : ∀ s t, (F (s, t)).holonomy K = (suExp (γ s • L)).1 := fun s t => by
    rw [← commutator_twisted _ (hγ s) hX t, ← hF]
    exact congrArg Subtype.val ((map_commutatorElement (FreeGroup.lift (tuple (F (s, t))))
      _ _).trans (by simp [handleA, handleB]))
  -- the variation of the commutator
  have e1 : velocity (fun u => F (s + u, t)) K = γ' • L.1 := by
    have e2 := hasDerivAt_suExp_smul L (t := 0) (HasDerivAt.comp_const_add s 0 (by rwa [add_zero]))
    rw [velocity_eq ((funext fun u => hK (s + u) t) ▸ e2), hK, smul_mul_assoc, mul_assoc,
      su_mul_star, mul_one]
  have e2 : ∀ k, cocycleValue (h2.velocityCocycle (ρ := F (s, t)) (by simp))
      (FreeGroup.of (⟨0, hg⟩, k)) = (⟨X.1, X.2⟩ : skewTraceFree n) -
        adjointAction (F (s, t)) (FreeGroup.of (⟨0, hg⟩, k)) ⟨X.1, X.2⟩ := fun k =>
    Subtype.ext (velocity_twisted hF (x := (⟨0, hg⟩, k)) rfl)
  -- it commutes with the commutator
  have e3 : (F (s, t)).holonomy K * L.1 = L.1 * (F (s, t)).holonomy K := by
    rw [hK]
    exact ((Commute.refl L.1).smul_left _).exp_left
  have e4 : leftTranslated (adjointAction (F (s, t))) (cocycleValue
      (h1.velocityCocycle (ρ := F (s, t)) (by simp))) K = γ' • ⟨L.1, L.2⟩ := by
    refine Subtype.ext ?_
    change (F (s, t)).holonomy K⁻¹ * velocity (fun u => F (s + u, t)) K *
      star ((F (s, t)).holonomy K⁻¹) = γ' • L.1
    rw [e1, holonomy_inv, star_star, mul_smul_comm, smul_mul_assoc, mul_assoc, ← e3, ← mul_assoc,
      ← holonomy_inv, ← IrreducibleRep.holonomy_mul, inv_mul_cancel]
    simp [IrreducibleRep.holonomy]
  rw [atiyahBottPairing_twist hg _ _ ⟨X.1, X.2⟩ e2
    fun x hx => Subtype.ext (velocity_twisted_eq_zero hF (x := x) hx), e4,
    map_smul, LinearMap.smul_apply, suForm_apply]
  change -(1 / (8 * π ^ 2)) * (γ' * (Matrix.trace (L.1 * X.1)).re) = _
  ring

end Supplements.PrequantumIntegrality
