import Canon.Other.Proofs.Lemmas.Algebra.DoubleCrossing
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.NestedTwist
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.PlaceAction
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldTwist.DrinfeldValue
import Canon.Other.Proofs.Lemmas.FiniteType.KZMonodromy.HalfTurn

/-!
# The double crossing in the bracketed exchange

For a hexagon pair `(R, Φ)` the leg `m` crossed twice round the block of the legs before it, by
exchanges of neighbours conjugated by the associator, is `R₂₁ R` with the block in the first leg
and `m` in the second. At `R = exp (ℏt/2)` this is `exp (ℏ ∑_{a<m} t_am)`. On a tensor power of a
module it is the product of the corresponding exchange operators.

## Main definitions

* `Canon.FiniteType.crossedBlock`: the double crossing, written without permutations.
* `Canon.FiniteType.blockLeg`: the legs before `m` in one group and `m` in the other.

## Main results

* `IsHexagonPair.crossedBlock_eq`, `IsHexagonPair.crossedBlock_val`: its value.
* `Canon.FiniteType.doubleCrossing_exchange`: the product of exchange operators.
-/

open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace Canon.FiniteType

open EnvelopingPower

universe u

section Legs

variable {k : Type*} [CommRing k] {g : Type*} [LieRing g] [LieAlgebra k g] {n m : ℕ}

/-- The legs before `m` in one group and the leg `m` in the other. -/
def blockLeg (n m : ℕ) : Fin n → Option (Fin 2) := fun j ↦
  if (j : ℕ) < m then some 0 else if (j : ℕ) = m then some 1 else none

variable (Φ : (PowerSeries (EnvelopingPower k g 3))ˣ)
  (R : (PowerSeries (EnvelopingPower k g 2))ˣ)

/-- The double crossing of the leg `m` round the legs before it in the bracketed exchange, the
permutations moved to the left. -/
def crossedBlock (n : ℕ) : ℕ → (PowerSeries (EnvelopingPower k g n))ˣ
  | 0 => 1
  | i + 1 =>
    if h : i + 1 < n then
      legUnit (swapLeg n i h) (bracketedExchange Φ R n i * crossedBlock n i) *
        bracketedExchange Φ R n i
    else 1

/-- The recursion of the double crossing. -/
theorem crossedBlock_succ (i : ℕ) (h : i + 1 < n) :
    crossedBlock Φ R n (i + 1) =
      legUnit (swapLeg n i h) (bracketedExchange Φ R n i * crossedBlock Φ R n i) *
        bracketedExchange Φ R n i :=
  dif_pos h

variable {Φ R}

/-- The two hexagons: a leg crossing twice round two legs, one after the other. -/
theorem IsHexagonPair.doubleBraiding (h : IsHexagonPair R Φ) :
    legUnit ![some 0, some 0, some 1] (legUnit ![some 1, some 0] R * R) =
      Φ⁻¹ * legUnit ![none, some 1, some 0] R * legUnit ![some 0, some 2, some 1] Φ *
        (legUnit ![some 1, none, some 0] R * legUnit ![some 0, none, some 1] R) *
        (legUnit ![some 0, some 2, some 1] Φ)⁻¹ * legUnit ![none, some 0, some 1] R * Φ := by
  have e : legUnit ![some 2, some 0, some 1] Φ * legUnit ![some 0, some 1, some 1] R * Φ =
      legUnit ![some 0, none, some 1] R * legUnit ![some 1, some 0, some 2] Φ *
        legUnit ![some 0, some 1, none] R :=
    Units.ext (by simpa [coe_legUnit] using h.hexagon)
  have e' := congrArg (legUnit ![some (1 : Fin 3), some 2, some 0]) e
  simp only [map_mul, legUnit_legUnit (f' := ![some 0, some 1, some 2])
      (f := ![some (2 : Fin 3), some 0, some 1]) (h := ![some (1 : Fin 3), some 2, some 0])
      (by decide),
    legUnit_legUnit (f' := ![some 1, some 1, some 0])
      (f := ![some (0 : Fin 2), some 1, some 1]) (h := ![some (1 : Fin 3), some 2, some 0])
      (by decide),
    legUnit_legUnit (f' := ![none, some 1, some 0])
      (f := ![some (0 : Fin 2), none, some 1]) (h := ![some (1 : Fin 3), some 2, some 0])
      (by decide),
    legUnit_legUnit (f' := ![some 0, some 2, some 1])
      (f := ![some (1 : Fin 3), some 0, some 2]) (h := ![some (1 : Fin 3), some 2, some 0])
      (by decide),
    legUnit_legUnit (f' := ![some 1, none, some 0])
      (f := ![some (0 : Fin 2), some 1, none]) (h := ![some (1 : Fin 3), some 2, some 0])
      (by decide)] at e'
  have hid : legUnit ![some (0 : Fin 3), some 1, some 2] Φ = Φ := Units.ext <| by
    rw [coe_legUnit, show (![some 0, some 1, some 2] : Fin 3 → Option (Fin 3)) = some by decide,
      legMapSeries_some]
  rw [hid] at e'
  rw [map_mul, legUnit_legUnit (f' := ![some 1, some 1, some 0]) (by decide), h.hexagon_first]
  generalize legUnit ![some 1, some 1, some 0] R = X at e' ⊢
  generalize legUnit ![some 1, some 2, some 0] Φ = A at e' ⊢
  generalize legUnit ![some 0, some 2, some 1] Φ = B at e' ⊢
  generalize legUnit ![none, some 1, some 0] R = P at e' ⊢
  generalize legUnit ![some 1, none, some 0] R = Q at e' ⊢
  generalize legUnit ![some 0, none, some 1] R = Y
  generalize legUnit ![none, some 0, some 1] R = Z
  calc X * (A * Y * B⁻¹ * Z * Φ) = Φ⁻¹ * (Φ * X * A) * Y * B⁻¹ * Z * Φ := by group
    _ = Φ⁻¹ * (P * B * Q) * Y * B⁻¹ * Z * Φ := by rw [e']
    _ = _ := by group

/-- The double crossing of the leg `m` round the legs before it is `R₂₁ R`, the block in the first
leg. -/
theorem IsHexagonPair.crossedBlock_eq (h : IsHexagonPair R Φ) :
    ∀ m, m < n → crossedBlock Φ R n m = legUnit (blockLeg n m) (legUnit ![some 1, some 0] R * R)
  | 0, _ => by
    have hc : ∀ i : Fin 2, legUnit ![some i] R = 1 :=
      fun i ↦ Units.ext (by simpa [coe_legUnit] using h.counit_rMatrix i)
    have e : ∀ u : (PowerSeries (EnvelopingPower k g 2))ˣ, legUnit (blockLeg n 0) u =
        legUnit (fun j ↦ if (j : ℕ) = 0 then some (0 : Fin 1) else none)
          (legUnit ![some (1 : Fin 2)] u) := fun u ↦ by
      refine (legUnit_legUnit (fun j ↦ ?_) u).symm
      simp only [blockLeg, Nat.not_lt_zero, if_false]
      split_ifs <;> simp
    rw [e, map_mul, legUnit_legUnit (f' := ![some 0]) (by decide), hc, hc, one_mul, map_one]
    rfl
  | i + 1, hi => by
    have eP : ∀ (f : Fin 3 → Option (Fin 3)) (_ : ∀ j,
          (swapLeg n i hi j).bind (prefixLeg n i) = (prefixLeg n i j).bind f)
        (u : (PowerSeries (EnvelopingPower k g 3))ˣ),
        legUnit (swapLeg n i hi) (legUnit (prefixLeg n i) u) =
          legUnit (prefixLeg n i) (legUnit f u) := fun f hf u ↦ by
      rw [legUnit_legUnit hf, legUnit_legUnit fun j ↦ rfl]
    have hσ : legUnit (swapLeg n i hi) (bracketedExchange Φ R n i) =
        legUnit (prefixLeg n i)
          (Φ⁻¹ * legUnit ![none, some 1, some 0] R * legUnit ![some 0, some 2, some 1] Φ) := by
      rw [bracketedExchange, eP ![some 0, some 2, some 1] (fun j ↦ by
        simp only [swapLeg, prefixLeg, Option.bind_some, Equiv.swap_apply_def, Fin.ext_iff]
        split_ifs <;> simp_all)]
      have hid : legUnit ![some (0 : Fin 3), some 1, some 2] Φ = Φ := Units.ext <| by
        rw [coe_legUnit,
          show (![some 0, some 1, some 2] : Fin 3 → Option (Fin 3)) = some by decide,
          legMapSeries_some]
      simp only [map_mul, map_inv]
      rw [legUnit_legUnit (f' := ![some (0 : Fin 3), some 1, some 2]) (by decide), hid,
        legUnit_legUnit (f' := ![none, some (1 : Fin 2), some 0]) (by decide)]
    have hL : ∀ u : (PowerSeries (EnvelopingPower k g 2))ˣ,
        legUnit (swapLeg n i hi) (legUnit (blockLeg n i) u) =
          legUnit (prefixLeg n i) (legUnit ![some 0, none, some 1] u) := fun u ↦ by
      rw [legUnit_legUnit (f' := fun j ↦ (swapLeg n i hi j).bind (blockLeg n i)) fun _ ↦ rfl,
        legUnit_legUnit]
      intro j
      simp only [swapLeg, prefixLeg, blockLeg, Option.bind_some, Equiv.swap_apply_def,
        Fin.ext_iff]
      split_ifs <;> simp_all
    have hS : legUnit ![some 0, none, some 1] (legUnit ![some 1, some 0] R * R) =
        legUnit ![some 1, none, some 0] R * legUnit ![some 0, none, some 1] R := by
      rw [map_mul, legUnit_legUnit (f' := ![some (1 : Fin 2), none, some 0]) (by decide)]
    have hT : legUnit (blockLeg n (i + 1)) (legUnit ![some 1, some 0] R * R) =
        legUnit (prefixLeg n i)
          (legUnit ![some 0, some 0, some 1] (legUnit ![some 1, some 0] R * R)) := by
      refine (legUnit_legUnit (fun j ↦ ?_) _).symm
      simp only [prefixLeg, blockLeg]
      split_ifs <;> simp_all <;> omega
    rw [crossedBlock_succ _ _ i hi, h.crossedBlock_eq i (by omega), map_mul, hσ, hL, hS, hT,
      h.doubleBraiding, bracketedExchange]
    generalize legUnit ![none, some 1, some 0] R = P
    generalize legUnit ![some 0, some 2, some 1] Φ = B
    generalize legUnit ![some 1, none, some 0] R = Q
    generalize legUnit ![some 0, none, some 1] R = Y
    generalize legUnit ![none, some 0, some 1] R = Z
    simp only [map_mul, map_inv]
    group

end Legs

section HalfExp

variable {k : Type u} [CommRing k] [Algebra ℚ k] {g : Type u} [LieRing g] [LieAlgebra k g]
  {n : ℕ} {t : g ⊗[k] g}

omit [Algebra ℚ k] in
/-- A tensor in the two groups of `blockLeg`. -/
theorem legMap_blockLeg (m : Fin n) (s : g ⊗[k] g) :
    legMap (blockLeg n m) (placeTwo (k := k) 0 1 s) =
      ∑ a ∈ Finset.Iio m, placeTwo (k := k) a m s := by
  induction s with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb, Finset.sum_add_distrib]
  | tmul x y =>
    rw [placeTwo_tmul, map_mul, legMap_apply_leg, legMap_apply_leg,
      show Finset.univ.filter (fun j ↦ blockLeg n m j = some 0) = Finset.Iio m by
        ext j; rw [Finset.mem_filter]
        simp only [blockLeg, Finset.mem_univ, true_and, Finset.mem_Iio, Fin.lt_def]
        split_ifs <;> simp_all,
      show Finset.univ.filter (fun j ↦ blockLeg n m j = some 1) = {m} by
        ext j; rw [Finset.mem_filter]
        simp only [blockLeg, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
        split_ifs <;> simp_all; omega,
      Finset.sum_singleton, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ ↦ (placeTwo_tmul ..).symm

/-- For `R = exp (ℏt/2)` the double crossing is `exp (ℏ ∑_{a<m} t_am)`. -/
theorem IsHexagonPair.crossedBlock_val {Φ : (PowerSeries (EnvelopingPower k g 3))ˣ}
    {R : (PowerSeries (EnvelopingPower k g 2))ˣ} (h : IsHexagonPair R Φ)
    (ht : IsQuasitriangularTensor t) (hR : R.val = halfExp t) (m : Fin n) :
    (crossedBlock Φ R n m).val = BraidedPair.expOf (k := k)
      ((∑ a ∈ Finset.Iio m, placeTwo (k := k) a m t) +
        ∑ a ∈ Finset.Iio m, placeTwo (k := k) a m t) := by
  have hs : legUnit ![some 1, some 0] R = R :=
    Units.ext (by rw [coe_legUnit, hR, legMapSeries_swap_halfExp ht])
  rw [h.crossedBlock_eq m m.2, hs, map_mul, Units.val_mul, coe_legUnit, hR, legMapSeries_halfExp,
    legMap_blockLeg, ← BraidedPair.expOf_add (Commute.refl _)]

end HalfExp

section Operators

open KZ

variable {g : Type} [LieRing g] [LieAlgebra ℂ g] {V : Type u} [AddCommGroup V] [Module ℂ V]
  [LieRingModule g V] [LieModule ℂ g V] {n : ℕ}

variable (V) in
/-- A series in `n` legs as a series of operators on the tensor power. -/
def seriesAction (n : ℕ) :
    PowerSeries (EnvelopingPower ℂ g n) →+* PowerSeries (Module.End ℂ (⨂[ℂ] _ : Fin n, V)) :=
  PowerSeries.map (placeAction g V).toRingHom

/-- The action of a series on the places is taken coefficientwise. -/
theorem coeff_seriesAction (u : PowerSeries (EnvelopingPower ℂ g n)) (N : ℕ) :
    PowerSeries.coeff N (seriesAction V n u) = placeAction g V (PowerSeries.coeff N u) :=
  PowerSeries.coeff_map _ _ _

/-- The exchange of two neighbours exchanges the legs of a series. -/
theorem C_exchange_mul_seriesAction (i : Fin (n - 1)) (h : (i : ℕ) + 1 < n)
    (u : PowerSeries (EnvelopingPower ℂ g n)) :
    PowerSeries.C (exchange V i) * seriesAction V n u =
      seriesAction V n (legMapSeries (swapLeg n i h) u) * PowerSeries.C (exchange V i) :=
  PowerSeries.ext fun N => by
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_C, coeff_seriesAction, coeff_seriesAction,
      exchange_mul_placeAction _ h, coeff_legMapSeries]

/-- The exchange operators compose to the double crossing. -/
theorem doubleCrossing_exchange (Φ : (PowerSeries (EnvelopingPower ℂ g 3))ˣ)
    (R : (PowerSeries (EnvelopingPower ℂ g 2))ˣ)
    {B : ℕ → PowerSeries (Module.End ℂ (⨂[ℂ] _ : Fin n, V))}
    (hB : ∀ (i : ℕ) (h : i < n - 1),
      B i = PowerSeries.C (exchange V (⟨i, h⟩ : Fin (n - 1))) *
        seriesAction V n (bracketedExchange Φ R n i).val) :
    ∀ m, m < n → doubleCrossing B m = seriesAction V n (crossedBlock Φ R n m).val
  | 0, _ => by rw [doubleCrossing_zero, crossedBlock, Units.val_one, map_one]
  | i + 1, hi => by
    set P := PowerSeries.C (R := Module.End ℂ (⨂[ℂ] _ : Fin n, V))
      (exchange V (⟨i, by omega⟩ : Fin (n - 1))) with hP
    have hPP : P * P = 1 := by rw [hP, ← map_mul, exchange_mul_exchange, map_one]
    have hmove : ∀ u : PowerSeries (EnvelopingPower ℂ g n),
        P * seriesAction V n u = seriesAction V n (legMapSeries (swapLeg n i hi) u) * P :=
      C_exchange_mul_seriesAction (⟨i, by omega⟩ : Fin (n - 1)) hi
    rw [doubleCrossing_succ, doubleCrossing_exchange Φ R hB i (by omega), hB i (by omega), ← hP,
      crossedBlock_succ _ _ i hi, Units.val_mul, map_mul, coe_legUnit, Units.val_mul]
    calc P * seriesAction V n (bracketedExchange Φ R n i).val *
          seriesAction V n (crossedBlock Φ R n i).val *
          (P * seriesAction V n (bracketedExchange Φ R n i).val)
        = P * seriesAction V n ((bracketedExchange Φ R n i).val *
            (crossedBlock Φ R n i).val) * P * seriesAction V n (bracketedExchange Φ R n i).val := by
          rw [map_mul]; simp only [mul_assoc]
      _ = _ := by
          rw [hmove, mul_assoc (seriesAction V n _) P P, hPP, mul_one]

end Operators

end Canon.FiniteType

end
