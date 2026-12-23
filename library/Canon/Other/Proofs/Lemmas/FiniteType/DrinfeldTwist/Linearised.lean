import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldQuantization.InvariantTwist
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldQuantization.Obstruction
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldTwist.Gauge
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldTwist.Primitive

/-!
# The linearised hexagons of two gauged pairs

Two pairs of an associator and an R-matrix satisfy the pentagon and both hexagons and agree below
degree `n`. If their R-matrices differ symmetrically in degree `n`, the linearised hexagons and
their cyclic images force that difference to be primitive in each leg, so to be a tensor in
`g ⊗ g`; if it vanishes, the associators differ by a solution of the linearised relations.

## Main definitions

* `Canon.FiniteType.IsHexagonPair`: the relations of a pair for the cocommutative coproduct.

## Main statements

* `IsHexagonPair.exists_eq_placeTwo`, `IsHexagonPair.linearRelations`
-/

open scoped TensorProduct

noncomputable section

namespace Canon.FiniteType

open EnvelopingPower

variable {k : Type*} [CommRing k] {g : Type*} [LieRing g] [LieAlgebra k g]

/-- An associator and an R-matrix for the cocommutative coproduct: invariant, starting with one,
normalised, with the pentagon and both hexagons. -/
structure IsHexagonPair (R : (PowerSeries (EnvelopingPower k g 2))ˣ)
    (Φ : (PowerSeries (EnvelopingPower k g 3))ˣ) : Prop extends
    AssociatorRelations R.val Φ.val where
  invariant_rMatrix : IsInvariantSeries R.val
  coeff_zero_rMatrix : PowerSeries.coeff 0 R.val = 1
  counit_rMatrix (i : Fin 2) : legMapSeries ![some i] R.val = 1
  hexagon_first : legUnit ![some 0, some 0, some 1] R =
    legUnit ![some 1, some 2, some 0] Φ * legUnit ![some 0, none, some 1] R *
      (legUnit ![some 0, some 2, some 1] Φ)⁻¹ * legUnit ![none, some 0, some 1] R * Φ

/-- The gauged pair is a hexagon pair. -/
theorem IsTrivialisedHopf.isHexagonPair {F R : (PowerSeries (EnvelopingPower k g 2))ˣ}
    (h : IsTrivialisedHopf F R) : IsHexagonPair (gaugedRMatrix F R) (gaugedAssociator F) where
  invariant := h.invariant_associator
  coeff_zero := h.coeff_zero_associator
  counit i := by simpa [coe_legUnit] using congrArg Units.val (h.counit_associator i)
  pentagon := by simpa [coe_legUnit] using congrArg Units.val h.pentagon
  hexagon := by simpa [coe_legUnit] using congrArg Units.val h.hexagonSecond
  invariant_rMatrix := h.invariant_rMatrix
  coeff_zero_rMatrix := h.coeff_zero_gaugedRMatrix
  counit_rMatrix i := by simpa [coe_legUnit] using congrArg Units.val (h.counit_gaugedRMatrix i)
  hexagon_first := h.hexagonFirst

variable {R R' : (PowerSeries (EnvelopingPower k g 2))ˣ}
  {Φ Φ' : (PowerSeries (EnvelopingPower k g 3))ˣ} {n : ℕ}

/-- The linearised second hexagon. -/
theorem IsHexagonPair.coeff_hexagonSecond_sub (h : IsHexagonPair R Φ) (h' : IsHexagonPair R' Φ')
    (hn : n ≠ 0) (hR : AgreeBelow n R'.val R.val) (hΦ : AgreeBelow n Φ'.val Φ.val) :
    let φ := PowerSeries.coeff n Φ'.val - PowerSeries.coeff n Φ.val
    let D := PowerSeries.coeff n R'.val - PowerSeries.coeff n R.val
    legMap ![some 2, some 0, some 1] φ + legMap ![some 0, some 1, some 1] D + φ =
      legMap ![some 0, none, some 1] D + legMap ![some 1, some 0, some 2] φ +
        legMap ![some 0, some 1, none] D := by
  intro φ D
  have e := congrArg₂ (fun u v ↦ PowerSeries.coeff n u - PowerSeries.coeff n v)
    h'.hexagon h.hexagon
  have mΦ : ∀ f : Fin 3 → Option (Fin 3),
      AgreeBelow n (legMapSeries f Φ'.val) (legMapSeries f Φ.val) := fun f ↦ hΦ.map _
  have mR : ∀ f : Fin 3 → Option (Fin 2),
      AgreeBelow n (legMapSeries f R'.val) (legMapSeries f R.val) := fun f ↦ hR.map _
  have zΦ : ∀ f : Fin 3 → Option (Fin 3), PowerSeries.coeff 0 (legMapSeries f Φ.val) = 1 :=
    fun f ↦ coeff_zero_legMapSeries f h.coeff_zero
  have zR : ∀ f : Fin 3 → Option (Fin 2), PowerSeries.coeff 0 (legMapSeries f R.val) = 1 :=
    fun f ↦ coeff_zero_legMapSeries f h.coeff_zero_rMatrix
  simp only [AgreeBelow.coeff_mul_sub hn ((mΦ _).mul (mR _)) hΦ
      (coeff_zero_mul_eq_one (zΦ _) (zR _)) h.coeff_zero,
    AgreeBelow.coeff_mul_sub hn (mΦ _) (mR _) (zΦ _) (zR _),
    AgreeBelow.coeff_mul_sub hn ((mR _).mul (mΦ _)) (mR _)
      (coeff_zero_mul_eq_one (zR _) (zΦ _)) (zR _),
    AgreeBelow.coeff_mul_sub hn (mR _) (mΦ _) (zR _) (zΦ _), coeff_legMapSeries, ← map_sub] at e
  exact e

/-- The linearised first hexagon. -/
theorem IsHexagonPair.coeff_hexagonFirst_sub (h : IsHexagonPair R Φ) (h' : IsHexagonPair R' Φ')
    (hn : n ≠ 0) (hR : AgreeBelow n R'.val R.val) (hΦ : AgreeBelow n Φ'.val Φ.val) :
    let φ := PowerSeries.coeff n Φ'.val - PowerSeries.coeff n Φ.val
    let D := PowerSeries.coeff n R'.val - PowerSeries.coeff n R.val
    legMap ![some 0, some 0, some 1] D =
      legMap ![some 1, some 2, some 0] φ + legMap ![some 0, none, some 1] D -
        legMap ![some 0, some 2, some 1] φ + legMap ![none, some 0, some 1] D + φ := by
  intro φ D
  have e := congrArg₂
    (fun u v ↦ PowerSeries.coeff n (Units.val u) - PowerSeries.coeff n (Units.val v))
    h'.hexagon_first h.hexagon_first
  have mΦ : ∀ f : Fin 3 → Option (Fin 3),
      AgreeBelow n (legMapSeries f Φ'.val) (legMapSeries f Φ.val) := fun f ↦ hΦ.map _
  have mi : ∀ f : Fin 3 → Option (Fin 3),
      AgreeBelow n (legMapSeries f Φ'⁻¹.val) (legMapSeries f Φ⁻¹.val) :=
    fun f ↦ hΦ.units_inv.map _
  have mR : ∀ f : Fin 3 → Option (Fin 2),
      AgreeBelow n (legMapSeries f R'.val) (legMapSeries f R.val) := fun f ↦ hR.map _
  have zΦ : ∀ f : Fin 3 → Option (Fin 3), PowerSeries.coeff 0 (legMapSeries f Φ.val) = 1 :=
    fun f ↦ coeff_zero_legMapSeries f h.coeff_zero
  have zi : ∀ f : Fin 3 → Option (Fin 3), PowerSeries.coeff 0 (legMapSeries f Φ⁻¹.val) = 1 :=
    fun f ↦ coeff_zero_legMapSeries f (AgreeBelow.coeff_zero_units_inv h.coeff_zero)
  have zR : ∀ f : Fin 3 → Option (Fin 2), PowerSeries.coeff 0 (legMapSeries f R.val) = 1 :=
    fun f ↦ coeff_zero_legMapSeries f h.coeff_zero_rMatrix
  simp only [Units.val_mul, ← map_inv, coe_legUnit,
    AgreeBelow.coeff_mul_sub hn ((((mΦ _).mul (mR _)).mul (mi _)).mul (mR _)) hΦ
      (coeff_zero_mul_eq_one (coeff_zero_mul_eq_one (coeff_zero_mul_eq_one (zΦ _) (zR _)) (zi _))
        (zR _)) h.coeff_zero,
    AgreeBelow.coeff_mul_sub hn (((mΦ _).mul (mR _)).mul (mi _)) (mR _)
      (coeff_zero_mul_eq_one (coeff_zero_mul_eq_one (zΦ _) (zR _)) (zi _)) (zR _),
    AgreeBelow.coeff_mul_sub hn ((mΦ _).mul (mR _)) (mi _)
      (coeff_zero_mul_eq_one (zΦ _) (zR _)) (zi _),
    AgreeBelow.coeff_mul_sub hn (mΦ _) (mR _) (zΦ _) (zR _), coeff_legMapSeries, ← map_sub,
    AgreeBelow.coeff_units_inv_sub hn hΦ h.coeff_zero, map_neg] at e
  simpa only [φ, D, map_sub, ← sub_eq_add_neg] using e

/-- A symmetric difference of R-matrices in the first differing degree is primitive in each leg:
the linearised hexagons make the failure `C` of that equal to its cyclic image and to the
negative of it. -/
theorem IsHexagonPair.primitive [Algebra ℚ k] (h : IsHexagonPair R Φ) (h' : IsHexagonPair R' Φ')
    (hn : n ≠ 0) (hR : AgreeBelow n R'.val R.val) (hΦ : AgreeBelow n Φ'.val Φ.val)
    (hsym : legMap ![some 1, some 0] (PowerSeries.coeff n R'.val - PowerSeries.coeff n R.val) =
      PowerSeries.coeff n R'.val - PowerSeries.coeff n R.val) :
    let D := PowerSeries.coeff n R'.val - PowerSeries.coeff n R.val
    legMap ![some 0, some 0, some 1] D =
        legMap ![some 0, none, some 1] D + legMap ![none, some 0, some 1] D ∧
      legMap ![some 0, some 1, some 1] D =
        legMap ![some 0, none, some 1] D + legMap ![some 0, some 1, none] D := by
  intro D
  let φ := PowerSeries.coeff n Φ'.val - PowerSeries.coeff n Φ.val
  let C := legMap ![some 0, some 0, some 1] D -
    (legMap ![some 0, none, some 1] D + legMap ![none, some 0, some 1] D)
  let C' := legMap ![some 0, some 1, some 1] D -
    (legMap ![some 0, none, some 1] D + legMap ![some 0, some 1, none] D)
  have e₁ : C = legMap ![some 1, some 2, some 0] φ - legMap ![some 0, some 2, some 1] φ + φ := by
    simp only [C, φ, D, h.coeff_hexagonFirst_sub h' hn hR hΦ]
    abel
  have e₂ : C' = legMap ![some 1, some 0, some 2] φ - legMap ![some 2, some 0, some 1] φ - φ := by
    have e := h.coeff_hexagonSecond_sub h' hn hR hΦ
    simp only [C', φ, D] at e ⊢
    linear_combination (norm := abel) e
  have hs : ∀ f : Fin 3 → Option (Fin 2), legMap f D =
      legMap (fun j ↦ (f j).bind ![some (1 : Fin 2), some 0]) D := fun f ↦ by
    conv_lhs => rw [← show legMap ![some 1, some 0] D = D from hsym, legMap_legMap]
  have e₃ : legMap ![some 2, some 0, some 1] C = C' := by
    simp only [C, C', map_sub, map_add, legMap_legMap]
    rw [hs (fun j ↦
        (![some (2 : Fin 3), some 0, some 1] j).bind ![some (0 : Fin 2), some 0, some 1]),
      hs (fun j ↦ (![some (2 : Fin 3), some 0, some 1] j).bind ![some (0 : Fin 2), none, some 1]),
      hs (fun j ↦ (![some (2 : Fin 3), some 0, some 1] j).bind ![none, some (0 : Fin 2), some 1]),
      add_comm (legMap ![some (0 : Fin 2), none, some 1] D)]
    congr 2
  have e₄ : legMap ![some 2, some 0, some 1] C = -C' := by
    rw [e₁, e₂, map_add, map_sub, legMap_legMap, legMap_legMap,
      show (fun j ↦
          (![some (2 : Fin 3), some 0, some 1] j).bind ![some (1 : Fin 3), some 2, some 0]) =
        (some : Fin 3 → _) by decide, legMap_some_apply,
      show (fun j ↦
          (![some (2 : Fin 3), some 0, some 1] j).bind ![some (0 : Fin 3), some 2, some 1]) =
        ![some 1, some 0, some 2] by decide]
    abel
  have hC' : C' = 0 := by
    have h2 : (2 : k) • C' = 0 := by rw [two_smul]; nth_rw 2 [← e₃]; rw [e₄, add_neg_cancel]
    obtain ⟨u, hu⟩ : IsUnit (2 : k) := by
      simpa only [map_ofNat] using (IsUnit.mk0 (2 : ℚ) two_ne_zero).map (algebraMap ℚ k)
    rw [← hu] at h2
    simpa [smul_smul] using congrArg (fun x ↦ (u⁻¹ : kˣ).val • x) h2
  have hC : C = 0 := by
    have := congrArg (legMap ![some (1 : Fin 3), some 2, some 0]) e₃
    rwa [legMap_legMap, show (fun j ↦ (![some (1 : Fin 3), some 2, some 0] j).bind
      ![some (2 : Fin 3), some 0, some 1]) = (some : Fin 3 → _) by decide, legMap_some_apply, hC',
      map_zero] at this
  exact ⟨sub_eq_zero.1 hC, sub_eq_zero.1 hC'⟩

/-- A symmetric difference of R-matrices in the first differing degree is a tensor in `g ⊗ g`. -/
theorem IsHexagonPair.exists_eq_placeTwo [Algebra ℚ k] (h : IsHexagonPair R Φ)
    (h' : IsHexagonPair R' Φ') (hn : n ≠ 0) (hR : AgreeBelow n R'.val R.val)
    (hΦ : AgreeBelow n Φ'.val Φ.val)
    (hsym : legMap ![some 1, some 0] (PowerSeries.coeff n R'.val - PowerSeries.coeff n R.val) =
      PowerSeries.coeff n R'.val - PowerSeries.coeff n R.val) :
    ∃ s, placeTwo 0 1 s = PowerSeries.coeff n R'.val - PowerSeries.coeff n R.val := by
  have hc : ∀ i : Fin 2, legMap ![some i]
      (PowerSeries.coeff n R'.val - PowerSeries.coeff n R.val) = 0 := fun i ↦ by
    rw [map_sub, ← coeff_legMapSeries, ← coeff_legMapSeries, h.counit_rMatrix, h'.counit_rMatrix,
      sub_self]
  exact EnvelopingPower.exists_eq_placeTwo (hc 1) (hc 0) (h.primitive h' hn hR hΦ hsym).1
    (h.primitive h' hn hR hΦ hsym).2

/-- Associators with R-matrices agreeing up to degree `n` differ there by a solution of the
linearised relations. -/
theorem IsHexagonPair.linearRelations (h : IsHexagonPair R Φ) (h' : IsHexagonPair R' Φ')
    (hn : n ≠ 0) (hR : AgreeBelow (n + 1) R'.val R.val) (hΦ : AgreeBelow n Φ'.val Φ.val) :
    LinearRelations (PowerSeries.coeff n Φ'.val - PowerSeries.coeff n Φ.val) where
  invariant x := (h'.invariant n x).sub_right (h.invariant n x)
  counit i := by
    rw [map_sub, ← coeff_legMapSeries, ← coeff_legMapSeries, h.counit, h'.counit, sub_self]
  pentagon := coeff_pentagon_sub hn hΦ h.coeff_zero h.pentagon h'.pentagon
  hexagon := by
    have e := h.coeff_hexagonSecond_sub h' hn (fun i hi ↦ hR i (hi.trans (Nat.lt_succ_self n))) hΦ
    simpa [sub_eq_zero.2 (hR n (Nat.lt_succ_self n))] using e

end Canon.FiniteType

end
