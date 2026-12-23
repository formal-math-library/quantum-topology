import Canon.Lemmas.Homfly.ClosureTrace
import Canon.Lemmas.LinkPoly.HomflyPolynomialLaws
import Canon.Lemmas.LinkPoly.SkeinModels
import Canon.Lemmas.Soergel.EulerMarkov
import Mathlib.RingTheory.Localization.FractionRing

/-!
# The Euler characteristic of triply graded homology and the HOMFLY-PT polynomial

The Euler characteristic `χ` of the triply graded homology of the Rouquier complex over `ℚ` of a
braid word, normalised by the number of strands and the exponent sum, is a function of the braid
of the word (`Soergel.braidEuler`).  It is constant on the classes of Markov equivalence,
satisfies the skein relation `a χ(x σᵢ y) - a⁻¹ χ(x σᵢ⁻¹ y) = (q - q⁻¹) χ(x y)` and on one strand
`(q - q⁻¹) χ = a - a⁻¹`.  In the field of fractions of the ring of Laurent series in `q` with
coefficients Laurent polynomials in `a`, the function `(q - q⁻¹) χ / (a - a⁻¹)` on braids and
the HOMFLY-PT polynomial of the closure diagram at `z = q - q⁻¹` have the three properties that
determine the normalised Ocneanu trace, so they agree
(`Soergel.eulerCharacteristic_rouquierEH_mul_eq_homflyPT`).
-/

namespace Soergel

open Braid LaurentPolynomial

/-- The Euler characteristic of triply graded homology as a function on the braids with any
number of strands: the Euler characteristic of the Rouquier complex over `ℚ` of a word of the
braid, normalised by the exponent sum of the braid. -/
noncomputable def braidEuler (x : Σ n, BraidGroup n) : LaurentSeries (LaurentPolynomial ℤ) :=
  eulerCharacteristic (rouquierEH ℚ x.1 (exists_mk_eq x.2).choose)
    (Multiplicative.toAdd (BraidGroup.exponentSum x.1 x.2))

/-- The value at the braid of a word is the normalised Euler characteristic of the word. -/
theorem braidEuler_mk {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    braidEuler ⟨n, BraidGroup.mk n (FreeGroup.mk w)⟩ =
      eulerCharacteristic (rouquierEH ℚ n w)
        (Multiplicative.toAdd (BraidGroup.exponentSum n (BraidGroup.mk n (FreeGroup.mk w)))) :=
  eulerCharacteristic_eq_of_htpyEquiv (rouquierEH_htpyEquiv_of_mk_eq ℚ n _ w
    (exists_mk_eq (BraidGroup.mk n (FreeGroup.mk w))).choose_spec) _

/-- Markov equivalent braids have the same normalised Euler characteristic. -/
theorem braidEuler_eq_of_markovEquiv {x y : Σ n, BraidGroup n} (h : MarkovEquiv x y) :
    braidEuler x = braidEuler y := by
  obtain ⟨n, β⟩ := x
  obtain ⟨n', β'⟩ := y
  have hx := (exists_mk_eq β).choose_spec
  have hy := (exists_mk_eq β').choose_spec
  have h' : MarkovEquiv ⟨n, BraidGroup.mk n (FreeGroup.mk (exists_mk_eq β).choose)⟩
      ⟨n', BraidGroup.mk n' (FreeGroup.mk (exists_mk_eq β').choose)⟩ := by
    rw [hx, hy]
    exact h
  have e := eulerCharacteristic_rouquierEH_eq_of_markovEquiv (k := ℚ) _ _ h'
  rw [hx, hy] at e
  exact e

/-- The skein relation of the braid group for the normalised Euler characteristic:
`a χ(x σᵢ y) - a⁻¹ χ(x σᵢ⁻¹ y) = (q - q⁻¹) χ(x y)`. -/
theorem braidEuler_skein (n : ℕ) (x y : BraidGroup n) (i : Fin (n - 1)) :
    HahnSeries.C (T 1) * braidEuler ⟨n, x * BraidGroup.σ i * y⟩ -
        HahnSeries.C (T (-1)) * braidEuler ⟨n, x * (BraidGroup.σ i)⁻¹ * y⟩ =
      (HahnSeries.single 1 (1 : LaurentPolynomial ℤ) - HahnSeries.single (-1) 1) *
        braidEuler ⟨n, x * y⟩ := by
  obtain ⟨wx, rfl⟩ := exists_mk_eq x
  obtain ⟨wy, rfl⟩ := exists_mk_eq y
  have e1 : BraidGroup.mk n (FreeGroup.mk wx) * BraidGroup.σ i *
      BraidGroup.mk n (FreeGroup.mk wy) =
      BraidGroup.mk n (FreeGroup.mk (wx ++ (i, true) :: wy)) := by
    rw [← List.singleton_append, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, map_mul, map_mul,
      mul_assoc]
    rfl
  have e2 : BraidGroup.mk n (FreeGroup.mk wx) * (BraidGroup.σ i)⁻¹ *
      BraidGroup.mk n (FreeGroup.mk wy) =
      BraidGroup.mk n (FreeGroup.mk (wx ++ (i, false) :: wy)) := by
    rw [← List.singleton_append, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, map_mul, map_mul,
      mul_assoc]
    have f : FreeGroup.mk [(i, false)] = (FreeGroup.of i)⁻¹ := rfl
    rw [f, map_inv]
    rfl
  have e3 : BraidGroup.mk n (FreeGroup.mk wx) * BraidGroup.mk n (FreeGroup.mk wy) =
      BraidGroup.mk n (FreeGroup.mk (wx ++ wy)) := by
    rw [← FreeGroup.mul_mk, map_mul]
  rw [e1, e2, e3, braidEuler_mk, braidEuler_mk, braidEuler_mk]
  exact eulerCharacteristic_rouquierEH_skein wx wy i

/-- At the braid on one strand the normalised Euler characteristic `χ` satisfies
`(q - q⁻¹) χ = a - a⁻¹`. -/
theorem braidEuler_one :
    (HahnSeries.single 1 (1 : LaurentPolynomial ℤ) - HahnSeries.single (-1) 1) *
        braidEuler ⟨1, 1⟩ = HahnSeries.C (T 1 - T (-1)) := by
  have hw : ∀ w : List (Fin (1 - 1) × Bool), w = [] := fun w => by
    cases w with
    | nil => rfl
    | cons a _ => exact a.1.elim0
  have e : braidEuler ⟨1, 1⟩ = eulerCharacteristic (regular ℚ 1) 0 := by
    unfold braidEuler
    rw [hw (exists_mk_eq (1 : BraidGroup 1)).choose, map_one, toAdd_one]
    rfl
  rw [e, HahnSeries.C_apply]
  exact eulerCharacteristic_regular_one

/-- **The Euler characteristic of triply graded homology is the HOMFLY-PT polynomial.** Let `w`
be a braid word on `n ≥ 1` strands and `χ` the Euler characteristic of the triply graded homology
of its Rouquier complex over `ℚ`, normalised by `n` and the exponent sum of `w`.  Then
`(q - q⁻¹) χ = (a - a⁻¹) P(a, q - q⁻¹)` in the ring of Laurent series in `q` with coefficients
Laurent polynomials in `a`, where `P(a, z)` is the HOMFLY-PT polynomial of the closure diagram of
`w`.  The unit `u` of the ring of Laurent series is `q - q⁻¹`. -/
theorem eulerCharacteristic_rouquierEH_mul_eq_homflyPT {n : ℕ} (hn : 1 ≤ n)
    (w : List (Fin (n - 1) × Bool)) (u : (LaurentSeries (LaurentPolynomial ℤ))ˣ)
    (hu : (u : LaurentSeries (LaurentPolynomial ℤ)) =
      HahnSeries.single 1 1 - HahnSeries.single (-1) 1) :
    (u : LaurentSeries (LaurentPolynomial ℤ)) *
        eulerCharacteristic (rouquierEH ℚ n w)
          (Multiplicative.toAdd (BraidGroup.exponentSum n (BraidGroup.mk n (FreeGroup.mk w)))) =
      HahnSeries.C (T 1 - T (-1)) *
        LaurentPolynomial.eval₂ HahnSeries.C u
          (LinkPoly.homflyPT (closureDiagram w) (closureOrientation w)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  -- the field of fractions of the ring of Laurent series, and the substitution `z = q - q⁻¹`
  let ι : LaurentSeries (LaurentPolynomial ℤ) →+*
      FractionRing (LaurentSeries (LaurentPolynomial ℤ)) := algebraMap _ _
  have hι : Function.Injective ι := IsFractionRing.injective _ _
  let Φ : LaurentPolynomial (LaurentPolynomial ℤ) →+* LaurentSeries (LaurentPolynomial ℤ) :=
    LaurentPolynomial.eval₂ HahnSeries.C u
  -- the HOMFLY-PT relations of the polynomial, carried to the field
  let a₀ : (LaurentPolynomial (LaurentPolynomial ℤ))ˣ :=
    Units.map (C : LaurentPolynomial ℤ →+* LaurentPolynomial (LaurentPolynomial ℤ)).toMonoidHom
      (isUnit_T 1).unit
  have ha₀ : (a₀ : LaurentPolynomial (LaurentPolynomial ℤ)) = C (T 1) := rfl
  have hH := ((LinkPoly.isHomflyPT_homflyPT ha₀).map Φ).map ι
  set A : (FractionRing (LaurentSeries (LaurentPolynomial ℤ)))ˣ :=
    Units.map (ι : LaurentSeries (LaurentPolynomial ℤ) →* _)
      (Units.map (Φ : LaurentPolynomial (LaurentPolynomial ℤ) →* _) a₀) with hA
  have hAval : (A : FractionRing (LaurentSeries (LaurentPolynomial ℤ))) =
      ι (HahnSeries.C (T 1)) := by
    rw [hA, Units.coe_map, Units.coe_map, ha₀]
    exact congrArg ι (eval₂_C _ _ _)
  have hz : ι (Φ (T 1)) = ι u := by
    have h := eval₂_T (HahnSeries.C : LaurentPolynomial ℤ →+* _) u 1
    rw [zpow_one] at h
    exact congrArg ι h
  have hTT : HahnSeries.C (T (1 : ℤ) : LaurentPolynomial ℤ) * HahnSeries.C (T (-1)) =
      (1 : LaurentSeries (LaurentPolynomial ℤ)) := by
    rw [← map_mul, ← T_add]
    simp
  have hAinv : ((A⁻¹ : (FractionRing (LaurentSeries (LaurentPolynomial ℤ)))ˣ) :
      FractionRing (LaurentSeries (LaurentPolynomial ℤ))) = ι (HahnSeries.C (T (-1))) := by
    rw [Units.val_inv_eq_inv_val, hAval]
    apply inv_eq_of_mul_eq_one_right
    rw [← map_mul, hTT, map_one]
  have hF : LinkPoly.IsHomflyPT (A⁻¹)⁻¹ (ι u)
      (fun X => ι (Φ (LinkPoly.homflyPT X.1 X.2))) := by
    rw [inv_inv, ← hz]
    exact hH
  -- `q - q⁻¹`, `1 - a⁻²` and `a - a⁻¹` are not zero
  have hu0 : ι u ≠ 0 := by
    rw [Ne, map_eq_zero_iff ι hι]
    exact u.ne_zero
  have hTne : ∀ j : ℤ, j ≠ 0 → (T j : LaurentPolynomial ℤ) ≠ 1 := by
    intro j hj h
    rw [← T_zero] at h
    have h' := congrArg LaurentPolynomial.degree h
    rw [degree_T, degree_T] at h'
    exact hj (WithBot.coe_injective h')
  have hv2 : ((A⁻¹ : (FractionRing (LaurentSeries (LaurentPolynomial ℤ)))ˣ) :
      FractionRing (LaurentSeries (LaurentPolynomial ℤ))) ^ 2 ≠ 1 := by
    rw [hAinv, ← map_pow, ← map_pow, T_pow, ← map_one ι, Ne, hι.eq_iff, ← map_one HahnSeries.C,
      HahnSeries.C_injective.eq_iff]
    exact hTne _ (by norm_num)
  have hd : ι (HahnSeries.C (T 1 - T (-1))) ≠ 0 := by
    rw [Ne, map_eq_zero_iff ι hι]
    apply HahnSeries.C_ne_zero
    intro h
    have h2 : (T 2 : LaurentPolynomial ℤ) = 1 := by
      have h3 : (T (1 : ℤ) : LaurentPolynomial ℤ) * T 1 = T (-1) * T 1 := by
        rw [sub_eq_zero.mp h]
      rw [← T_add, ← T_add] at h3
      simpa using h3
    exact hTne 2 (by norm_num) h2
  -- the function `(q - q⁻¹) χ / (a - a⁻¹)` on braids has the properties of the polynomial
  set c : FractionRing (LaurentSeries (LaurentPolynomial ℤ)) :=
    ι u / ι (HahnSeries.C (T 1 - T (-1))) with hc
  have key := LinkPoly.IsHomflyPT.apply_closureDiagram_eq_of_skein_of_markovEquiv hF hu0 hv2
    (P := fun x => c * ι (braidEuler x))
    (fun x y h => by rw [braidEuler_eq_of_markovEquiv h])
    (fun n x y i => ?_) ?_ m w
  · rw [braidEuler_mk] at key
    apply hι
    rw [map_mul, map_mul]
    change ι u * ι (eulerCharacteristic (rouquierEH ℚ (m + 1) w) _) =
      ι (HahnSeries.C (T 1 - T (-1))) *
        ι (Φ (LinkPoly.homflyPT (closureDiagram w) (closureOrientation w)))
    rw [key, hc]
    field_simp
  · have h := congrArg ι (braidEuler_skein n x y i)
    rw [← hu, map_sub, map_mul, map_mul, map_mul] at h
    rw [hAinv, ← hAinv, Units.val_inv_eq_inv_val, inv_inv, hAval]
    rw [Units.val_inv_eq_inv_val, hAval] at hAinv
    rw [hAinv]
    linear_combination c * h
  · have h := congrArg ι braidEuler_one
    rw [← hu, map_mul] at h
    change c * ι (braidEuler ⟨1, 1⟩) = 1
    rw [hc, div_mul_eq_mul_div, h, div_self hd]

end Soergel
