import Canon.Lemmas.FurtherTheory.KRSSEuler.SkeinUnique
import Canon.Lemmas.Soergel.EulerHomfly

/-!
# The Euler characteristic of triply graded homology over any field

Over every field the Euler characteristic of the triply graded homology of a braid word is the
HOMFLY-PT polynomial of its closure: it satisfies the same skein relation and the same stabilisation
rules as over the rational numbers.

## Main results

* `WebsterWilliamson.eulerCharacteristic_rouquierEH_mul_eq_homflyPT`.
-/

open Braid LaurentPolynomial Soergel

noncomputable section

namespace WebsterWilliamson

/-- A function on braids that is constant on the classes of Markov equivalence, satisfies a skein
relation with weights and is zero on one strand, is zero. -/
theorem eq_zero_of_skein_of_markovEquiv {R : Type*} [CommRing R] [IsDomain R] {a : Rˣ} {z : R}
    (hz : z ≠ 0) {D : (Σ n, BraidGroup n) → R} (hM : ∀ x y, MarkovEquiv x y → D x = D y)
    (hS : ∀ (n : ℕ) (x y : BraidGroup n) (i : Fin (n - 1)),
      a * D ⟨n, x * BraidGroup.σ i * y⟩ - ↑a⁻¹ * D ⟨n, x * (BraidGroup.σ i)⁻¹ * y⟩ =
        z * D ⟨n, x * y⟩) (h₁ : D ⟨1, 1⟩ = 0) {n : ℕ} (hn : 1 ≤ n) (β : BraidGroup n) :
    D ⟨n, β⟩ = 0 := by
  let ι : R →+* FractionRing R := algebraMap _ _
  have hι : Function.Injective ι := IsFractionRing.injective _ _
  let e {N : ℕ} (β : BraidGroup N) : ℤ := Multiplicative.toAdd (BraidGroup.exponentSum N β)
  have hσ {N : ℕ} (x y : BraidGroup N) (i : Fin (N - 1)) :
      e (x * BraidGroup.σ i * y) = e (x * y) + 1 := by
    simp [e]
    ring
  have hσ' {N : ℕ} (x y : BraidGroup N) (i : Fin (N - 1)) :
      e (x * (BraidGroup.σ i)⁻¹ * y) = e (x * y) - 1 := by
    simp [e]
    ring
  have he {N : ℕ} (x : BraidGroup N) : e (BraidGroup.inclSucc N x) = e x :=
    congrArg Multiplicative.toAdd (BraidGroup.exponentSum_inclSucc N x)
  have hc {N : ℕ} (x y g : BraidGroup N) : MarkovEquiv ⟨N, x * g * y⟩ ⟨N, y * x * g⟩ :=
    mul_assoc y x g ▸ .of_move (.mul_comm _ _)
  have key := FurtherTheory.KRSSEuler.eq_zero_of_skein_markov (z := ι z) (c := ι a) (c' := ι ↑a⁻¹)
    ((map_ne_zero_iff ι hι).2 hz) le_rfl (fun N β ↦ ι (↑(a ^ e β) * D ⟨N, β⟩)) ?_ ?_ ?_ ?_ n hn β
  · exact (mul_eq_zero.1 ((map_eq_zero_iff ι hι).1 key)).resolve_left (Units.ne_zero _)
  · intro N _ x y i
    rw [← map_sub, ← map_mul, hσ, hσ', zpow_add_one, zpow_sub_one, Units.val_mul, Units.val_mul]
    congr 1
    linear_combination (a ^ e (x * y) : Rˣ) * hS N x y i
  · intro m _ x y
    rw [← map_mul, hσ, zpow_add_one, Units.val_mul, ← map_mul, he, hM _ _ (hc _ _ _), ← map_mul,
      ← hM _ _ (MarkovEquiv.stab _), hM _ _ (.of_move (.mul_comm y x))]
    congr 1
    ring
  · intro m _ x y
    rw [← map_mul, hσ', zpow_sub_one, Units.val_mul, ← map_mul, he, hM _ _ (hc _ _ _), ← map_mul,
      ← hM _ _ (MarkovEquiv.stab_inv _), hM _ _ (.of_move (.mul_comm y x))]
    congr 1
    ring
  · intro y
    rw [(BraidGroup.subsingleton_of_le_one le_rfl).elim y 1, h₁, mul_zero, map_zero]

variable (K : Type) [Field K]

/-- The Euler characteristic of the triply graded homology over a field, as a function on braids. -/
def fieldEuler (x : Σ n, BraidGroup n) : LaurentSeries (LaurentPolynomial ℤ) :=
  eulerCharacteristic (rouquierEH K x.1 (exists_mk_eq x.2).choose)
    (Multiplicative.toAdd (BraidGroup.exponentSum x.1 x.2))

theorem fieldEuler_eq {x : Σ n, BraidGroup n} {n : ℕ} {w : List (Fin (n - 1) × Bool)}
    (h : MarkovEquiv x ⟨n, BraidGroup.mk n (FreeGroup.mk w)⟩) :
    fieldEuler K x = eulerCharacteristic (rouquierEH K n w)
      (Multiplicative.toAdd (BraidGroup.exponentSum n (BraidGroup.mk n (FreeGroup.mk w)))) := by
  have hx := (exists_mk_eq x.2).choose_spec
  have e := eulerCharacteristic_rouquierEH_eq_of_markovEquiv (k := K) (exists_mk_eq x.2).choose w
    (by rw [hx]; exact h)
  rwa [hx] at e

theorem fieldEuler_eq_of_markovEquiv {x y : Σ n, BraidGroup n} (h : MarkovEquiv x y) :
    fieldEuler K x = fieldEuler K y := by
  obtain ⟨n, y⟩ := y
  obtain ⟨w, rfl⟩ := exists_mk_eq y
  rw [fieldEuler_eq K h, fieldEuler_eq K (Relation.EqvGen.refl _)]

theorem fieldEuler_skein (n : ℕ) (x y : BraidGroup n) (i : Fin (n - 1)) :
    HahnSeries.C (T 1) * fieldEuler K ⟨n, x * BraidGroup.σ i * y⟩ -
        HahnSeries.C (T (-1)) * fieldEuler K ⟨n, x * (BraidGroup.σ i)⁻¹ * y⟩ =
      (HahnSeries.single 1 (1 : LaurentPolynomial ℤ) - HahnSeries.single (-1) 1) *
        fieldEuler K ⟨n, x * y⟩ := by
  obtain ⟨w, rfl⟩ := exists_mk_eq x
  obtain ⟨v, rfl⟩ := exists_mk_eq y
  have h {β : BraidGroup n} {u : List (Fin (n - 1) × Bool)}
      (hu : β = BraidGroup.mk n (FreeGroup.mk u)) := fieldEuler_eq K (x := ⟨n, β⟩) (w := u)
    (hu ▸ Relation.EqvGen.refl _)
  have e (b : Bool) : BraidGroup.mk n (FreeGroup.mk w) * BraidGroup.mk n (FreeGroup.mk [(i, b)]) *
      BraidGroup.mk n (FreeGroup.mk v) = BraidGroup.mk n (FreeGroup.mk (w ++ (i, b) :: v)) := by
    rw [← map_mul, ← map_mul, FreeGroup.mul_mk, FreeGroup.mul_mk, List.append_assoc]
    rfl
  have e' : BraidGroup.mk n (FreeGroup.mk w) * BraidGroup.mk n (FreeGroup.mk v) =
      BraidGroup.mk n (FreeGroup.mk (w ++ v)) := by
    rw [← map_mul, FreeGroup.mul_mk]
  have key := eulerCharacteristic_rouquierEH_skein (K := K) w v i
  rw [← h (e true), ← h (e false), ← h e'] at key
  exact key

theorem fieldEuler_one (n : ℕ) : fieldEuler K ⟨n, 1⟩ = braidEuler ⟨n, 1⟩ := by
  have h (K : Type) [Field K] :
      fieldEuler K ⟨n, 1⟩ = eulerCharacteristic (regular K n) 0 := by
    refine (fieldEuler_eq K (n := n) (w := []) ?_).trans ?_
    · exact Relation.EqvGen.refl _
    · exact congrArg (eulerCharacteristic (regular K n)) (BraidGroup.toAdd_exponentSum_mk [])
  refine (h K).trans (.trans ?_ (h ℚ).symm)
  have h' : eulerCoeff (regular K n) 0 = eulerCoeff (regular ℚ n) 0 := by
    funext m
    simp only [eulerCoeff, finrank_tripleHomology_regular]
  exact open Classical in congrArg (fun f : ℤ → LaurentPolynomial ℤ ↦
    if h : BddBelow (Function.support f) then HahnSeries.ofSuppBddBelow f h else 0) h'

/-- **The Euler characteristic of a braid** does not depend on the field. -/
theorem fieldEuler_eq_braidEuler (x : Σ n, BraidGroup n) : fieldEuler K x = braidEuler x := by
  obtain ⟨n, β⟩ := x
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [(BraidGroup.subsingleton_of_le_one zero_le_one).elim β 1, fieldEuler_one]
  have hT (i : ℤ) : HahnSeries.C (T i) * HahnSeries.C (T (-i)) =
      (1 : LaurentSeries (LaurentPolynomial ℤ)) := by
    rw [← map_mul, ← T_add, add_neg_cancel, T_zero, map_one]
  refine sub_eq_zero.1 (eq_zero_of_skein_of_markovEquiv (a := ⟨_, _, hT 1, hT (-1)⟩)
    (z := HahnSeries.single 1 1 - HahnSeries.single (-1) 1)
    (D := fun x ↦ fieldEuler K x - braidEuler x) ?_
    (fun x y h ↦ by rw [fieldEuler_eq_of_markovEquiv K h, braidEuler_eq_of_markovEquiv h])
    (fun n x y i ↦ by linear_combination fieldEuler_skein K n x y i - braidEuler_skein n x y i)
    (sub_eq_zero.2 (fieldEuler_one K 1)) hn β)
  exact fun h ↦ by simpa using congrArg (fun χ ↦ HahnSeries.coeff χ 1) h

/-- **The Euler characteristic of triply graded homology** over any field is the HOMFLY-PT
polynomial of the closure. -/
theorem eulerCharacteristic_rouquierEH_mul_eq_homflyPT {n : ℕ} (hn : 1 ≤ n)
    (w : List (Fin (n - 1) × Bool)) (u : (LaurentSeries (LaurentPolynomial ℤ))ˣ)
    (hu : (u : LaurentSeries (LaurentPolynomial ℤ)) =
      HahnSeries.single 1 1 - HahnSeries.single (-1) 1) :
    (u : LaurentSeries (LaurentPolynomial ℤ)) *
        eulerCharacteristic (rouquierEH K n w)
          (Multiplicative.toAdd (BraidGroup.exponentSum n (BraidGroup.mk n (FreeGroup.mk w)))) =
      HahnSeries.C (T 1 - T (-1)) *
        LaurentPolynomial.eval₂ HahnSeries.C u
          (LinkPoly.homflyPT (closureDiagram w) (closureOrientation w)) := by
  rw [← Soergel.eulerCharacteristic_rouquierEH_mul_eq_homflyPT hn w u hu, ← braidEuler_mk,
    ← fieldEuler_eq_braidEuler K, fieldEuler_eq K (.refl _)]

variable {K}

/-- The coefficients of the Euler characteristic. -/
theorem coeff_eulerCharacteristic_rouquierEH {n : ℕ} (w : List (Fin (n - 1) × Bool)) (e m : ℤ) :
    (eulerCharacteristic (rouquierEH K n w) e).coeff m = eulerCoeff (rouquierEH K n w) e m := by
  have h := rouquierEH_htpyEquiv_rouquierModel (k := K) w
  rw [eulerCharacteristic_eq_of_htpyEquiv h, coeff_eulerCharacteristic _ w.length _ _ fun p b hp ↦
    (pieceBound_rouquierModel w).eq_bot p b (.inl hp)]
  refine (congrFun (eulerCoeff_eq_of_finrank_eq _ _ e e 0 0 0 (fun i p b ↦ ?_) (by simp) (by simp)
    (by simp)) m).symm
  rw [add_zero, add_zero, add_zero]
  exact (BimoduleComplex.tripleHomology_equiv_of_homotopyEquivalent h.homotopyEquivalent i p
    b).some.finrank_eq

end WebsterWilliamson
