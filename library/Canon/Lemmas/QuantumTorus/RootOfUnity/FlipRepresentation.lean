/-
Transport of representations of quantum tori along diagonal exchanges at a root of unity.
-/
import Canon.Lemmas.QuantumTorus.Presentation
import Canon.Lemmas.QuantumTorus.RootOfUnity.FlipPower
import Canon.Lemmas.RingTheory.CentralFractionEval

/-!
# Transport of representations along a diagonal exchange

Let a representation `ρ` have enough central denominators. A map `φ` of fraction algebras whose
images of the generators of a quantum torus have invertible values along `ρ` gives exactly one
representation `ρ'` of that quantum torus with `ρ' = ρ ∘ φ` in the sense of values.

The images of a diagonal exchange are `B X`, `B⁻¹ X`, `U X`, `X` and `U⁻¹`. If
`ρ U ^ N = u` and `ρ X ^ N = x` are scalars and `1 + u ≠ 0`, each of them has an invertible
value, whose `N`-th power is given by the coordinate change at `q = 1` (Bonahon–Liu, Lemmas 27
and 29).

## Main results

* `Skein.QuantumTorus.existsUnique_algHom_takesValue`: the transported representation.
* `Skein.QuantumTorus.exists_takesValue_flipProduct_mul`: the value of `B X`.
* `Skein.QuantumTorus.exists_takesValue_inv_flipProduct_mul`: the value of `B⁻¹ X`.
-/

open CentralFractionEval

namespace Skein

namespace QuantumTorus

section Transport

variable {k : Type*} [CommRing k] {A K B K' : Type*} [Ring A] [Algebra k A] [DivisionRing K]
  [Algebra k K] [Ring B] [Nontrivial B] [Algebra k B] [DivisionRing K'] [Algebra k K']
  {j : A →ₐ[k] K} {ρ : A →ₐ[k] B} {q : kˣ}

/-- An element that takes an invertible value is not zero. -/
theorem ne_zero_of_takesValue_isUnit (hj : Function.Injective j) {x : K} {M : B}
    (hx : TakesValue j ρ x M) (hM : IsUnit M) : x ≠ 0 := by
  rintro rfl
  exact hM.ne_zero (hx.unique hj (by simpa using takesValue_self j ρ 0))

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ω : (ι → ℤ) →+ (ι → ℤ) →+ ℤ}
  {j' : QuantumTorus k q ω →ₐ[k] K'}

/-- A representation that gives the values at the generators gives them everywhere. -/
theorem takesValue_map_of_forall_single (hj : Function.Injective j)
    (h : HasCentralDenominators ρ) (φ : K' →ₐ[k] K) (ρ' : QuantumTorus k q ω →ₐ[k] B)
    (hρ' : ∀ i, TakesValue j ρ (φ (j' (e q ω (Pi.single i 1)))) (ρ' (e q ω (Pi.single i 1))))
    (a : QuantumTorus k q ω) : TakesValue j ρ (φ (j' a)) (ρ' a) := by
  have hneg : ∀ l : ι → ℤ, TakesValue j ρ (φ (j' (e q ω l))) (ρ' (e q ω l)) →
      TakesValue j ρ (φ (j' (e q ω (-l)))) (ρ' (e q ω (-l))) := by
    intro l hl
    obtain ⟨u, hu⟩ := (isUnit_e (q := q) (ω := ω) l).map ρ'
    have hne := ne_zero_of_takesValue_isUnit hj hl (hu ▸ u.isUnit)
    have h1 := (hl.inv hj h (N := (↑u⁻¹ : B)) (by rw [← hu, u.mul_inv])
      (by rw [← hu, u.inv_mul])).smul (((q ^ ω (-l) l : kˣ) : k))
    have hK : φ (j' (e q ω (-l))) =
        ((q ^ ω (-l) l : kˣ) : k) • (φ (j' (e q ω l)))⁻¹ := by
      rw [← mul_inv_cancel_right₀ hne (φ (j' (e q ω (-l)))), ← map_mul, ← map_mul, e_neg_mul_e,
        map_smul, map_smul, map_one, map_one, smul_mul_assoc, one_mul]
      simp
    have hB : ρ' (e q ω (-l)) = ((q ^ ω (-l) l : kˣ) : k) • (↑u⁻¹ : B) := by
      rw [← Units.mul_inv_cancel_right (ρ' (e q ω (-l))) u, hu, ← map_mul, e_neg_mul_e,
        map_smul, map_one, smul_mul_assoc, one_mul]
      simp
    rwa [hK, hB]
  have hadd : ∀ l m : ι → ℤ, TakesValue j ρ (φ (j' (e q ω l))) (ρ' (e q ω l)) →
      TakesValue j ρ (φ (j' (e q ω m))) (ρ' (e q ω m)) →
      TakesValue j ρ (φ (j' (e q ω (l + m)))) (ρ' (e q ω (l + m))) := by
    intro l m hl hm
    have h1 : e q ω (l + m) = (((q ^ ω l m)⁻¹ : kˣ) : k) • (e q ω l * e q ω m) := by
      rw [e_mul_e, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
    simp only [h1, map_smul, map_mul]
    exact (hl.mul hm).smul _
  refine takesValue_map_of_mem_adjoin φ (s := Set.range (e q ω)) ?_ ?_
  · rintro _ ⟨l, rfl⟩
    have hmem : l ∈ AddSubgroup.closure (Set.range fun i : ι => (Pi.single i 1 : ι → ℤ)) := by
      rw [← Finset.univ_sum_single l]
      refine sum_mem fun i _ => ?_
      rw [show (Pi.single i (l i) : ι → ℤ) = l i • Pi.single i 1 by
        rw [← Pi.single_smul, smul_eq_mul, mul_one]]
      exact zsmul_mem (AddSubgroup.subset_closure (Set.mem_range_self i)) _
    refine AddSubgroup.closure_induction
      (p := fun l _ => TakesValue j ρ (φ (j' (e q ω l))) (ρ' (e q ω l))) ?_ ?_
      (fun l m _ _ => hadd l m) (fun l _ => hneg l) hmem
    · rintro _ ⟨i, rfl⟩
      exact hρ' i
    · simpa [e_zero] using takesValue_one j ρ
  · have hx : a ∈ Submodule.span k (Set.range (e q ω : (ι → ℤ) → QuantumTorus k q ω)) := by
      rw [span_e]
      trivial
    exact Algebra.span_le_adjoin k _ hx

/-- **Transport of a representation** along a map of fraction algebras: if the images of the
generators of a quantum torus have invertible values, there is exactly one representation of the
quantum torus whose values at all elements are those of their images. -/
theorem existsUnique_algHom_takesValue (hω : ∀ a b, ω b a = -ω a b)
    (hj : Function.Injective j) (h : HasCentralDenominators ρ) (φ : K' →ₐ[k] K) (M : ι → Bˣ)
    (hM : ∀ i, TakesValue j ρ (φ (j' (e q ω (Pi.single i 1)))) (M i : B)) :
    ∃! ρ' : QuantumTorus k q ω →ₐ[k] B, ∀ a, TakesValue j ρ (φ (j' a)) (ρ' a) := by
  obtain ⟨ρ', hρ'⟩ := exists_algHom_single q ω hω M fun i l => by
    refine ((hM i).mul (hM l)).unique hj ?_
    have hrel : e q ω (Pi.single i 1) * e q ω (Pi.single l 1) =
        ((q ^ (2 * ω (Pi.single i 1) (Pi.single l 1)) : kˣ) : k) •
          (e q ω (Pi.single l 1) * e q ω (Pi.single i 1)) := by
      rw [e_mul_e, e_mul_e, add_comm (Pi.single l 1), smul_smul, ← Units.val_mul, ← zpow_add,
        hω]
      congr 3
      omega
    rw [← map_mul, ← map_mul, hrel]
    simpa using ((hM l).mul (hM i)).smul _
  refine ⟨ρ', fun a => takesValue_map_of_forall_single hj h φ ρ' (fun i => ?_) a,
    fun σ hσ => algHom_ext_single q ω fun i => ?_⟩
  · rw [hρ']
    exact hM i
  · rw [hρ']
    exact (hσ _).unique hj (hM i)

end Transport

section Values

variable {k : Type*} [Field k] {A K B : Type*} [Ring A] [Algebra k A] [DivisionRing K]
  [Algebra k K] [Ring B] [Nontrivial B] [Algebra k B] {j : A →ₐ[k] K} {ρ : A →ₐ[k] B} {q : k}
  {N : ℕ} (hq : IsPrimitiveRoot (q ^ 2) N) (hqN : q ^ N = 1) (hN : Odd N)

omit [Nontrivial B] in
/-- An element some positive power of which is a non-zero scalar is invertible. -/
theorem isUnit_of_pow_eq_smul_one {M : B} {n : ℕ} (hn : n ≠ 0) {c : k} (hc : c ≠ 0)
    (h : M ^ n = c • 1) : IsUnit M := by
  refine (isUnit_pow_iff hn).1 ?_
  rw [h, ← Algebra.algebraMap_eq_smul_one]
  exact (isUnit_iff_ne_zero.2 hc).map _

include hq hqN hN

omit [Nontrivial B] in
/-- The value `ρ B` of a product of flip factors is invertible when `1 + u` is not zero. -/
theorem isUnit_map_flipProduct {a : A} {u : k} (hau : ρ a ^ N = u • 1) (hu : 1 + u ≠ 0)
    (s : ℕ) : IsUnit (ρ ((List.range s).map fun l => 1 + q ^ (2 * l + 1) • a).prod) := by
  rw [map_list_prod, List.map_map,
    show (ρ ∘ fun l => 1 + q ^ (2 * l + 1) • a) = fun l => 1 + q ^ (2 * l + 1) • ρ a from
      funext fun l => by simp]
  refine isUnit_flipProduct hq hqN hN ?_ s
  rw [hau, ← one_smul k (1 : B), smul_smul, mul_one, ← add_smul,
    ← Algebra.algebraMap_eq_smul_one]
  exact (isUnit_iff_ne_zero.2 hu).map _

omit [Nontrivial B] in
/-- The image `B X` of a diagonal exchange takes an invertible value, with `N`-th power
`(1 + u) ^ s x`. -/
theorem exists_takesValue_flipProduct_mul {a b : A} {s : ℕ}
    (hab : b * a = q ^ (2 * s) • (a * b)) {u x : k} (hau : ρ a ^ N = u • 1)
    (hbx : ρ b ^ N = x • 1) (hu : 1 + u ≠ 0) (hx : x ≠ 0) :
    ∃ M : Bˣ, TakesValue j ρ
        (((List.range s).map fun l => 1 + q ^ (2 * l + 1) • j a).prod * j b) (M : B) ∧
      (M : B) ^ N = ((1 + u) ^ s * x) • 1 := by
  have hpow : (((List.range s).map fun l => 1 + q ^ (2 * l + 1) • ρ a).prod * ρ b) ^ N =
      ((1 + u) ^ s * x) • (1 : B) := by
    rw [flipProduct_mul_pow_card hq hqN hN (by rw [← map_mul, ← map_mul, hab, map_smul]), hau,
      hbx, show (1 + u • (1 : B)) = (1 + u) • 1 by rw [add_smul, one_smul], smul_pow, one_pow,
      smul_mul_assoc, one_mul, smul_smul]
  have hunit : IsUnit (((List.range s).map fun l => 1 + q ^ (2 * l + 1) • ρ a).prod * ρ b) :=
    isUnit_of_pow_eq_smul_one hN.pos.ne' (mul_ne_zero (pow_ne_zero _ hu) hx) hpow
  refine ⟨hunit.unit, ?_, hpow⟩
  have h := takesValue_self j ρ (((List.range s).map fun l => 1 + q ^ (2 * l + 1) • a).prod * b)
  simpa [map_list_prod, List.map_map, Function.comp_def] using h

/-- The image `B⁻¹ X` of a diagonal exchange takes an invertible value, with `N`-th power
`(1 + u) ^ (-s) x`. -/
theorem exists_takesValue_inv_flipProduct_mul (hj : Function.Injective j)
    (h : HasCentralDenominators ρ) {a b : A} {s : ℕ}
    (hab : b * a = q ^ (2 * s) • (a * b)) {u x : k} (hau : ρ a ^ N = u • 1)
    (hbx : ρ b ^ N = x • 1) (hu : 1 + u ≠ 0) (hx : x ≠ 0) :
    ∃ M : Bˣ, TakesValue j ρ
        ((((List.range s).map fun l => 1 + q ^ (2 * l + 1) • j a).prod)⁻¹ * j b) (M : B) ∧
      (M : B) ^ N = (((1 + u) ^ s)⁻¹ * x) • 1 := by
  obtain ⟨P, hP⟩ := isUnit_map_flipProduct (ρ := ρ) hq hqN hN hau hu s
  have hPB : ((List.range s).map fun l => 1 + q ^ (2 * l + 1) • ρ a).prod = (P : B) := by
    simp [hP, map_list_prod, List.map_map, Function.comp_def]
  have hpow : ((↑P⁻¹ : B) * ρ b) ^ N = (((1 + u) ^ s)⁻¹ * x) • (1 : B) := by
    have h1 := inverse_flipProduct_mul_pow_card hq hqN hN (U := ρ a) (X := ρ b)
      (P := (↑P⁻¹ : B)) (s := s) (by rw [← map_mul, ← map_mul, hab, map_smul])
      (by rw [hPB, P.mul_inv])
    rw [hau, hbx, show (1 + u • (1 : B)) = (1 + u) • 1 by rw [add_smul, one_smul], smul_pow,
      one_pow, smul_mul_assoc, one_mul] at h1
    rw [mul_smul, ← h1, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ hu), one_smul]
  have hunit : IsUnit ((↑P⁻¹ : B) * ρ b) :=
    isUnit_of_pow_eq_smul_one hN.pos.ne'
      (mul_ne_zero (inv_ne_zero (pow_ne_zero _ hu)) hx) hpow
  refine ⟨hunit.unit, ?_, hpow⟩
  have h2 := ((takesValue_self j ρ ((List.range s).map fun l => 1 + q ^ (2 * l + 1) • a).prod).inv
    hj h (N := (↑P⁻¹ : B)) (by rw [← hP, P.mul_inv]) (by rw [← hP, P.inv_mul])).mul
    (takesValue_self j ρ b)
  simpa [map_list_prod, List.map_map, Function.comp_def] using h2

omit hq hqN [Nontrivial B] in
/-- The image `U X` of a diagonal exchange, for commuting `U` and `X`, takes an invertible
value, with `N`-th power `u x`. -/
theorem exists_takesValue_mul {a b : A} (hab : Commute a b) {u x : k} (hau : ρ a ^ N = u • 1)
    (hbx : ρ b ^ N = x • 1) (hu : u ≠ 0) (hx : x ≠ 0) :
    ∃ M : Bˣ, TakesValue j ρ (j a * j b) (M : B) ∧ (M : B) ^ N = (u * x) • 1 := by
  have hpow : (ρ a * ρ b) ^ N = (u * x) • (1 : B) := by
    rw [(hab.map ρ).mul_pow, hau, hbx, mul_smul_comm, mul_one, smul_smul, mul_comm]
  exact ⟨(isUnit_of_pow_eq_smul_one hN.pos.ne' (mul_ne_zero hu hx) hpow).unit,
    (takesValue_self j ρ a).mul (takesValue_self j ρ b), hpow⟩

omit hq hqN [Nontrivial B] in
/-- A generator takes an invertible value. -/
theorem exists_takesValue_self {b : A} {x : k} (hbx : ρ b ^ N = x • 1) (hx : x ≠ 0) :
    ∃ M : Bˣ, TakesValue j ρ (j b) (M : B) ∧ (M : B) ^ N = x • 1 :=
  ⟨(isUnit_of_pow_eq_smul_one hN.pos.ne' hx hbx).unit, takesValue_self j ρ b, hbx⟩

omit hq hqN in
/-- The inverse of a generator takes an invertible value, with `N`-th power `x⁻¹`. -/
theorem exists_takesValue_inv (hj : Function.Injective j) (h : HasCentralDenominators ρ)
    {b : A} {x : k} (hbx : ρ b ^ N = x • 1) (hx : x ≠ 0) :
    ∃ M : Bˣ, TakesValue j ρ (j b)⁻¹ (M : B) ∧ (M : B) ^ N = x⁻¹ • 1 := by
  obtain ⟨P, hP⟩ := isUnit_of_pow_eq_smul_one hN.pos.ne' hx hbx
  refine ⟨P⁻¹, (takesValue_self j ρ b).inv hj h (by rw [← hP, P.mul_inv])
    (by rw [← hP, P.inv_mul]), ?_⟩
  have h1 : (↑P⁻¹ : B) ^ N * (P : B) ^ N = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul, inv_pow,
      inv_mul_cancel, Units.val_one]
  rw [hP, hbx, mul_smul_comm, mul_one] at h1
  rw [← h1, smul_smul, inv_mul_cancel₀ hx, one_smul]

end Values

end QuantumTorus

end Skein
