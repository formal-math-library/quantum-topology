/-
The non-split torus of `SL(2, ZMod p)` and an element of its normaliser.
-/
import Canon.Lemmas.ModularGroup.CentralCover

/-!
# The non-split torus of `SL(2, ZMod p)`

For an odd prime `p` the group `SL(2, ZMod p)` contains an element `c` of order `p + 1` and an
element `w` with `w c w⁻¹ = c⁻¹` and `w ^ 2 = c ^ ((p + 1) / 2)`
(`ModularGroup.exists_nonsplit_torus`): they generate a dicyclic group of order `2 (p + 1)`.

The field with `p ^ 2` elements acts on itself by multiplication; in a basis over `ZMod p` this
gives matrices.  A generator `g` of its group of units gives `c`, the matrix of `g ^ (p - 1)`,
and `w` is the matrix of the map `x ↦ (g ^ ((p - 1) / 2) * x) ^ p`.
-/

open Matrix MatrixGroups ModularGroup Matrix.SpecialLinearGroup

namespace ModularGroup

/-- The theorem of Cayley and Hamilton for matrices of size two. -/
theorem mul_self_eq_trace_smul_sub_det {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) :
    A * A = A.trace • A - A.det • (1 : Matrix (Fin 2) (Fin 2) R) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two, Matrix.trace_fin_two] <;> ring

/-- A matrix `W` of size two over a field with `W * W = -1` has determinant `1` as soon as
`C * W * C = W` for a matrix `C` with `C * C ≠ 1`: such a `W` is not a multiple of the identity,
so its trace vanishes. -/
theorem det_eq_one_of_mul_mul_eq {K : Type*} [Field K] {C W : Matrix (Fin 2) (Fin 2) K}
    (h1 : C * W * C = W) (h2 : W * W = -1) (h3 : C * C ≠ 1) : W.det = 1 := by
  have hch := mul_self_eq_trace_smul_sub_det W
  rw [h2] at hch
  by_cases ht : W.trace = 0
  · rw [ht, zero_smul, zero_sub] at hch
    have h00 := congrFun (congrFun hch 0) 0
    simp only [Matrix.neg_apply, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul,
      mul_one] at h00
    exact (neg_injective h00).symm
  · exfalso
    have hW : W = (W.trace)⁻¹ • ((W.det - 1) • (1 : Matrix (Fin 2) (Fin 2) K)) := by
      have h4 : W.trace • W = (W.det - 1) • (1 : Matrix (Fin 2) (Fin 2) K) := by
        rw [sub_smul, one_smul]
        rw [eq_sub_iff_add_eq] at hch
        rw [← hch]
        abel
      rw [← h4, smul_smul, inv_mul_cancel₀ ht, one_smul]
    rw [smul_smul] at hW
    generalize (W.trace)⁻¹ * (W.det - 1) = r at hW
    have hr : r ≠ 0 := by
      rintro rfl
      rw [zero_smul] at hW
      rw [hW, mul_zero] at h2
      have h00 := congrFun (congrFun h2 0) 0
      simp at h00
    rw [hW, Matrix.mul_smul, Matrix.smul_mul, mul_one] at h1
    exact h3 (smul_right_injective _ hr h1)

/-- The field with `p ^ 2` elements has an element of multiplicative order `p ^ 2 - 1`. -/
theorem exists_orderOf_galoisField (p : ℕ) [Fact p.Prime] :
    ∃ g : GaloisField p 2, orderOf g = p ^ 2 - 1 := by
  obtain ⟨u, hu⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (GaloisField p 2)ˣ)
  refine ⟨u, ?_⟩
  rw [orderOf_units, hu, Nat.card_units, GaloisField.card p 2 two_ne_zero]

/-- (SL4) The non-split torus and its normaliser: for an odd prime `p` the group
`SL(2, ZMod p)` has an element `c` of order `p + 1` and an element `w` that inverts it, with
`w ^ 2 = c ^ ((p + 1) / 2)`. -/
theorem exists_nonsplit_torus {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    ∃ c w : SL(2, ZMod p), orderOf c = p + 1 ∧ w * c * w⁻¹ = c⁻¹ ∧ w ^ 2 = c ^ ((p + 1) / 2) := by
  have hprime : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hprime.two_le
  have hodd : p % 2 = 1 := hprime.eq_two_or_odd.resolve_left hp
  obtain ⟨g, hg⟩ := exists_orderOf_galoisField p
  have hsq : p ^ 2 - 1 = (p + 1) * (p - 1) := by
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have h1 : (q + 1) ^ 2 = (q + 1 + 1) * q + 1 := by ring
    omega
  have hhalf : (p - 1) / 2 * 2 = p - 1 := by omega
  have hhalf' : (p + 1) / 2 * 2 = p + 1 := by omega
  have hcard : ∀ x : GaloisField p 2, x ^ p ^ 2 = x := by
    intro x
    have : Fintype (GaloisField p 2) := Fintype.ofFinite _
    have h := FiniteField.pow_card x
    rwa [← Nat.card_eq_fintype_card, GaloisField.card p 2 two_ne_zero] at h
  have hgpow : g ^ (p ^ 2 - 1) = 1 := hg ▸ pow_orderOf_eq_one g
  have hζ : orderOf (g ^ (p - 1)) = p + 1 := by
    rw [orderOf_pow' g (by omega), hg, hsq, Nat.gcd_mul_left_left,
      Nat.mul_div_cancel _ (by omega)]
  have hζ1 : (g ^ (p - 1)) ^ (p + 1) = 1 := hζ ▸ pow_orderOf_eq_one _
  have hζ2 : (g ^ (p - 1)) ^ ((p + 1) / 2) = -1 := by
    have h1 : ((g ^ (p - 1)) ^ ((p + 1) / 2)) ^ 2 = 1 := by rw [← pow_mul, hhalf', hζ1]
    have h2 : (g ^ (p - 1)) ^ ((p + 1) / 2) ≠ 1 :=
      pow_ne_one_of_lt_orderOf (by omega) (by rw [hζ]; omega)
    exact (mul_self_eq_one_iff.1 (by rw [← sq]; exact h1)).resolve_left h2
  have hη1 : (g ^ ((p - 1) / 2)) ^ (p + 1) = -1 := by
    rw [← hhalf', mul_comm, pow_mul, ← pow_mul g, hhalf, hζ2]
  have hpp : ∀ x : GaloisField p 2, (x ^ p) ^ p = x := fun x => by rw [← pow_mul, ← sq, hcard]
  -- the Frobenius map, linear over `ZMod p`
  let φ : GaloisField p 2 →ₗ[ZMod p] GaloisField p 2 :=
    { toFun := fun x => x ^ p
      map_add' := fun x y => add_pow_char x y p
      map_smul' := fun a x => by
        simp only [Algebra.smul_def, mul_pow, ← map_pow, ZMod.pow_card, RingHom.id_apply] }
  have hφ : ∀ x, φ x = x ^ p := fun x => rfl
  let b := Module.finBasisOfFinrankEq (ZMod p) (GaloisField p 2)
    (GaloisField.finrank p two_ne_zero)
  have hL : ∀ x : GaloisField p 2, Algebra.leftMulMatrix b x =
      LinearMap.toMatrix b b (Algebra.lmul (ZMod p) (GaloisField p 2) x) :=
    Algebra.leftMulMatrix_apply b
  have hLinj := Algebra.leftMulMatrix_injective b
  have hcomm : ∀ x : GaloisField p 2, LinearMap.toMatrix b b φ * Algebra.leftMulMatrix b x =
      Algebra.leftMulMatrix b (x ^ p) * LinearMap.toMatrix b b φ := by
    intro x
    rw [hL, hL, ← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp]
    congr 1
    ext y
    change (x * y) ^ p = x ^ p * y ^ p
    rw [mul_pow]
  have hcomm' : ∀ x : GaloisField p 2, Algebra.leftMulMatrix b x * LinearMap.toMatrix b b φ =
      LinearMap.toMatrix b b φ * Algebra.leftMulMatrix b (x ^ p) := by
    intro x
    rw [hcomm, hpp]
  have hW0 : LinearMap.toMatrix b b φ * LinearMap.toMatrix b b φ = 1 := by
    rw [← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_id b]
    congr 1
    ext y
    simp only [LinearMap.comp_apply, hφ, hpp, LinearMap.id_apply]
  have hg0 : g ≠ 0 := by
    rintro rfl
    rw [hsq, zero_pow (Nat.mul_ne_zero (by omega) (by omega))] at hgpow
    exact zero_ne_one hgpow
  have hCdet : (Algebra.leftMulMatrix b (g ^ (p - 1))).det = 1 := by
    rw [map_pow, Matrix.det_pow]
    refine ZMod.pow_card_sub_one_eq_one fun h0 => ?_
    have h1 : Algebra.leftMulMatrix b g * Algebra.leftMulMatrix b g⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hg0, map_one]
    have h2 := congrArg Matrix.det h1
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h2
    exact zero_ne_one h2
  have hCWC : Algebra.leftMulMatrix b (g ^ (p - 1)) *
      (LinearMap.toMatrix b b φ * Algebra.leftMulMatrix b (g ^ ((p - 1) / 2))) *
      Algebra.leftMulMatrix b (g ^ (p - 1)) =
      LinearMap.toMatrix b b φ * Algebra.leftMulMatrix b (g ^ ((p - 1) / 2)) := by
    rw [← mul_assoc, hcomm', mul_assoc, mul_assoc, ← map_mul, ← map_mul]
    congr 2
    rw [mul_left_comm, ← pow_succ, hζ1, mul_one]
  have hWW : LinearMap.toMatrix b b φ * Algebra.leftMulMatrix b (g ^ ((p - 1) / 2)) *
      (LinearMap.toMatrix b b φ * Algebra.leftMulMatrix b (g ^ ((p - 1) / 2))) = -1 := by
    rw [mul_assoc, ← mul_assoc (Algebra.leftMulMatrix b (g ^ ((p - 1) / 2))), hcomm', mul_assoc,
      ← mul_assoc, hW0, one_mul, ← map_mul, ← pow_succ, hη1, map_neg, map_one]
  have hCC : Algebra.leftMulMatrix b (g ^ (p - 1)) * Algebra.leftMulMatrix b (g ^ (p - 1)) ≠
      1 := by
    rw [← map_mul, ← map_one (Algebra.leftMulMatrix b), ← sq]
    exact fun h => pow_ne_one_of_lt_orderOf (two_ne_zero) (by rw [hζ]; omega) (hLinj h)
  have hWdet := det_eq_one_of_mul_mul_eq hCWC hWW hCC
  obtain ⟨c, hc⟩ : ∃ c : SL(2, ZMod p), (c : Matrix (Fin 2) (Fin 2) (ZMod p)) =
      Algebra.leftMulMatrix b (g ^ (p - 1)) := ⟨⟨_, hCdet⟩, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : SL(2, ZMod p), (w : Matrix (Fin 2) (Fin 2) (ZMod p)) =
      LinearMap.toMatrix b b φ * Algebra.leftMulMatrix b (g ^ ((p - 1) / 2)) :=
    ⟨⟨_, hWdet⟩, rfl⟩
  refine ⟨c, w, ?_, ?_, ?_⟩
  · refine (orderOf_eq_iff (by omega)).2 ⟨?_, fun m hm hm0 hcm => ?_⟩
    · have h1 : ((c ^ (p + 1) : SL(2, ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) =
          ((1 : SL(2, ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
        rw [Matrix.SpecialLinearGroup.coe_pow, Matrix.SpecialLinearGroup.coe_one, hc, ← map_pow,
          hζ1, map_one]
      exact Subtype.ext h1
    · have h1 : ((c ^ m : SL(2, ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) =
          ((1 : SL(2, ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) := by rw [hcm]
      rw [Matrix.SpecialLinearGroup.coe_pow, Matrix.SpecialLinearGroup.coe_one, hc, ← map_pow,
        ← map_one (Algebra.leftMulMatrix b)] at h1
      exact pow_ne_one_of_lt_orderOf hm0.ne' (by rw [hζ]; exact hm) (hLinj h1)
  · have h1 : c * w * c = w := by
      have h : ((c * w * c : SL(2, ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) =
          (w : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
        rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, hc, hw]
        exact hCWC
      exact Subtype.ext h
    have h2 : w * c = c⁻¹ * w := by
      rw [eq_inv_mul_iff_mul_eq, ← mul_assoc]
      exact h1
    rw [h2, mul_inv_cancel_right]
  · have h : ((w ^ 2 : SL(2, ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) =
        ((c ^ ((p + 1) / 2) : SL(2, ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
      rw [Matrix.SpecialLinearGroup.coe_pow, Matrix.SpecialLinearGroup.coe_pow, sq, hw, hWW, hc,
        ← map_pow, hζ2, map_neg, map_one]
    exact Subtype.ext h

end ModularGroup
