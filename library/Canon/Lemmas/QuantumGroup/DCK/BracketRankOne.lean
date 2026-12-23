/-
The bracket of `E_i ^ l` and `F_i ^ l`.
-/
import Canon.Lemmas.QuantumGroup.DCK.RankOneFactor
import Canon.Lemmas.QuantumGroup.DeConciniKacSpecialization

/-!
# The bracket of `E_i ^ l` and `F_i ^ l`

The commutation formula for divided powers gives `E_i ^ l F_i ^ l - F_i ^ l E_i ^ l` as a sum of
terms divisible by `(v - ζ) ^ 2`, apart from `[l]_i! ∏_j [K_i; -j]`, which has a simple zero.

## Main result

* `Uq.exists_dckPoisson_E_pow_F_pow`: `{E_i ^ l, F_i ^ l} = c (K_i ^ l - K_i ^ (-l))` with
  `c ≠ 0`.
-/

noncomputable section

namespace QuantumGroup

namespace Uq

variable {I : Type*} {k : Type*} [Field k] {C : CartanDatum I} {ζ : kˣ}

/-- A sum of multiples of `v - ζ` in the form is one, with the class of the sum. -/
theorem exists_sum_eq_paramSub_smul {α : Type*} (s : Finset α)
    (f : α → Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C))
    (g : α → deConciniKacSpecialization k C ζ)
    (h : ∀ a ∈ s, ∃ z : dckLocalForm k C ζ,
      f a = paramSub ζ • (z : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) ∧
      dckLocalMk k C ζ z = g a) :
    ∃ z : dckLocalForm k C ζ,
      ∑ a ∈ s, f a = paramSub ζ • (z : Uq (RatFunc k) (genericParameter k)
        (RootDatum.rootLattice C)) ∧
      dckLocalMk k C ζ z = ∑ a ∈ s, g a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨z, hz, hz'⟩ := h a (Finset.mem_insert_self _ _)
    obtain ⟨y, hy, hy'⟩ := ih fun b hb => h b (Finset.mem_insert_of_mem hb)
    refine ⟨z + y, ?_, by rw [map_add, hz', hy', Finset.sum_insert ha]⟩
    rw [Finset.sum_insert ha, AddMemClass.coe_add, smul_add, hz, hy]

variable [CharZero k] {l : ℕ} (hl : 1 < l) (hd : ∀ i, l.Coprime (C.d i))
  (hodd : Odd l) (hζ : IsPrimitiveRoot (ζ : k) l) (hgood : IsGoodValue C ζ)
include hl hd hodd hζ hgood

/-- **The bracket of `E_i ^ l` and `F_i ^ l`.** -/
theorem exists_dckPoisson_E_pow_F_pow (i : I) :
    ∃ c : k, c ≠ 0 ∧ dckPoisson (localE C ζ i ^ l) (localF C ζ i ^ l) =
      c • (deConciniKacSpecialization.K k C ζ (Finsupp.single i (l : ℤ)) -
        deConciniKacSpecialization.K k C ζ
          (Finsupp.single i (-(l : ℤ)))) := by
  obtain ⟨s, hs, hs0⟩ := exists_qFactorial_eq_paramSub_mul hl hd hodd hζ hgood i
  refine ⟨evalAt k (ζ : k) s *
    (((ζ ^ C.d i : kˣ) : k) - ((ζ ^ C.d i : kˣ) : k)⁻¹)⁻¹ ^ l, mul_ne_zero hs0 (pow_ne_zero _
      (inv_ne_zero (by rw [← Units.val_inv_eq_inv_val]; exact hgood.sub_inv_ne_zero i))), ?_⟩
  set V : (RatFunc k)ˣ := genericParameter k ^ C.d i with hV
  set E' := E (RatFunc k) (genericParameter k) (RootDatum.rootLattice C) i with hE'
  set F' := F (RatFunc k) (genericParameter k) (RootDatum.rootLattice C) i with hF'
  set K₁ := K (RatFunc k) (genericParameter k) (RootDatum.rootLattice C) (Finsupp.single i 1)
    with hK₁
  set K₂ := K (RatFunc k) (genericParameter k) (RootDatum.rootLattice C) (Finsupp.single i (-1))
    with hK₂
  have hv : ∀ n : ℕ, n ≠ 0 → V ^ n ≠ 1 := fun n hn => by
    rw [hV, ← pow_mul]
    exact genericParameter_not_root _ (Nat.mul_ne_zero (C.d_pos i).ne' hn)
  have hroot : (RootDatum.rootLattice C).root i = Finsupp.single i 1 := rfl
  have hneg : (Finsupp.single i (-1) : I →₀ ℤ) = -Finsupp.single i 1 := Finsupp.single_neg i 1
  have hp : (RootDatum.rootLattice C).pairing i (Finsupp.single i 1) = (C.d i : ℤ) * 2 := by
    rw [← hroot, (RootDatum.rootLattice C).pairing_root, C.cartan_diag]
  have h12 : K₁ * K₂ = 1 := by
    rw [hK₁, hK₂, K_mul_K, hneg, add_neg_cancel, K_zero]
  have h21 : K₂ * K₁ = 1 := by
    rw [hK₁, hK₂, K_mul_K, hneg, neg_add_cancel, K_zero]
  have hKE : K₁ * E' = (V : RatFunc k) ^ (2 : ℤ) • (E' * K₁) := by
    rw [hK₁, hE', K_mul_E, hp, zpow_mul, zpow_natCast, ← hV, Units.val_zpow_eq_zpow_val]
  have hKF : K₁ * F' = (V : RatFunc k) ^ (-2 : ℤ) • (F' * K₁) := by
    rw [hK₁, hF', K_mul_F, hp, ← mul_neg, zpow_mul, zpow_natCast, ← hV,
      Units.val_zpow_eq_zpow_val]
  have hEF : E' * F' - F' * E' =
      ((V : RatFunc k) - (V : RatFunc k)⁻¹)⁻¹ • (K₁ - K₂) := by
    rw [hE', hF', hK₁, hK₂, hneg, ← hroot, hV, ← Units.val_inv_eq_inv_val]
    exact E_mul_F_sub i
  have hne : ∀ n : ℕ, qFactorial V n ≠ 0 := KBinomial.qFactorial_ne_zero hv
  have hterm : ∀ t ∈ Finset.range l, ∃ z : dckLocalForm k C ζ,
      (qFactorial V l * qFactorial V l) • (dividedPowerB V F' (l - (t + 1)) *
        kBinom V K₁ K₂ (2 * ((t + 1 : ℕ) : ℤ) - l - l) (t + 1) *
        dividedPowerB V E' (l - (t + 1))) =
      paramSub ζ • (z : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) ∧
      dckLocalMk k C ζ z = if t + 1 = l then evalAt k (ζ : k) s • kBracketProd (ζ ^ C.d i)
          (deConciniKacSpecialization.K k C ζ (Finsupp.single i 1))
          (deConciniKacSpecialization.K k C ζ (Finsupp.single i (-1)))
          0 l else 0 := by
    intro t ht
    obtain ⟨P, hP, hP'⟩ := exists_kBracketProd hgood i (2 * ((t + 1 : ℕ) : ℤ) - l - l) (t + 1)
    rw [← hV, ← hK₁, ← hK₂] at hP
    by_cases htl : t + 1 = l
    · refine ⟨localSMul s P, ?_, ?_⟩
      · rw [coe_localSMul, hP, ← qFactorial_smul_kBinom hv, smul_smul, smul_smul, htl,
          Nat.sub_self, dividedPower_zero, dividedPower_zero, one_mul, mul_one, ← hs]
      · rw [if_pos htl, dckLocalMk_localSMul, hP', htl,
          show (2 : ℤ) * (l : ℤ) - l - l = 0 by ring]
    · have hlt : t + 1 < l := lt_of_le_of_ne (Finset.mem_range.1 ht) htl
      obtain ⟨a, ha, ha'⟩ := exists_regularAt_qFactorial ζ (C.d i) (l - (t + 1))
      obtain ⟨b, hb, hb'⟩ := exists_regularAt_qFactorial ζ (C.d i) (t + 1)
      have hprim := IsPrimitiveRoot.coe_units_iff.1 (isPrimitiveRoot_val_pow_d hd hζ i)
      obtain ⟨a₁, ha₁, -⟩ := exists_regularAt_inv a (by
        rw [ha']; exact qFactorial_ne_zero_of_isPrimitiveRoot _ hodd hprim (by omega))
      obtain ⟨b₁, hb₁, -⟩ := exists_regularAt_inv b (by
        rw [hb']; exact qFactorial_ne_zero_of_isPrimitiveRoot _ hodd hprim hlt)
      rw [ha, ← hV] at ha₁
      rw [hb, ← hV] at hb₁
      set W := localSMul (s * s * a₁ * a₁ * b₁)
        (localF C ζ i ^ (l - (t + 1)) * P * localE C ζ i ^ (l - (t + 1))) with hW
      refine ⟨localSMul ⟨_, paramSub_mem_regularAt⟩ W, ?_, ?_⟩
      · have e1 : ((s * s * a₁ * a₁ * b₁ : regularAt k (ζ : k)) : RatFunc k) =
            (s : RatFunc k) * s * a₁ * a₁ * b₁ := rfl
        have e2 : ((localF C ζ i ^ (l - (t + 1)) * P * localE C ζ i ^ (l - (t + 1)) :
              dckLocalForm k C ζ) : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) =
            F' ^ (l - (t + 1)) * (P : Uq (RatFunc k) (genericParameter k)
              (RootDatum.rootLattice C)) * E' ^ (l - (t + 1)) := rfl
        rw [coe_localSMul, hW, coe_localSMul, e1, e2, hP, ← qFactorial_smul_kBinom hv,
          dividedPower_eq_inv_smul, dividedPower_eq_inv_smul, ha₁, hb₁, hs]
        simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
        congr 1
        have := hne (t + 1)
        field_simp
      · rw [if_neg htl]
        exact dckLocalMk_eq_zero_of_eq_smul (coe_localSMul _ W)
  obtain ⟨z, hz, hz'⟩ := exists_sum_eq_paramSub_smul _ _ _ hterm
  have hsum : E' ^ l * F' ^ l - F' ^ l * E' ^ l =
      ∑ t ∈ Finset.range l, (qFactorial V l * qFactorial V l) • (dividedPowerB V F' (l - (t + 1)) *
        kBinom V K₁ K₂ (2 * ((t + 1 : ℕ) : ℤ) - l - l) (t + 1) *
        dividedPowerB V E' (l - (t + 1))) := by
    have h := KBinomial.dividedPower_mul_dividedPower hv h12 h21 hKE hKF hEF l l
    rw [min_self, Finset.sum_range_succ'] at h
    rw [← qFactorial_smul_dividedPower V E' (hne l), ← qFactorial_smul_dividedPower V F' (hne l),
      smul_mul_smul_comm, smul_mul_smul_comm, h, ← Finset.smul_sum, smul_add, Nat.cast_zero,
      Nat.sub_zero, show kBinom V K₁ K₂ (2 * 0 - (l : ℤ) - l) 0 = 1 from rfl, mul_one,
      add_sub_cancel_right]
  have hz1 : dckPoisson (localE C ζ i ^ l) (localF C ζ i ^ l) = dckLocalMk k C ζ z := by
    refine dckPoisson_eq ?_
    rw [SubmonoidClass.coe_pow, SubmonoidClass.coe_pow, coe_localE, coe_localF, ← hE', ← hF',
      hsum, hz]
  rw [hz1, hz', Finset.sum_eq_single (l - 1) (fun b _ hb => if_neg (by omega))
    (fun h => absurd (Finset.mem_range.2 (by omega)) h), if_pos (by omega)]
  have hK := deConciniKacSpecialization.K_relations k C ζ
  rw [kBracketProd_root_of_unity _ hodd (isPrimitiveRoot_val_pow_d hd hζ i)
    (fun a : ℤ => deConciniKacSpecialization.K k C ζ (Finsupp.single i a))
    (by rw [Finsupp.single_zero]; exact hK.1)
    (fun a b => by rw [Finsupp.single_add]; exact (hK.2 _ _).symm), smul_smul]

end Uq

end QuantumGroup
