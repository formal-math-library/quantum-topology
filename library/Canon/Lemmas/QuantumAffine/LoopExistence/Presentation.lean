import Canon.Lemmas.QuantumAffine.LoopExistence.Basic
import Canon.Lemmas.QuantumAffine.WeightStrings
import Canon.Lemmas.QuantumGroup.GTL.LogCoeff
import Canon.Lemmas.QuantumGroup.GTL.Serre
import Canon.Lemmas.QuantumGroup.GTL.SymmetricSerre
import Canon.Lemmas.QuantumGroup.QuantumAffine.ExpCoeff
import Mathlib.RingTheory.Adjoin.Basic

/-!
# From the loop relations to an action of the quantum affine algebra

In a finite-dimensional algebra the logarithms of the Cartan series shift the currents as the
`h_{i,r}` do, and the quantum `sl₂` triples of degree zero give the Serre relations, which the
shifts spread to all modes.  So a family with the loop relations is the image of the quantum
affine algebra at central charge one.

## Main statements

* `QuantumGroup.QuantumAffine.LoopRelations.exists_cartanMode`.
* `QuantumGroup.QuantumAffine.LoopRelations.exists_algHom`.
-/

open Finset

namespace QuantumGroup.QuantumAffine.LoopRelations

variable {I : Type} {A : Type*} [Ring A] [Algebra ℂ A] {C : CartanDatum I} {q : ℂˣ}
  {k : I → Aˣ} {x : ℤˣ → I → ℤ → A} {φ : ℤˣ → I → ℤ → A} (h : LoopRelations C q k x φ)
include h

/-- A series expands the exchange of its coefficients with a current, in the direction of the
series. -/
theorem exchange_mode (u s : ℤˣ) (i j : I) (n : ℕ) (l : ℤ) :
    φ u i ((u : ℤ) * ((n + 1 : ℕ) : ℤ)) * x s j ((u : ℤ) * l) -
        ((qPow C q i ^ ((u : ℤ) * ((s : ℤ) * C.cartan i j)) : ℂˣ) : ℂ) •
          (φ u i ((u : ℤ) * n) * x s j ((u : ℤ) * (l + 1))) =
      ((qPow C q i ^ ((u : ℤ) * ((s : ℤ) * C.cartan i j)) : ℂˣ) : ℂ) •
          (x s j ((u : ℤ) * l) * φ u i ((u : ℤ) * ((n + 1 : ℕ) : ℤ))) -
        x s j ((u : ℤ) * (l + 1)) * φ u i ((u : ℤ) * n) := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simpa only [Units.val_one, one_mul, Nat.cast_succ] using h.exchange 1 s i j n l
  · have e := h.exchange (-1) s i j (-(n : ℤ) - 1) (-l - 1)
    simp only [sub_add_cancel] at e
    simp only [Units.val_neg, Units.val_one, neg_one_mul, Nat.cast_succ, neg_add, ← sub_eq_add_neg,
      zpow_neg, Units.val_inv_eq_inv_val]
    set V := ((qPow C q i ^ ((s : ℤ) * C.cartan i j) : ℂˣ) : ℂ)
    have hV : V ≠ 0 := Units.ne_zero _
    have e' := congrArg (V⁻¹ • ·) e
    simp only [smul_sub, smul_smul, inv_mul_cancel₀ hV, one_smul] at e'
    linear_combination (norm := module) -e'

/-- **The Cartan generators**: the logarithms of the series. -/
theorem exists_cartanMode (hq : ∀ i, ¬ IsOfFinOrder (qPow C q i)) :
    ∃ H : I → ℤ → A, (∀ i j r t, Commute (H i r) (H j t)) ∧
      (∀ i j r, Commute (k i : A) (H j r)) ∧
      (∀ (u : ℤˣ) i (n : ℕ), φ u i ((u : ℤ) * n) = ((k i ^ (u : ℤ) : Aˣ) : A) *
        expCoeff (fun m : ℕ => if m = 0 then 0 else
          (((u : ℤ) : ℂ) * ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ))) • H i ((u : ℤ) * m)) n) ∧
      ∀ (s : ℤˣ) (i j : I) (r : ℤ), r ≠ 0 → ∀ l, ⁅H i r, x s j l⁆ =
        (((s : ℤ) : ℂ) * (r : ℂ)⁻¹ * qInt (qPow C q i) (r * C.cartan i j)) • x s j (r + l) := by
  set R := Algebra.adjoin ℂ (Set.range fun p : ℤˣ × I × ℤ => φ p.1 p.2.1 p.2.2)
  have hmem : ∀ u i n, φ u i n ∈ R := fun u i n => Algebra.subset_adjoin ⟨(u, i, n), rfl⟩
  have hk : ∀ (i : I) (u : ℤˣ), ((k i ^ (u : ℤ) : Aˣ) : A) ∈ R := fun i u =>
    h.φ_zero u i ▸ hmem u i 0
  have hcomm : ∀ a b : R, (a : A) * b = b * a := fun a b =>
    (Algebra.commute_of_mem_adjoin_of_forall_mem_commute b.2 fun _ hy => by
      obtain ⟨⟨u, i, n⟩, rfl⟩ := hy
      refine (Algebra.commute_of_mem_adjoin_of_forall_mem_commute a.2 ?_).symm
      rintro _ ⟨⟨u', j, m⟩, rfl⟩
      exact h.φ_comm _ _ _ _ _ _).eq
  let _ : CommRing R := { (inferInstance : Ring R) with
    mul_comm := fun a b => Subtype.ext (hcomm a b) }
  set T : ℤˣ → I → ℕ → R := fun u i m =>
    ⟨((k i ^ (-(u : ℤ)) : Aˣ) : A), by
      rw [← Units.val_neg]; exact hk i (-u)⟩ * ⟨φ u i ((u : ℤ) * m), hmem _ _ _⟩
  have hT0 : ∀ u i, T u i 0 = 1 := fun u i => Subtype.ext <| by
    simp only [T, Nat.cast_zero, mul_zero, MulMemClass.coe_mul, h.φ_zero, OneMemClass.coe_one,
      ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one]
  have hkT : ∀ (u : ℤˣ) i m, ((k i ^ (u : ℤ) : Aˣ) : A) * (T u i m : A) = φ u i ((u : ℤ) * m) :=
    fun u i m => by
      simp only [T, MulMemClass.coe_mul, ← mul_assoc, ← Units.val_mul, ← zpow_add, add_neg_cancel,
        zpow_zero, Units.val_one, one_mul]
  set L : ℤˣ → I → ℕ → A := fun u i n => (GTL.logCoeff (T u i) n : R)
  set sgn : ℤ → ℤˣ := fun r => if 0 < r then 1 else -1
  set H : I → ℤ → A := fun i r => ((((sgn r : ℤˣ) : ℤ) : ℂ) *
    ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ)))⁻¹ • L (sgn r) i r.natAbs
  have hw : ∀ (u : ℤˣ) i, ((u : ℤ) : ℂ) * ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ)) ≠ 0 :=
    fun u i => mul_ne_zero (Int.cast_ne_zero.2 u.ne_zero) <| by
      rw [Units.val_inv_eq_inv_val]
      exact _root_.QuantumAffine.sub_inv_ne_zero_of_not_isOfFinOrder (hq i)
  have hH : ∀ i r, H i r ∈ R := fun i r => R.smul_mem (SetLike.coe_mem _) _
  have hkey : ∀ (u : ℤˣ) (m : ℕ), m ≠ 0 →
      sgn ((u : ℤ) * m) = u ∧ ((u : ℤ) * m).natAbs = m := fun u m hm => by
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp [sgn, Nat.pos_of_ne_zero hm]
  refine ⟨H, fun i j r t => hcomm ⟨_, hH i r⟩ ⟨_, hH j t⟩,
    fun i j r => hcomm ⟨_, by simpa using hk i 1⟩ ⟨_, hH j r⟩, fun u i n => ?_,
    fun s i j r hr l => ?_⟩
  · rw [← hkT u i n, ← GTL.expCoeff_logCoeff (hT0 u i) n, ← R.val_apply, map_expCoeff]
    congr 2
    funext m
    rcases eq_or_ne m 0 with rfl | hm
    · simp [GTL.logCoeff]
    · obtain ⟨h1, h2⟩ := hkey u m hm
      simp only [H, L, if_neg hm, h1, h2, smul_smul, mul_inv_cancel₀ (hw u i), one_smul]
      rfl
  obtain ⟨u, n, hn, rfl⟩ : ∃ (u : ℤˣ) (n : ℕ), n ≠ 0 ∧ r = (u : ℤ) * n :=
    ⟨sgn r, r.natAbs, Int.natAbs_ne_zero.2 hr, by
      rcases lt_or_gt_of_ne hr with hlt | hgt
      · simp [sgn, hlt.not_gt, abs_of_neg hlt]
      · simp [sgn, hgt, abs_of_pos hgt]⟩
  set Q := qPow C q i ^ ((u : ℤ) * ((s : ℤ) * C.cartan i j)) with hQ
  have h0 : ∀ m : ℤ, φ u i ((u : ℤ) * ((0 : ℕ) : ℤ)) * x s j ((u : ℤ) * m) =
      (Q : ℂ) • (x s j ((u : ℤ) * m) * φ u i ((u : ℤ) * ((0 : ℕ) : ℤ))) := fun m => by
    rw [Nat.cast_zero, mul_zero, h.φ_zero]
    rw [units_zpow_mul (h.k_x s i j ((u : ℤ) * m)) (u : ℤ), hQ, ← zpow_mul,
      mul_comm ((s : ℤ) * C.cartan i j)]
  have hrec : ∀ m : ℕ, (m : ℂ) • φ u i ((u : ℤ) * m) =
      ∑ p ∈ range (m + 1), (p : ℂ) • (L u i p * φ u i ((u : ℤ) * ((m - p : ℕ) : ℤ))) := fun m => by
    have e : (m : ℂ) • (T u i m : A) =
        ∑ p ∈ range (m + 1), (p : ℂ) • (L u i p * (T u i (m - p) : A)) := by
      simpa using congrArg R.val (GTL.logCoeff_spec (hT0 u i) m)
    rw [← hkT u i m, ← mul_smul_comm, e, mul_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [← hkT u i (m - p), mul_smul_comm, ← mul_assoc, ← mul_assoc,
      hcomm ⟨_, hk i u⟩ (GTL.logCoeff (T u i) p)]
  have key := GTL.commutator_of_exchange (S := fun m => φ u i ((u : ℤ) * m))
    (L := L u i) (X := fun m => x s j ((u : ℤ) * m)) (Q := (Q : ℂ)) Q.ne_zero h0
    (fun m p => h.exchange_mode u s i j m p) hrec
    (by simp only [Nat.cast_zero, mul_zero, h.φ_zero]; exact Units.isUnit _)
    n ((u : ℤ) * l)
  have hu2 : (u : ℤ) * (u : ℤ) = 1 := by rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  simp only [mul_add, ← mul_assoc, hu2, one_mul] at key
  obtain ⟨h1, h2⟩ := hkey u n hn
  simp only [H, h1, h2, Ring.lie_def, smul_mul_assoc, mul_smul_comm, ← smul_sub]
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
  rw [← inv_smul_smul₀ hn0 (L u i n * x s j l - x s j l * L u i n), key, smul_smul, smul_smul,
    add_comm l]
  congr 1
  have hq2 : (Q : ℂ) ^ n - ((Q : ℂ) ^ n)⁻¹ = ((s : ℤ) : ℂ) *
      (((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ)) *
        qInt (qPow C q i) ((u : ℤ) * n * C.cartan i j)) := by
    rw [sub_inv_mul_qInt, ← zpow_natCast, ← Units.val_zpow_eq_zpow_val,
      ← Units.val_inv_eq_inv_val, hQ, ← zpow_mul, ← zpow_neg,
      show (u : ℤ) * ((s : ℤ) * C.cartan i j) * (n : ℤ) =
        (s : ℤ) * ((u : ℤ) * n * C.cartan i j) by ring]
    rcases Int.units_eq_one_or s with rfl | rfl <;> simp
  rw [hq2]
  have := right_ne_zero_of_mul (hw u i)
  generalize (qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ) = δ at this ⊢
  push_cast
  rcases Int.units_eq_one_or u with e | e <;> simp [e] <;> field_simp

/-- **A family with the loop relations comes from the quantum affine algebra.** -/
theorem exists_algHom [FiniteDimensional ℂ A] (hq : ∀ i, ¬ IsOfFinOrder (qPow C q i)) :
    ∃ ρ : QuantumAffine C q →ₐ[ℂ] A, ρ (cHalf C q 1) = 1 ∧
      (∀ i, ρ (QuantumAffine.k C q 1 i) = k i) ∧
      ∀ s i r, ρ (QuantumAffine.x C q s i r) = x s i r := by
  obtain ⟨H, hHH, hkH, hexp, hHx⟩ := h.exists_cartanMode hq
  let g : Gen I → A
    | .inl (s, i, r) => x s i r
    | .inr (.inl (i, r)) => H i r
    | .inr (.inr (.inl (s, i))) => ((k i ^ (s : ℤ) : Aˣ) : A)
    | .inr (.inr (.inr _)) => 1
  have hC : ∀ n : ℤ, FreeAlgebra.lift ℂ g (freeCPow n) = 1 := fun n => by
    unfold freeCPow
    split_ifs <;> simp [freeC, g]
  have hX : ∀ s i r, FreeAlgebra.lift ℂ g (freeX s i r) = x s i r := fun s i r => by simp [freeX, g]
  have hK : ∀ s i, FreeAlgebra.lift ℂ g (freeK s i) = ((k i ^ (s : ℤ) : Aˣ) : A) := fun s i => by
    simp [freeK, g]
  have hH : ∀ i r, FreeAlgebra.lift ℂ g (freeH i r) = H i r := fun i r => by simp [freeH, g]
  have hphi : ∀ u i n, FreeAlgebra.lift ℂ g (freePhi C q u i n) = φ u i n := by
    intro u i n
    unfold freePhi
    split_ifs with hn
    swap
    · rw [map_zero, h.φ_eq_zero u i n (by omega)]
    obtain ⟨m, hm⟩ : ∃ m : ℕ, n = (u : ℤ) * m := ⟨((u : ℤ) * n).toNat, by
      rw [Int.toNat_of_nonneg hn, ← mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one,
        one_mul]⟩
    subst hm
    rw [show ((u : ℤ) * ((u : ℤ) * m)).toNat = m by
      rw [← mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul,
        Int.toNat_natCast], map_mul, map_expCoeff, hK, hexp]
    congr 2
    funext p
    by_cases hp : p = 0 <;> simp [hp, hH]
  have hk2 : ∀ (s : ℤˣ) (i : I),
      ((k i ^ (s : ℤ) : Aˣ) : A) * ((k i ^ ((-s : ℤˣ) : ℤ) : Aˣ) : A) = 1 := fun s i => by
    rw [← Units.val_mul, ← zpow_add, Units.val_neg, add_neg_cancel, zpow_zero, Units.val_one]
  have hrel : ∀ a b, Rel C q a b → FreeAlgebra.lift ℂ g a = FreeAlgebra.lift ℂ g b := by
    intro a b hab
    rcases hab with ⟨s, rfl, rfl⟩ | ⟨w, rfl, rfl⟩ | ⟨s, i, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩ |
      ⟨i, j, r, rfl, rfl⟩ | ⟨s, i, j, r, rfl, rfl⟩ | ⟨i, j, r, t, rfl, rfl⟩ |
      ⟨s, i, j, r, l, rfl, rfl⟩ | ⟨s, i, j, r, l, rfl, rfl⟩ | ⟨i, r, l, rfl, rfl⟩ |
      ⟨i, j, r, l, hij, rfl, rfl⟩ | ⟨s, i, j, r, l, hij, rfl, rfl⟩
    · simp [freeC, g]
    · simp [freeC, g]
    · rw [map_mul, hK, hK, map_one, hk2]
    · simp only [map_mul, hK, Units.val_one, zpow_one]
      exact congrArg Units.val (h.k_comm i j).eq
    · simp only [map_mul, hK, hH, Units.val_one, zpow_one]
      exact (hkH i j r).eq
    · simp only [map_mul, map_smul, hK, hX, Units.val_one, zpow_one]
      exact h.k_x s i j r
    · rw [apply_ite (FreeAlgebra.lift ℂ g)]
      simp [hH, hC, (hHH i j r t).eq]
    · simp only [map_sub, map_mul, map_smul, hH, hX, hC, one_mul]
      exact hHx s i j r r.2 l
    · simp only [map_sub, map_mul, map_smul, hX]
      exact h.x_exchange s i j r l
    · simp only [map_sub, map_mul, map_smul, hX, hC, hphi, one_mul]
      exact h.x_comm i r l
    · simp only [map_sub, map_mul, hX, map_zero]
      exact sub_eq_zero.2 (h.x_ne i j hij r l).eq
    rw [map_zero]
    have hv : ∀ n : ℤ, n ≠ 0 → qPow C q i ^ n ≠ 1 := fun n hn e =>
      hq i (isOfFinOrder_iff_zpow_eq_one.2 ⟨n, hn, e⟩)
    have hs : (s : ℤ) * (s : ℤ) = 1 := by rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
    have hkx : ∀ b p, ((k i ^ (s : ℤ) : Aˣ) : A) * x s b p =
        ((qPow C q i ^ C.cartan i b : ℂˣ) : ℂ) •
          (x s b p * ((k i ^ (s : ℤ) : Aˣ) : A)) := fun b p => by
      rw [units_zpow_mul (h.k_x s i b p) (s : ℤ), ← zpow_mul, mul_right_comm, hs, one_mul]
    have hEF : x s i 0 * x (-s) i 0 - x (-s) i 0 * x s i 0 =
        ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ))⁻¹ •
          (((k i ^ (s : ℤ) : Aˣ) : A) - ((k i ^ ((-s : ℤˣ) : ℤ) : Aˣ) : A)) := by
      have e := h.x_comm i 0 0
      rw [add_zero, h.φ_zero, h.φ_zero, Ring.lie_def] at e
      rcases Int.units_eq_one_or s with rfl | rfl
      · exact e
      · rw [neg_neg, ← neg_sub (x 1 i 0 * x (-1) i 0), e, ← smul_neg, neg_sub]
    have hFY : ∀ p, x (-s) i 0 * x s j p = x s j p * x (-s) i 0 := fun p => by
      rcases Int.units_eq_one_or s with rfl | rfl
      · exact (h.x_ne j i hij.symm p 0).eq.symm
      · rw [neg_neg]
        exact (h.x_ne i j hij 0 p).eq
    have base : ∀ p, ∑ t ∈ range (C.serreExp i j + 1),
        ((-1 : ℂ) ^ t * qBinomial (qPow C q i) (C.serreExp i j) t) •
          GTL.serreWord t (fun _ : Fin (C.serreExp i j) => x s i 0) (x s j p) = 0 := fun p => by
      refine Eq.trans (sum_congr rfl fun t ht => ?_) (GTL.qSerre_eq_zero (qPow C q i) hv
        (hk2 s i) (by simpa only [neg_neg] using hk2 (-s) i) (C.cartan i j)
        (C.cartan_nonpos i j hij)
        (by simpa only [C.cartan_diag] using hkx i 0) (hkx j p) hEF (hFY p))
      rw [CartanDatum.serreExp] at ht ⊢
      rw [GTL.serreWord, List.ofFn_const, List.take_replicate, List.drop_replicate,
        List.prod_replicate, List.prod_replicate, min_eq_left (Nat.lt_succ_iff.1 (mem_range.1 ht))]
    have shift : ∀ b t, t ≠ 0 → ∀ p, H i t * x s b p - x s b p * H i t =
        (((s : ℤ) : ℂ) * (t : ℂ)⁻¹ * qInt (qPow C q i) (t * C.cartan i b)) • x s b (p + t) :=
      fun b t ht p => by rw [add_comm]; exact hHx s i b t ht p
    have hne : ∀ t : ℤ, t ≠ 0 →
        ((s : ℤ) : ℂ) * (t : ℂ)⁻¹ * qInt (qPow C q i) (t * C.cartan i i) ≠ 0 := fun t ht => by
      rw [C.cartan_diag]
      exact mul_ne_zero (mul_ne_zero (Int.cast_ne_zero.2 s.ne_zero)
        (inv_ne_zero (Int.cast_ne_zero.2 ht)))
        (_root_.QuantumAffine.qInt_ne_zero (hq i) (mul_ne_zero ht two_ne_zero))
    have key := GTL.symmetrised_serre_eq_zero
      (fun t => (-1 : ℂ) ^ t * qBinomial (qPow C q i) (C.serreExp i j) t)
      (X := x s i) (Y := x s j) (H := H i) (shift i) (shift j) hne base r l
    simpa only [freeSerre, map_sum, map_smul, map_mul, map_list_prod, List.map_take,
      List.map_drop, List.map_ofFn, Function.comp_def, hX, GTL.serreWord] using key
  refine ⟨lift g hrel, ?_, fun i => ?_, fun s i r => ?_⟩
  · simp [cHalf, freeC, g]
  · simp [QuantumAffine.k, hK]
  · simp [QuantumAffine.x, hX]

end QuantumGroup.QuantumAffine.LoopRelations
