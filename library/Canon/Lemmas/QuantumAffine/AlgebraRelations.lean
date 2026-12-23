import Canon.Lemmas.QuantumAffine.AdjointIntegrable
import Canon.Lemmas.QuantumGroup.QuantumAffine.CartanAction
import Canon.Lemmas.QuantumGroup.QuantizedEnvelopingTensor

/-!
# The quantum affine algebra in an algebra at central charge one

For an algebra map `π` with `π c^{1/2} = 1` into an algebra, the images of the Chevalley
generators act on it as `ChevalleyTriples` in two mirrored ways, and the images of the `x⁻_{i,1}`
and of the `x⁺_{i,-1}` are degree one systems for these actions.

## Main statements

* `QuantumGroup.QuantumAffine.qSerre_x`: the Serre relation of two fixed modes.
* `QuantumGroup.QuantumAffine.degreeOne_lowering`, `degreeOne_raising`.
-/

open Module

namespace QuantumGroup.QuantumAffine

open _root_.QuantumAffine

variable {I : Type} {C : CartanDatum I} {q : ℂˣ} {A : Type*} [Ring A] [Algebra ℂ A]
  (π : QuantumAffine C q →ₐ[ℂ] A)

/-- The symmetry of the parameters. -/
theorem qPow_zpow_cartan (i j : I) : qPow C q i ^ C.cartan i j = qPow C q j ^ C.cartan j i := by
  rw [qPow, qPow, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, C.symm i j]

/-- `φ^s_{i,n}` vanishes on the side opposite to `s`. -/
theorem phi_eq_zero {s : ℤˣ} (i : I) {n : ℤ} (h : (s : ℤ) * n < 0) : phi C q s i n = 0 := by
  simp [phi, freePhi, not_le.2 h]

/-- `φ^s_{i,s} = s (q_i - q_i⁻¹) k_i^s h_{i,s}`. -/
theorem phi_units (s : ℤˣ) (i : I) :
    phi C q s i (s : ℤ) = k C q s i *
      ((((s : ℤ) : ℂ) * ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ))) •
        h C q i ⟨(s : ℤ), s.ne_zero⟩) := by
  have hs : (s : ℤ) * (s : ℤ) = 1 := by rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  simp [phi, k, h, freePhi, hs, expCoeff, Finset.sum_range_succ]

/-- The quantum Serre relation of a mode of one current and a mode of another. -/
theorem qSerre_x (s : ℤˣ) {i j : I} (hij : i ≠ j) (a l : ℤ) :
    qSerre ℂ (qPow C q i) (C.serreExp i j) (x C q s i a) (x C q s j l) = 0 := by
  have h := mk_eq_of_rel (C := C) (q := q)
    (u := freeSerre C q s i j (m := C.serreExp i j) (fun _ => a) l) (v := 0)
    (.inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr
      ⟨s, i, j, fun _ => a, l, hij, rfl, rfl⟩)
  simp only [freeSerre, List.ofFn_const, List.take_replicate, List.drop_replicate,
    List.prod_replicate, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ, map_sum, map_smul, map_mul, map_pow, map_zero, smul_eq_zero,
    Nat.cast_eq_zero, Nat.factorial_ne_zero, false_or] at h
  refine (quantizedEnveloping.sum_range_serre_eq_zero_iff _ _ _ _).1 ((Finset.sum_congr rfl
    fun t ht => ?_).trans h)
  rw [min_eq_left (Finset.mem_range_succ_iff.1 ht)]
  rfl

section Central

variable {π} (hπ : π (cHalf C q 1) = 1)
include hπ

/-- The powers of `c^{1/2}` map to `1`. -/
theorem map_cHalfPow (n : ℤ) : π (cHalfPow C q n) = 1 := by
  have hneg : π (cHalf C q (-1)) = 1 := by
    have h := congrArg π (mk_eq_of_rel (C := C) (q := q) (u := freeC 1 * freeC (-1)) (v := 1)
      (.inl ⟨1, rfl, rfl⟩))
    rw [map_mul, map_mul, map_one, map_one] at h
    rwa [show π (mk C q (freeC 1)) = 1 from hπ, one_mul] at h
  unfold cHalfPow freeCPow
  split_ifs <;> rw [map_pow, map_pow]
  · rw [show π (mk C q (freeC 1)) = 1 from hπ, one_pow]
  · rw [show π (mk C q (freeC (-1))) = 1 from hneg, one_pow]

/-- `[h_{i,r}, x^s_{j,l}]` in the algebra. -/
theorem map_h_commutator_x (s : ℤˣ) (i j : I) (r : {r : ℤ // r ≠ 0}) (l : ℤ) :
    π (h C q i r) * π (x C q s j l) - π (x C q s j l) * π (h C q i r) =
      (((s : ℤ) : ℂ) * ((r : ℤ) : ℂ)⁻¹ * qInt (qPow C q i) ((r : ℤ) * C.cartan i j)) •
        π (x C q s j (r + l)) := by
  have hrel := congrArg π (mk_eq_of_rel (C := C) (q := q)
    (u := freeH i r * freeX s j l - freeX s j l * freeH i r) (v := _)
    (.inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl ⟨s, i, j, r, l, rfl, rfl⟩))
  simp only [map_sub, map_mul, map_smul] at hrel
  rw [show π (mk C q (freeCPow (-((s : ℤ) * |(r : ℤ)|)))) = 1 from map_cHalfPow hπ _,
    one_mul] at hrel
  exact hrel

/-- `[x^+_{i,r}, x^-_{i,l}]` in the algebra. -/
theorem map_x_commutator (i : I) (r l : ℤ) :
    π (x C q 1 i r) * π (x C q (-1) i l) - π (x C q (-1) i l) * π (x C q 1 i r) =
      ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ))⁻¹ •
        (π (phi C q 1 i (r + l)) - π (phi C q (-1) i (r + l))) := by
  have hrel := congrArg π (mk_eq_of_rel (C := C) (q := q)
    (u := freeX 1 i r * freeX (-1) i l - freeX (-1) i l * freeX 1 i r) (v := _)
    (.inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl
      ⟨i, r, l, rfl, rfl⟩))
  simp only [map_sub, map_mul, map_smul] at hrel
  rw [show π (mk C q (freeCPow (r - l))) = 1 from map_cHalfPow hπ _,
    show π (mk C q (freeCPow (l - r))) = 1 from map_cHalfPow hπ _, one_mul, one_mul] at hrel
  exact hrel

omit hπ in
/-- The exchange of two neighbouring modes of one current. -/
theorem map_x_mul_x_succ (s : ℤˣ) (i : I) (a : ℤ) :
    π (x C q s i (a + 1)) * π (x C q s i a) =
      ((qPow C q i ^ ((s : ℤ) * 2) : ℂˣ) : ℂ) •
        (π (x C q s i a) * π (x C q s i (a + 1))) := by
  have hrel := congrArg π (mk_eq_of_rel (C := C) (q := q)
    (u := freeX s i (a + 1) * freeX s i a -
      ((qPow C q i ^ ((s : ℤ) * C.cartan i i) : ℂˣ) : ℂ) • (freeX s i a * freeX s i (a + 1)))
    (v := _) (.inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl
      ⟨s, i, i, a, a, rfl, rfl⟩))
  simp only [map_sub, map_mul, map_smul, C.cartan_diag] at hrel
  simp only [x] at hrel ⊢
  linear_combination (norm := module) ((2 : ℂ)⁻¹) • hrel

end Central

/-- The image of `k_i`, as a unit. -/
noncomputable def kImage (i : I) : Aˣ :=
  Units.map (π : QuantumAffine C q →* A) (kUnit C q i)

/-- The value of `kImage`. -/
theorem kImage_val (i : I) : (kImage π i : A) = π (k C q 1 i) := rfl

/-- The value of the inverse of `kImage`. -/
theorem kImage_inv_val (i : I) : ((kImage π i)⁻¹ : Aˣ) = π (k C q (-1) i) := rfl

/-- The images of the `k_i` commute. -/
theorem kImage_comm (i j : I) : Commute (kImage π i) (kImage π j) :=
  (show Commute (kUnit C q i) (kUnit C q j) from Units.ext (k_mul_k_comm i j)).map _

variable [Fintype I] [DecidableEq I]

/-- The weight of a current. -/
theorem map_x_mem_adWeight (s : ℤˣ) (i : I) (r : ℤ) :
    π (x C q s i r) ∈ adWeight C (qPow C q) (kImage π) ((s : ℤ) • Pi.single i 1) := by
  rw [mem_adWeight]
  intro j
  rw [C.toWeight_smul, Pi.smul_apply, ChevalleyTriples.toWeight_single_apply, smul_eq_mul,
    kImage_val, ← map_mul, k_mul_x, map_smul, map_mul]

omit [DecidableEq I] in
/-- Inverting the units negates the weights. -/
theorem mem_adWeight_inv {B : Type*} [Ring B] [Algebra ℂ B] {v : I → ℂˣ} {k : I → Bˣ}
    {μ : I → ℤ} {y : B} (hy : y ∈ adWeight C v k (-μ)) :
    y ∈ adWeight C v (fun i => (k i)⁻¹) μ := by
  rw [mem_adWeight] at hy ⊢
  intro i
  have := inv_mul_smul (hy i)
  rwa [C.toWeight_neg, Pi.neg_apply, zpow_neg, inv_inv] at this

/-- The images of the Chevalley generators. -/
theorem chevalleyTriples : ChevalleyTriples C (qPow C q) (kImage π)
    (fun i => π (x C q 1 i 0)) (fun i => π (x C q (-1) i 0)) where
  k_comm := kImage_comm π
  e_mem i := by simpa using map_x_mem_adWeight π 1 i 0
  f_mem i := by simpa using map_x_mem_adWeight π (-1) i 0
  symm := qPow_zpow_cartan
  comm i j := by
    split_ifs with h
    · subst h
      rw [← map_mul, ← map_mul, ← map_sub, x_zero_commutator, map_smul, map_sub]
      rfl
    · rw [← map_mul, ← map_mul, ← map_sub, x_mul_x_of_ne h, sub_self, map_zero]

/-- The mirrored images of the Chevalley generators. -/
theorem chevalleyTriples_swap : ChevalleyTriples C (qPow C q) (fun i => (kImage π i)⁻¹)
    (fun i => π (x C q (-1) i 0)) (fun i => π (x C q 1 i 0)) where
  k_comm i j := ((kImage_comm π i j).inv_left).inv_right
  e_mem i := mem_adWeight_inv (by simpa using map_x_mem_adWeight π (-1) i 0)
  f_mem i := mem_adWeight_inv (by simpa using map_x_mem_adWeight π 1 i 0)
  symm := qPow_zpow_cartan
  comm i j := by
    rw [← neg_sub, (chevalleyTriples π).comm j i]
    rcases eq_or_ne i j with rfl | h
    · rw [if_pos rfl, if_pos rfl, ← smul_neg, neg_sub, inv_inv]
    · rw [if_neg h, if_neg (Ne.symm h), neg_zero]

variable {π} (hπ : π (cHalf C q 1) = 1) (hC : C.IsFiniteType)
  (hq : ∀ i, ¬ IsOfFinOrder (qPow C q i))
include hπ

omit [Fintype I] [DecidableEq I] in
/-- `(e x⁻_{1} - x⁻_{1} e) k⁻¹ = h_1`. -/
theorem adRaise_lowering (hq : ∀ i, ¬ IsOfFinOrder (qPow C q i)) (i : I) :
    adRaise (π (x C q 1 i 0)) (kImage π i) (π (x C q (-1) i 1)) =
      π (h C q i ⟨1, one_ne_zero⟩) := by
  have hw : (qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ) ≠ 0 := by
    rw [Units.val_inv_eq_inv_val]; exact sub_inv_ne_zero_of_not_isOfFinOrder (hq i)
  have hphi := phi_units (C := C) (q := q) 1 i
  have hkh : π (h C q i ⟨1, one_ne_zero⟩) * π (k C q 1 i) =
      π (k C q 1 i) * π (h C q i ⟨1, one_ne_zero⟩) := by
    rw [← map_mul, ← map_mul, k_mul_h_comm]
  rw [adRaise_apply, map_x_commutator hπ, zero_add, phi_eq_zero i (s := -1) (n := 1) (by norm_num),
    map_zero, sub_zero]
  simp only [Units.val_one, Int.cast_one, one_mul] at hphi
  rw [hphi, map_mul, map_smul, mul_smul_comm, ← hkh, smul_smul, inv_mul_cancel₀ hw, one_smul,
    ← kImage_val, Units.mul_inv_cancel_right]

omit [Fintype I] [DecidableEq I] in
/-- `(f x⁺_{-1} - x⁺_{-1} f) k = -h_{-1}`. -/
theorem adRaise_raising (hq : ∀ i, ¬ IsOfFinOrder (qPow C q i)) (i : I) :
    adRaise (π (x C q (-1) i 0)) (kImage π i)⁻¹ (π (x C q 1 i (-1))) =
      -π (h C q i ⟨-1, by decide⟩) := by
  have hw : (qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ) ≠ 0 := by
    rw [Units.val_inv_eq_inv_val]; exact sub_inv_ne_zero_of_not_isOfFinOrder (hq i)
  have hphi := phi_units (C := C) (q := q) (-1) i
  have hkh : π (h C q i ⟨-1, by decide⟩) * π (k C q (-1) i) =
      π (k C q (-1) i) * π (h C q i ⟨-1, by decide⟩) := by
    rw [← map_mul, ← map_mul,
      (commute_k_of_commute (k_mul_h_comm i i ⟨-1, by decide⟩) (-1)).eq]
  rw [adRaise_apply, ← neg_sub, map_x_commutator hπ, add_zero,
    phi_eq_zero i (s := 1) (n := -1) (by norm_num), map_zero, zero_sub, smul_neg, neg_neg, inv_inv]
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul] at hphi
  rw [hphi, map_mul, map_smul, mul_smul_comm, ← hkh, smul_smul, mul_neg, inv_mul_cancel₀ hw,
    neg_smul, one_smul, neg_mul, ← kImage_inv_val, Units.inv_mul_cancel_right]

omit hπ in
/-- `x⁻_{i,1}` is killed by lowering at `i`. -/
theorem adLower_x_neg_self (i : I) :
    adLower (π (x C q (-1) i 0)) (kImage π i) (π (x C q (-1) i 1)) = 0 := by
  have hk : ((kImage π i)⁻¹ : Aˣ) * π (x C q (-1) i 1) =
      ((qPow C q i ^ (2 : ℤ) : ℂˣ) : ℂ) • (π (x C q (-1) i 1) * ((kImage π i)⁻¹ : Aˣ)) := by
    have := inv_mul_smul (mem_adWeight.1 (map_x_mem_adWeight π (-1) i 1) i)
    simpa [C.toWeight_neg, ChevalleyTriples.toWeight_single_apply, C.cartan_diag] using this
  have hxx := map_x_mul_x_succ (π := π) (-1) i 0
  rw [zero_add] at hxx
  rw [adLower_apply, hk, smul_mul_assoc, mul_assoc, Units.inv_mul_cancel_left, hxx, smul_smul,
    Units.val_neg, Units.val_one, ← Units.val_mul, ← zpow_add]
  simp

omit hπ in
/-- `x⁺_{i,-1}` is killed by the mirrored lowering at `i`. -/
theorem adLower_x_pos_self (i : I) :
    adLower (π (x C q 1 i 0)) (kImage π i)⁻¹ (π (x C q 1 i (-1))) = 0 := by
  have hk : (kImage π i : A) * π (x C q 1 i (-1)) =
      ((qPow C q i ^ (2 : ℤ) : ℂˣ) : ℂ) • (π (x C q 1 i (-1)) * (kImage π i : A)) := by
    simpa [ChevalleyTriples.toWeight_single_apply, C.cartan_diag] using
      mem_adWeight.1 (map_x_mem_adWeight π 1 i (-1)) i
  have hxx := map_x_mul_x_succ (π := π) 1 i (-1)
  rw [neg_add_cancel] at hxx
  rw [adLower_apply, inv_inv, hk, smul_mul_assoc, mul_assoc, Units.mul_inv_cancel_left, hxx]
  simp

omit [Fintype I] [DecidableEq I] hπ in
/-- The Serre relations of the images of the Chevalley generators. -/
theorem qSerre_map (s : ℤˣ) {i l : I} (h : i ≠ l) (a b : ℤ) :
    qSerre ℂ (qPow C q i) (C.serreExp i l) (π (x C q s i a)) (π (x C q s l b)) = 0 := by
  rw [← map_qSerre, qSerre_x s h, map_zero]

/-- `x⁻_{i,1}` is integrable for the adjoint action. -/
theorem map_x_neg_mem_adIntegrable (hq : ∀ i, ¬ IsOfFinOrder (qPow C q i)) (i : I) :
    π (x C q (-1) i 1) ∈ adIntegrable C (qPow C q) (kImage π) (fun l => π (x C q 1 l 0))
      (fun l => π (x C q (-1) l 0)) (-Pi.single i 1) := by
  have hmem : π (x C q (-1) i 1) ∈ adWeight C (qPow C q) (kImage π) (-Pi.single i 1) := by
    simpa using map_x_mem_adWeight π (-1) i 1
  refine mem_adIntegrable.2 ⟨hmem, fun l => ?_⟩
  rcases eq_or_ne l i with rfl | h
  · refine ⟨⟨3, ?_⟩, ⟨1, ?_⟩⟩
    · have hh := map_h_commutator_x hπ 1 l l ⟨1, one_ne_zero⟩ 0
      have hxx := map_x_mul_x_succ (π := π) 1 l 0
      rw [zero_add] at hxx
      rw [add_zero] at hh
      have hk := inv_mul_smul (mem_adWeight.1 (map_x_mem_adWeight π 1 l 0) l)
      rw [pow_succ, pow_succ, pow_one, End.mul_apply, End.mul_apply, adRaise_lowering hπ hq,
        adRaise_apply _ _ (π (h C q l _)), ← neg_sub, hh, neg_mul, map_neg, smul_mul_assoc,
        map_smul, adRaise_apply, mul_assoc (π (x C q 1 l 1)), hk, mul_smul_comm,
        ← mul_assoc (π (x C q 1 l 1)), ← mul_assoc (π (x C q 1 l 0)), hxx]
      simp [smul_smul, ChevalleyTriples.toWeight_single_apply, C.cartan_diag]
    · rw [pow_one]
      exact adLower_x_neg_self l
  · refine ⟨⟨1, ?_⟩, ?_⟩
    · rw [pow_one, adRaise_apply, ← map_mul, ← map_mul, x_mul_x_of_ne h, sub_self, zero_mul]
    · exact (chevalleyTriples π).exists_adLower_pow (μ := -Pi.single i 1) h hmem
        (by simp [C.toWeight_neg, ChevalleyTriples.toWeight_single_apply]) (qSerre_map (-1) h 0 1)

/-- `x⁺_{i,-1}` is integrable for the mirrored action. -/
theorem map_x_pos_mem_adIntegrable (hq : ∀ i, ¬ IsOfFinOrder (qPow C q i)) (i : I) :
    π (x C q 1 i (-1)) ∈ adIntegrable C (qPow C q) (fun l => (kImage π l)⁻¹)
      (fun l => π (x C q (-1) l 0)) (fun l => π (x C q 1 l 0)) (-Pi.single i 1) := by
  have hmem : π (x C q 1 i (-1)) ∈
      adWeight C (qPow C q) (fun l => (kImage π l)⁻¹) (-Pi.single i 1) :=
    mem_adWeight_inv <| by simpa using map_x_mem_adWeight π 1 i (-1)
  refine mem_adIntegrable.2 ⟨hmem, fun l => ?_⟩
  rcases eq_or_ne l i with rfl | h
  · refine ⟨⟨3, ?_⟩, ⟨1, ?_⟩⟩
    · have hh := map_h_commutator_x hπ (-1) l l ⟨-1, by decide⟩ 0
      have hxx := map_x_mul_x_succ (π := π) (-1) l (-1)
      rw [neg_add_cancel] at hxx
      rw [add_zero] at hh
      have hk := mem_adWeight.1 (map_x_mem_adWeight π (-1) l 0) l
      rw [pow_succ, pow_succ, pow_one, End.mul_apply, End.mul_apply, adRaise_raising hπ hq,
        adRaise_apply _ _ (-π (h C q l _)), mul_neg, neg_mul, sub_neg_eq_add, neg_add_eq_sub, hh,
        smul_mul_assoc, map_smul, adRaise_apply, inv_inv,
        mul_assoc (π (x C q (-1) l (-1))), hk, mul_smul_comm,
        ← mul_assoc (π (x C q (-1) l (-1))), ← mul_assoc (π (x C q (-1) l 0)), hxx]
      simp [C.toWeight_neg, ChevalleyTriples.toWeight_single_apply, C.cartan_diag]
    · rw [pow_one]
      exact adLower_x_pos_self l
  · refine ⟨⟨1, ?_⟩, ?_⟩
    · rw [pow_one, adRaise_apply, ← map_mul, ← map_mul, ← x_mul_x_of_ne (Ne.symm h), sub_self,
        zero_mul]
    · exact (chevalleyTriples_swap π).exists_adLower_pow (μ := -Pi.single i 1) h hmem
        (by simp [C.toWeight_neg, ChevalleyTriples.toWeight_single_apply])
        (qSerre_map (π := π) 1 h 0 (-1))

include hC hq

/-- **The degree one system of the `x⁻_{i,1}`.** -/
theorem degreeOne_lowering : DegreeOne C (qPow C q)
    (adIntegrable C (qPow C q) (kImage π) (fun i => π (x C q 1 i 0))
      (fun i => π (x C q (-1) i 0)))
    (fun i => adRaise (π (x C q 1 i 0)) (kImage π i))
    (fun i => adLower (π (x C q (-1) i 0)) (kImage π i)) (fun i => π (x C q (-1) i 1)) := by
  refine (chevalleyTriples π).degreeOne hq (fun i l h => qSerre_map (π := π) 1 h 0 0)
    (fun i l h => qSerre_map (π := π) (-1) h 0 0) hC _ (map_x_neg_mem_adIntegrable hπ hq)
    (fun i l h => by
      rw [← map_mul, ← map_mul, x_mul_x_of_ne h]) (fun i => ?_)
    fun i l => ⟨qInt (qPow C q l) (C.cartan l i), ?_⟩
  · exact adLower_x_neg_self i
  · rw [adRaise_lowering hπ hq, adLower_apply, ← mul_assoc]
    have hc : ((kImage π i)⁻¹ : Aˣ) * π (h C q l ⟨1, one_ne_zero⟩) * (kImage π i : A) =
        π (h C q l ⟨1, one_ne_zero⟩) := by
      rw [kImage_inv_val, kImage_val, ← map_mul, ← map_mul,
        (commute_k_of_commute (k_mul_h_comm i l _) (-1)).eq, mul_assoc]
      rw [show k C q (-1) i * k C q 1 i = 1 by simpa using k_mul_k_neg (C := C) (q := q) (-1) i,
        mul_one]
    rw [hc, ← neg_sub, map_h_commutator_x hπ]
    simp

/-- **The degree one system of the `x⁺_{i,-1}`.** -/
theorem degreeOne_raising :
    DegreeOne C (qPow C q) (adIntegrable C (qPow C q) (fun i => (kImage π i)⁻¹)
        (fun i => π (x C q (-1) i 0)) fun i => π (x C q 1 i 0))
      (fun i => adRaise (π (x C q (-1) i 0)) (kImage π i)⁻¹)
      (fun i => adLower (π (x C q 1 i 0)) (kImage π i)⁻¹) (fun i => π (x C q 1 i (-1))) := by
  refine (chevalleyTriples_swap π).degreeOne hq (fun i l h => qSerre_map (π := π) (-1) h 0 0)
    (fun i l h => qSerre_map (π := π) 1 h 0 0) hC _ (map_x_pos_mem_adIntegrable hπ hq)
    (fun i l h => by
      rw [← map_mul, ← map_mul, ← x_mul_x_of_ne (Ne.symm h)]) (fun i => ?_)
    fun i l => ⟨qInt (qPow C q l) (C.cartan l i), ?_⟩
  · exact adLower_x_pos_self i
  · rw [adRaise_raising hπ hq, adLower_apply, inv_inv, ← mul_assoc]
    have hc : (kImage π i : A) * π (h C q l ⟨-1, by decide⟩) * ((kImage π i)⁻¹ : Aˣ) =
        π (h C q l ⟨-1, by decide⟩) := by
      rw [kImage_val, ← map_mul, k_mul_h_comm, map_mul, ← kImage_val, Units.mul_inv_cancel_right]
    simp only [mul_neg, neg_mul, hc]
    rw [← sub_eq_zero]
    have := map_h_commutator_x hπ 1 l i ⟨-1, by decide⟩ 0
    simp only [add_zero, Units.val_one, Int.cast_one, one_mul, Int.cast_neg, inv_neg, inv_one,
      neg_mul, one_mul, qInt_neg, neg_neg] at this
    linear_combination (norm := module) this

end QuantumGroup.QuantumAffine
