import Canon.Lemmas.QuantumAffine.TensorCoproduct
import Canon.Lemmas.RootSystem.RootSum
import Canon.Lemmas.RootSystem.HighestExists

/-!
# The commutator of the affine generators along a path to the highest root

Inside an algebra, at central charge one, the images `a`, `b` of the root vectors
built from `x⁻_{j,1}` and `x⁺_{j,-1}` along a suitable path to a positive root `β` satisfy
`[a, b] = λ (k_β⁻¹ - k_β)`, with `λ` depending on the path alone. The path runs through strings:
from the bottom of an `α_i`-string, where the raising operators of the two adjoint actions
vanish, the relation is carried along the string by the relations of the node `i`.

## Main statements

* `QuantumAffine.ChevalleyTriples.lower_pow_commutator`.
* `QuantumGroup.QuantumAffine.exists_path_commutator`.
-/

open Module QuantumGroup

namespace QuantumAffine

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- The coefficient of raising in the string of a highest vector of pairing `N`. -/
noncomputable def raiseCoeff (w : ℂˣ) (N : ℤ) (m : ℕ) : ℂ :=
  ∑ r ∈ Finset.range m, qInt w (N - 2 * r)

/-- The factor of the commutator of two lowered highest vectors of pairing `N`. -/
noncomputable def commutatorFactor (w : ℂˣ) (N : ℤ) (m : ℕ) : ℂ :=
  ∏ r ∈ Finset.range m, -((w ^ (2 * (r : ℤ) - N) : ℂˣ) : ℂ) * raiseCoeff w N (r + 1)

/-- The raising coefficient of a string is a product of two quantum integers. -/
theorem raiseCoeff_succ {w : ℂˣ} (hw : ¬ IsOfFinOrder w) (N : ℤ) (n : ℕ) :
    raiseCoeff w N (n + 1) = qInt w ((n : ℤ) + 1) * qInt w (N - n) := by
  induction n with
  | zero =>
    have h1 := sub_inv_mul_qInt w 1
    have hne := sub_inv_ne_zero_of_not_isOfFinOrder hw
    rw [← Units.val_inv_eq_inv_val] at hne
    simp only [zpow_one, zpow_neg] at h1
    simp [raiseCoeff, mul_left_cancel₀ hne (h1.trans (mul_one _).symm)]
  | succ n ih =>
    have key := qInt_succ_mul_add (sub_inv_ne_zero_of_not_isOfFinOrder hw) (-N) n
    rw [show -N + (n : ℤ) = -(N - n) by ring,
      show -N + (n + 1 : ℕ) • (2 : ℤ) = -(N - 2 * ((n + 1 : ℕ) : ℤ)) by rw [nsmul_eq_mul]; ring,
      show -N + ((n + 1 : ℕ) : ℤ) = -(N - (n + 1 : ℕ)) by ring, qInt_neg, qInt_neg, qInt_neg,
      mul_neg, mul_neg, ← neg_add, neg_inj] at key
    rw [raiseCoeff, Finset.sum_range_succ, ← raiseCoeff, ih, key]

/-- The raising coefficient does not vanish inside the string. -/
theorem raiseCoeff_ne_zero {w : ℂˣ} (hw : ¬ IsOfFinOrder w) {N : ℤ} {n : ℕ} (hn : (n : ℤ) < N) :
    raiseCoeff w N (n + 1) ≠ 0 := by
  rw [raiseCoeff_succ hw]
  exact mul_ne_zero (qInt_ne_zero hw (by omega)) (qInt_ne_zero hw (by omega))

/-- The factor of the commutator does not vanish inside the string. -/
theorem commutatorFactor_ne_zero {w : ℂˣ} (hw : ¬ IsOfFinOrder w) {N : ℤ} {m : ℕ}
    (hm : (m : ℤ) ≤ N) : commutatorFactor w N m ≠ 0 := by
  refine Finset.prod_ne_zero_iff.2 fun r hr => mul_ne_zero (neg_ne_zero.2 (Units.ne_zero _)) ?_
  have := Finset.mem_range.1 hr
  exact raiseCoeff_ne_zero hw (by omega)

/-- Lowering the first factor of a commutator. -/
theorem commutator_lower_step {ki K Ki f a b bp : A} {w w' c lam y : ℂ}
    (hG : a * b - b * a = lam • (Ki - K)) (hfb : f * b - b * f = c • (bp * ki))
    (hka : ki * a = w • (a * ki)) (hKif : Ki * f = w • (f * Ki)) (hKf : K * f = w' • (f * K))
    (hw : w * w' = 1) (hQ : (a * bp - bp * a) * ki = y • (f * Ki)) :
    (f * a - w • (a * f)) * b - b * (f * a - w • (a * f)) =
      (lam * (1 - w * w) - w * c * y) • (f * Ki) := by
  have key : (f * a - w • (a * f)) * b - b * (f * a - w • (a * f)) =
      f * (a * b - b * a) - w • ((a * b - b * a) * f) + (f * b - b * f) * a -
        w • (a * (f * b - b * f)) := by
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_sub, mul_assoc]
    abel
  have hbp : (bp * ki) * a = w • (bp * a * ki) := by
    rw [mul_assoc, hka, mul_smul_comm, mul_assoc]
  rw [key, hG, hfb, smul_mul_assoc c, hbp, smul_mul_assoc lam, sub_mul Ki, hKif, hKf,
    mul_smul_comm c, ← mul_assoc]
  rw [sub_mul] at hQ
  linear_combination (norm := skip) (-(w * c)) • hQ
  simp only [mul_sub, mul_smul_comm, smul_sub, smul_smul, mul_assoc,
    show ∀ s : ℂ, w * (s * w') = s from fun s => by rw [mul_left_comm, hw, mul_one]]
  module

/-- Lowering the second factor of a commutator. -/
theorem commutator_raise_step {k ki K Ki e f a a' b : A} {w w' c lam x δi : ℂ}
    (hG : a * b - b * a = lam • (Ki - K)) (hX : a' * b - b * a' = x • (f * Ki))
    (hea : e * a' - a' * e = c • (a * k)) (hkb : k * b = w • (b * k))
    (hKie : Ki * e = w' • (e * Ki)) (hw : w * w' = 1) (hef : e * f - f * e = δi • (k - ki))
    (hKk : K * k = k * K) (hKik : Ki * k = k * Ki) (hx : δi * x = w * c * lam) :
    a' * (e * b - w • (b * e)) - (e * b - w • (b * e)) * a' =
      (-(w * c * lam)) • (ki * Ki - k * K) := by
  have key : a' * (e * b - w • (b * e)) - (e * b - w • (b * e)) * a' =
      e * (a' * b - b * a') - w • ((a' * b - b * a') * e) - (e * a' - a' * e) * b +
        w • (b * (e * a' - a' * e)) := by
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_sub, mul_assoc]
    abel
  have hkb' : a * k * b = w • (a * b * k) := by
    rw [mul_assoc, hkb, mul_smul_comm, mul_assoc]
  have hG' : a * b * k - b * a * k = lam • (k * Ki - k * K) := by
    rw [← sub_mul, hG, smul_mul_assoc, sub_mul, hKik, hKk]
  have hef' : e * f * Ki - f * e * Ki = δi • (k * Ki - ki * Ki) := by
    rw [← sub_mul, hef, smul_mul_assoc, sub_mul]
  rw [key, hX, hea, smul_mul_assoc c, hkb', smul_mul_assoc x, mul_assoc f Ki, hKie,
    mul_smul_comm c, ← mul_assoc b]
  linear_combination (norm := skip) x • hef' - (w * c) • hG'
  simp only [mul_smul_comm, smul_sub, smul_smul, mul_assoc,
    show ∀ s : ℂ, w * (s * w') = s from fun s => by rw [mul_left_comm, hw, mul_one]]
  rw [mul_comm x δi, hx]
  module

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {v : I → ℂˣ} {k : I → Aˣ}
  {e f : I → A}

namespace ChevalleyTriples

variable (H : ChevalleyTriples C v k e f)
include H

/-- The weights along a string. -/
theorem lower_pow_mem (i : I) {μ : I → ℤ} {a : A} (ha : a ∈ adWeight C v k μ) :
    ∀ m : ℕ, (adLower (f i) (k i) ^ m) a ∈ adWeight C v k (μ - (m : ℤ) • Pi.single i 1)
  | 0 => by simpa using ha
  | m + 1 => by
    rw [pow_succ', End.mul_apply, Nat.cast_succ, add_smul, one_smul, ← sub_sub]
    exact H.adLower_mem i (lower_pow_mem i ha m)

omit H in
/-- The pairing along a string. -/
theorem toWeight_string (C : CartanDatum I) (i : I) (μ : I → ℤ) (m : ℕ) :
    C.toWeight (μ - (m : ℤ) • Pi.single i 1) i = C.toWeight μ i - 2 * m := by
  rw [C.toWeight_sub, C.toWeight_smul, Pi.sub_apply, Pi.smul_apply, toWeight_single_apply,
    C.cartan_diag, smul_eq_mul, mul_comm]

/-- The next vector of a string. -/
theorem lower_pow_succ (i : I) {μ : I → ℤ} {a : A} (ha : a ∈ adWeight C v k μ) (m : ℕ) :
    (adLower (f i) (k i) ^ (m + 1)) a = f i * (adLower (f i) (k i) ^ m) a -
      ((v i ^ (2 * (m : ℤ) - C.toWeight μ i) : ℂˣ) : ℂ) •
        ((adLower (f i) (k i) ^ m) a * f i) := by
  rw [pow_succ', End.mul_apply, adLower_apply,
    inv_mul_smul (mem_adWeight.1 (H.lower_pow_mem i ha m) i), toWeight_string, ← zpow_neg,
    neg_sub, smul_mul_assoc, mul_assoc, Units.inv_mul_cancel_left]

/-- Raising along a string that starts at a highest vector. -/
theorem raise_lower_pow (hv : ∀ i, ¬ IsOfFinOrder (v i)) (i : I) {μ : I →
    ℤ} {a : A} (ha : a ∈ adWeight C v k μ)
    (h0 : adRaise (e i) (k i) a = 0) (m : ℕ) :
    e i * (adLower (f i) (k i) ^ (m + 1)) a - (adLower (f i) (k i) ^ (m + 1)) a * e i =
      raiseCoeff (v i) (C.toWeight μ i) (m + 1) • ((adLower (f i) (k i) ^ m) a * k i) := by
  have h : adRaise (e i) (k i) ((adLower (f i) (k i) ^ (m + 1)) a) =
      raiseCoeff (v i) (C.toWeight μ i) (m + 1) • (adLower (f i) (k i) ^ m) a := by
    induction m with
    | zero =>
      have h1 := H.comm_adjoint hv i ha
      rw [h0, map_zero, sub_zero] at h1
      simpa [raiseCoeff] using h1
    | succ m ih =>
      rw [pow_succ', End.mul_apply,
        sub_eq_iff_eq_add'.1 (H.comm_adjoint hv i (H.lower_pow_mem i ha _)),
        ih, map_smul, ← End.mul_apply, ← pow_succ', toWeight_string, ← add_smul,
        raiseCoeff, raiseCoeff, Finset.sum_range_succ _ (m + 1)]
  rw [adRaise_apply] at h
  rw [← smul_mul_assoc, ← h, Units.inv_mul_cancel_right]

/-- **The commutator along a string.** If `[a, b] = λ (K⁻¹ - K)` for highest vectors `a`, `b` of
opposite weights of the two adjoint actions at the node `i`, the lowered vectors satisfy the same
with `K` times the powers of `k_i`. -/
theorem lower_pow_commutator
    (H' : ChevalleyTriples C v (fun i => (k i)⁻¹) f e)
    (hv : ∀ i, ¬ IsOfFinOrder (v i)) (i : I) {μ : I → ℤ} {a b : A}
    (ha : a ∈ adWeight C v k μ) (hb : b ∈ adWeight C v (fun i => (k i)⁻¹) μ)
    (ha0 : adRaise (e i) (k i) a = 0) (hb0 : adRaise (f i) (k i)⁻¹ b = 0) {K : Aˣ}
    (hKk : Commute K (k i))
    (hKe : (K : A) * e i = ((v i ^ (-C.toWeight μ i) : ℂˣ) : ℂ) • (e i * K))
    (hKf : (K : A) * f i = ((v i ^ C.toWeight μ i : ℂˣ) : ℂ) • (f i * K)) {lam : ℂ}
    (h0 : a * b - b * a = lam • (((K⁻¹ : Aˣ) : A) - K)) (m : ℕ) :
    (adLower (f i) (k i) ^ m) a * (adLower (e i) (k i)⁻¹ ^ m) b -
        (adLower (e i) (k i)⁻¹ ^ m) b * (adLower (f i) (k i) ^ m) a =
      (lam * commutatorFactor (v i) (C.toWeight μ i) m) •
        ((((k i ^ m * K)⁻¹ : Aˣ) : A) - (k i ^ m * K : Aˣ)) := by
  set N := C.toWeight μ i with hN
  set A' : ℕ → A := fun m => (adLower (f i) (k i) ^ m) a with hA
  set B' : ℕ → A := fun m => (adLower (e i) (k i)⁻¹ ^ m) b with hB
  set L : ℕ → ℂ := fun m => lam * commutatorFactor (v i) N m with hL
  set w : ℕ → ℂˣ := fun m => v i ^ (2 * (m : ℤ) - N) with hw
  set K' : ℕ → Aˣ := fun m => k i ^ m * K with hK'
  set δ : ℂ := (v i : ℂ) - ((v i)⁻¹ : ℂˣ) with hδ
  have hδ0 : δ ≠ 0 := by
    rw [hδ, Units.val_inv_eq_inv_val]; exact sub_inv_ne_zero_of_not_isOfFinOrder (hv i)
  have hcomm : ∀ m, Commute (K' m) (k i) := fun m => ((Commute.refl _).pow_left m).mul_left hKk
  have hKs : ∀ m, K' (m + 1) = k i * K' m := fun m => by
    simp only [hK', pow_succ', mul_assoc]
  have hLs : ∀ m, L (m + 1) = -(w m : ℂ) * raiseCoeff (v i) N (m + 1) * L m := fun m => by
    simp only [hL, hw, commutatorFactor, Finset.prod_range_succ]; ring
  have hKef : ∀ m, (K' m : A) * e i = (w m : ℂ) • (e i * K' m) ∧
      (K' m : A) * f i = (((w m)⁻¹ : ℂˣ) : ℂ) • (f i * K' m) := by
    intro m
    induction m with
    | zero =>
      simp only [hK', hw, pow_zero, one_mul, Nat.cast_zero, mul_zero, zero_sub, ← zpow_neg,
        neg_neg]
      exact ⟨hKe, hKf⟩
    | succ m ih =>
      rw [hKs, Units.val_mul]
      constructor
      · rw [mul_assoc, ih.1, mul_smul_comm, ← mul_assoc, H.k_mul_e i i, smul_mul_assoc, smul_smul,
          mul_assoc, ← Units.val_mul]
        congr 3
        simp only [hw, C.cartan_diag, ← zpow_add]
        congr 1
        push_cast
        ring
      · rw [mul_assoc, ih.2, mul_smul_comm, ← mul_assoc, H.k_mul_f i i, smul_mul_assoc, smul_smul,
          mul_assoc, ← Units.val_mul]
        congr 3
        simp only [hw, C.cartan_diag, ← zpow_neg, ← zpow_add]
        congr 1
        push_cast
        ring
  have hKinv : ∀ m, (((K' (m + 1))⁻¹ : Aˣ) : A) = ((k i)⁻¹ : Aˣ) * ((K' m)⁻¹ : Aˣ) := fun m => by
    rw [hKs, mul_inv_rev (k i) (K' m), (hcomm m).inv_inv.eq, Units.val_mul]
  have hkA : ∀ m, ((k i)⁻¹ : Aˣ) * A' m = (w m : ℂ) • (A' m * ((k i)⁻¹ : Aˣ)) := fun m => by
    rw [inv_mul_smul (mem_adWeight.1 (H.lower_pow_mem i ha m) i), toWeight_string, ← zpow_neg,
      neg_sub]
  have hkB : ∀ m, (k i : A) * B' m = (w m : ℂ) • (B' m * (k i : A)) := fun m => by
    have h := inv_mul_smul (mem_adWeight.1 (H'.lower_pow_mem i hb m) i)
    rwa [inv_inv, toWeight_string, ← zpow_neg, neg_sub] at h
  have hδc : ∀ m, δ * raiseCoeff (v i) N (m + 1) =
      δ * raiseCoeff (v i) N m + (((w m)⁻¹ : ℂˣ) : ℂ) - (w m : ℂ) := fun m => by
    rw [raiseCoeff, raiseCoeff, Finset.sum_range_succ, mul_add, hδ, sub_inv_mul_qInt,
      ← add_sub_assoc]
    simp only [hw, ← zpow_neg, neg_sub]
  have hQ : ∀ m bp y, f i * B' m - B' m * f i = raiseCoeff (v i) N m • (bp * ((k i)⁻¹ : Aˣ)) →
      (A' m * bp - bp * A' m) * ((k i)⁻¹ : Aˣ) = y • (f i * ((K' m)⁻¹ : Aˣ)) →
      raiseCoeff (v i) N m * y = raiseCoeff (v i) N m * (-δ * L m) →
      A' m * B' m - B' m * A' m = L m • (((K' m)⁻¹ : Aˣ) - (K' m : A)) →
      A' (m + 1) * B' m - B' m * A' (m + 1) = (-δ * L (m + 1)) • (f i * ((K' m)⁻¹ : Aˣ)) := by
    intro m bp y hfb hQy hcy hP
    have hKif := inv_mul_smul (hKef m).2
    rw [inv_inv] at hKif
    rw [show A' (m + 1) = f i * A' m - (w m : ℂ) • (A' m * f i) from H.lower_pow_succ i ha m,
      commutator_lower_step hP hfb (hkA m) hKif (hKef m).2 (Units.mul_inv _) hQy]
    congr 1
    have hww : (w m : ℂ) * ((w m)⁻¹ : ℂˣ) = 1 := Units.mul_inv _
    rw [mul_assoc (w m : ℂ), hcy, hLs]
    linear_combination (-(w m : ℂ) * L m) * hδc m - L m * hww
  have main : ∀ m, A' m * B' m - B' m * A' m = L m • (((K' m)⁻¹ : Aˣ) - (K' m : A)) ∧
      A' (m + 1) * B' m - B' m * A' (m + 1) = (-δ * L (m + 1)) • (f i * ((K' m)⁻¹ : Aˣ)) := by
    intro m
    induction m with
    | zero =>
      have hP : A' 0 * B' 0 - B' 0 * A' 0 = L 0 • (((K' 0)⁻¹ : Aˣ) - (K' 0 : A)) := by
        simpa [hA, hB, hL, hK', commutatorFactor] using h0
      refine ⟨hP, hQ 0 0 0 ?_ ?_ ?_ hP⟩
      · rw [adRaise_apply, Units.mul_left_eq_zero] at hb0
        simpa [hB, raiseCoeff] using hb0
      · simp
      · simp [raiseCoeff]
    | succ m ih =>
      have hKie := inv_mul_smul (hKef m).1
      have hP : A' (m + 1) * B' (m + 1) - B' (m + 1) * A' (m + 1) =
          L (m + 1) • (((K' (m + 1))⁻¹ : Aˣ) - (K' (m + 1) : A)) := by
        have hB1 : B' (m + 1) = e i * B' m - (w m : ℂ) • (B' m * e i) :=
          H'.lower_pow_succ i hb m
        rw [hB1, commutator_raise_step (δi := δ⁻¹) ih.1 ih.2 (H.raise_lower_pow hv i ha ha0 m)
          (hkB m) hKie (Units.mul_inv _) (by rw [H.comm, if_pos rfl])
          (congrArg Units.val (hcomm m).eq) (congrArg Units.val (hcomm m).inv_left.eq)]
        · rw [hKinv, hLs, show (K' (m + 1) : A) = (k i : A) * (K' m : A) by rw [hKs, Units.val_mul]]
          simp only [neg_mul, hN]
        · rw [hLs]; field_simp; ring
      refine ⟨hP, hQ (m + 1) (B' m) (-δ * L (m + 1)) ?_ ?_ rfl hP⟩
      · exact H'.raise_lower_pow hv i hb hb0 m
      · rw [ih.2, smul_mul_assoc, mul_assoc, hKinv, ← Units.val_mul, ← Units.val_mul,
          (hcomm m).inv_inv.eq]
  exact (main m).1

end ChevalleyTriples

end QuantumAffine

namespace QuantumGroup.QuantumAffine

open _root_.QuantumAffine

universe u

variable {I : Type} {C : CartanDatum I} {q : ℂˣ}

section Path

variable [DecidableEq I]

/-- The weight of a path without steps. -/
theorem pathSum_nil (j : I) : pathSum [] j = Pi.single j 1 := by
  funext x; simp [pathSum, Pi.single_apply]

/-- The weight of a longer path. -/
theorem pathSum_cons (i : I) (l : List I) (j : I) :
    pathSum (i :: l) j = pathSum l j + Pi.single i 1 := by
  funext x
  simp only [pathSum, List.count_cons, Pi.add_apply, Pi.single_apply, beq_iff_eq]
  rcases eq_or_ne x i with rfl | h
  · simp; ring
  · simp [h, Ne.symm h]

/-- The weight of a path extended by a string. -/
theorem pathSum_replicate_append (i : I) (l : List I) (j : I) :
    ∀ m : ℕ, pathSum (List.replicate m i ++ l) j = pathSum l j + (m : ℤ) • Pi.single i 1
  | 0 => by simp
  | m + 1 => by
    rw [List.replicate_succ, List.cons_append, pathSum_cons, pathSum_replicate_append i l j m,
      Nat.cast_succ, add_smul, one_smul, add_assoc]

omit [DecidableEq I] in
/-- Iterating along a repeated node. -/
theorem foldr_replicate_append {V : Type*} [AddCommGroup V] [Module ℂ V] (g : I → End ℂ V)
    (i : I) (l : List I) (z : V) :
    ∀ m : ℕ, (List.replicate m i ++ l).foldr (fun i => ⇑(g i)) z =
      (g i ^ m) (l.foldr (fun i => ⇑(g i)) z)
  | 0 => by simp
  | m + 1 => by
    rw [List.replicate_succ, List.cons_append, List.foldr_cons, foldr_replicate_append g i l z m,
      pow_succ', End.mul_apply]

omit [DecidableEq I] in
/-- Suffixes of a path extended by a string. -/
theorem suffix_replicate_append {i : I} {l l' : List I} :
    ∀ {m : ℕ}, l' <:+ List.replicate m i ++ l →
      l' <:+ l ∨ ∃ m' ≤ m, l' = List.replicate m' i ++ l
  | 0, h => .inl (by simpa using h)
  | m + 1, h => by
    rw [List.replicate_succ, List.cons_append, List.suffix_cons_iff] at h
    rcases h with h | h
    · exact .inr ⟨m + 1, le_rfl, by rw [h, List.replicate_succ, List.cons_append]⟩
    · rcases suffix_replicate_append h with h | ⟨m', hm, h⟩
      exacts [.inl h, .inr ⟨m', by omega, h⟩]

end Path

variable [Fintype I] [DecidableEq I]

/-- The monomials in the `k_i` on a current. -/
theorem kWeight_mul_x (μ : I → ℤ) (s : ℤˣ) (i : I) :
    (kWeight C q μ : QuantumAffine C q) * x C q s i 0 =
      ((qPow C q i ^ ((s : ℤ) * C.toWeight μ i) : ℂˣ) : ℂ) •
        (x C q s i 0 * (kWeight C q μ : QuantumAffine C q)) := by
  induction μ using Pi.single_induction with
  | zero => simp [kWeight_zero, C.toWeight_zero]
  | add f g hf hg =>
    rw [kWeight_add, Units.val_mul, mul_assoc, hg, mul_smul_comm, ← mul_assoc, hf, smul_mul_assoc,
      smul_smul, mul_assoc, C.toWeight_add, Pi.add_apply, mul_add, zpow_add, Units.val_mul,
      mul_comm]
  | single a n =>
    have h : (kUnit C q a : QuantumAffine C q) * x C q s i 0 =
        ((qPow C q a ^ ((s : ℤ) * C.cartan a i) : ℂˣ) : ℂ) •
          (x C q s i 0 * (kUnit C q a : QuantumAffine C q)) := k_mul_x s a i 0
    have hsingle : C.toWeight (Pi.single a n) i = n * C.cartan i a := by
      rw [C.toWeight_apply]; simp [Pi.single_apply, Finset.sum_ite_eq']
    rw [kWeight_single, units_zpow_mul h n, hsingle, mul_comm (s : ℤ) (C.cartan a i),
      mul_comm n (C.cartan i a), ← mul_assoc (s : ℤ), mul_comm (s : ℤ) (C.cartan i a), zpow_mul,
      qPow_zpow_cartan a i, ← zpow_mul, ← zpow_mul, ← mul_assoc]

variable {A : Type*} [Ring A] [Algebra ℂ A] (π : QuantumAffine C q →ₐ[ℂ] A)

/-- An element of weight zero commutes with the monomials in the `k_i`. -/
theorem commute_map_kWeight {y : A}
    (hy : y ∈ adWeight C (qPow C q) (fun i => (kImage π i)⁻¹) 0) (μ : I → ℤ) :
    Commute (Units.map (π : QuantumAffine C q →* A) (kWeight C q μ) : A) y := by
  induction μ using Pi.single_induction with
  | zero => rw [kWeight_zero, map_one, Units.val_one]; exact Commute.one_left _
  | add f g hf hg => rw [kWeight_add, map_mul, Units.val_mul]; exact hf.mul_left hg
  | single a n =>
    have h : Commute ((kImage π a)⁻¹ : Aˣ).val y := by
      have h := mem_adWeight.1 hy a
      rwa [C.toWeight_zero, Pi.zero_apply, zpow_zero, Units.val_one, one_smul] at h
    rw [kWeight_single, map_zpow, show Units.map (π : QuantumAffine C q →* A) (kUnit C q a) =
      kImage π a from rfl, ← inv_inv (kImage π a)]
    exact (h.units_inv_left).units_zpow_left n

omit [Fintype I] [DecidableEq I] in
/-- Root vectors of one sign along a path. -/
theorem map_foldr_lowering (l : List I) (j : I) :
    π (l.foldr (wOperator C q (-1)) (x C q (-1) j 1)) =
      l.foldr (fun i => ⇑(adLower (π (x C q (-1) i 0)) (kImage π i))) (π (x C q (-1) j 1)) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.foldr_cons, List.foldr_cons, ← ih, adLower_apply, wOperator, neg_neg, map_sub,
      map_mul, map_mul, map_mul, map_mul, kImage_inv_val, kImage_val]
    simp only [mul_assoc]

omit [Fintype I] [DecidableEq I] in
/-- Root vectors of the other sign along a path. -/
theorem map_foldr_raising (l : List I) (j : I) :
    π (l.foldr (wOperator C q 1) (x C q 1 j (-1))) =
      l.foldr (fun i => ⇑(adLower (π (x C q 1 i 0)) (kImage π i)⁻¹)) (π (x C q 1 j (-1))) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.foldr_cons, List.foldr_cons, ← ih, adLower_apply, wOperator, map_sub,
      map_mul, map_mul, map_mul, map_mul, inv_inv, kImage_inv_val, kImage_val]
    simp only [mul_assoc]

/-- A path reaches the part of its weight. -/
theorem foldr_mem_part {v : I → ℂˣ} {W : (I → ℤ) → Submodule ℂ A} {E F : I → End ℂ A}
    {X : I → A} (D : DegreeOne C v W E F X) (j : I) :
    ∀ l : List I, l.foldr (fun i => ⇑(F i)) (X j) ∈ DegreeOne.part E F X (-pathSum l j)
  | [] => Submodule.subset_span (pathSum_nil j ▸ DegreeOne.Generator.x j)
  | i :: l => by
    rw [List.foldr_cons, pathSum_cons, neg_add']
    exact (D.string_part i).lower_mem _ _ (foldr_mem_part D j l)

variable {π}

omit [DecidableEq I] in
/-- The `α_i`-string below a root with positive pairing is unbroken up to that pairing. -/
theorem sub_smul_single_mem_roots [DecidableEq I] (hC : C.IsFiniteType) {β : I → ℤ}
    (hβ : β ∈ C.roots) (i : I) (hne : ∀ t : ℤ, β ≠ t • Pi.single i 1) {t : ℕ}
    (ht : (t : ℤ) ≤ C.toWeight β i) : β - (t : ℤ) • Pi.single i 1 ∈ C.roots := by
  suffices key : ∀ (n : ℕ) (β : I → ℤ), β ∈ C.roots → (∀ t : ℤ, β ≠ t • Pi.single i 1) →
      C.toWeight β i = n → ∀ t : ℕ, t ≤ n → β - (t : ℤ) • Pi.single i 1 ∈ C.roots by
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le ((Int.natCast_nonneg t).trans ht)
    exact key n β hβ hne hn t (by omega)
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro β hβ hne hn t ht
    rcases Nat.eq_zero_or_pos t with rfl | ht0
    · simpa using hβ
    have hrefl : β - (n : ℤ) • Pi.single i 1 ∈ C.roots := by
      have h := C.rootReflection_mem_roots i hβ
      rwa [CartanDatum.rootReflection, hn] at h
    rcases eq_or_ne t n with rfl | htn
    · exact hrefl
    have hsub : β - Pi.single i 1 ∈ C.roots := by
      refine hC.sub_mem_roots hβ (C.single_mem_roots i) ?_ fun h => hne 1 (by simp [h])
      rw [C.form_toWeight_comm, C.form_single_left, hn]
      exact mul_pos (by exact_mod_cast C.d_pos i) (by omega)
    have hev : C.toWeight (β - Pi.single i 1) i = ((n - 2 : ℕ) : ℤ) := by
      rw [C.toWeight_sub, Pi.sub_apply, hn, ChevalleyTriples.toWeight_single_apply, C.cartan_diag]
      omega
    have h := ih (n - 2) (by omega) _ hsub
      (fun s h => hne (s + 1) (by rw [add_smul, one_smul, ← h, sub_add_cancel])) hev (t - 1)
      (by omega)
    rwa [Nat.cast_sub ht0, sub_smul, Nat.cast_one, one_smul, sub_sub_sub_cancel_right] at h

/-- The commutators of root vectors, with a property of the path kept along the strings. -/
theorem exists_root_commutator_and (hC : C.IsFiniteType) (hq : ∀ i, ¬ IsOfFinOrder (qPow C q i))
    (P : List I → I → ℂ → Prop)
    (hP0 : ∀ j, P [] j ((qPow C q j : ℂ) - ((qPow C q j)⁻¹ : ℂˣ))⁻¹)
    (hP : ∀ (i : I) (l : List I) (j : I) (lam : ℂ) (M : ℕ),
      (∀ (A : Type u) [Ring A] [Algebra ℂ A] (π : QuantumAffine C q →ₐ[ℂ] A),
        π (cHalf C q 1) = 1 →
        adRaise (π (x C q 1 i 0)) (kImage π i)
          (π (l.foldr (wOperator C q (-1)) (x C q (-1) j 1))) = 0) →
      P l j lam → P (List.replicate M i ++ l) j
        (lam * commutatorFactor (qPow C q i) (C.toWeight (-pathSum l j) i) M))
    {β : I → ℤ} (hβ : β ∈ C.roots) (hnn : 0 ≤ β) :
    ∃ (l : List I) (j : I) (lam : ℂ), lam ≠ 0 ∧ P l j lam ∧ pathSum l j = β ∧
      (∀ l', l' <:+ l → pathSum l' j ∈ C.roots) ∧
      ∀ (A : Type u) [Ring A] [Algebra ℂ A]
        (π : QuantumAffine C q →ₐ[ℂ] A), π (cHalf C q 1) = 1 →
        π (l.foldr (wOperator C q (-1)) (x C q (-1) j 1)) *
            π (l.foldr (wOperator C q 1) (x C q 1 j (-1))) -
          π (l.foldr (wOperator C q 1) (x C q 1 j (-1))) *
            π (l.foldr (wOperator C q (-1)) (x C q (-1) j 1)) =
          lam • ((((Units.map (π : QuantumAffine C q →* A) (kWeight C q β))⁻¹ : Aˣ) : A) -
            (Units.map (π : QuantumAffine C q →* A) (kWeight C q β) : A)) := by
  classical
  induction hn : (∑ a, β a).toNat using Nat.strong_induction_on generalizing β with
  | _ n ih =>
    have hβ0 : β ≠ 0 := CartanDatum.ne_zero_of_mem_roots hβ
    obtain ⟨i, hi⟩ : ∃ i, 0 < C.toWeight β i := by
      by_contra h
      push Not at h
      refine (hC β hβ0).not_ge (Finset.sum_nonpos fun i _ => ?_)
      exact mul_nonpos_of_nonneg_of_nonpos (hnn i)
        (mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) (h i))
    by_cases hsimple : β = Pi.single i 1
    · refine ⟨[], i, ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ))⁻¹, inv_ne_zero (by
        rw [Units.val_inv_eq_inv_val]; exact sub_inv_ne_zero_of_not_isOfFinOrder (hq i)), hP0 i,
        by rw [hsimple, pathSum_nil],
        fun l' hl' => ?_, fun A _ _ π hπ => ?_⟩
      · rw [List.suffix_nil.1 hl', pathSum_nil]; exact hsimple ▸ hβ
      · rw [List.foldr_nil, List.foldr_nil, ← neg_sub, map_x_commutator hπ, neg_add_cancel,
          phi_zero, phi_zero, hsimple, kWeight_single, zpow_one, ← smul_neg, neg_sub]
        rfl
    obtain ⟨a, hai, haβ⟩ : ∃ a, a ≠ i ∧ 0 < β a := by
      by_contra h
      push Not at h
      have hβi : β = β i • Pi.single i 1 := funext fun a => by
        rcases eq_or_ne a i with rfl | ha
        · simp
        · simp [Pi.single_eq_of_ne ha, le_antisymm (h a ha) (hnn a)]
      rcases hC.eq_one_or_neg_one_of_smul_single_mem_roots (hβi ▸ hβ) with h1 | h1
      · exact hsimple (by rw [hβi, h1, one_smul])
      · have := hnn i; simp [h1] at this
    set α : I → ℤ := Pi.single i 1 with hα
    have hpos : ∀ m : ℕ, β - (m : ℤ) • α ∈ C.roots → 0 ≤ β - (m : ℤ) • α := fun m hm => by
      refine (hC.nonneg_or_nonpos_of_mem_roots hm).resolve_right fun h => ?_
      have := h a
      simp [hα, Pi.single_eq_of_ne hai] at this
      omega
    have hex : ∃ m : ℕ, β - (m : ℤ) • α ∉ C.roots := by
      refine ⟨(β i).toNat + 1, fun h => ?_⟩
      have := hpos _ h i
      simp [hα] at this
    have hfirst : β - ((1 : ℕ) : ℤ) • α ∈ C.roots := by
      rw [Nat.cast_one, one_smul]
      refine hC.sub_mem_roots hβ (C.single_mem_roots i) ?_ hsimple
      rw [C.form_toWeight_comm, C.form_single_left]
      exact mul_pos (by exact_mod_cast C.d_pos i) hi
    obtain ⟨M, hM⟩ : ∃ M, Nat.find hex = M + 1 := Nat.exists_eq_succ_of_ne_zero fun h => by
      have := Nat.find_spec hex
      rw [h] at this
      simp [hβ] at this
    have hin : ∀ m ≤ M, β - (m : ℤ) • α ∈ C.roots := fun m hm =>
      not_not.1 (Nat.find_min hex (by omega))
    have hout : β - ((M + 1 : ℕ) : ℤ) • α ∉ C.roots := hM ▸ Nat.find_spec hex
    have hM0 : 1 ≤ M := by
      by_contra h
      obtain rfl : M = 0 := by omega
      exact hout hfirst
    set β₀ := β - (M : ℤ) • α with hβ₀
    obtain ⟨l, j, lam, hlam, hPl, hsum, hpath, hcom⟩ := ih (∑ a, β₀ a).toNat (by
      have h1 : ∑ a, β₀ a = ∑ a, β a - M := by
        simp [hβ₀, hα, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have h2 : (0 : ℤ) ≤ ∑ a, β₀ a := Finset.sum_nonneg fun a _ => hpos M (hin M le_rfl) a
      omega) (hin M le_rfl) (hpos M (hin M le_rfl)) rfl
    have hsum' : ∀ m : ℕ,
        pathSum (List.replicate m i ++ l) j = β - ((M : ℤ) - m) • α := fun m => by
      rw [pathSum_replicate_append, hsum, sub_smul, ← hα]; abel
    have hbot : ∀ {A : Type u} [Ring A] [Algebra ℂ A] {W : (I → ℤ) → Submodule ℂ A} {E F : I →
        End ℂ A} {X : I → A},
        DegreeOne C (qPow C q) W E F X →
          E i (l.foldr (fun i => ⇑(F i)) (X j)) = 0 := by
      intro A _ _ W E F X D
      have hmem := (D.string_part i).raise_mem _ _ (foldr_mem_part D j l)
      suffices h : DegreeOne.part E F X (-(β₀ - α)) = ⊥ by
        rw [hsum, show -β₀ + Pi.single i 1 = -(β₀ - α) by rw [hα]; abel, h] at hmem
        exact (Submodule.mem_bot ℂ).1 hmem
      have hb : β₀ - α = β - ((M + 1 : ℕ) : ℤ) • α := by
        rw [hβ₀, Nat.cast_succ, add_smul, one_smul, sub_sub]
      have hβa : 0 < (β₀ - α) a := by
        rw [hb]; simpa [hα, Pi.single_eq_of_ne hai] using haβ
      by_cases h0 : 0 ≤ β₀ - α
      · by_contra hne
        refine hout (hb ▸ (D.finrank_part_le_one hC h0 (fun h => ?_) hne).1)
        rw [h] at hβa; exact lt_irrefl _ hβa
      · refine DegreeOne.part_eq_bot (fun h => ?_) fun h => h0 (neg_nonpos.1 h)
        have := neg_nonneg.1 h a
        simp only [Pi.zero_apply] at this
        omega
    refine ⟨List.replicate M i ++ l, j,
      lam * commutatorFactor (qPow C q i) (C.toWeight (-β₀) i) M,
      mul_ne_zero hlam (commutatorFactor_ne_zero (hq i) ?_),
      (by
        have h := hP i l j lam M (fun A _ _ π hπ => by
          rw [map_foldr_lowering]; exact hbot (degreeOne_lowering hπ hC hq)) hPl
        rwa [hsum] at h),
      by simp [hsum' M],
      fun l' hl' => ?_, fun A _ _ π hπ => ?_⟩
    · have hne : ∀ t : ℤ, β ≠ t • Pi.single i 1 := fun t h => by
        have := congrFun h a
        simp [Pi.single_eq_of_ne hai] at this
        omega
      have hle : C.toWeight β i ≤ M := by
        by_contra h
        exact hout (sub_smul_single_mem_roots hC hβ i hne (by push_cast; omega))
      rw [hβ₀, C.toWeight_neg, Pi.neg_apply, C.toWeight_sub, C.toWeight_smul, Pi.sub_apply,
        Pi.smul_apply, hα, ChevalleyTriples.toWeight_single_apply, C.cartan_diag, smul_eq_mul]
      omega
    · rcases suffix_replicate_append hl' with h | ⟨m, hm, rfl⟩
      · exact hpath l' h
      · rw [hsum' m, show (M : ℤ) - m = ((M - m : ℕ) : ℤ) by omega]
        exact hin _ (by omega)
    · have D := degreeOne_lowering hπ hC hq
      have D' := degreeOne_raising hπ hC hq
      have ha := adIntegrable_le _ (D.part_le _ (foldr_mem_part D j l))
      have hb := adIntegrable_le _ (D'.part_le _ (foldr_mem_part D' j l))
      rw [hsum] at ha hb
      set K := Units.map (π : QuantumAffine C q →* A) (kWeight C q β₀) with hK
      have hkey := (chevalleyTriples π).lower_pow_commutator (chevalleyTriples_swap π) hq i
        ha hb (hbot D) (hbot D') (K := K) ?_ ?_ ?_
        (by simpa only [map_foldr_lowering, map_foldr_raising] using hcom A π hπ) M
      · have hprod : kImage π i ^ M * K =
            Units.map (π : QuantumAffine C q →* A) (kWeight C q β) := by
          rw [show kWeight C q β = kUnit C q i ^ M * kWeight C q β₀ by
            rw [← zpow_natCast, ← kWeight_single, ← kWeight_add]
            congr 1
            rw [hβ₀, hα, ← Pi.single_smul', smul_eq_mul, mul_one]; abel, map_mul, map_pow]
          rfl
        rw [hprod] at hkey
        simpa only [map_foldr_lowering, map_foldr_raising, foldr_replicate_append] using hkey
      · exact Units.ext ((commute_k_kWeight 1 i β₀).symm.map π).eq
      · rw [C.toWeight_neg, Pi.neg_apply, neg_neg]
        have h := congrArg π (kWeight_mul_x (C := C) (q := q) β₀ 1 i)
        rw [map_mul, map_smul, map_mul, Units.val_one, one_mul] at h
        exact h
      · rw [C.toWeight_neg, Pi.neg_apply]
        have h := congrArg π (kWeight_mul_x (C := C) (q := q) β₀ (-1) i)
        rw [map_mul, map_smul, map_mul, Units.val_neg, Units.val_one, neg_one_mul] at h
        exact h

/-- **The commutators of root vectors.** Every positive root has a path along which the two root
vectors have a commutator proportional to `k_β⁻¹ - k_β`, with a factor not depending on the
algebra. -/
theorem exists_root_commutator (hC : C.IsFiniteType) (hq : ∀ i, ¬ IsOfFinOrder (qPow C q i))
    {β : I → ℤ} (hβ : β ∈ C.roots) (hnn : 0 ≤ β) :
    ∃ (l : List I) (j : I) (lam : ℂ), lam ≠ 0 ∧ pathSum l j = β ∧
      (∀ l', l' <:+ l → pathSum l' j ∈ C.roots) ∧
      ∀ (A : Type u) [Ring A] [Algebra ℂ A]
        (π : QuantumAffine C q →ₐ[ℂ] A), π (cHalf C q 1) = 1 →
        π (l.foldr (wOperator C q (-1)) (x C q (-1) j 1)) *
            π (l.foldr (wOperator C q 1) (x C q 1 j (-1))) -
          π (l.foldr (wOperator C q 1) (x C q 1 j (-1))) *
            π (l.foldr (wOperator C q (-1)) (x C q (-1) j 1)) =
          lam • ((((Units.map (π : QuantumAffine C q →* A) (kWeight C q β))⁻¹ : Aˣ) : A) -
            (Units.map (π : QuantumAffine C q →* A) (kWeight C q β) : A)) := by
  obtain ⟨l, j, lam, hlam, -, h⟩ :=
    exists_root_commutator_and.{u} hC hq (fun _ _ _ => True) (fun _ => trivial)
      (fun _ _ _ _ _ _ _ => trivial) hβ hnn
  exact ⟨l, j, lam, hlam, h⟩

/-- The path to the highest root, with a property kept along the strings. -/
theorem exists_path_commutator_and (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hq : ∀ i, ¬ IsOfFinOrder (qPow C q i)) (P : List I → I → ℂ → Prop)
    (hP0 : ∀ j, P [] j ((qPow C q j : ℂ) - ((qPow C q j)⁻¹ : ℂˣ))⁻¹)
    (hP : ∀ (i : I) (l : List I) (j : I) (lam : ℂ) (M : ℕ),
      (∀ (A : Type u) [Ring A] [Algebra ℂ A] (π : QuantumAffine C q →ₐ[ℂ] A),
        π (cHalf C q 1) = 1 →
        adRaise (π (x C q 1 i 0)) (kImage π i)
          (π (l.foldr (wOperator C q (-1)) (x C q (-1) j 1))) = 0) →
      P l j lam → P (List.replicate M i ++ l) j
        (lam * commutatorFactor (qPow C q i) (C.toWeight (-pathSum l j) i) M)) :
    ∃ (l : List I) (j : I) (lam : ℂ), lam ≠ 0 ∧ P l j lam ∧ IsHighestRootPath C l j ∧
      ∀ (A : Type u) [Ring A] [Algebra ℂ A]
        (π : QuantumAffine C q →ₐ[ℂ] A), π (cHalf C q 1) = 1 →
        π (eZero C q l j) * π (fZero C q l j) - π (fZero C q l j) * π (eZero C q l j) =
          lam • (π (kTheta C q l j (-1)) - π (kTheta C q l j 1)) := by
  have hθ := hC.isGreatest_highestRoot hind
  obtain ⟨i₀⟩ := hind.1
  have hnn : 0 ≤ C.highestRoot :=
    (Pi.single_nonneg.2 zero_le_one).trans (hθ.2 (C.single_mem_roots i₀))
  obtain ⟨l, j, lam, hlam, hPl, hsum, hpath, hcom⟩ :=
    exists_root_commutator_and.{u} hC hq P hP0 hP hθ.1 hnn
  refine ⟨l, j, lam, hlam, hPl, ⟨hpath, hsum⟩, fun A _ _ π hπ => ?_⟩
  set K := Units.map (π : QuantumAffine C q →* A) (kWeight C q C.highestRoot) with hK
  have hk : ∀ s : ℤˣ, kTheta C q l j s = (kWeight C q ((s : ℤ) • pathSum l j) : _) := fun s => rfl
  have h1 : π (kTheta C q l j 1) = K := by
    rw [hk, Units.val_one, one_smul, hsum, hK]; rfl
  have h2 : π (kTheta C q l j (-1)) = ((K⁻¹ : Aˣ) : A) := by
    rw [hk, Units.val_neg, Units.val_one, neg_one_smul, hsum, hK, ← map_inv,
      ← eq_inv_of_mul_eq_one_left (a := kWeight C q (-C.highestRoot))
        (by rw [← kWeight_add, neg_add_cancel, kWeight_zero])]
    rfl
  have hc := hcom A π hπ
  set a := π (l.foldr (wOperator C q (-1)) (x C q (-1) j 1)) with ha
  set b := π (l.foldr (wOperator C q 1) (x C q 1 j (-1))) with hb
  have hba : Commute (K : A) (b * a) := by
    refine commute_map_kWeight π ?_ _
    have h1 := adIntegrable_le _ ((degreeOne_raising hπ hC hq).part_le _
      (foldr_mem_part (degreeOne_raising hπ hC hq) j l))
    have h2 := adIntegrable_le _ ((degreeOne_lowering hπ hC hq).part_le _
      (foldr_mem_part (degreeOne_lowering hπ hC hq) j l))
    rw [← map_foldr_raising, ← hb] at h1
    rw [← map_foldr_lowering, ← ha] at h2
    rw [← neg_add_cancel (pathSum l j)]
    exact mul_mem_adWeight h1 (mem_adWeight_inv h2)
  rw [eZero, fZero, map_mul, map_mul, h1, h2, ← ha, ← hb, mul_assoc a, Units.inv_mul_cancel_left,
    mul_assoc (K : A), ← mul_assoc b, ← mul_assoc (K : A), hba.eq, Units.mul_inv_cancel_right, hc]

/-- **One path to the highest root** along which, in every finite-dimensional algebra of central
charge one, the commutator of the two affine generators is proportional to `k_θ⁻¹ - k_θ`. -/
theorem exists_path_commutator (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hq : ∀ i, ¬ IsOfFinOrder (qPow C q i)) :
    ∃ (l : List I) (j : I) (lam : ℂ), lam ≠ 0 ∧ IsHighestRootPath C l j ∧
      ∀ (A : Type u) [Ring A] [Algebra ℂ A]
        (π : QuantumAffine C q →ₐ[ℂ] A), π (cHalf C q 1) = 1 →
        π (eZero C q l j) * π (fZero C q l j) - π (fZero C q l j) * π (eZero C q l j) =
          lam • (π (kTheta C q l j (-1)) - π (kTheta C q l j 1)) := by
  obtain ⟨l, j, lam, hlam, -, h⟩ :=
    exists_path_commutator_and.{u} hC hind hq (fun _ _ _ => True) (fun _ => trivial)
      (fun _ _ _ _ _ _ _ => trivial)
  exact ⟨l, j, lam, hlam, h⟩

end QuantumGroup.QuantumAffine
