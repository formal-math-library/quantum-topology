import Canon.LinearAlgebra.RootSystem.GoodPrime
import Canon.LinearAlgebra.RootSystem.GoodPrime.Widening.Agreement

noncomputable section

open RootPairing

namespace GoodPrimeSanity

/-- The lattice `ℤ²`. -/
abbrev V := Fin 2 → ℤ

/-- The standard pairing `⟨v, c⟩ = v₀c₀ + v₁c₁` on `ℤ²`. -/
def pair (v c : V) : ℤ := v 0 * c 0 + v 1 * c 1

/-- `c ∈ ℤ²` seen as the functional `v ↦ ⟨v, c⟩`. -/
def dual : V →ₗ[ℤ] Module.Dual ℤ V :=
  LinearMap.mk₂ ℤ (fun c v => pair v c) (by intros; simp only [pair, Pi.add_apply]; ring)
    (by intros; simp only [pair, Pi.smul_apply, smul_eq_mul]; ring)
    (by intros; simp only [pair, Pi.add_apply]; ring)
    (by intros; simp only [pair, Pi.smul_apply, smul_eq_mul]; ring)

@[simp] lemma dual_apply (c v : V) : dual c v = pair v c := rfl

lemma dual_injective : Function.Injective dual := by
  intro c c' h
  have h0 := LinearMap.congr_fun h ![1, 0]
  have h1 := LinearMap.congr_fun h ![0, 1]
  simp only [dual_apply, pair, Fin.isValue, Matrix.cons_val_zero, one_mul, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, zero_mul, add_zero, zero_add] at h0 h1
  funext k
  revert k
  rw [Fin.forall_fin_two]
  exact ⟨h0, h1⟩

/-- The roots of `B₂`. -/
def rootB2 : Fin 8 → V :=
  ![![1, -1], ![0, 1], ![1, 0], ![1, 1], ![-1, 1], ![0, -1], ![-1, 0], ![-1, -1]]

/-- The coroots of `B₂`. -/
def corootB2 : Fin 8 → V :=
  ![![1, -1], ![0, 2], ![2, 0], ![1, 1], ![-1, 1], ![0, -2], ![-2, 0], ![-1, -1]]

/-- The reflection permutations of `B₂`: `reflB2 i j` indexes `s_{α_i}(α_j)`. -/
def reflB2 : Fin 8 → Fin 8 → Fin 8 :=
  ![![4, 2, 1, 3, 0, 6, 5, 7], ![3, 5, 2, 0, 7, 1, 6, 4], ![7, 1, 6, 4, 3, 5, 2, 0],
    ![0, 6, 5, 7, 4, 2, 1, 3], ![4, 2, 1, 3, 0, 6, 5, 7], ![3, 5, 2, 0, 7, 1, 6, 4],
    ![7, 1, 6, 4, 3, 5, 2, 0], ![0, 6, 5, 7, 4, 2, 1, 3]]

lemma reflB2_involutive (i : Fin 8) : Function.Involutive (reflB2 i) := by
  have h : ∀ i x, reflB2 i (reflB2 i x) = x := by decide
  exact h i

lemma rootB2_injective : Function.Injective rootB2 := by decide

lemma corootB2_injective : Function.Injective corootB2 := by decide

/-- The root pairing of type `B₂` on `ℤ²`. -/
def B2 : RootPairing (Fin 8) ℤ V (Module.Dual ℤ V) where
  toLinearMap := Module.Dual.eval ℤ V
  root := ⟨rootB2, rootB2_injective⟩
  coroot := ⟨fun i => dual (corootB2 i), dual_injective.comp corootB2_injective⟩
  root_coroot_two i := by
    change pair (rootB2 i) (corootB2 i) = 2
    revert i
    decide
  reflectionPerm i := Function.Involutive.toPerm (reflB2 i) (reflB2_involutive i)
  reflectionPerm_root i j := by
    change rootB2 j - pair (rootB2 j) (corootB2 i) • rootB2 i = rootB2 (reflB2 i j)
    revert i j
    decide
  reflectionPerm_coroot i j := by
    change dual (corootB2 j) - pair (rootB2 i) (corootB2 j) • dual (corootB2 i) =
      dual (corootB2 (reflB2 i j))
    rw [← map_smul, ← map_sub]
    congr 1
    revert i j
    decide

lemma B2_root_apply (i : Fin 8) : B2.root i = rootB2 i := rfl

lemma B2_coroot_apply (i : Fin 8) : B2.coroot i = dual (corootB2 i) := rfl

lemma pairingIn_B2 (i j : Fin 8) : B2.pairingIn ℤ i j = pair (rootB2 i) (corootB2 j) := by
  have h := B2.algebraMap_pairingIn ℤ i j
  rw [Algebra.algebraMap_self_apply] at h
  rw [h, ← root_coroot_eq_pairing]
  rfl

/-- The cone `ℕα₁ + ℕα₂ = {v | 0 ≤ v₀, 0 ≤ v₀ + v₁}`. -/
def coneB2 : AddSubmonoid V where
  carrier := {v | 0 ≤ v 0 ∧ 0 ≤ v 0 + v 1}
  add_mem' := by
    rintro a b ⟨ha0, ha1⟩ ⟨hb0, hb1⟩
    show 0 ≤ (a + b) 0 ∧ 0 ≤ (a + b) 0 + (a + b) 1
    simp only [Pi.add_apply]
    exact ⟨by omega, by omega⟩
  zero_mem' := by simp only [Fin.isValue, Set.mem_ofPred_eq, Pi.zero_apply, Std.le_refl, add_zero,
      and_self]

lemma mem_closure_B2 (v : V) :
    v ∈ AddSubmonoid.closure (B2.root '' {0, 1}) ↔ 0 ≤ v 0 ∧ 0 ≤ v 0 + v 1 := by
  constructor
  · intro hv
    have hle : AddSubmonoid.closure (B2.root '' {0, 1}) ≤ coneB2 := by
      rw [AddSubmonoid.closure_le]
      rintro _ ⟨j, hj, rfl⟩
      rcases hj with rfl | rfl
      · exact (by decide : 0 ≤ rootB2 0 0 ∧ 0 ≤ rootB2 0 0 + rootB2 0 1)
      · exact (by decide : 0 ≤ rootB2 1 0 ∧ 0 ≤ rootB2 1 0 + rootB2 1 1)
    exact hle hv
  · rintro ⟨h0, h1⟩
    have hv : v = (v 0).toNat • B2.root 0 + (v 0 + v 1).toNat • B2.root 1 := by
      funext k
      revert k
      rw [Fin.forall_fin_two]
      simp only [Fin.isValue, B2_root_apply, rootB2, Int.reduceNeg, Matrix.cons_val_zero,
          Matrix.smul_cons, Int.nsmul_eq_mul, Int.toNat_of_nonneg h0, mul_one, mul_neg,
          Matrix.smul_empty, Matrix.cons_val_one, nsmul_zero, Int.toNat_of_nonneg h1, Pi.add_apply,
          add_zero, Matrix.cons_val_fin_one, neg_add_cancel_left, and_self]
    rw [hv]
    exact add_mem (nsmul_mem (AddSubmonoid.subset_closure (Set.mem_image_of_mem B2.root
      (by simp only [Fin.isValue, Set.mem_insert_iff, Set.mem_singleton_iff, zero_ne_one,
          or_false] : (0 : Fin 8) ∈ ({0, 1} : Set (Fin 8))))) _)
      (nsmul_mem (AddSubmonoid.subset_closure (Set.mem_image_of_mem B2.root
      (by simp only [Fin.isValue, Set.mem_insert_iff, one_ne_zero, Set.mem_singleton_iff,
          or_true] : (1 : Fin 8) ∈ ({0, 1} : Set (Fin 8))))) _)

lemma coroot_mem_B2 (c : V) (n m : ℕ) (h : c = n • corootB2 0 + m • corootB2 1) :
    dual c ∈ AddSubmonoid.closure (B2.coroot '' {0, 1}) := by
  rw [h, map_add, map_nsmul, map_nsmul]
  exact add_mem (nsmul_mem (AddSubmonoid.subset_closure (Set.mem_image_of_mem B2.coroot
    (by simp only [Fin.isValue, Set.mem_insert_iff, Set.mem_singleton_iff, zero_ne_one,
        or_false] : (0 : Fin 8) ∈ ({0, 1} : Set (Fin 8))))) _)
    (nsmul_mem (AddSubmonoid.subset_closure (Set.mem_image_of_mem B2.coroot
    (by simp only [Fin.isValue, Set.mem_insert_iff, one_ne_zero, Set.mem_singleton_iff,
        or_true] : (1 : Fin 8) ∈ ({0, 1} : Set (Fin 8))))) _)

/-- The base `{α₁, α₂} = {e₁ - e₂, e₂}` of `B₂`. -/
def bB2 : B2.Base where
  support := {0, 1}
  linearIndepOn_root := by
    rw [Finset.coe_insert, Finset.coe_singleton, LinearIndepOn.pair_iff _ (by decide)]
    intro c d h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [Fin.isValue, B2_root_apply, rootB2, Int.reduceNeg, Matrix.cons_val_zero,
        Matrix.smul_cons, Int.zsmul_eq_mul, mul_one, mul_neg, Matrix.smul_empty,
        Matrix.cons_val_one, mul_zero, Pi.add_apply, add_zero, Pi.zero_apply,
        Matrix.cons_val_fin_one] at h0 h1
    exact ⟨by omega, by omega⟩
  linearIndepOn_coroot := by
    rw [Finset.coe_insert, Finset.coe_singleton, LinearIndepOn.pair_iff _ (by decide)]
    intro c d h
    have h0 := LinearMap.congr_fun h ![1, 0]
    have h1 := LinearMap.congr_fun h ![0, 1]
    simp only [Fin.isValue, B2_coroot_apply, corootB2, Int.reduceNeg, Matrix.cons_val_zero,
        Matrix.cons_val_one, LinearMap.add_apply, LinearMap.smul_apply, dual_apply, pair, mul_one,
        Matrix.cons_val_fin_one, mul_neg, neg_zero, add_zero, Int.zsmul_eq_mul, mul_zero, zero_mul,
        LinearMap.zero_apply, zero_add, one_mul] at h0 h1
    exact ⟨by omega, by omega⟩
  root_mem_or_neg_mem i := by
    rw [Finset.coe_insert, Finset.coe_singleton, mem_closure_B2, mem_closure_B2, B2_root_apply]
    revert i
    decide
  coroot_mem_or_neg_mem i := by
    rw [Finset.coe_insert, Finset.coe_singleton, B2_coroot_apply, ← map_neg]
    fin_cases i
    · exact Or.inl (coroot_mem_B2 _ 1 0 (by decide))
    · exact Or.inl (coroot_mem_B2 _ 0 1 (by decide))
    · exact Or.inl (coroot_mem_B2 _ 2 1 (by decide))
    · exact Or.inl (coroot_mem_B2 _ 1 1 (by decide))
    · exact Or.inr (coroot_mem_B2 _ 1 0 (by decide))
    · exact Or.inr (coroot_mem_B2 _ 0 1 (by decide))
    · exact Or.inr (coroot_mem_B2 _ 2 1 (by decide))
    · exact Or.inr (coroot_mem_B2 _ 1 1 (by decide))

lemma support_bB2 : bB2.support = {0, 1} := rfl

lemma mem_closure_bB2 (v : V) :
    v ∈ AddSubmonoid.closure (B2.root '' bB2.support) ↔ 0 ≤ v 0 ∧ 0 ≤ v 0 + v 1 := by
  rw [support_bB2, Finset.coe_insert, Finset.coe_singleton]
  exact mem_closure_B2 v

/-- The coefficients of the highest root `α₁ + 2α₂` of `B₂` in the simple roots. -/
lemma repr_bB2_three (k : bB2.support) :
    bB2.toWeightBasisInt.repr (B2.rootSpanMem ℤ 3) k = if (k : Fin 8) = 0 then 1 else 2 := by
  have h : B2.rootSpanMem ℤ 3 = bB2.toWeightBasisInt ⟨0, by simp only [support_bB2, Fin.isValue,
      Finset.mem_insert, Finset.mem_singleton, zero_ne_one, or_false]⟩ +
      (2 : ℤ) • bB2.toWeightBasisInt ⟨1, by simp only [support_bB2, Fin.isValue, Finset.mem_insert,
          one_ne_zero, Finset.mem_singleton, or_true]⟩ := by
    apply Subtype.ext
    simp only [Submodule.coe_add, Submodule.coe_smul, Base.coe_toWeightBasisInt_apply,
      B2_root_apply]
    decide
  rw [h, map_add, map_smul, Module.Basis.repr_self, Module.Basis.repr_self]
  obtain ⟨k, hk⟩ := k
  simp only [support_bB2, Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl <;> simp only [Fin.isValue, Finsupp.smul_single, Int.zsmul_eq_mul,
      mul_one, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same, Finsupp.single_apply,
      ↓reduceIte, add_eq_left, ite_eq_right_iff, OfNat.ofNat_ne_zero, imp_false, ne_eq, one_ne_zero,
      add_eq_right] <;>
    exact fun h => absurd (congrArg Subtype.val h)
      (by first | (show ¬ (1 : Fin 8) = 0; decide) | (show ¬ (0 : Fin 8) = 1; decide))

/-- `e₁ - e₂ ↦ 0`, `e₂ ↦ 1`: the simple roots of `B₂` indexed by `Fin 2`. -/
def eB2 : Fin 2 ≃ bB2.support where
  toFun k := ⟨![0, 1] k, by fin_cases k <;> simp only [support_bB2, Fin.isValue,
      Nat.succ_eq_add_one, Nat.reduceAdd, Fin.zero_eta, Matrix.cons_val_zero, Finset.mem_insert,
      Finset.mem_singleton, zero_ne_one, or_false, Fin.mk_one, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, one_ne_zero, or_true]⟩
  invFun x := if (x : Fin 8) = 0 then 0 else 1
  left_inv k := by fin_cases k <;> rfl
  right_inv := by
    rintro ⟨x, hx⟩
    simp only [support_bB2, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> rfl

lemma det_bB2 : bB2.cartanMatrix.det = 2 := by
  rw [← Matrix.det_submatrix_equiv_self eB2, Matrix.det_fin_two]
  simp only [Matrix.submatrix_apply, Base.cartanMatrixIn_def, pairingIn_B2]
  decide

/-- The roots `±(e₁ - e₂)`, which are also the coroots. -/
def rootA1 : Fin 2 → V := ![![1, -1], ![-1, 1]]

lemma rootA1_injective : Function.Injective rootA1 := by decide

lemma swapA1_involutive : Function.Involutive (![1, 0] : Fin 2 → Fin 2) := by
  intro x
  revert x
  decide

/-- The root pairing of type `A₁` (of `GL₂`) on `ℤ²`. -/
def A1 : RootPairing (Fin 2) ℤ V (Module.Dual ℤ V) where
  toLinearMap := Module.Dual.eval ℤ V
  root := ⟨rootA1, rootA1_injective⟩
  coroot := ⟨fun i => dual (rootA1 i), dual_injective.comp rootA1_injective⟩
  root_coroot_two i := by
    change pair (rootA1 i) (rootA1 i) = 2
    revert i
    decide
  reflectionPerm _ := Function.Involutive.toPerm _ swapA1_involutive
  reflectionPerm_root i j := by
    change rootA1 j - pair (rootA1 j) (rootA1 i) • rootA1 i = rootA1 (![1, 0] j)
    revert i j
    decide
  reflectionPerm_coroot i j := by
    change dual (rootA1 j) - pair (rootA1 i) (rootA1 j) • dual (rootA1 i) =
      dual (rootA1 (![1, 0] j))
    rw [← map_smul, ← map_sub]
    congr 1
    revert i j
    decide

lemma pairingIn_A1 (i j : Fin 2) : A1.pairingIn ℤ i j = pair (rootA1 i) (rootA1 j) := by
  have h := A1.algebraMap_pairingIn ℤ i j
  rw [Algebra.algebraMap_self_apply] at h
  rw [h, ← root_coroot_eq_pairing]
  rfl

/-- The base `{e₁ - e₂}` of `A₁`. -/
def bA1 : A1.Base where
  support := {0}
  linearIndepOn_root := by
    rw [Finset.coe_singleton, linearIndepOn_singleton_iff]
    exact (by decide : rootA1 0 ≠ 0)
  linearIndepOn_coroot := by
    rw [Finset.coe_singleton, linearIndepOn_singleton_iff]
    intro h
    have := LinearMap.congr_fun h ![1, 0]
    simp only [A1, rootA1, Int.reduceNeg, Fin.isValue, Function.Embedding.coeFn_mk,
        Matrix.cons_val_zero, dual_apply, pair, mul_one, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, mul_neg, neg_zero, add_zero, LinearMap.zero_apply,
        one_ne_zero] at this
  root_mem_or_neg_mem i := by
    fin_cases i
    · exact Or.inl (AddSubmonoid.subset_closure ⟨0, by simp only [Fin.isValue, Finset.coe_singleton,
        Set.mem_singleton_iff], rfl⟩)
    · refine Or.inr ?_
      change -A1.root 1 ∈ _
      rw [show -A1.root 1 = A1.root 0 from (by decide : -rootA1 1 = rootA1 0)]
      exact AddSubmonoid.subset_closure ⟨0, by simp only [Fin.isValue, Finset.coe_singleton,
          Set.mem_singleton_iff], rfl⟩
  coroot_mem_or_neg_mem i := by
    fin_cases i
    · exact Or.inl (AddSubmonoid.subset_closure ⟨0, by simp only [Fin.isValue, Finset.coe_singleton,
        Set.mem_singleton_iff], rfl⟩)
    · refine Or.inr ?_
      change -dual (rootA1 1) ∈ _
      rw [← map_neg, show -rootA1 1 = rootA1 0 by decide]
      exact AddSubmonoid.subset_closure ⟨0, by simp only [Fin.isValue, Finset.coe_singleton,
          Set.mem_singleton_iff], rfl⟩

lemma support_bA1 : bA1.support = {0} := rfl

/-- The roots of `A₁ × A₁`, indexed `0 ↦ e₁`, `1 ↦ e₂` (simple), `2 ↦ -e₁`, `3 ↦ -e₂`. -/
def rootAA : Fin 4 → V := ![![1, 0], ![0, 1], ![-1, 0], ![0, -1]]

/-- The coroots of `A₁ × A₁`. -/
def corootAA : Fin 4 → V := ![![2, 0], ![0, 2], ![-2, 0], ![0, -2]]

/-- The reflection permutations of `A₁ × A₁`: `reflAA i j` indexes `s_{α_i}(α_j)`. -/
def reflAA : Fin 4 → Fin 4 → Fin 4 :=
  ![![2, 1, 0, 3], ![0, 3, 2, 1], ![2, 1, 0, 3], ![0, 3, 2, 1]]

lemma reflAA_involutive (i : Fin 4) : Function.Involutive (reflAA i) := by
  have h : ∀ i x, reflAA i (reflAA i x) = x := by decide
  exact h i

lemma rootAA_injective : Function.Injective rootAA := by decide

lemma corootAA_injective : Function.Injective corootAA := by decide

/-- The root pairing of type `A₁ × A₁` on `ℤ²`. -/
def AA : RootPairing (Fin 4) ℤ V (Module.Dual ℤ V) where
  toLinearMap := Module.Dual.eval ℤ V
  root := ⟨rootAA, rootAA_injective⟩
  coroot := ⟨fun i => dual (corootAA i), dual_injective.comp corootAA_injective⟩
  root_coroot_two i := by
    change pair (rootAA i) (corootAA i) = 2
    revert i
    decide
  reflectionPerm i := Function.Involutive.toPerm (reflAA i) (reflAA_involutive i)
  reflectionPerm_root i j := by
    change rootAA j - pair (rootAA j) (corootAA i) • rootAA i = rootAA (reflAA i j)
    revert i j
    decide
  reflectionPerm_coroot i j := by
    change dual (corootAA j) - pair (rootAA i) (corootAA j) • dual (corootAA i) =
      dual (corootAA (reflAA i j))
    rw [← map_smul, ← map_sub]
    congr 1
    revert i j
    decide

lemma AA_root_apply (i : Fin 4) : AA.root i = rootAA i := rfl

lemma AA_coroot_apply (i : Fin 4) : AA.coroot i = dual (corootAA i) := rfl

lemma pairingIn_AA (i j : Fin 4) : AA.pairingIn ℤ i j = pair (rootAA i) (corootAA j) := by
  have h := AA.algebraMap_pairingIn ℤ i j
  rw [Algebra.algebraMap_self_apply] at h
  rw [h, ← root_coroot_eq_pairing]
  rfl

lemma mem_closure_AA (v : V) :
    v ∈ AddSubmonoid.closure (AA.root '' {0, 1}) ↔ 0 ≤ v 0 ∧ 0 ≤ v 1 := by
  rw [Set.image_insert_eq, Set.image_singleton, AddSubmonoid.mem_closure_pair]
  constructor
  · rintro ⟨m, n, rfl⟩
    simp only [Fin.isValue, AA_root_apply, rootAA, Int.reduceNeg, Matrix.cons_val_zero,
        Matrix.smul_cons, Int.nsmul_eq_mul, mul_one, nsmul_zero, Matrix.smul_empty,
        Matrix.cons_val_one, Pi.add_apply, add_zero, Nat.cast_nonneg, Matrix.cons_val_fin_one,
        zero_add, and_self]
  · rintro ⟨h0, h1⟩
    refine ⟨(v 0).toNat, (v 1).toNat, ?_⟩
    funext k
    revert k
    rw [Fin.forall_fin_two]
    simp only [Fin.isValue, AA_root_apply, rootAA, Int.reduceNeg, Matrix.cons_val_zero,
        Matrix.smul_cons, Int.nsmul_eq_mul, Int.toNat_of_nonneg h0, mul_one, nsmul_zero,
        Matrix.smul_empty, Matrix.cons_val_one, Int.toNat_of_nonneg h1, Pi.add_apply, add_zero,
        Matrix.cons_val_fin_one, zero_add, and_self]

lemma coroot_mem_AA (c : V) (n m : ℕ) (h : c = n • corootAA 0 + m • corootAA 1) :
    dual c ∈ AddSubmonoid.closure (AA.coroot '' {0, 1}) := by
  rw [h, map_add, map_nsmul, map_nsmul]
  exact add_mem (nsmul_mem (AddSubmonoid.subset_closure (Set.mem_image_of_mem AA.coroot
    (by simp only [Fin.isValue, Set.mem_insert_iff, Set.mem_singleton_iff, zero_ne_one,
        or_false] : (0 : Fin 4) ∈ ({0, 1} : Set (Fin 4))))) _)
    (nsmul_mem (AddSubmonoid.subset_closure (Set.mem_image_of_mem AA.coroot
    (by simp only [Fin.isValue, Set.mem_insert_iff, one_ne_zero, Set.mem_singleton_iff,
        or_true] : (1 : Fin 4) ∈ ({0, 1} : Set (Fin 4))))) _)

/-- The base `{e₁, e₂}` of `A₁ × A₁`. -/
def bAA : AA.Base where
  support := {0, 1}
  linearIndepOn_root := by
    rw [Finset.coe_insert, Finset.coe_singleton, LinearIndepOn.pair_iff _ (by decide)]
    intro c d h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [Fin.isValue, AA_root_apply, rootAA, Int.reduceNeg, Matrix.cons_val_zero,
        Matrix.smul_cons, Int.zsmul_eq_mul, mul_one, mul_zero, Matrix.smul_empty,
        Matrix.cons_val_one, Pi.add_apply, add_zero, Pi.zero_apply, Matrix.cons_val_fin_one,
        zero_add] at h0 h1
    exact ⟨h0, h1⟩
  linearIndepOn_coroot := by
    rw [Finset.coe_insert, Finset.coe_singleton, LinearIndepOn.pair_iff _ (by decide)]
    intro c d h
    have h0 := LinearMap.congr_fun h ![1, 0]
    have h1 := LinearMap.congr_fun h ![0, 1]
    simp only [Fin.isValue, AA_coroot_apply, corootAA, Int.reduceNeg, Matrix.cons_val_zero,
        Matrix.cons_val_one, LinearMap.add_apply, LinearMap.smul_apply, dual_apply, pair, one_mul,
        Matrix.cons_val_fin_one, mul_zero, add_zero, Int.zsmul_eq_mul, zero_mul,
        LinearMap.zero_apply, mul_eq_zero, OfNat.ofNat_ne_zero, or_false, zero_add] at h0 h1
    exact ⟨h0, h1⟩
  root_mem_or_neg_mem i := by
    rw [Finset.coe_insert, Finset.coe_singleton, mem_closure_AA, mem_closure_AA, AA_root_apply]
    revert i
    decide
  coroot_mem_or_neg_mem i := by
    rw [Finset.coe_insert, Finset.coe_singleton, AA_coroot_apply, ← map_neg]
    fin_cases i
    · exact Or.inl (coroot_mem_AA _ 1 0 (by decide))
    · exact Or.inl (coroot_mem_AA _ 0 1 (by decide))
    · exact Or.inr (coroot_mem_AA _ 1 0 (by decide))
    · exact Or.inr (coroot_mem_AA _ 0 1 (by decide))

lemma support_bAA : bAA.support = {0, 1} := rfl

lemma mem_closure_bAA (v : V) :
    v ∈ AddSubmonoid.closure (AA.root '' bAA.support) ↔ 0 ≤ v 0 ∧ 0 ≤ v 1 := by
  rw [support_bAA, Finset.coe_insert, Finset.coe_singleton]
  exact mem_closure_AA v

/-- `e₁ ↦ 0`, `e₂ ↦ 1`: the simple roots of `A₁ × A₁` indexed by `Fin 2`. -/
def eAA : Fin 2 ≃ bAA.support where
  toFun k := ⟨![0, 1] k, by fin_cases k <;> simp only [support_bAA, Fin.isValue,
      Nat.succ_eq_add_one, Nat.reduceAdd, Fin.zero_eta, Matrix.cons_val_zero, Finset.mem_insert,
      Finset.mem_singleton, zero_ne_one, or_false, Fin.mk_one, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, one_ne_zero, or_true]⟩
  invFun x := if (x : Fin 4) = 0 then 0 else 1
  left_inv k := by fin_cases k <;> rfl
  right_inv := by
    rintro ⟨x, hx⟩
    simp only [support_bAA, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> rfl

lemma det_bAA : bAA.cartanMatrix.det = 4 := by
  rw [← Matrix.det_submatrix_equiv_self eAA, Matrix.det_fin_two]
  simp only [Matrix.submatrix_apply, Base.cartanMatrixIn_def, pairingIn_AA]
  decide

/-- The highest short root of `B₂` is `e₁ = α₁ + α₂`. -/
theorem isHighestShortRoot_bB2_two : bB2.IsHighestShortRoot 2 := by
  simp only [Base.IsHighestShortRoot, pairingIn_B2, B2_root_apply, mem_closure_bB2]
  decide

/-- Non-instance: the highest root `e₁ + e₂ = α₁ + 2α₂` of `B₂` is long, so it is not `α₀`. -/
theorem not_isHighestShortRoot_bB2_three : ¬ bB2.IsHighestShortRoot 3 := by
  simp only [Base.IsHighestShortRoot, pairingIn_B2, B2_root_apply, mem_closure_bB2]
  decide

/-- Non-instance: the short simple root `e₂ = α₂` of `B₂` is short but not the highest one. -/
theorem not_isHighestShortRoot_bB2_one : ¬ bB2.IsHighestShortRoot 1 := by
  simp only [Base.IsHighestShortRoot, pairingIn_B2, B2_root_apply, mem_closure_bB2]
  decide

/-- Degenerate (simply laced): in `A₁` every root is short and `α₀` is the highest root `α`. -/
theorem isHighestShortRoot_bA1_zero : bA1.IsHighestShortRoot 0 := by
  refine ⟨fun j => ?_, fun j _ => ?_⟩
  · rw [pairingIn_A1, pairingIn_A1]
    revert j
    decide
  · fin_cases j
    · simp only [Fin.isValue, Fin.zero_eta, sub_self, zero_mem]
    · change A1.root 0 - A1.root 1 ∈ _
      rw [show A1.root 0 - A1.root 1 = 2 • A1.root 0 from
        (by decide : rootA1 0 - rootA1 1 = 2 • rootA1 0)]
      exact nsmul_mem (AddSubmonoid.subset_closure
        (Set.mem_image_of_mem A1.root
          (by simp only [support_bA1, Fin.isValue, Finset.coe_singleton,
              Set.mem_singleton_iff] : (0 : Fin 2) ∈ (bA1.support : Set (Fin 2))))) 2

/-- In `B₂` every root lies below `α₁ + 2α₂`, so `α₁ + 2α₂` is the only maximal root. -/
lemma maximal_bB2 (i : Fin 8) :
    (∀ j, B2.root j - B2.root i ∈ AddSubmonoid.closure (B2.root '' bB2.support) → j = i) ↔
      i = 3 := by
  simp only [mem_closure_bB2, B2_root_apply]
  revert i
  decide

/-- `2` is bad for `B₂` (the highest root `α₁ + 2α₂` has the coefficient `2`). -/
theorem not_isGoodPrime_bB2_two : ¬ bB2.IsGoodPrime 2 := by
  rintro ⟨-, h⟩
  have h1 := h 3 ((maximal_bB2 3).2 rfl) ⟨1, by simp only [support_bB2, Fin.isValue,
      Finset.mem_insert, one_ne_zero, Finset.mem_singleton, or_true]⟩
  rw [repr_bB2_three] at h1
  exact absurd (h1 (by decide)) (by decide)

/-- `3` is good for `B₂`. -/
theorem isGoodPrime_bB2_three : bB2.IsGoodPrime 3 := by
  refine ⟨Nat.prime_three, fun i hi k => ?_⟩
  obtain rfl := (maximal_bB2 i).1 hi
  rw [repr_bB2_three]
  split_ifs <;> decide

/-- Non-instance: `4` divides no coefficient of `α₁ + 2α₂` but is not prime, so it is not good. -/
theorem not_isGoodPrime_bB2_four : ¬ bB2.IsGoodPrime 4 := by
  rintro ⟨h, -⟩
  exact absurd h (by decide)

/-- For `A₁` (`SL₂ = SL(1·2)`), `2` is good but not very good: the Cartan determinant is
`2`. -/
theorem isGoodPrime_bA1_two_and_not_isVeryGoodPrime :
    bA1.IsGoodPrime 2 ∧ ¬ bA1.IsVeryGoodPrime 2 := by
  have hgood : bA1.IsGoodPrime 2 := by
    refine ⟨Nat.prime_two, fun i hi k => ?_⟩
    have hi0 : i = 0 := by
      refine (hi 0 ?_).symm
      fin_cases i
      · simp only [Fin.isValue, Fin.zero_eta, sub_self, zero_mem]
      · change A1.root 0 - A1.root 1 ∈ _
        rw [show A1.root 0 - A1.root 1 = 2 • A1.root 0 from
          (by decide : rootA1 0 - rootA1 1 = 2 • rootA1 0)]
        exact nsmul_mem (AddSubmonoid.subset_closure
        (Set.mem_image_of_mem A1.root
          (by simp only [support_bA1, Fin.isValue, Finset.coe_singleton,
              Set.mem_singleton_iff] : (0 : Fin 2) ∈ (bA1.support : Set (Fin 2))))) 2
    subst hi0
    have h0 : (0 : Fin 2) ∈ bA1.support := by simp only [support_bA1, Fin.isValue,
        Finset.mem_singleton]
    have hk : k = ⟨0, h0⟩ := by
      obtain ⟨k, hk⟩ := k
      simp only [support_bA1, Finset.mem_singleton] at hk
      subst hk
      rfl
    have hspan : A1.rootSpanMem ℤ 0 = bA1.toWeightBasisInt ⟨0, h0⟩ :=
      Subtype.ext (by simp only [Fin.isValue, Base.coe_toWeightBasisInt_apply])
    rw [hspan, Module.Basis.repr_self, hk, Finsupp.single_eq_same]
    decide
  refine ⟨hgood, fun ⟨_, h⟩ => h ?_⟩
  rw [Matrix.det_eq_elem_of_card_eq_one (by simp only [support_bA1, Fin.isValue,
      Finset.mem_singleton, Fintype.card_unique]) ⟨0, by simp only [support_bA1, Fin.isValue,
      Finset.mem_singleton]⟩,
    Base.cartanMatrix_apply_same]
  decide

/-- `3` is very good for `B₂` (good, and prime to the Cartan determinant `2`). -/
theorem isVeryGoodPrime_bB2_three : bB2.IsVeryGoodPrime 3 := by
  refine ⟨isGoodPrime_bB2_three, ?_⟩
  rw [det_bB2]
  decide

/-- In `A₁ × A₁` the maximal roots are the highest roots `e₁`, `e₂` of the two components. -/
lemma maximal_bAA (i : Fin 4) :
    (∀ j, AA.root j - AA.root i ∈ AddSubmonoid.closure (AA.root '' bAA.support) → j = i) ↔
      i = 0 ∨ i = 1 := by
  simp only [mem_closure_bAA, AA_root_apply]
  revert i
  decide

/-- Test (reducible): every prime is good for `A₁ × A₁` (`SL₂ × SL₂`). The highest root `e₁` of
one component has coefficient `0` on the simple root `e₂` of the other, which does not count. -/
theorem isGoodPrime_bAA (p : ℕ) (hp : p.Prime) : bAA.IsGoodPrime p := by
  refine ⟨hp, fun i hi k hk => ?_⟩
  have hi' : i ∈ bAA.support := by
    rcases (maximal_bAA i).1 hi with rfl | rfl <;> simp only [support_bAA, Fin.isValue,
        Finset.mem_insert, Finset.mem_singleton, zero_ne_one, or_false, one_ne_zero, or_true]
  have hspan : AA.rootSpanMem ℤ i = bAA.toWeightBasisInt ⟨i,
      hi'⟩ := Subtype.ext (by simp only [Base.coe_toWeightBasisInt_apply])
  rw [hspan, Module.Basis.repr_self, Finsupp.single_apply] at hk ⊢
  split_ifs at hk ⊢
  · exact absurd (by exact_mod_cast hk) hp.not_dvd_one
  · rfl

/-- Test (reducible): `2` is not very good for `A₁ × A₁` (`SL₂ × SL₂` has the factor
`SL(1·2)`; the Cartan determinant is `4`). -/
theorem not_isVeryGoodPrime_bAA_two : ¬ bAA.IsVeryGoodPrime 2 := by
  rintro ⟨-, h⟩
  rw [det_bAA] at h
  exact h (by decide)

/-- Test (reducible): `3` is very good for `A₁ × A₁` (good, and prime to the Cartan
determinant `4`). -/
theorem isVeryGoodPrime_bAA_three : bAA.IsVeryGoodPrime 3 := by
  refine ⟨isGoodPrime_bAA 3 Nat.prime_three, ?_⟩
  rw [det_bAA]
  decide

/-- Degenerate (torus): for a root pairing with no roots, a natural number is good iff it is
prime, and very good iff it is prime (the Cartan matrix is `0 × 0`, of determinant `1`). -/
theorem isGoodPrime_iff_and_isVeryGoodPrime_iff_of_isEmpty {ι R M N : Type*} [CommRing R]
    [CharZero R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {P : RootPairing ι R M N} [P.IsCrystallographic] [IsEmpty ι] [DecidableEq ι] (b : P.Base)
    (p : ℕ) : (b.IsGoodPrime p ↔ p.Prime) ∧ (b.IsVeryGoodPrime p ↔ p.Prime) := by
  have hg : b.IsGoodPrime p ↔ p.Prime := by
    simp only [Base.IsGoodPrime, IsEmpty.forall_iff, imp_self, and_true]
  have : IsEmpty b.support := ⟨fun x => isEmptyElim x.1⟩
  refine ⟨hg, ?_⟩
  rw [Base.IsVeryGoodPrime, hg, Matrix.det_isEmpty]
  exact ⟨And.left, fun hp => ⟨hp, fun h => hp.not_dvd_one (by exact_mod_cast h)⟩⟩

/-- Characterisation: `α₀` is short, `|⟨α₀, α_j^∨⟩| ≤ |⟨α_j, α₀^∨⟩|` for every root `α_j`. Catches a
definition that drops shortness (the highest root) or flips the inequality (the highest long root):
both pick the long root `α₁ + 2α₂` of `B₂`. Catalogue: rt-def-highest-short-root. -/
theorem isHighestShortRoot_short {ι R M N : Type} [CommRing R] [CharZero R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} [P.IsCrystallographic]
    (b : P.Base) (i : ι) (hi : b.IsHighestShortRoot i)
    (j : ι) : |P.pairingIn ℤ i j| ≤ |P.pairingIn ℤ j i| :=
  hi.1 j

/-- Characterisation: `α₀` lies above every short root, `α₀ - α_j ∈ ℕ·{simple roots}`. Catches the
reversed dominance order (the lowest short root `-α` of `A₁`). Catalogue:
rt-def-highest-short-root. -/
theorem isHighestShortRoot_sub_mem {ι R M N : Type} [CommRing R] [CharZero R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} [P.IsCrystallographic]
    (b : P.Base) (i : ι) (hi : b.IsHighestShortRoot i) (j : ι)
    (hj : ∀ k, |P.pairingIn ℤ j k| ≤ |P.pairingIn ℤ k j|) :
    P.root i - P.root j ∈ AddSubmonoid.closure (P.root '' b.support) :=
  hi.2 j hj

/-- Characterisation: a good prime divides no nonzero coefficient of a maximal (highest) root.
Catches reading the coefficients of the highest short root instead (`2` would be good for `B₂`).
Catalogue: rt-def-good-prime. -/
theorem isGoodPrime_not_dvd {ι R M N : Type} [CommRing R] [CharZero R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} [P.IsCrystallographic]
    (b : P.Base) (p : ℕ) (hp : b.IsGoodPrime p) (i : ι)
    (hi : ∀ j, P.root j - P.root i ∈ AddSubmonoid.closure (P.root '' b.support) → j = i)
    (k : b.support) (hk : b.toWeightBasisInt.repr (P.rootSpanMem ℤ i) k ≠ 0) :
    ¬ (p : ℤ) ∣ b.toWeightBasisInt.repr (P.rootSpanMem ℤ i) k :=
  fun h => hk (hp.2 i hi k h)

/-- Characterisation: a good prime is prime. Catches dropping primality (`4` would be good for the
empty root system). Catalogue: rt-def-good-prime. -/
theorem isGoodPrime_prime {ι R M N : Type} [CommRing R] [CharZero R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} [P.IsCrystallographic]
    (b : P.Base) (p : ℕ) (hp : b.IsGoodPrime p) : p.Prime :=
  hp.1

/-- Characterisation: a very good prime does not divide the Cartan determinant. Catches dropping
that clause (`2` would be very good for `A₁`, i.e. `SL₂ = SL(1·2)`).
Catalogue: rt-def-good-prime. -/
theorem isVeryGoodPrime_not_dvd_det {ι R M N : Type} [CommRing R] [CharZero R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} [P.IsCrystallographic]
    [DecidableEq ι] (b : P.Base) (p : ℕ) (hp : b.IsVeryGoodPrime p) :
    ¬ (p : ℤ) ∣ b.cartanMatrix.det :=
  hp.2

/-- Agreement with lengths: in an irreducible crystallographic root pairing with a root-positive
invariant form `B`, the root `α_i` is the highest short root exactly when it has minimal length
for `B` and `α_i - α_j` is a sum of simple roots for every root `α_j` of minimal length. -/
theorem isHighestShortRoot_iff_rootLength {ι R M N : Type} [CommRing R] [CharZero R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] {P : RootPairing ι R M N}
    [P.IsCrystallographic] [P.IsIrreducible] (b : P.Base) (B : P.RootPositiveForm ℤ) (i : ι) :
    b.IsHighestShortRoot i ↔
      (∀ j, B.rootLength i ≤ B.rootLength j) ∧
        ∀ j, (∀ k, B.rootLength j ≤ B.rootLength k) →
          P.root i - P.root j ∈ AddSubmonoid.closure (P.root '' b.support) :=
  Base.isHighestShortRoot_iff_rootLength b B i

/-- Uniqueness: a base has at most one highest short root. -/
theorem isHighestShortRoot_unique {ι R M N : Type} [CommRing R] [CharZero R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} [P.IsCrystallographic]
    (b : P.Base) (i i' : ι) (hi : b.IsHighestShortRoot i) (hi' : b.IsHighestShortRoot i') :
    i = i' :=
  Base.IsHighestShortRoot.eq b hi hi'

/-- In `B₂` the pairing condition of the definition picks out the roots of least Euclidean length:
`|⟨α, β^∨⟩| ≤ |⟨β, α^∨⟩|` for all roots `β` exactly when `α` is one of `±e₁`, `±e₂`, of square
length `1`, which is the least square length of a root (the roots `±e₁ ± e₂` have `2`). -/
theorem pairingIn_B2_le_iff_sq_length (i : Fin 8) :
    (∀ j, |B2.pairingIn ℤ i j| ≤ |B2.pairingIn ℤ j i|) ↔
      pair (rootB2 i) (rootB2 i) = 1 ∧
        ∀ j, pair (rootB2 i) (rootB2 i) ≤ pair (rootB2 j) (rootB2 j) := by
  simp only [pairingIn_B2]
  revert i
  decide

/-- In `B₂` the root `e₁ = α₁ + α₂` is the only highest short root. -/
theorem isHighestShortRoot_bB2_iff (i : Fin 8) : bB2.IsHighestShortRoot i ↔ i = 2 := by
  refine ⟨fun h => isHighestShortRoot_unique bB2 i 2 h isHighestShortRoot_bB2_two, ?_⟩
  rintro rfl
  exact isHighestShortRoot_bB2_two

end GoodPrimeSanity
