import Canon.Lemmas.StatementNotions.CommutingPairs.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Centralizer
import Mathlib.Tactic.NoncommRing

/-!
# The top coefficient of the Euler class

The product of the Euler factors of a flag variety has as its coefficient at the top monomial, up to
sign, the permanent of the numbers that the coroots take at the roots.

## Main results

* `StatementNotions.CommutingPairs.TriangularBasis.top_prod_eulerFactor`
-/

open TensorProduct Finset

noncomputable section

namespace StatementNotions.CommutingPairs

/-- A product of sums of elements with square zero is a permanent. -/
theorem prod_sum_smul {K R : Type*} [Field K] [CommRing R] [Algebra K R] {n : ℕ} {t : Fin n → R}
    (ht : ∀ k, t k * t k = 0) (A : Matrix (Fin n) (Fin n) K) :
    ∏ i, ∑ k, A i k • t k = A.permanent • ∏ k, t k := by
  rw [← Matrix.permanent_transpose, Matrix.permanent, sum_smul, Finset.prod_univ_sum]
  refine (sum_of_injOn (fun σ : Equiv.Perm (Fin n) => ⇑σ) DFunLike.coe_injective.injOn
    (fun σ _ => by simp) (fun p _ hp => ?_) fun σ _ => ?_).symm
  · have h1 : ¬ Function.Injective p := fun h => hp
      ⟨Equiv.ofBijective p (Finite.injective_iff_bijective.1 h), by simp, rfl⟩
    obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.1 h1
    rw [← mul_prod_erase _ _ (mem_univ i),
      ← mul_prod_erase _ _ (mem_erase.2 ⟨hne.symm, mem_univ j⟩), ← mul_assoc, smul_mul_smul_comm,
      hij, ht, smul_zero, zero_mul]
  · rw [← Equiv.prod_comp σ t]
    exact (Finset.prod_smul univ _ _).symm

section Triangular

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- A product of two vectors is central in the exterior algebra. -/
theorem ι_mul_ι_mem_center (v w : V) :
    ExteriorAlgebra.ι K v * ExteriorAlgebra.ι K w ∈ Subalgebra.center K (ExteriorAlgebra K V) := by
  have h : ∀ x y : V, ExteriorAlgebra.ι K x * ExteriorAlgebra.ι K y =
      -(ExteriorAlgebra.ι K y * ExteriorAlgebra.ι K x) := fun x y =>
    eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap x y)
  refine Subalgebra.mem_center_iff.2 fun b => ?_
  induction b using ExteriorAlgebra.induction with
  | algebraMap r => exact Algebra.commutes r _
  | ι u => rw [← mul_assoc, h u v, neg_mul, mul_assoc, h u w, mul_neg, neg_neg, mul_assoc]
  | mul a b ha hb => rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
  | add a b ha hb => rw [add_mul, mul_add, ha, hb]

/-- A product of sums of vectors with central coefficients, if the coefficients are triangular. -/
theorem prod_ofFn_sum_mul_ι : ∀ {n : ℕ} (w : Fin n → V)
    (m : Fin n → Fin n → Subalgebra.center K (ExteriorAlgebra K V)),
    (∀ i j, j < i → m i j = 0) →
    (List.ofFn fun i => ∑ j, (m i j : ExteriorAlgebra K V) * ExteriorAlgebra.ι K (w j)).prod =
      (∏ i, m i i : Subalgebra.center K (ExteriorAlgebra K V)) *
        (List.ofFn fun i => ExteriorAlgebra.ι K (w i)).prod
  | 0, w, m, _ => by simp
  | n + 1, w, m, hm => by
    have ih := prod_ofFn_sum_mul_ι (fun i => w i.succ) (fun i j => m i.succ j.succ)
      fun i j hij => hm _ _ (Fin.succ_lt_succ_iff.2 hij)
    have h1 : ∀ i : Fin n, ∑ j, (m i.succ j : ExteriorAlgebra K V) * ExteriorAlgebra.ι K (w j) =
        ∑ j : Fin n, (m i.succ j.succ : ExteriorAlgebra K V) * ExteriorAlgebra.ι K (w j.succ) :=
      fun i => by
        rw [Fin.sum_univ_succ, hm _ _ (Fin.succ_pos i), ZeroMemClass.coe_zero, zero_mul, zero_add]
    rw [List.ofFn_succ, List.prod_cons]
    simp only [h1]
    have h2 : ∀ a b c : ExteriorAlgebra K V, ∀ z : Subalgebra.center K (ExteriorAlgebra K V),
        a * b * (z * c) = a * z * (b * c) := fun a b c z => by
      rw [mul_assoc, ← mul_assoc b, Subalgebra.mem_center_iff.1 z.2 b]
      simp only [mul_assoc]
    rw [ih, sum_mul, Fin.sum_univ_succ, sum_eq_zero fun j _ => by
      rw [h2, ExteriorAlgebra.ι_mul_prod_list (fun i => w i.succ), mul_zero], add_zero, h2,
      Fin.prod_univ_succ, List.ofFn_succ, List.prod_cons]
    rfl

end Triangular

/-- In a filtered algebra a product of sums is the product of the leading terms, up to lower
degree. -/
theorem prod_add_sub_mem {K R ι : Type*} [Field K] [Ring R] [Algebra K R] {P : ℕ → Submodule K R}
    (hP : Monotone P) (h1 : 1 ∈ P 1) {a b : ι → R} (ha : ∀ i m, ∀ u ∈ P m, a i * u ∈ P m)
    (hb : ∀ i m, ∀ u ∈ P m, b i * u ∈ P (m + 1)) : ∀ l : List ι,
    (l.map fun i => a i + b i).prod - (l.map b).prod ∈ P l.length ∧
      (l.map b).prod ∈ P (l.length + 1)
  | [] => by simp [h1]
  | i :: l => by
    obtain ⟨h2, h3⟩ := prod_add_sub_mem hP h1 ha hb l
    refine ⟨?_, by simpa using hb i _ _ h3⟩
    have h4 : (a i + b i) * (l.map fun i => a i + b i).prod - b i * (l.map b).prod =
        a i * (l.map b).prod + (a i * ((l.map fun i => a i + b i).prod - (l.map b).prod) +
          b i * ((l.map fun i => a i + b i).prod - (l.map b).prod)) := by noncomm_ring
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, h4]
    exact add_mem (ha i _ _ h3) (add_mem (hP (Nat.le_succ _) (ha i _ _ h2)) (hb i _ _ h2))

section Forms

variable (K Q : Type*) [Field K] [CommRing Q] [Algebra K Q] {n : ℕ}

/-- The forms that do not contain one of the odd variables. -/
def formsWithout (p : Fin 3 × Fin n) : Subalgebra K (Forms K Q n) :=
  (Algebra.TensorProduct.map (Algebra.adjoin K
    {v | ∃ q ≠ p, v = ExteriorAlgebra.ι K (Pi.single q (1 : K))}).val (AlgHom.id K Q)).range

variable {K Q}

theorem oddVar_mem_formsWithout {p : Fin 3} {i : Fin n} {q : Fin 3 × Fin n} (h : (p, i) ≠ q) :
    oddVar K Q p i ∈ formsWithout K Q q :=
  ⟨⟨_, Algebra.subset_adjoin ⟨(p, i), h, rfl⟩⟩ ⊗ₜ 1, rfl⟩

theorem coeff_mem_formsWithout (x : Q) (p : Fin 3 × Fin n) :
    (1 ⊗ₜ x : Forms K Q n) ∈ formsWithout K Q p :=
  ⟨1 ⊗ₜ x, rfl⟩

/-- The top coefficient of a form that does not contain one of the odd variables is zero. -/
theorem top_eq_zero {τ : ExteriorAlgebra K (Fin 3 × Fin n → K) →ₗ[K] K} {p : Fin 3 × Fin n}
    (hτ : ∀ u ∈ Algebra.adjoin K {v | ∃ q ≠ p, v = ExteriorAlgebra.ι K (Pi.single q (1 : K))},
      τ u = 0) {u : Forms K Q n} (hu : u ∈ formsWithout K Q p) : τ.rTensor Q u = 0 := by
  obtain ⟨w, rfl⟩ := hu
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul v x =>
    exact (congrArg (· ⊗ₜ[K] x) (hτ v v.2)).trans (zero_tmul _ _)
  | add v w hv hw => rw [map_add, map_add, hv, hw, add_zero]

end Forms

variable {K L Q : Type*} [Field K] [LieRing L] [LieAlgebra K L] [CommRing Q] [Algebra K Q] {n : ℕ}

variable (K) in
/-- The odd variable number `i` of the family `p`, without coefficients in functions. -/
private abbrev gen (p : Fin 3) (i : Fin n) : ExteriorAlgebra K (Fin 3 × Fin n → K) :=
  ExteriorAlgebra.ι K (Pi.single (p, i) 1)

/-- The product of the cubic parts of the Euler factors. -/
private theorem prod_cubic (T : TriangularBasis K L n) :
    (List.ofFn fun i => -∑ g, ∑ k, ∑ j, T.ξ i ⁅T.proj ⁅T.f g, T.e k⁆, T.e j⁆ •
      (gen K 0 g * gen K 1 k * gen K 2 j)).prod =
      ((-1) ^ n * Matrix.permanent (fun i j => T.ξ i ⁅⁅T.f j, T.e j⁆, T.e i⁆)) •
        (List.ofFn fun i : Fin n => gen K 0 i * gen K 1 i * gen K 2 i).prod := by
  let t : Fin n → Fin n → Subalgebra.center K (ExteriorAlgebra K (Fin 3 × Fin n → K)) := fun g k =>
    ⟨gen K 0 g * gen K 1 k, ι_mul_ι_mem_center _ _⟩
  let m : Fin n → Fin n → Subalgebra.center K (ExteriorAlgebra K (Fin 3 × Fin n → K)) := fun i j =>
    ∑ g, ∑ k, -T.ξ i ⁅T.proj ⁅T.f g, T.e k⁆, T.e j⁆ • t g k
  have hproj : ∀ x, T.proj x = x - ∑ l, T.ξ l x • T.e l := fun x => by simp [TriangularBasis.proj]
  have h1 := prod_ofFn_sum_mul_ι (fun j => Pi.single (2, j) 1) m fun i j hij =>
    sum_eq_zero fun g _ => sum_eq_zero fun k _ => by
      rw [T.ξ_lie_e _ (fun l => by simp [hproj, T.ξ_e]) i j hij, neg_zero, zero_smul]
  set A : Matrix (Fin n) (Fin n) K := fun i j => T.ξ i ⁅⁅T.f j, T.e j⁆, T.e i⁆
  have h2 : ∏ i, m i i = ((-1) ^ n * A.permanent) • ∏ k, t k k := by
    have h3 := prod_sum_smul (t := fun k => t k k) (fun k => Subtype.ext ?_) ((-1 : K) • A)
    · rw [Matrix.permanent_smul, Fintype.card_fin] at h3
      rw [← h3]
      refine prod_congr rfl fun i _ => sum_congr rfl fun g _ => ?_
      rw [sum_eq_single g (fun k _ hk => by
        rw [hproj, T.ξ_lie_lie i g k hk.symm, neg_zero, zero_smul]) (by simp), hproj]
      simp only [T.ξ_lie_self, zero_smul, sum_const_zero, sub_zero]
      exact congrArg (· • t g g) (neg_one_mul _).symm
    · show gen K 0 k * gen K 1 k * (gen K 0 k * gen K 1 k) = 0
      rw [mul_assoc, Subalgebra.mem_center_iff.1 (ι_mul_ι_mem_center _ _) (gen K 1 k), mul_assoc,
        ExteriorAlgebra.ι_sq_zero, mul_zero, mul_zero]
  have h3 := prod_ofFn_sum_mul_ι (fun j => Pi.single (2, j) 1)
    (fun i j => if i = j then t i i else 0) fun i j hij => if_neg hij.ne'
  have h4 : (List.ofFn fun i => -∑ g, ∑ k, ∑ j, T.ξ i ⁅T.proj ⁅T.f g, T.e k⁆, T.e j⁆ •
      (gen K 0 g * gen K 1 k * gen K 2 j)) = List.ofFn fun i => ∑ j,
        (m i j : ExteriorAlgebra K (Fin 3 × Fin n → K)) * gen K 2 j := by
    congr 1
    funext i
    simp only [m, AddSubmonoidClass.coe_finsetSum, sum_mul, ← sum_neg_distrib]
    refine Eq.trans ?_ (sum_comm.trans (sum_congr rfl fun g _ => sum_comm)).symm
    refine sum_congr rfl fun g _ => sum_congr rfl fun k _ => sum_congr rfl fun j _ => ?_
    rw [← neg_smul, ← smul_mul_assoc]
    rfl
  rw [h4, h1, h2, SetLike.val_smul, smul_mul_assoc]
  simp only [if_true] at h3
  rw [← h3]
  refine congrArg (fun l : List _ => _ • l.prod) (congrArg List.ofFn (funext fun i => ?_))
  rw [sum_eq_single i (fun j _ hj => by rw [if_neg hj.symm, ZeroMemClass.coe_zero, zero_mul])
    (by simp), if_pos rfl]

/-- **The top coefficient of the Euler class** of a flag variety is, up to sign, a permanent. -/
theorem TriangularBasis.top_prod_eulerFactor (T : TriangularBasis K L n)
    (a b : Q ⊗[K] L) {τ : ExteriorAlgebra K (Fin 3 × Fin n → K) →ₗ[K] K}
    (hτ : τ (List.ofFn fun i : Fin n ↦ ExteriorAlgebra.ι K (Pi.single ((0 : Fin 3), i) (1 : K)) *
        ExteriorAlgebra.ι K (Pi.single (1, i) 1) * ExteriorAlgebra.ι K (Pi.single (2, i) 1)).prod
          = 1)
    (hτ' : ∀ p, ∀ u ∈ Algebra.adjoin K
      {v | ∃ q ≠ p, v = ExteriorAlgebra.ι K (Pi.single q (1 : K))}, τ u = 0) (q : Q) :
    TensorProduct.lid K Q (τ.rTensor Q ((List.ofFn (T.eulerFactor a b)).prod * 1 ⊗ₜ q)) =
      ((-1) ^ n * Matrix.permanent (fun i j ↦ T.ξ i ⁅⁅T.f j, T.e j⁆, T.e i⁆)) • q := by
  -- forms with less than `m` variables of the family `0`
  let P : ℕ → Submodule K (Forms K Q n) := fun m => Submodule.span K
    {u | ∃ G : Finset (Fin n), G.card < m ∧ ∀ g ∉ G, u ∈ formsWithout K Q (0, g)}
  have hS : ∀ s : Forms K Q n, (∀ g, s ∈ formsWithout K Q (0, g)) → ∀ m, ∀ u ∈ P m,
      s * u ∈ P m ∧ u * s ∈ P m := fun s hs m u hu => by
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨G, hG, hu⟩ := hu
      exact ⟨Submodule.subset_span ⟨G, hG, fun g hg => mul_mem (hs g) (hu g hg)⟩,
        Submodule.subset_span ⟨G, hG, fun g hg => mul_mem (hu g hg) (hs g)⟩⟩
    | zero => simp
    | add u v _ _ hu hv =>
      rw [mul_add, add_mul]
      exact ⟨add_mem hu.1 hv.1, add_mem hu.2 hv.2⟩
    | smul r u _ hu =>
      rw [mul_smul_comm, smul_mul_assoc]
      exact ⟨Submodule.smul_mem _ _ hu.1, Submodule.smul_mem _ _ hu.2⟩
  have hy : ∀ g m, ∀ u ∈ P m, oddVar K Q 0 g * u ∈ P (m + 1) := fun g m u hu => by
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨G, hG, hu⟩ := hu
      refine Submodule.subset_span ⟨insert g G, (card_insert_le _ _).trans_lt (by omega),
        fun k hk => ?_⟩
      rw [mem_insert, not_or] at hk
      exact mul_mem (oddVar_mem_formsWithout fun h => hk.1 (congrArg Prod.snd h).symm) (hu k hk.2)
    | zero => simp
    | add u v _ _ hu hv =>
      rw [mul_add]
      exact add_mem hu hv
    | smul r u _ hu =>
      rw [mul_smul_comm]
      exact Submodule.smul_mem _ _ hu
  have hodd : ∀ {p : Fin 3}, p ≠ 0 → ∀ i g : Fin n, oddVar K Q p i ∈ formsWithout K Q (0, g) :=
    fun hp i g => oddVar_mem_formsWithout fun h => hp (congrArg Prod.fst h)
  -- only the cubic parts count
  let c : Fin n → ExteriorAlgebra K (Fin 3 × Fin n → K) := fun i =>
    -∑ g, ∑ k, ∑ j, T.ξ i ⁅T.proj ⁅T.f g, T.e k⁆, T.e j⁆ • (gen K 0 g * gen K 1 k * gen K 2 j)
  let ε : ExteriorAlgebra K (Fin 3 × Fin n → K) →ₐ[K] Forms K Q n :=
    Algebra.TensorProduct.includeLeft
  have h1 := prod_add_sub_mem (P := P) (fun m m' h => Submodule.span_mono fun u ⟨G, hG, hu⟩ =>
      ⟨G, hG.trans_le h, hu⟩) (Submodule.subset_span ⟨∅, by simp, fun _ _ => one_mem _⟩)
    (a := fun i => ∑ j, 1 ⊗ₜ value (T.ξ i ∘ₗ LieAlgebra.ad K L (T.e j)) a * oddVar K Q 1 j -
      ∑ j, 1 ⊗ₜ value (T.ξ i ∘ₗ LieAlgebra.ad K L (T.e j) ∘ₗ T.proj) b * oddVar K Q 2 j)
    (b := fun i => ε (c i)) (fun i m u hu => (hS _ (fun g =>
      sub_mem (sum_mem fun j _ => mul_mem (coeff_mem_formsWithout _ _) (hodd (by decide) _ _))
        (sum_mem fun j _ => mul_mem (coeff_mem_formsWithout _ _) (hodd (by decide) _ _))) m u hu).1)
    (fun i m u hu => by
      simp only [c, map_neg, map_sum, map_smul, map_mul, neg_mul, sum_mul, smul_mul_assoc]
      refine neg_mem (sum_mem fun g _ => sum_mem fun k _ => sum_mem fun j _ =>
        Submodule.smul_mem _ _ ?_)
      rw [mul_assoc, mul_assoc]
      exact hy g m _ (hS _ (hodd (by decide) k) m _ (hS _ (hodd (by decide) j) m u hu).1).1)
    (List.finRange n)
  have h2 : ∀ u ∈ P n, τ.rTensor Q u = 0 := fun u hu => by
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨G, hG, hu⟩ := hu
      obtain ⟨g, hg⟩ : ∃ g, g ∉ G := by
        by_contra! h
        rw [eq_univ_iff_forall.2 h, card_fin] at hG
        exact hG.false
      exact top_eq_zero (hτ' (0, g)) (hu g hg)
    | zero => simp
    | add u v _ _ hu hv => rw [map_add, hu, hv, add_zero]
    | smul r u _ hu => rw [map_smul, hu, smul_zero]
  have h3 := h2 _ (hS (1 ⊗ₜ q) (fun g => coeff_mem_formsWithout _ _) n _
    (List.length_finRange (n := n) ▸ h1.1)).2
  rw [sub_mul, map_sub, sub_eq_zero] at h3
  have h4 : (fun i => ∑ j, 1 ⊗ₜ value (T.ξ i ∘ₗ LieAlgebra.ad K L (T.e j)) a * oddVar K Q 1 j -
      ∑ j, 1 ⊗ₜ value (T.ξ i ∘ₗ LieAlgebra.ad K L (T.e j) ∘ₗ T.proj) b * oddVar K Q 2 j +
        ε (c i)) = T.eulerFactor a b := funext fun i => by
    simp only [c, map_neg, map_sum, map_smul, map_mul, ← sub_eq_add_neg]
    rfl
  have h5 : ((List.finRange n).map fun i => ε (c i)).prod = ε (List.ofFn c).prod := by
    rw [map_list_prod, List.ofFn_eq_map, List.map_map]
    rfl
  have h6 : ∀ x, ε x * 1 ⊗ₜ q = x ⊗ₜ q := fun x =>
    (Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).trans (by rw [mul_one, one_mul])
  rw [List.ofFn_eq_map, ← h4, h3, h5, prod_cubic, h6, LinearMap.rTensor_tmul, map_smul, hτ,
    TensorProduct.lid_tmul, smul_eq_mul, mul_one]

end StatementNotions.CommutingPairs
