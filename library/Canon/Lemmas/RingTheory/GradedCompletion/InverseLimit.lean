/-
The completion of a graded algebra as an inverse limit.
-/
import Canon.Lemmas.RingTheory.GradedCompletion
import Mathlib.Algebra.DirectSum.Decomposition

/-!
# The completion of a graded algebra is an inverse limit

* `GradedCompletion.exists_algHom_existsUnique`: the completion of a graded algebra is the inverse
  limit of its quotients by the elements of degree greater than `n`.
* `GradedCompletion.exists_algHom_quotient_existsUnique`: the case of a commutative algebra, with
  its quotients by ideals.
-/

open DirectSum

namespace GradedCompletion

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {𝒜 : ℕ → Submodule R A}

/-- The elements of degree greater than `n` are those without terms of degree at most `n`. -/
theorem mem_iSup_gt_iff [Decomposition 𝒜] {n : ℕ} {a : A} :
    a ∈ ⨆ i > n, 𝒜 i ↔ ∀ d ≤ n, (decompose 𝒜 a d : A) = 0 := by
  classical
  constructor
  · intro h d hd
    induction h using Submodule.iSup_induction' with
    | mem i x hx =>
      obtain rfl | hi := eq_or_ne x 0
      · simp
      · have h : n < i := by
          by_contra h
          simp [h] at hx
          exact hi hx
        rw [iSup_pos h] at hx
        exact decompose_of_mem_ne 𝒜 hx (by omega)
    | zero => simp
    | add x y _ _ hx hy => simp [decompose_add, hx, hy]
  · intro h
    rw [← sum_support_decompose 𝒜 a]
    refine Submodule.sum_mem _ fun d _ => ?_
    by_cases hd : d ≤ n
    · rw [h d hd]
      exact zero_mem _
    · exact Submodule.mem_iSup_of_mem d (Submodule.mem_iSup_of_mem (not_le.1 hd)
        (decompose 𝒜 a d).2)

variable [SetLike.GradedMonoid 𝒜]

/-- Formal sums cut after the term of degree `n` are multiplied like the formal sums, up to elements
of degree greater than `n`. -/
theorem map_sum_component_mul {Q : Type*} [Ring Q] [Algebra R Q] (q : A →ₐ[R] Q) {n : ℕ}
    (hq : ∀ i > n, ∀ a ∈ 𝒜 i, q a = 0) (x y : GradedCompletion 𝒜) :
    q (∑ d ∈ Finset.range (n + 1), component 𝒜 d (x * y)) =
      q (∑ d ∈ Finset.range (n + 1), component 𝒜 d x) *
        q (∑ d ∈ Finset.range (n + 1), component 𝒜 d y) := by
  classical
  let s := (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter fun p => p.1 + p.2 ≤ n
  rw [← map_mul, Finset.sum_mul_sum, ← Finset.sum_product', map_sum, map_sum,
    ← Finset.sum_filter_of_ne (p := fun p => p.1 + p.2 ≤ n) fun p _ h => not_lt.1 fun hp =>
      h (hq _ hp _ (SetLike.mul_mem_graded (component_mem p.1 x) (component_mem p.2 y))),
    ← Finset.sum_fiberwise_of_maps_to (s := s) (t := Finset.range (n + 1))
      (g := fun p => p.1 + p.2) fun p hp => by simpa [Nat.lt_succ_iff] using
        (Finset.mem_filter.1 hp).2]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [component_mul, map_sum]
  refine Finset.sum_congr (Finset.ext fun p => ?_) fun _ _ => rfl
  simp only [s, Finset.mem_antidiagonal, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    at hd ⊢
  omega

variable {Q : ℕ → Type*} [∀ n, Ring (Q n)] [∀ n, Algebra R (Q n)]

/-- **The completion of a graded algebra is an inverse limit.**  Let `q n : A → Q n` be the
quotients of `A` by the elements of degree greater than `n`, and `t n : Q (n + 1) → Q n` the maps
between them.  The formal sums cut after the term of degree `n` are algebra maps `π n` from the
completion to these quotients, and each compatible sequence comes from exactly one formal sum. -/
theorem exists_algHom_existsUnique (h𝒜 : IsInternal 𝒜) (q : ∀ n, A →ₐ[R] Q n)
    (hq : ∀ n, Function.Surjective (q n)) (hker : ∀ n a, q n a = 0 ↔ a ∈ ⨆ i > n, 𝒜 i)
    (t : ∀ n, Q (n + 1) →ₐ[R] Q n) (ht : ∀ n a, t n (q (n + 1) a) = q n a) :
    ∃ π : ∀ n, GradedCompletion 𝒜 →ₐ[R] Q n,
      (∀ n x, π n x = q n (∑ d ∈ Finset.range (n + 1), component 𝒜 d x)) ∧
        ∀ y : ∀ n, Q n, (∀ n, t n (y (n + 1)) = y n) → ∃! x, ∀ n, π n x = y n := by
  classical
  have : Decomposition 𝒜 := h𝒜.chooseDecomposition
  have hq' : ∀ n, ∀ i > n, ∀ a ∈ 𝒜 i, q n a = 0 := fun n i hi a ha =>
    (hker n a).2 (Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hi ha))
  have heq : ∀ {n a b}, q n a = q n b ↔ ∀ d ≤ n, decompose 𝒜 a d = decompose 𝒜 b d := by
    intro n a b
    rw [← sub_eq_zero, ← map_sub, hker, mem_iSup_gt_iff]
    simp [decompose_sub, sub_eq_zero]
  have hcomp : ∀ {n d} (x : GradedCompletion 𝒜), d ≤ n →
      (decompose 𝒜 (∑ e ∈ Finset.range (n + 1), component 𝒜 e x) d : A) = component 𝒜 d x := by
    intro n d x hd
    rw [decompose_sum, DFinsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum,
      Finset.sum_eq_single d]
    · exact decompose_of_mem_same 𝒜 (component_mem d x)
    · exact fun e _ he => decompose_of_mem_ne 𝒜 (component_mem e x) he
    · exact fun h => (h (Finset.mem_range.2 (Nat.lt_succ_of_le hd))).elim
  refine ⟨fun n => AlgHom.ofLinearMap ((q n).toLinearMap ∘ₗ
    ∑ d ∈ Finset.range (n + 1), component 𝒜 d) ?_ fun x y => ?_, fun n x => ?_, fun y hy => ?_⟩
  · simp
  · simpa using map_sum_component_mul (q n) (hq' n) x y
  · simp
  · choose a ha using fun n => hq n (y n)
    have hstep : ∀ n, q n (a (n + 1)) = q n (a n) := fun n => by
      rw [ha, ← hy, ← ha, ht]
    have hle : ∀ {d n}, d ≤ n → decompose 𝒜 (a n) d = decompose 𝒜 (a d) d := by
      intro d n h
      induction n, h using Nat.le_induction with
      | base => rfl
      | succ n h ih => exact (heq.1 (hstep n) d h).trans ih
    let f : ∀ d, 𝒜 d := fun d => decompose 𝒜 (a d) d
    have hπ : ∀ n x, q n (∑ d ∈ Finset.range (n + 1), component 𝒜 d x) = y n ↔
        ∀ d ≤ n, component 𝒜 d x = f d := fun n x => by
      rw [← ha, heq]
      exact forall₂_congr fun d hd => by rw [Subtype.ext_iff, hcomp x hd, hle hd]
    refine ⟨mk 𝒜 f, fun n => ?_, fun x hx => ext fun d => ?_⟩
    · simpa using (hπ n _).2 fun d _ => component_mk f d
    · exact ((hπ d x).1 (by simpa using hx d) d le_rfl).trans (component_mk f d).symm

/-- **The completion of a commutative graded algebra is the inverse limit** of its quotients by the
ideals of the elements of degree greater than `n`. -/
theorem exists_algHom_quotient_existsUnique {A : Type*} [CommRing A] [Algebra R A]
    {𝒜 : ℕ → Submodule R A} [SetLike.GradedMonoid 𝒜] (h𝒜 : IsInternal 𝒜) {I : ℕ → Ideal A}
    (hI : ∀ n, I n = Ideal.span {a | ∃ i > n, a ∈ 𝒜 i}) (hle : ∀ n, I (n + 1) ≤ I n) :
    ∃ π : ∀ n, GradedCompletion 𝒜 →ₐ[R] A ⧸ I n,
      (∀ n x, π n x = Ideal.Quotient.mk (I n) (∑ d ∈ Finset.range (n + 1), component 𝒜 d x)) ∧
        ∀ y : ∀ n, A ⧸ I n, (∀ n, Ideal.Quotient.factor (hle n) (y (n + 1)) = y n) →
          ∃! x, ∀ n, π n x = y n := by
  have hmul : ∀ n, (⨆ j, 𝒜 j) * ⨆ i > n, 𝒜 i ≤ ⨆ i > n, 𝒜 i := fun n => by
    simp only [Submodule.iSup_mul, Submodule.mul_iSup, iSup_le_iff]
    exact fun i hi j => Submodule.mul_le.2 fun x hx y hy => Submodule.mem_iSup_of_mem (j + i)
      (Submodule.mem_iSup_of_mem (by omega) (SetLike.mul_mem_graded hx hy))
  have hmem : ∀ n a, Ideal.Quotient.mkₐ R (I n) a = 0 ↔ a ∈ ⨆ i > n, 𝒜 i := fun n a => by
    rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem, hI]
    constructor
    · intro h
      induction h using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨i, hi, hx⟩ := hx
        exact Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hi hx)
      | zero => exact zero_mem _
      | add x y _ _ hx hy => exact add_mem hx hy
      | smul a x _ hx =>
        exact hmul n (Submodule.mul_mem_mul (h𝒜.submodule_iSup_eq_top ▸ Submodule.mem_top) hx)
    · exact fun h => (iSup₂_le fun i hi x hx => Ideal.subset_span ⟨i, hi, hx⟩ :
        ⨆ i > n, 𝒜 i ≤ (Ideal.span {a | ∃ i > n, a ∈ 𝒜 i}).restrictScalars R) h
  exact exists_algHom_existsUnique h𝒜 (fun n => Ideal.Quotient.mkₐ R (I n))
    (fun n => Ideal.Quotient.mkₐ_surjective R (I n)) hmem
    (fun n => Ideal.Quotient.factorₐ R (hle n)) fun _ _ => rfl

end GradedCompletion
