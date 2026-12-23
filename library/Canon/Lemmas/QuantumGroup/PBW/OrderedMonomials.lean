/-
Ordered monomials in the iterated images of a family under algebra maps.
-/
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Finsupp.SumProd
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Ordered monomials in iterated images

Let `A` be an algebra over a field `k`, `E : I → A` a family of elements and `T : I → A →ₐ[k] A`
a family of algebra maps.  To a word `u = [i_1, …, i_t]` are attached the elements
`e_r = T_{i_1} ⋯ T_{i_{r-1}} (E_{i_r})` (`OrderedMonomial.iterVec`) and the ordered monomials
`e_1^(m_1) ⋯ e_t^(m_t)` and `e_t^(m_t) ⋯ e_1^(m_1)` (`OrderedMonomial.monoInc`,
`OrderedMonomial.monoDec`).

The monomials of `i :: u` are the products `E_i ^ n * T_i x` (respectively `T_i x * E_i ^ n`)
with `x` a monomial of `u`.  Hence, if for a class of subspaces `B` the maps
`(b_n) ↦ ∑ E_i ^ n * T_i b_n` and `(b_n) ↦ ∑ T_i b_n * E_i ^ n` on finitely supported families in
`B` are injective, have the same range, and this range is again in the class, then the ordered
monomials of a word, in either order, are linearly independent and span the same subspace
(`OrderedMonomial.linearIndependent_of_step`).  The ranges of the two maps are the spans of the
products (`OrderedMonomial.range_stepL`, `OrderedMonomial.range_stepR`), and the maps are
injective when no nontrivial finite sum of such products vanishes
(`OrderedMonomial.injective_stepL`, `OrderedMonomial.injective_stepR`).
-/

namespace QuantumGroup

namespace OrderedMonomial

/-- A product of a list whose entries are `1` except at one position is the entry there. -/
theorem prod_ofFn_eq_of_ne {M : Type*} [Monoid M] {t : ℕ} (f : Fin t → M) (r : Fin t)
    (h : ∀ s, s ≠ r → f s = 1) : (List.ofFn f).prod = f r := by
  induction t with
  | zero => exact r.elim0
  | succ t ih =>
    rw [List.ofFn_succ, List.prod_cons]
    rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨r', rfl⟩
    · have h1 : (List.ofFn fun s : Fin t => f s.succ).prod = 1 :=
        List.prod_eq_one fun x hx => by
          obtain ⟨s, rfl⟩ := List.mem_ofFn.mp hx
          exact h s.succ (Fin.succ_ne_zero s)
      rw [h1, mul_one]
    · rw [h 0 (Fin.succ_ne_zero r').symm, one_mul]
      exact ih (fun s => f s.succ) r' fun s hs => h s.succ fun hh => hs (Fin.succ_injective _ hh)

variable {I : Type*} {k : Type*} [Field k] {A : Type*} [Ring A] [Algebra k A]
variable (E : I → A) (T : I → A →ₐ[k] A)

/-- The element `e_r = T_{i_1} ⋯ T_{i_{r-1}} (E_{i_r})` attached to position `r` of a word
`[i_1, …, i_t]`; positions are counted from `0`. -/
def iterVec (u : List I) (r : Fin u.length) : A :=
  (u.take r).foldr (fun i y => T i y) (E (u.get r))

/-- The ordered monomial `e_1^(m_1) ⋯ e_t^(m_t)` of a word, in increasing order. -/
def monoInc (u : List I) (m : Fin u.length → ℕ) : A :=
  (List.ofFn fun r => iterVec E T u r ^ m r).prod

/-- The ordered monomial `e_t^(m_t) ⋯ e_1^(m_1)` of a word, in decreasing order. -/
def monoDec (u : List I) (m : Fin u.length → ℕ) : A :=
  (List.ofFn fun r => iterVec E T u r ^ m r).reverse.prod

/-- The map `(b_n) ↦ ∑ E_i ^ n * T_i b_n` on finitely supported families in a subspace `B`. -/
noncomputable def stepL (i : I) (B : Submodule k A) : (ℕ →₀ B) →ₗ[k] A :=
  Finsupp.lsum k fun n => LinearMap.mulLeft k (E i ^ n) ∘ₗ (T i).toLinearMap ∘ₗ B.subtype

/-- The map `(b_n) ↦ ∑ T_i b_n * E_i ^ n` on finitely supported families in a subspace `B`. -/
noncomputable def stepR (i : I) (B : Submodule k A) : (ℕ →₀ B) →ₗ[k] A :=
  Finsupp.lsum k fun n => LinearMap.mulRight k (E i ^ n) ∘ₗ (T i).toLinearMap ∘ₗ B.subtype

/-- The monomial with all exponents `0` is `1`. -/
theorem monoInc_zero (u : List I) : monoInc E T u 0 = 1 :=
  List.prod_eq_one fun x hx => by
    obtain ⟨s, rfl⟩ := List.mem_ofFn.mp hx
    simp

/-- The monomial with exponent `1` at one position and `0` elsewhere is the element attached
to that position. -/
theorem monoInc_single (u : List I) (r : Fin u.length) :
    monoInc E T u (Pi.single r 1) = iterVec E T u r := by
  unfold monoInc
  rw [prod_ofFn_eq_of_ne _ r fun s hs => by rw [Pi.single_eq_of_ne hs, pow_zero],
    Pi.single_eq_same, pow_one]

variable {E T}

/-- The value of `stepL` on a family with one term. -/
theorem stepL_single (i : I) (B : Submodule k A) (n : ℕ) (b : B) :
    stepL E T i B (Finsupp.single n b) = E i ^ n * T i (b : A) := by
  simp [stepL]

/-- The value of `stepR` on a family with one term. -/
theorem stepR_single (i : I) (B : Submodule k A) (n : ℕ) (b : B) :
    stepR E T i B (Finsupp.single n b) = T i (b : A) * E i ^ n := by
  simp [stepR]

/-- The value of `stepL` as a sum over an initial segment containing the support. -/
theorem stepL_eq_sum (i : I) (B : Submodule k A) (f : ℕ →₀ B) (N : ℕ)
    (hN : ∀ n, N ≤ n → f n = 0) :
    stepL E T i B f = ∑ n ∈ Finset.range N, E i ^ n * T i (f n : A) := by
  have h1 : stepL E T i B f = f.sum fun n b => E i ^ n * T i (b : A) := by
    rw [stepL, Finsupp.lsum_apply]
    rfl
  rw [h1]
  refine Finsupp.sum_of_support_subset f (fun n hn => ?_) _ fun n _ => by simp
  rw [Finset.mem_range]
  by_contra hlt
  exact (Finsupp.mem_support_iff.mp hn) (hN n (not_lt.mp hlt))

/-- The value of `stepR` as a sum over an initial segment containing the support. -/
theorem stepR_eq_sum (i : I) (B : Submodule k A) (f : ℕ →₀ B) (N : ℕ)
    (hN : ∀ n, N ≤ n → f n = 0) :
    stepR E T i B f = ∑ n ∈ Finset.range N, T i (f n : A) * E i ^ n := by
  have h1 : stepR E T i B f = f.sum fun n b => T i (b : A) * E i ^ n := by
    rw [stepR, Finsupp.lsum_apply]
    rfl
  rw [h1]
  refine Finsupp.sum_of_support_subset f (fun n hn => ?_) _ fun n _ => by simp
  rw [Finset.mem_range]
  by_contra hlt
  exact (Finsupp.mem_support_iff.mp hn) (hN n (not_lt.mp hlt))

/-- A bound for the support of a finitely supported family indexed by the natural numbers. -/
theorem exists_bound {M : Type*} [Zero M] (f : ℕ →₀ M) : ∃ N : ℕ, ∀ n, N ≤ n → f n = 0 := by
  refine ⟨f.support.sup id + 1, fun n hn => ?_⟩
  by_contra h
  have h1 : n ≤ f.support.sup id := Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr h)
  omega

/-- The range of `stepL` is the span of the products `E_i ^ n * T_i b` with `b` in `B`. -/
theorem range_stepL (i : I) (B : Submodule k A) :
    LinearMap.range (stepL E T i B) =
      Submodule.span k {z : A | ∃ (n : ℕ) (b : A), b ∈ B ∧ z = E i ^ n * T i b} := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · rintro _ ⟨f, rfl⟩
    obtain ⟨N, hN⟩ := exists_bound f
    rw [stepL_eq_sum i B f N hN]
    exact Submodule.sum_mem _ fun n _ => Submodule.subset_span ⟨n, f n, (f n).2, rfl⟩
  · rintro _ ⟨n, b, hb, rfl⟩
    exact ⟨Finsupp.single n ⟨b, hb⟩, stepL_single i B n ⟨b, hb⟩⟩

/-- The range of `stepR` is the span of the products `T_i b * E_i ^ n` with `b` in `B`. -/
theorem range_stepR (i : I) (B : Submodule k A) :
    LinearMap.range (stepR E T i B) =
      Submodule.span k {z : A | ∃ (n : ℕ) (b : A), b ∈ B ∧ z = T i b * E i ^ n} := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · rintro _ ⟨f, rfl⟩
    obtain ⟨N, hN⟩ := exists_bound f
    rw [stepR_eq_sum i B f N hN]
    exact Submodule.sum_mem _ fun n _ => Submodule.subset_span ⟨n, f n, (f n).2, rfl⟩
  · rintro _ ⟨n, b, hb, rfl⟩
    exact ⟨Finsupp.single n ⟨b, hb⟩, stepR_single i B n ⟨b, hb⟩⟩

/-- `stepL` is injective when the sum of the subspaces `E_i ^ n * T_i B` is direct and `T_i` is
injective on `B`: no nontrivial finite sum `∑ E_i ^ n * T_i (y n)` with `y n` in `B` vanishes. -/
theorem injective_stepL (i : I) (B : Submodule k A)
    (h : ∀ (N : ℕ) (y : ℕ → A), (∀ n, y n ∈ B) →
      ∑ n ∈ Finset.range N, E i ^ n * T i (y n) = 0 → ∀ n, n < N → y n = 0) :
    Function.Injective (stepL E T i B) := by
  refine (injective_iff_map_eq_zero _).mpr fun f hf => ?_
  obtain ⟨N, hN⟩ := exists_bound f
  rw [stepL_eq_sum i B f N hN] at hf
  ext n
  by_cases hn : n < N
  · rw [h N (fun n => (f n : A)) (fun n => (f n).2) hf n hn]
    rfl
  · rw [hN n (not_lt.mp hn)]
    rfl

/-- `stepR` is injective when the sum of the subspaces `T_i B * E_i ^ n` is direct and `T_i` is
injective on `B`: no nontrivial finite sum `∑ T_i (y n) * E_i ^ n` with `y n` in `B` vanishes. -/
theorem injective_stepR (i : I) (B : Submodule k A)
    (h : ∀ (N : ℕ) (y : ℕ → A), (∀ n, y n ∈ B) →
      ∑ n ∈ Finset.range N, T i (y n) * E i ^ n = 0 → ∀ n, n < N → y n = 0) :
    Function.Injective (stepR E T i B) := by
  refine (injective_iff_map_eq_zero _).mpr fun f hf => ?_
  obtain ⟨N, hN⟩ := exists_bound f
  rw [stepR_eq_sum i B f N hN] at hf
  ext n
  by_cases hn : n < N
  · rw [h N (fun n => (f n : A)) (fun n => (f n).2) hf n hn]
    rfl
  · rw [hN n (not_lt.mp hn)]
    rfl

/-- The element attached to the first letter of a word is the element of that letter. -/
theorem iterVec_cons_zero (i : I) (u : List I) :
    iterVec E T (i :: u) ⟨0, Nat.succ_pos _⟩ = E i := by
  simp [iterVec]

/-- The elements attached to the later letters of `i :: u` are the images under `T i` of those
of `u`. -/
theorem iterVec_cons_succ (i : I) (u : List I) (r : Fin u.length) :
    iterVec E T (i :: u) r.succ = T i (iterVec E T u r) := by
  simp [iterVec]

/-- The powers of the elements attached to the later letters of `i :: u`. -/
theorem iterVec_cons_succ_pow (i : I) (u : List I) (m : Fin (u.length + 1) → ℕ) :
    (fun r : Fin u.length => iterVec E T (i :: u) r.succ ^ m r.succ) =
      ⇑(T i) ∘ fun r : Fin u.length => iterVec E T u r ^ m r.succ := by
  funext r
  simp [iterVec_cons_succ]

/-- The increasing monomials of `i :: u`. -/
theorem monoInc_cons (i : I) (u : List I) (m : Fin (u.length + 1) → ℕ) :
    monoInc E T (i :: u) m = E i ^ m 0 * T i (monoInc E T u fun r => m r.succ) := by
  unfold monoInc
  rw [show (List.ofFn fun r : Fin (i :: u).length => iterVec E T (i :: u) r ^ m r) =
      (iterVec E T (i :: u) ⟨0, Nat.succ_pos _⟩ ^ m 0) ::
        List.ofFn fun r : Fin u.length => iterVec E T (i :: u) r.succ ^ m r.succ from
      List.ofFn_succ, List.prod_cons, iterVec_cons_zero, iterVec_cons_succ_pow, map_list_prod,
    List.map_ofFn]

/-- The decreasing monomials of `i :: u`. -/
theorem monoDec_cons (i : I) (u : List I) (m : Fin (u.length + 1) → ℕ) :
    monoDec E T (i :: u) m = T i (monoDec E T u fun r => m r.succ) * E i ^ m 0 := by
  unfold monoDec
  rw [show (List.ofFn fun r : Fin (i :: u).length => iterVec E T (i :: u) r ^ m r) =
      (iterVec E T (i :: u) ⟨0, Nat.succ_pos _⟩ ^ m 0) ::
        List.ofFn fun r : Fin u.length => iterVec E T (i :: u) r.succ ^ m r.succ from
      List.ofFn_succ, List.reverse_cons, List.prod_append, List.prod_singleton,
    iterVec_cons_zero, iterVec_cons_succ_pow, map_list_prod, List.map_reverse, List.map_ofFn]

/-- Splitting the exponents of `i :: u` into the exponent of `i` and the exponents of `u`. -/
def consEquiv (n : ℕ) : (Fin (n + 1) → ℕ) ≃ ℕ × (Fin n → ℕ) where
  toFun m := (m 0, fun r => m r.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv m := by
    funext r
    refine Fin.cases ?_ (fun r => ?_) r <;> simp
  right_inv p := by simp

/-! ### One step -/

section Step

variable (i : I) {M : Type*} (x : M → A)

/-- If `x` is linearly independent and `stepL` is injective on the span of `x`, the products
`E_i ^ n * T_i x_m` are linearly independent. -/
theorem linearIndependent_stepL (hx : LinearIndependent k x)
    (hinj : Function.Injective (stepL E T i (Submodule.span k (Set.range x)))) :
    LinearIndependent k fun p : ℕ × M => E i ^ p.1 * T i (x p.2) := by
  let g : (M →₀ k) →ₗ[k] Submodule.span k (Set.range x) :=
    (Finsupp.linearCombination k x).codRestrict _ fun c => by
      rw [← Finsupp.range_linearCombination]
      exact LinearMap.mem_range_self _ c
  have hg : Function.Injective g := fun a b h => hx (congrArg Subtype.val h)
  have hΦ : Function.Injective (stepL E T i (Submodule.span k (Set.range x)) ∘ₗ
      Finsupp.mapRange.linearMap g ∘ₗ (Finsupp.curryLinearEquiv k).toLinearMap) :=
    hinj.comp ((Finsupp.mapRange_injective g (map_zero g) hg).comp
      (Finsupp.curryLinearEquiv k).injective)
  have heq : stepL E T i (Submodule.span k (Set.range x)) ∘ₗ
      Finsupp.mapRange.linearMap g ∘ₗ (Finsupp.curryLinearEquiv k).toLinearMap =
      Finsupp.linearCombination k fun p : ℕ × M => E i ^ p.1 * T i (x p.2) := by
    refine Finsupp.lhom_ext fun p c => ?_
    obtain ⟨n, m⟩ := p
    have h1 : (Finsupp.curryLinearEquiv k) (Finsupp.single (n, m) c) =
        Finsupp.single n (Finsupp.single m c) := by
      simp [Finsupp.curryLinearEquiv]
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, h1,
      Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single, stepL_single,
      Finsupp.linearCombination_single]
    show E i ^ n * T i (Finsupp.linearCombination k x (Finsupp.single m c)) = _
    rw [Finsupp.linearCombination_single, map_smul, mul_smul_comm]
  show Function.Injective (Finsupp.linearCombination k _)
  rw [← heq]
  exact hΦ

/-- If `x` is linearly independent and `stepR` is injective on the span of `x`, the products
`T_i x_m * E_i ^ n` are linearly independent. -/
theorem linearIndependent_stepR (hx : LinearIndependent k x)
    (hinj : Function.Injective (stepR E T i (Submodule.span k (Set.range x)))) :
    LinearIndependent k fun p : ℕ × M => T i (x p.2) * E i ^ p.1 := by
  let g : (M →₀ k) →ₗ[k] Submodule.span k (Set.range x) :=
    (Finsupp.linearCombination k x).codRestrict _ fun c => by
      rw [← Finsupp.range_linearCombination]
      exact LinearMap.mem_range_self _ c
  have hg : Function.Injective g := fun a b h => hx (congrArg Subtype.val h)
  have hΦ : Function.Injective (stepR E T i (Submodule.span k (Set.range x)) ∘ₗ
      Finsupp.mapRange.linearMap g ∘ₗ (Finsupp.curryLinearEquiv k).toLinearMap) :=
    hinj.comp ((Finsupp.mapRange_injective g (map_zero g) hg).comp
      (Finsupp.curryLinearEquiv k).injective)
  have heq : stepR E T i (Submodule.span k (Set.range x)) ∘ₗ
      Finsupp.mapRange.linearMap g ∘ₗ (Finsupp.curryLinearEquiv k).toLinearMap =
      Finsupp.linearCombination k fun p : ℕ × M => T i (x p.2) * E i ^ p.1 := by
    refine Finsupp.lhom_ext fun p c => ?_
    obtain ⟨n, m⟩ := p
    have h1 : (Finsupp.curryLinearEquiv k) (Finsupp.single (n, m) c) =
        Finsupp.single n (Finsupp.single m c) := by
      simp [Finsupp.curryLinearEquiv]
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, h1,
      Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single, stepR_single,
      Finsupp.linearCombination_single]
    show T i (Finsupp.linearCombination k x (Finsupp.single m c)) * E i ^ n = _
    rw [Finsupp.linearCombination_single, map_smul, smul_mul_assoc]
  show Function.Injective (Finsupp.linearCombination k _)
  rw [← heq]
  exact hΦ

/-- The products `E_i ^ n * T_i x_m` span the range of `stepL` on the span of `x`. -/
theorem span_range_stepL :
    Submodule.span k (Set.range fun p : ℕ × M => E i ^ p.1 * T i (x p.2)) =
      LinearMap.range (stepL E T i (Submodule.span k (Set.range x))) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨⟨n, m⟩, rfl⟩
    exact ⟨Finsupp.single n ⟨x m, Submodule.subset_span ⟨m, rfl⟩⟩, stepL_single ..⟩
  · rintro _ ⟨f, rfl⟩
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg =>
      rw [map_add]
      exact add_mem hf hg
    | single n b =>
      rw [stepL_single]
      obtain ⟨b, hb⟩ := b
      induction hb using Submodule.span_induction with
      | mem b hb =>
        obtain ⟨m, rfl⟩ := hb
        exact Submodule.subset_span ⟨(n, m), rfl⟩
      | zero => simp
      | add a b _ _ ha hb =>
        rw [map_add, mul_add]
        exact add_mem ha hb
      | smul c a _ ha =>
        rw [map_smul, mul_smul_comm]
        exact Submodule.smul_mem _ c ha

/-- The products `T_i x_m * E_i ^ n` span the range of `stepR` on the span of `x`. -/
theorem span_range_stepR :
    Submodule.span k (Set.range fun p : ℕ × M => T i (x p.2) * E i ^ p.1) =
      LinearMap.range (stepR E T i (Submodule.span k (Set.range x))) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨⟨n, m⟩, rfl⟩
    exact ⟨Finsupp.single n ⟨x m, Submodule.subset_span ⟨m, rfl⟩⟩, stepR_single ..⟩
  · rintro _ ⟨f, rfl⟩
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg =>
      rw [map_add]
      exact add_mem hf hg
    | single n b =>
      rw [stepR_single]
      obtain ⟨b, hb⟩ := b
      induction hb using Submodule.span_induction with
      | mem b hb =>
        obtain ⟨m, rfl⟩ := hb
        exact Submodule.subset_span ⟨(n, m), rfl⟩
      | zero => simp
      | add a b _ _ ha hb =>
        rw [map_add, add_mul]
        exact add_mem ha hb
      | smul c a _ ha =>
        rw [map_smul, smul_mul_assoc]
        exact Submodule.smul_mem _ c ha

end Step

/-! ### The induction over a word -/

/-- The increasing monomials of `i :: u` are the products `E_i ^ n * T_i x`, with `x` an
increasing monomial of `u`. -/
theorem monoInc_cons_eq (i : I) (u : List I) :
    monoInc E T (i :: u) =
      (fun p : ℕ × (Fin u.length → ℕ) => E i ^ p.1 * T i (monoInc E T u p.2)) ∘
        consEquiv u.length :=
  funext fun m => monoInc_cons i u m

/-- The decreasing monomials of `i :: u` are the products `T_i x * E_i ^ n`, with `x` a
decreasing monomial of `u`. -/
theorem monoDec_cons_eq (i : I) (u : List I) :
    monoDec E T (i :: u) =
      (fun p : ℕ × (Fin u.length → ℕ) => T i (monoDec E T u p.2) * E i ^ p.1) ∘
        consEquiv u.length :=
  funext fun m => monoDec_cons i u m

/-- **Ordered monomials of a word.**  Let `Nice` be a class of subspaces containing the line
of `1`, and `NoW i` a condition on subspaces, such that for `B` in the class with `NoW i B` the
maps `stepL i B` and `stepR i B` are injective with the same range, again in the class.  Let
`P` be a condition on words, inherited by tails, such that `NoW i` holds for the span of the
increasing monomials of `u` whenever `P (i :: u)`.  Then for every word `u` with `P u` the
increasing monomials and the decreasing monomials of `u` are linearly independent, span the
same subspace, and this subspace is in the class. -/
theorem linearIndependent_of_step [Nontrivial A] (Nice : Submodule k A → Prop)
    (NoW : I → Submodule k A → Prop) (h0 : Nice (Submodule.span k {1}))
    (hstep : ∀ (i : I) (B : Submodule k A), Nice B → NoW i B →
      Nice (LinearMap.range (stepL E T i B)) ∧
      LinearMap.range (stepL E T i B) = LinearMap.range (stepR E T i B) ∧
      Function.Injective (stepL E T i B) ∧ Function.Injective (stepR E T i B))
    (P : List I → Prop) (hP : ∀ i u, P (i :: u) → P u)
    (hNoW : ∀ i u, P (i :: u) → NoW i (Submodule.span k (Set.range (monoInc E T u))))
    (u : List I) (hu : P u) :
    LinearIndependent k (monoInc E T u) ∧ LinearIndependent k (monoDec E T u) ∧
      Submodule.span k (Set.range (monoInc E T u)) =
        Submodule.span k (Set.range (monoDec E T u)) ∧
      Nice (Submodule.span k (Set.range (monoInc E T u))) := by
  induction u with
  | nil =>
    have h1 : monoInc E T ([] : List I) = fun _ => 1 := funext fun m => by simp [monoInc]
    have h2 : monoDec E T ([] : List I) = fun _ => 1 := funext fun m => by simp [monoDec]
    have h3 : Set.range (fun _ : Fin ([] : List I).length → ℕ => (1 : A)) = {1} :=
      Set.range_const
    rw [h1, h2, h3]
    have : Unique (Fin ([] : List I).length → ℕ) := (inferInstance : Unique (Fin 0 → ℕ))
    have hli : LinearIndependent k fun _ : Fin ([] : List I).length → ℕ => (1 : A) :=
      linearIndependent_unique_iff.mpr one_ne_zero
    exact ⟨hli, hli, rfl, h0⟩
  | cons i u ih =>
    obtain ⟨hI, hD, hspan, hnice⟩ := ih (hP i u hu)
    obtain ⟨hnice', hrange, hinjL, hinjR⟩ := hstep i _ hnice (hNoW i u hu)
    have hinjR' : Function.Injective
        (stepR E T i (Submodule.span k (Set.range (monoDec E T u)))) := by
      rw [← hspan]
      exact hinjR
    have hsL : Submodule.span k (Set.range (monoInc E T (i :: u))) =
        LinearMap.range (stepL E T i (Submodule.span k (Set.range (monoInc E T u)))) := by
      rw [monoInc_cons_eq, (consEquiv u.length).surjective.range_comp, span_range_stepL]
    have hsR : Submodule.span k (Set.range (monoDec E T (i :: u))) =
        LinearMap.range (stepR E T i (Submodule.span k (Set.range (monoInc E T u)))) := by
      rw [monoDec_cons_eq, (consEquiv u.length).surjective.range_comp, span_range_stepR, hspan]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [monoInc_cons_eq]
      exact (linearIndependent_stepL i _ hI hinjL).comp _ (consEquiv u.length).injective
    · rw [monoDec_cons_eq]
      exact (linearIndependent_stepR i _ hD hinjR').comp _ (consEquiv u.length).injective
    · rw [hsL, hsR, hrange]
    · rw [hsL]
      exact hnice'

end OrderedMonomial

end QuantumGroup
