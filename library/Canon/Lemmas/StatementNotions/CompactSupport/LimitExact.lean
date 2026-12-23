/-
Direct limits of exact sequences, and Euler characteristics in long exact sequences.
-/
import Mathlib.Algebra.Colimit.Module
import Mathlib.Algebra.Exact.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.LinearCombination

/-!
# Direct limits of exact sequences and Euler characteristics

Over a directed index type a sequence of directed systems which is exact at every index is exact
in the limit, and a cofinal monotone reindexing does not change the limit.  In a long exact
sequence `0 → A₀ → B₀ → C₀ → A₁ → ⋯` of vector spaces the Euler characteristic is additive, and
two of the three families being of finite type make the third one so.

## Main definition

* `StatementNotions.HasEulerCharacteristic K V e`: the spaces `V n` are finite dimensional, almost
  all zero, with alternating sum `e` of their dimensions.

## Main results

* `StatementNotions.exact_directLimitMap`, `StatementNotions.injective_directLimitMap`.
* `StatementNotions.exists_directLimit_equiv_of_cofinal`.
* `StatementNotions.HasEulerCharacteristic.left_of_exact`,
  `StatementNotions.HasEulerCharacteristic.middle_of_exact`,
  `StatementNotions.HasEulerCharacteristic.right_of_exact`.
-/

open Module

namespace StatementNotions

section Limit

variable {R : Type*} [Semiring R] {ι : Type*} [Preorder ι] [DecidableEq ι] [IsDirectedOrder ι]
  [Nonempty ι] {A B C : ι → Type*} [∀ i, AddCommMonoid (A i)] [∀ i, Module R (A i)]
  [∀ i, AddCommMonoid (B i)] [∀ i, Module R (B i)] [∀ i, AddCommMonoid (C i)]
  [∀ i, Module R (C i)] {fA : ∀ i j, i ≤ j → A i →ₗ[R] A j} {fB : ∀ i j, i ≤ j → B i →ₗ[R] B j}
  {fC : ∀ i j, i ≤ j → C i →ₗ[R] C j}

/-- A map of directed systems which is injective at every index is injective in the limit. -/
theorem injective_directLimitMap [DirectedSystem B (fB · · ·)] (g : ∀ i, A i →ₗ[R] B i)
    (hg : ∀ i j h, g j ∘ₗ fA i j h = fB i j h ∘ₗ g i) (hinj : ∀ i, Function.Injective (g i)) :
    Function.Injective (Module.DirectLimit.map g hg) := by
  intro z w h
  obtain ⟨i, x, y, rfl, rfl⟩ := Module.DirectLimit.exists_of₂ z w
  rw [Module.DirectLimit.map_apply_of, Module.DirectLimit.map_apply_of] at h
  obtain ⟨j, hij, hxy⟩ := Module.DirectLimit.exists_eq_of_of_eq h
  have hx := LinearMap.congr_fun (hg i j hij) x
  have hy := LinearMap.congr_fun (hg i j hij) y
  simp only [LinearMap.comp_apply] at hx hy
  rw [← Module.DirectLimit.of_f (hij := hij) (x := x), ← Module.DirectLimit.of_f (hij := hij) (x
      := y),
    hinj j (hx.trans (hxy.trans hy.symm))]

/-- **A sequence exact at every index is exact in the limit.** -/
theorem exact_directLimitMap [DirectedSystem C (fC · · ·)] (g : ∀ i, A i →ₗ[R] B i)
    (hg : ∀ i j h, g j ∘ₗ fA i j h = fB i j h ∘ₗ g i) (k : ∀ i, B i →ₗ[R] C i)
    (hk : ∀ i j h, k j ∘ₗ fB i j h = fC i j h ∘ₗ k i) (hex : ∀ i, Function.Exact (g i) (k i)) :
    Function.Exact (Module.DirectLimit.map g hg) (Module.DirectLimit.map k hk) := by
  intro z
  constructor
  · intro hz
    obtain ⟨i, x, rfl⟩ := Module.DirectLimit.exists_of z
    rw [Module.DirectLimit.map_apply_of] at hz
    obtain ⟨j, hij, hj⟩ := Module.DirectLimit.of.zero_exact hz
    have hx := LinearMap.congr_fun (hk i j hij) x
    simp only [LinearMap.comp_apply] at hx
    obtain ⟨a, ha⟩ := (hex j (fB i j hij x)).1 (hx.trans hj)
    exact ⟨Module.DirectLimit.of R ι A fA j a, by rw [Module.DirectLimit.map_apply_of, ha,
        Module.DirectLimit.of_f]⟩
  · rintro ⟨a, rfl⟩
    obtain ⟨i, a, rfl⟩ := Module.DirectLimit.exists_of a
    rw [Module.DirectLimit.map_apply_of, Module.DirectLimit.map_apply_of, (hex i _).2 ⟨a, rfl⟩,
        map_zero]

variable {κ : Type*} [Preorder κ] [DecidableEq κ] [IsDirectedOrder κ] [Nonempty κ]

/-- **Cofinal reindexing.**  A monotone map with cofinal image, and isomorphisms commuting with
the transition maps, give an isomorphism of the limits. -/
theorem exists_directLimit_equiv_of_cofinal [DirectedSystem A (fA · · ·)]
    (φ : κ → ι) (hφ : Monotone φ) (hcof : ∀ i, ∃ k, i ≤ φ k) {G : κ → Type*}
    [∀ k, AddCommMonoid (G k)] [∀ k, Module R (G k)] {fG : ∀ k l, k ≤ l → G k →ₗ[R] G l}
    [DirectedSystem G (fG · · ·)] (e : ∀ k, G k →ₗ[R] A (φ k))
    (he : ∀ k, Function.Bijective (e k))
    (hnat : ∀ k l (h : k ≤ l) x, e l (fG k l h x) = fA (φ k) (φ l) (hφ h) (e k x)) :
    ∃ E : Module.DirectLimit G fG ≃ₗ[R] Module.DirectLimit A fA,
      ∀ k x, E (Module.DirectLimit.of R κ G fG k x) = Module.DirectLimit.of R ι A fA (φ k) (e k x)
          := by
  set F : Module.DirectLimit G fG →ₗ[R] Module.DirectLimit A fA :=
    Module.DirectLimit.lift R κ G fG (fun k => Module.DirectLimit.of R ι A fA (φ k) ∘ₗ e k) fun k
        l h x => by
      simp only [LinearMap.comp_apply]
      rw [hnat k l h x, Module.DirectLimit.of_f] with hF
  have hFof : ∀ k x, F (Module.DirectLimit.of R κ G fG k x) = Module.DirectLimit.of R ι A fA (φ k)
      (e k x) :=
    fun k x => by rw [hF, Module.DirectLimit.lift_of, LinearMap.comp_apply]
  have hbij : Function.Bijective F := by
    constructor
    · intro z w h
      obtain ⟨k, x, y, rfl, rfl⟩ := Module.DirectLimit.exists_of₂ z w
      rw [hFof, hFof] at h
      obtain ⟨i, hki, hi⟩ := Module.DirectLimit.exists_eq_of_of_eq h
      obtain ⟨l₀, hl₀⟩ := hcof i
      obtain ⟨l, hkl, hll⟩ := exists_ge_ge k l₀
      have h' := congrArg (fA i (φ l) (hl₀.trans (hφ hll))) hi
      rw [DirectedSystem.map_map' (f := fA), DirectedSystem.map_map' (f := fA),
        ← hnat k l hkl, ← hnat k l hkl] at h'
      rw [← Module.DirectLimit.of_f (hij := hkl) (x := x), ← Module.DirectLimit.of_f (hij := hkl)
          (x := y),
        (he l).1 h']
    · intro z
      obtain ⟨i, a, rfl⟩ := Module.DirectLimit.exists_of z
      obtain ⟨k, hik⟩ := hcof i
      obtain ⟨x, hx⟩ := (he k).2 (fA i (φ k) hik a)
      exact ⟨Module.DirectLimit.of R κ G fG k x, by rw [hFof, hx, Module.DirectLimit.of_f]⟩
  exact ⟨LinearEquiv.ofBijective F hbij, hFof⟩

end Limit

section Euler

variable {K : Type*} [Field K]

/-- The spaces `V n` are finite dimensional, zero for large `n`, and the alternating sum of their
dimensions is `e`. -/
def HasEulerCharacteristic (K : Type*) [Field K] (V : ℕ → Type*) [∀ n, AddCommGroup (V n)]
    [∀ n, Module K (V n)] (e : ℤ) : Prop :=
  (∀ n, FiniteDimensional K (V n)) ∧ ∃ N, (∀ n, N ≤ n → Subsingleton (V n)) ∧
    e = ∑ n ∈ Finset.range N, (-1) ^ n * (finrank K (V n) : ℤ)

variable {A B C : ℕ → Type*} [∀ n, AddCommGroup (A n)] [∀ n, Module K (A n)]
  [∀ n, AddCommGroup (B n)] [∀ n, Module K (B n)] [∀ n, AddCommGroup (C n)]
  [∀ n, Module K (C n)] {a b c : ℤ}

/-- The bound in the alternating sum may be raised. -/
theorem HasEulerCharacteristic.eq_sum {e : ℤ} (h : HasEulerCharacteristic K A e) {N : ℕ}
    (hN : ∀ n, N ≤ n → Subsingleton (A n)) :
    e = ∑ n ∈ Finset.range N, (-1) ^ n * (finrank K (A n) : ℤ) := by
  obtain ⟨-, M, hM, rfl⟩ := h
  have key : ∀ L L', L ≤ L' → (∀ n, L ≤ n → Subsingleton (A n)) →
      ∑ n ∈ Finset.range L, (-1) ^ n * (finrank K (A n) : ℤ) =
        ∑ n ∈ Finset.range L', (-1) ^ n * (finrank K (A n) : ℤ) := fun L L' hL h0 =>
    Finset.sum_subset (Finset.range_subset_range.2 hL) fun n _ hn => by
      have := h0 n (not_lt.1 fun hlt => hn (Finset.mem_range.2 hlt))
      simp [finrank_zero_of_subsingleton]
  rw [key M (max M N) (le_max_left _ _) hM, key N (max M N) (le_max_right _ _) hN]

/-- The alternating sum is determined by the spaces. -/
theorem HasEulerCharacteristic.unique {e e' : ℤ} (h : HasEulerCharacteristic K A e)
    (h' : HasEulerCharacteristic K A e') : e = e' := by
  obtain ⟨-, N, hN, rfl⟩ := h'
  exact h.eq_sum hN

/-- Isomorphic families have the same Euler characteristic. -/
theorem HasEulerCharacteristic.congr {e : ℤ} (h : HasEulerCharacteristic K A e)
    (f : ∀ n, Nonempty (A n ≃ₗ[K] B n)) : HasEulerCharacteristic K B e := by
  obtain ⟨hfin, N, hN, rfl⟩ := h
  exact ⟨fun n => have := hfin n; (f n).some.finiteDimensional, N,
    fun n hn => have := hN n hn; (f n).some.symm.toEquiv.subsingleton,
    Finset.sum_congr rfl fun n _ => by rw [(f n).some.finrank_eq]⟩

/-- The dimensions of two neighbours determine the middle one. -/
theorem finrank_eq_range_add_range {U V W : Type*} [AddCommGroup U] [Module K U] [AddCommGroup V]
    [Module K V] [AddCommGroup W] [Module K W] [FiniteDimensional K V] {f : U →ₗ[K] V}
    {g : V →ₗ[K] W} (h : Function.Exact f g) :
    finrank K V = finrank K (LinearMap.range f) + finrank K (LinearMap.range g) := by
  rw [← g.finrank_range_add_finrank_ker, h.linearMap_ker_eq, add_comm]

/-- The middle of an exact sequence between finite-dimensional spaces is finite dimensional. -/
theorem finiteDimensional_of_exact {U V W : Type*} [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [FiniteDimensional K U]
    [FiniteDimensional K W] {f : U →ₗ[K] V} {g : V →ₗ[K] W} (h : Function.Exact f g) :
    FiniteDimensional K V := by
  have h1 : FiniteDimensional K (LinearMap.ker g) := by
    rw [h.linearMap_ker_eq]
    infer_instance
  have h2 : FiniteDimensional K (V ⧸ LinearMap.ker g) := g.quotKerEquivRange.symm.finiteDimensional
  exact Module.Finite.of_submodule_quotient (LinearMap.ker g)

/-- The middle of an exact sequence between zero spaces is zero. -/
theorem subsingleton_of_exact {U V W : Type*} [Zero W] {f : U → V} {g : V → W}
    [Subsingleton U] [Subsingleton W] (h : Function.Exact f g) : Subsingleton V := by
  refine ⟨fun x y => ?_⟩
  obtain ⟨a, rfl⟩ := (h x).1 (Subsingleton.elim _ _)
  obtain ⟨a', rfl⟩ := (h y).1 (Subsingleton.elim _ _)
  rw [Subsingleton.elim a a']

variable (α : ∀ n, A n →ₗ[K] B n) (β : ∀ n, B n →ₗ[K] C n) (δ : ∀ n, C n →ₗ[K] A (n + 1))
  (hα : Function.Injective (α 0)) (h₁ : ∀ n, Function.Exact (α n) (β n))
  (h₂ : ∀ n, Function.Exact (β n) (δ n)) (h₃ : ∀ n, Function.Exact (δ n) (α (n + 1)))

include hα h₁ h₂ h₃ in
/-- In a long exact sequence of spaces of finite type the alternating sums add up. -/
theorem sum_finrank_eq_add (hA : ∀ n, FiniteDimensional K (A n))
    (hB : ∀ n, FiniteDimensional K (B n)) (hC : ∀ n, FiniteDimensional K (C n)) {N : ℕ}
    (hN : ∀ n, N ≤ n → Subsingleton (A n)) :
    ∑ n ∈ Finset.range N, (-1) ^ n * (finrank K (B n) : ℤ) =
      ∑ n ∈ Finset.range N, (-1) ^ n * (finrank K (A n) : ℤ) +
        ∑ n ∈ Finset.range N, (-1) ^ n * (finrank K (C n) : ℤ) := by
  set k : ℕ → ℤ := fun n => (finrank K (LinearMap.ker (α n)) : ℤ) with hk
  have hk0 : k 0 = 0 := by simp [hk, LinearMap.ker_eq_bot.2 hα]
  have hstep : ∀ n, (finrank K (A n) : ℤ) + finrank K (C n) = finrank K (B n) + k n + k (n + 1) :=
    fun n => by
      have := hA n; have := hB n; have := hC n; have := hA (n + 1)
      have e1 := (α n).finrank_range_add_finrank_ker
      have e2 := finrank_eq_range_add_range (h₁ n)
      have e3 := finrank_eq_range_add_range (h₂ n)
      have e4 := (h₃ n).linearMap_ker_eq
      simp only [hk]
      rw [e4]
      omega
  have key : ∀ M, ∑ n ∈ Finset.range M, (-1 : ℤ) ^ n * (finrank K (B n) : ℤ) =
      ∑ n ∈ Finset.range M, (-1 : ℤ) ^ n * (finrank K (A n) : ℤ) +
        ∑ n ∈ Finset.range M, (-1 : ℤ) ^ n * (finrank K (C n) : ℤ) + (-1 : ℤ) ^ M * k M := by
    intro M
    induction M with
    | zero => simp [hk0]
    | succ M ih =>
      simp only [Finset.sum_range_succ]
      linear_combination ih + (-(-1 : ℤ) ^ M) * hstep M
  have := hN N le_rfl
  rw [key N, hk]
  simp [finrank_zero_of_subsingleton]

include hα h₁ h₂ h₃ in
/-- **Additivity, solved for the last family.** -/
theorem HasEulerCharacteristic.right_of_exact (hA : HasEulerCharacteristic K A a)
    (hB : HasEulerCharacteristic K B b) : HasEulerCharacteristic K C (b - a) := by
  obtain ⟨NA, hNA, -⟩ := hA.2
  obtain ⟨NB, hNB, -⟩ := hB.2
  set N := max NA NB
  have hA0 : ∀ n, N ≤ n → Subsingleton (A n) := fun n hn => hNA n ((le_max_left _ _).trans hn)
  have hB0 : ∀ n, N ≤ n → Subsingleton (B n) := fun n hn => hNB n ((le_max_right _ _).trans hn)
  have hfin : ∀ n, FiniteDimensional K (C n) := fun n =>
    have := hB.1 n; have := hA.1 (n + 1)
    finiteDimensional_of_exact (h₂ n)
  have hC0 : ∀ n, N ≤ n → Subsingleton (C n) := fun n hn =>
    have := hB0 n hn; have := hA0 (n + 1) (by omega)
    subsingleton_of_exact (h₂ n)
  refine ⟨hfin, N, hC0, ?_⟩
  have := sum_finrank_eq_add α β δ hα h₁ h₂ h₃ hA.1 hB.1 hfin hA0
  rw [hA.eq_sum hA0, hB.eq_sum hB0]
  linarith

include hα h₁ h₂ h₃ in
/-- **Additivity, solved for the middle family.** -/
theorem HasEulerCharacteristic.middle_of_exact (hA : HasEulerCharacteristic K A a)
    (hC : HasEulerCharacteristic K C c) : HasEulerCharacteristic K B (a + c) := by
  obtain ⟨NA, hNA, -⟩ := hA.2
  obtain ⟨NC, hNC, -⟩ := hC.2
  set N := max NA NC
  have hA0 : ∀ n, N ≤ n → Subsingleton (A n) := fun n hn => hNA n ((le_max_left _ _).trans hn)
  have hC0 : ∀ n, N ≤ n → Subsingleton (C n) := fun n hn => hNC n ((le_max_right _ _).trans hn)
  have hfin : ∀ n, FiniteDimensional K (B n) := fun n =>
    have := hA.1 n; have := hC.1 n
    finiteDimensional_of_exact (h₁ n)
  have hB0 : ∀ n, N ≤ n → Subsingleton (B n) := fun n hn =>
    have := hA0 n hn; have := hC0 n hn
    subsingleton_of_exact (h₁ n)
  refine ⟨hfin, N, hB0, ?_⟩
  have := sum_finrank_eq_add α β δ hα h₁ h₂ h₃ hA.1 hfin hC.1 hA0
  rw [hA.eq_sum hA0, hC.eq_sum hC0]
  linarith

include hα h₁ h₂ h₃ in
/-- **Additivity, solved for the first family.** -/
theorem HasEulerCharacteristic.left_of_exact (hB : HasEulerCharacteristic K B b)
    (hC : HasEulerCharacteristic K C c) : HasEulerCharacteristic K A (b - c) := by
  obtain ⟨NB, hNB, -⟩ := hB.2
  obtain ⟨NC, hNC, -⟩ := hC.2
  set N := max NB NC + 1
  have hfin : ∀ n, FiniteDimensional K (A n) := by
    intro n
    cases n with
    | zero => have := hB.1 0; exact FiniteDimensional.of_injective (α 0) hα
    | succ n =>
      have := hC.1 n; have := hB.1 (n + 1)
      exact finiteDimensional_of_exact (h₃ n)
  have hle : NB ≤ N ∧ NC ≤ N := ⟨by omega, by omega⟩
  have hA0 : ∀ n, N ≤ n → Subsingleton (A n) := by
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have := hNC m (by omega)
    have := hNB (m + 1) (by omega)
    exact subsingleton_of_exact (h₃ m)
  refine ⟨hfin, N, hA0, ?_⟩
  have := sum_finrank_eq_add α β δ hα h₁ h₂ h₃ hfin hB.1 hC.1 hA0
  rw [hB.eq_sum (N := N) fun n hn => hNB n (by omega),
    hC.eq_sum (N := N) fun n hn => hNC n (by omega)]
  linarith

end Euler

end StatementNotions
