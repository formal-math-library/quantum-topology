import Canon.RingTheory.WeylAlgebra.Quantum
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The q-Weyl algebra in one variable: a Gaussian to the wrong base

Over `ℚ` with `q = 2` the Gaussian `n ↦ 3^{n²}` on `ℕ` is annihilated by no nonzero operator of
`A_1 = QWeylAlgebra ℚ 2 (Fin 1)` (`GaussianNearMiss.annihilatorIdeal_gaussian`): the functions
`Q^a E^b f` are eigenvectors, with the distinct eigenvalues `2^a 3^{2b}`, of the operator
`g ↦ (n ↦ 3^{-(2n+1)} g(n+1))`, and the ordered monomials `Q^a E^b` span `A_1`.
-/

open QWeylAlgebra

noncomputable section

namespace GaussianNearMiss

section Span

variable {K : Type*} [Field K] {p : Kˣ}

/-- The relation `E Q^a = p^a Q^a E` in `A_1`. -/
theorem E_mul_Q_pow (a : ℕ) :
    (E 0 : QWeylAlgebra K p (Fin 1)) * Q 0 ^ a = ((p : K) ^ a) • (Q 0 ^ a * E 0) := by
  have hbase : (E 0 : QWeylAlgebra K p (Fin 1)) * Q 0 = (p : K) • (Q 0 * E 0) := by
    have := RingQuot.mkAlgHom_rel K (QWeylAlgebra.Rel.EQ (R := K) (q := p) (0 : Fin 1))
    simp only [map_mul, AlgHom.commutes] at this
    rw [Algebra.smul_def]
    exact this
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, hbase, mul_smul_comm, smul_smul,
      ← mul_assoc, ← pow_succ, ← pow_succ]

/-- The monomials `Q^a E^b` span `A_1`. -/
theorem span_monomials :
    Submodule.span K (Set.range fun x : ℕ × ℕ => (Q 0 ^ x.1 * E 0 ^ x.2 : QWeylAlgebra K p (Fin 1)))
      = ⊤ := by
  set S := Submodule.span K
    (Set.range fun x : ℕ × ℕ => (Q 0 ^ x.1 * E 0 ^ x.2 : QWeylAlgebra K p (Fin 1)))
  have hQ : ∀ y ∈ S, Q 0 * y ∈ S := fun y hy => by
    refine (Submodule.map_span_le (LinearMap.mulLeft K (Q 0)) _ S).2 ?_
      (Submodule.mem_map_of_mem hy)
    rintro _ ⟨⟨a, b⟩, rfl⟩
    exact Submodule.subset_span ⟨(a + 1, b), by simp [pow_succ', mul_assoc]⟩
  have hE : ∀ y ∈ S, E 0 * y ∈ S := fun y hy => by
    refine (Submodule.map_span_le (LinearMap.mulLeft K (E 0)) _ S).2 ?_
      (Submodule.mem_map_of_mem hy)
    rintro _ ⟨⟨a, b⟩, rfl⟩
    rw [LinearMap.mulLeft_apply, ← mul_assoc, E_mul_Q_pow, smul_mul_assoc, mul_assoc, ← pow_succ']
    exact S.smul_mem _ (Submodule.subset_span ⟨(a, b + 1), rfl⟩)
  have key : ∀ t : FreeAlgebra K (Fin 1 ⊕ Fin 1), ∀ y ∈ S,
      RingQuot.mkAlgHom K (QWeylAlgebra.Rel K p (Fin 1)) t * y ∈ S := by
    intro t
    induction t using FreeAlgebra.induction with
    | grade0 r => intro y hy; rw [AlgHom.commutes, ← Algebra.smul_def]; exact S.smul_mem r hy
    | grade1 x =>
      rcases x with i | i <;> obtain rfl := Subsingleton.elim i 0
      · exact hQ
      · exact hE
    | mul a b ha hb => intro y hy; rw [map_mul, mul_assoc]; exact ha _ (hb y hy)
    | add a b ha hb => intro y hy; rw [map_add, add_mul]; exact add_mem (ha y hy) (hb y hy)
  have h1 : (1 : QWeylAlgebra K p (Fin 1)) ∈ S := Submodule.subset_span ⟨(0, 0), by simp⟩
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨t, rfl⟩ := RingQuot.mkAlgHom_surjective K _ x
  simpa using key t 1 h1

end Span

/-- The unit `q = 2` of `ℚ`. -/
def two : ℚˣ := Units.mk0 2 two_ne_zero

/-- The Gaussian `f(n) = 3^{n²}` on `ℕ^1`. -/
def gaussian : (Fin 1 → ℕ) → ℚ := fun n => 3 ^ (n 0 ^ 2)

/-- `(E g)(n) = g(n + 1)`. -/
theorem actNat_E (g : (Fin 1 → ℕ) → ℚ) (n : Fin 1 → ℕ) :
    actNat (q := two) ℚ (E 0) g n = g (n + Pi.single 0 1) := by
  simp [actNat, actOn, E, ops]

/-- `(Q g)(n) = 2^n g(n)`. -/
theorem actNat_Q (g : (Fin 1 → ℕ) → ℚ) (n : Fin 1 → ℕ) :
    actNat (q := two) ℚ (Q 0) g n = 2 ^ n 0 * g n := by
  have h2 : ((two : ℚˣ) : ℚ) = 2 := rfl
  simp [actNat, actOn, Q, ops, h2]

/-- `(E^b f)(n) = 3^{(n+b)²}`. -/
theorem actNat_E_pow_gaussian (b : ℕ) (n : Fin 1 → ℕ) :
    actNat (q := two) ℚ (E 0 ^ b) gaussian n = 3 ^ ((n 0 + b) ^ 2) := by
  induction b generalizing n with
  | zero => simp [gaussian]
  | succ b ih =>
    rw [pow_succ', map_mul, Module.End.mul_apply, actNat_E, ih]
    simp only [Pi.add_apply, Pi.single_eq_same]
    ring_nf

/-- `(Q^a g)(n) = (2^n)^a g(n)`. -/
theorem actNat_Q_pow (a : ℕ) (g : (Fin 1 → ℕ) → ℚ) (n : Fin 1 → ℕ) :
    actNat (q := two) ℚ (Q 0 ^ a) g n = (2 ^ n 0) ^ a * g n := by
  induction a with
  | zero => simp
  | succ a ih => rw [pow_succ', map_mul, Module.End.mul_apply, actNat_Q, ih]; ring

/-- `(Q^a E^b f)(n) = 2^{a n} 3^{(n+b)²}`. -/
theorem monomial_apply (a b : ℕ) (n : Fin 1 → ℕ) :
    actNat (q := two) ℚ (Q 0 ^ a * E 0 ^ b) gaussian n = (2 ^ n 0) ^ a * 3 ^ ((n 0 + b) ^ 2) := by
  rw [map_mul, Module.End.mul_apply, actNat_Q_pow, actNat_E_pow_gaussian]

/-- The operator `g ↦ (n ↦ 3^{-(2n+1)} g(n+1))` on functions `ℕ^1 → ℚ`. -/
def shiftDamp : Module.End ℚ ((Fin 1 → ℕ) → ℚ) where
  toFun g n := g (n + Pi.single 0 1) * ((3 : ℚ) ^ (2 * n 0 + 1))⁻¹
  map_add' g h := by funext n; simp [add_mul]
  map_smul' c g := by funext n; simp [mul_assoc]

/-- `Q^a E^b f` is an eigenvector of `shiftDamp` with eigenvalue `2^a 3^{2b}`. -/
theorem shiftDamp_monomial (a b : ℕ) :
    shiftDamp (actNat (q := two) ℚ (Q 0 ^ a * E 0 ^ b) gaussian) =
      ((2 : ℚ) ^ a * 3 ^ (2 * b)) • actNat (q := two) ℚ (Q 0 ^ a * E 0 ^ b) gaussian := by
  funext n
  simp only [shiftDamp, LinearMap.coe_mk, AddHom.coe_mk, monomial_apply, Pi.add_apply,
    Pi.single_eq_same, Pi.smul_apply, smul_eq_mul]
  rw [show (n 0 + 1 + b) ^ 2 = (n 0 + b) ^ 2 + 2 * b + (2 * n 0 + 1) by ring, pow_add, pow_add]
  field_simp
  ring

/-- The eigenvalues `2^a 3^{2b}` are distinct. -/
theorem eigenvalue_injective :
    Function.Injective fun x : ℕ × ℕ => (2 : ℚ) ^ x.1 * 3 ^ (2 * x.2) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  have h' : 2 ^ a * 3 ^ (2 * b) = 2 ^ c * 3 ^ (2 * d) := by simp only at h; exact_mod_cast h
  have h2 := congrArg (fun m => Nat.factorization m 2) h'
  have h3 := congrArg (fun m => Nat.factorization m 3) h'
  simp [Nat.factorization_mul, Nat.factorization_pow, Nat.prime_two.factorization,
    Nat.prime_three.factorization] at h2 h3
  simp only [Prod.mk.injEq]
  omega

/-- The recursion ideal of the Gaussian `3^{n²}` at `q = 2` is zero: it satisfies no
q-difference equation. -/
theorem annihilatorIdeal_gaussian : annihilatorIdeal (actNat (q := two) ℚ) gaussian = ⊥ := by
  set mono := fun x : ℕ × ℕ => (Q 0 ^ x.1 * E 0 ^ x.2 : QWeylAlgebra ℚ two (Fin 1))
  set φ := (LinearMap.applyₗ gaussian).comp (actNat (q := two) ℚ).toLinearMap
  have hli : LinearIndependent ℚ (φ ∘ mono) :=
    Module.End.eigenvectors_linearIndependent' shiftDamp _ eigenvalue_injective _ fun x =>
      Module.End.hasEigenvector_iff.2 ⟨Module.End.mem_eigenspace_iff.2 (shiftDamp_monomial _ _),
        fun h => by
          have h2 : actNat (q := two) ℚ (Q 0 ^ x.1 * E 0 ^ x.2) gaussian 0 = 0 := congrFun h 0
          rw [monomial_apply] at h2
          simp at h2⟩
  refine eq_bot_iff.2 fun P hP => ?_
  have hspan : P ∈ LinearMap.range (Finsupp.linearCombination ℚ mono) := by
    rw [Finsupp.range_linearCombination, span_monomials]; trivial
  obtain ⟨c, rfl⟩ := hspan
  have h0 : φ (Finsupp.linearCombination ℚ mono c) = 0 := hP
  rw [Finsupp.apply_linearCombination] at h0
  rw [linearIndependent_iff.1 hli c h0, map_zero]
  exact Submodule.zero_mem _

end GaussianNearMiss
