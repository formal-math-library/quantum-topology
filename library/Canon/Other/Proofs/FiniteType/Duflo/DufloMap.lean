import Canon.Other.Proofs.FiniteType.Duflo.Enveloping
import Canon.Other.Proofs.FiniteType.Wheeling.ModifiedBernoulli
import Mathlib.Algebra.Algebra.Subalgebra.Basic

/-!
# The Duflo–Kirillov map of a Lie superalgebra

The invariant elements of the symmetric algebra, the differential operator of the square root of
the Duflo function, and the Duflo–Kirillov map.

## Main definitions

* `Canon.FiniteType.LieSuperalgebra.invariants`: the algebra `S(g)^g`.
* `Canon.FiniteType.LieSuperalgebra.dufloOperator`: the operator of `j ^ (1/2)`.
* `Canon.FiniteType.LieSuperalgebra.dufloKirillovMap`: the composite of this operator and `χ`.
-/

noncomputable section

namespace Canon.FiniteType.LieSuperalgebra

open Module

variable {K L : Type*} [Field K] [AddCommGroup L] [Module K L] (g : LieSuperalgebra K L)

theorem isDerivationData_bracket {p : ZMod 2} {x : L} (hx : x ∈ g.part p) :
    g.IsDerivationData p (g.symmι ∘ₗ g.bracket x) := by
  intro i j y hy z hz
  rw [LinearMap.comp_apply, add_comm i p]
  exact g.symmι_mul_symmι (g.bracket_mem x hx y hy) hz

/-- The adjoint action of a homogeneous element on `S(g)`: the superderivation extending
`y ↦ [x, y]`. -/
def adjointDerivation {p : ZMod 2} {x : L} (hx : x ∈ g.part p) :
    Module.End K g.SymmetricAlgebra :=
  g.derivation p (g.symmι ∘ₗ g.bracket x) (g.isDerivationData_bracket hx)

theorem adjointDerivation_mul_eq_zero {p : ZMod 2} {x : L} (hx : x ∈ g.part p)
    {a b : g.SymmetricAlgebra} (ha : g.adjointDerivation hx a = 0)
    (hb : g.adjointDerivation hx b = 0) : g.adjointDerivation hx (a * b) = 0 := by
  simp_all [adjointDerivation, SuperGrading.derivation, Matrix.mul_apply, Fin.sum_univ_two]

/-- The subalgebra `S(g)^g` of the elements of `S(g)` killed by the adjoint action of every
homogeneous element of `g`, extended to `S(g)` by superderivations.

-/
def invariants : Subalgebra K g.SymmetricAlgebra where
  carrier := {a | ∀ (p : ZMod 2) (x : L) (hx : x ∈ g.part p), g.adjointDerivation hx a = 0}
  mul_mem' ha hb p x hx := g.adjointDerivation_mul_eq_zero hx (ha p x hx) (hb p x hx)
  add_mem' ha hb p x hx := by rw [map_add, ha p x hx, hb p x hx, add_zero]
  algebraMap_mem' r p x hx := by simp [adjointDerivation]

theorem mem_invariants {a : g.SymmetricAlgebra} : a ∈ g.invariants ↔
    ∀ (p : ZMod 2) (x : L) (hx : x ∈ g.part p), g.adjointDerivation hx a = 0 :=
  Iff.rfl

variable [FiniteDimensional K L]

/-- The summand at a word of basis vectors of the operator of the function
`x ↦ ∑ cₙ str ((ad x) ^ n)`. -/
def traceSummand (c : ℕ → K) (a : g.SymmetricAlgebra)
    (w : List (Fin (finrank K (g.part 0)) ⊕ Fin (finrank K (g.part 1)))) : g.SymmetricAlgebra :=
  (c w.length * g.supertrace (w.map fun i ↦ g.bracket (g.homogeneousBasis i)).prod) •
    g.wordPartial w a

theorem finite_support_traceSummand (c : ℕ → K) (a : g.SymmetricAlgebra) :
    (Function.support (g.traceSummand c a)).Finite :=
  g.finite_support_wordPartial a _ fun w h ↦ by simp [traceSummand, h]

/-- The constant-coefficient differential operator on `S(g)` of the function
`x ↦ ∑ cₙ str ((ad x) ^ n)` on `g`, each coordinate of `x` becoming the partial derivative along
its basis vector. -/
def traceOperator (c : ℕ → K) : Module.End K g.SymmetricAlgebra where
  toFun a := ∑ᶠ w, g.traceSummand c a w
  map_add' a b := by
    rw [← finsum_add_distrib (g.finite_support_traceSummand c a)
      (g.finite_support_traceSummand c b)]
    exact finsum_congr fun w ↦ by simp [traceSummand, smul_add]
  map_smul' r a := by
    rw [RingHom.id_apply, smul_finsum' r (g.finite_support_traceSummand c a)]
    exact finsum_congr fun w ↦ by simp [traceSummand, smul_smul, mul_comm, mul_left_comm]

theorem traceOperator_mem_degreeLE {c : ℕ → K} (hc : c 0 = 0) {n : ℕ} {a : g.SymmetricAlgebra}
    (ha : a ∈ g.degreeLE n) : g.traceOperator c a ∈ g.degreeLE (n - 1) := by
  change ∑ᶠ w, g.traceSummand c a w ∈ _
  rw [finsum_eq_sum _ (g.finite_support_traceSummand c a)]
  refine Submodule.sum_mem _ fun w _ ↦ ?_
  rcases w with _ | ⟨i, w⟩
  · simp [traceSummand, hc]
  · exact Submodule.smul_mem _ _ (g.degreeLE_mono (by simp; omega)
      (g.wordPartial_mem_degreeLE _ ha))

theorem traceOperator_eq_zero {c : ℕ → K} (hc : c 0 = 0) {a : g.SymmetricAlgebra}
    (ha : a ∈ g.degreeLE 0) : g.traceOperator c a = 0 := by
  change ∑ᶠ w, g.traceSummand c a w = 0
  refine finsum_eq_zero_of_forall_eq_zero fun w ↦ ?_
  rcases w with _ | ⟨i, w⟩
  · simp [traceSummand, hc]
  · simp [traceSummand, g.wordPartial_eq_zero (i :: w) ha (by simp)]

theorem traceOperator_pow_eq_zero {c : ℕ → K} (hc : c 0 = 0) {n k : ℕ} {a : g.SymmetricAlgebra}
    (ha : a ∈ g.degreeLE n) (h : n < k) : (g.traceOperator c ^ k) a = 0 := by
  induction k generalizing n a with
  | zero => simp at h
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [g.traceOperator_eq_zero hc ha, map_zero]
    · exact ih (g.traceOperator_mem_degreeLE hc ha) (by omega)

theorem finite_support_pow_traceOperator {c : ℕ → K} (hc : c 0 = 0) (a : g.SymmetricAlgebra) :
    (Function.support fun k : ℕ ↦
      (k.factorial : K)⁻¹ • (g.traceOperator c ^ k) a).Finite := by
  obtain ⟨n, hn⟩ := g.exists_mem_degreeLE a
  refine (Set.finite_Iic n).subset fun k hk ↦ ?_
  by_contra h
  exact hk (by simp [g.traceOperator_pow_eq_zero hc hn (by simpa using h)])

/-- The exponential of `traceOperator c`, for `c 0 = 0`: on each element only finitely many powers
are non-zero. -/
def expTraceOperator (c : ℕ → K) (hc : c 0 = 0) : Module.End K g.SymmetricAlgebra where
  toFun a := ∑ᶠ k : ℕ, (k.factorial : K)⁻¹ • (g.traceOperator c ^ k) a
  map_add' a b := by
    rw [← finsum_add_distrib (g.finite_support_pow_traceOperator hc a)
      (g.finite_support_pow_traceOperator hc b)]
    exact finsum_congr fun k ↦ by simp [smul_add]
  map_smul' r a := by
    rw [RingHom.id_apply, smul_finsum' r (g.finite_support_pow_traceOperator hc a)]
    exact finsum_congr fun k ↦ by simp [smul_comm r]

/-- The operator `∂_{j^{1/2}}` on `S(g)` of the square root of the Duflo function
`j x = sdet (sinh (ad x / 2) / (ad x / 2))`: as `log ∘ sdet = str ∘ log`, this root is the
exponential of `∑ bₙ str ((ad x) ^ n)`, with the modified Bernoulli numbers
`∑ bₙ tⁿ = ½ log (sinh (t/2) / (t/2))`, and the coordinates of `x` act as the partial derivatives.


-/
def dufloOperator [CharZero K] : Module.End K g.SymmetricAlgebra :=
  g.expTraceOperator (fun n ↦ (modifiedBernoulli n : K)) (by simp [modifiedBernoulli])

variable [CharZero K]

/-- The Duflo–Kirillov map `χ ∘ ∂_{j^{1/2}} : S(g) → U(g)`.

-/
def dufloKirillovMap : g.SymmetricAlgebra →ₗ[K] g.EnvelopingAlgebra :=
  g.symmetrization ∘ₗ g.dufloOperator

end Canon.FiniteType.LieSuperalgebra
