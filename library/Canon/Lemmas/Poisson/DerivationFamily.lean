/-
The Poisson bracket of a family of commuting derivations, and log-canonical brackets.
-/
import Canon.Lemmas.Poisson.CommutingDerivations
import Canon.Lemmas.FieldTheory.RationalCoordinates
import Canon.Lemmas.RingTheory.Derivation.FractionRing
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.RingTheory.Derivation.Lie

/-!
# Poisson brackets of commuting derivations

A finite family `δ` of commuting derivations of a commutative algebra and a skew-symmetric matrix
`Ω` of scalars give the Poisson bracket `{a, b} = ∑ i j, Ω i j • (δ i a * δ j b)`. For the Euler
derivations `x i ∂/∂(x i)` of a field of rational functions this is the bracket with
`{x i, x j} = Ω i j • (x i * x j)`.

## Main definitions

* `PoissonAlgebra.ofDerivationFamily`: the bracket of a commuting family.
* `PoissonAlgebra.transport`: a bracket carried along an isomorphism of algebras.

## Main results

* `PoissonAlgebra.exists_bracket_eq_smul_mul`: every skew-symmetric matrix is the matrix of a
  bracket on the field of rational functions that is log-canonical in the coordinates.
-/

noncomputable section

namespace PoissonAlgebra

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

section Family

variable {ι : Type*} [Fintype ι] (δ : ι → Derivation R A A) (Ω : ι → ι → R)

/-- The bilinear map `(a, b) ↦ ∑ i j, Ω i j • (δ i a * δ j b)`. -/
def familyBracket : A →ₗ[R] A →ₗ[R] A :=
  LinearMap.mk₂ R (fun a b => ∑ i, ∑ j, Ω i j • (δ i a * δ j b))
    (fun a a' b => by simp only [map_add, add_mul, smul_add, Finset.sum_add_distrib])
    (fun r a b => by
      simp only [Derivation.map_smul, smul_mul_assoc, Finset.smul_sum, smul_comm r])
    (fun a b b' => by simp only [map_add, mul_add, smul_add, Finset.sum_add_distrib])
    (fun r a b => by
      simp only [Derivation.map_smul, mul_smul_comm, Finset.smul_sum, smul_comm r])

/-- The bracket of a family on two elements. -/
theorem familyBracket_apply (a b : A) :
    familyBracket δ Ω a b = ∑ i, ∑ j, Ω i j • (δ i a * δ j b) :=
  LinearMap.mk₂_apply ..

/-- The sum of the products of a first derivative, a second derivative and a first derivative
that occurs when the bracket of a family is applied twice. -/
def familyTriple (a b c : A) : A :=
  ∑ i, ∑ j, ∑ k, ∑ l, (Ω i j * Ω k l) • (δ i a * δ j (δ k b) * δ l c)

/-- The bracket with a bracket splits into two triple sums. -/
theorem familyBracket_familyBracket (hΩ : ∀ i j, Ω i j = -Ω j i) (a b c : A) :
    familyBracket δ Ω a (familyBracket δ Ω b c) =
      familyTriple δ Ω a b c - familyTriple δ Ω a c b := by
  have h1 : ∀ i j, Ω i j • (δ i a * δ j (familyBracket δ Ω b c)) =
      (∑ k, ∑ l, (Ω i j * Ω k l) • (δ i a * δ j (δ k b) * δ l c)) -
        ∑ k, ∑ l, (Ω i j * Ω k l) • (δ i a * δ j (δ k c) * δ l b) := by
    intro i j
    rw [Finset.sum_comm (f := fun k l => (Ω i j * Ω k l) • (δ i a * δ j (δ k c) * δ l b)),
      sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, familyBracket_apply]
    simp only [map_sum, Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Derivation.map_smul, Derivation.leibniz, hΩ l k, mul_smul_comm, smul_smul, mul_neg,
      neg_smul, neg_neg, ← smul_add]
    congr 1
    simp only [smul_eq_mul]
    ring
  rw [familyBracket_apply δ Ω a]
  simp only [h1, Finset.sum_sub_distrib, familyTriple]

/-- The triple sum of a commuting family is symmetric in its outer arguments. -/
theorem familyTriple_comm (hΩ : ∀ i j, Ω i j = -Ω j i)
    (hδ : ∀ i j a, δ i (δ j a) = δ j (δ i a)) (a b c : A) :
    familyTriple δ Ω a b c = familyTriple δ Ω c b a := by
  let F : ι → ι → ι → ι → A := fun i j k l => (Ω i j * Ω k l) • (δ i a * δ j (δ k b) * δ l c)
  let G : ι → ι → ι → ι → A := fun i j k l => (Ω i j * Ω k l) • (δ i c * δ j (δ k b) * δ l a)
  have hFG : ∀ i j k l, F i j k l = G l k j i := by
    intro i j k l
    simp only [F, G, hΩ l k, hΩ j i, neg_mul_neg, hδ k j]
    rw [mul_comm (Ω k l)]
    congr 1
    ring
  calc familyTriple δ Ω a b c = ∑ p : ι × ι × ι × ι, F p.1 p.2.1 p.2.2.1 p.2.2.2 := by
        simp only [familyTriple, Fintype.sum_prod_type, F]
    _ = ∑ p : ι × ι × ι × ι, G p.1 p.2.1 p.2.2.1 p.2.2.2 :=
        Fintype.sum_equiv
          ⟨fun p => (p.2.2.2, p.2.2.1, p.2.1, p.1), fun p => (p.2.2.2, p.2.2.1, p.2.1, p.1),
            fun _ => rfl, fun _ => rfl⟩ _ _ fun p => hFG _ _ _ _
    _ = familyTriple δ Ω c b a := by
        simp only [familyTriple, Fintype.sum_prod_type, G]

/-- The bracket of a family with a skew-symmetric matrix changes sign with its arguments. -/
theorem familyBracket_swap (hΩ : ∀ i j, Ω i j = -Ω j i) (a b : A) :
    familyBracket δ Ω a b = -familyBracket δ Ω b a := by
  rw [familyBracket_apply, familyBracket_apply, Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hΩ j i, neg_smul, mul_comm]

/-- The Poisson bracket `{a, b} = ∑ i j, Ω i j • (δ i a * δ j b)` of commuting derivations `δ` and
an alternating matrix `Ω`. -/
def ofDerivationFamily (hΩ : ∀ i j, Ω i j = -Ω j i) (hΩ₀ : ∀ i, Ω i i = 0)
    (hδ : ∀ i j a, δ i (δ j a) = δ j (δ i a)) : PoissonAlgebra R A where
  bracket := familyBracket δ Ω
  bracket_self a := by
    rw [familyBracket_apply, ← Fintype.sum_prod_type']
    refine Finset.sum_involution (fun p _ => (p.2, p.1)) (fun p _ => ?_) (fun p _ hne heq => ?_)
      (fun p _ => Finset.mem_univ _) (fun p _ => rfl)
    · change Ω p.1 p.2 • (δ p.1 a * δ p.2 a) + Ω p.2 p.1 • (δ p.2 a * δ p.1 a) = 0
      rw [hΩ p.2 p.1, neg_smul, mul_comm (δ p.2 a), add_neg_cancel]
    · apply hne
      have h : p.2 = p.1 := congrArg Prod.fst heq
      rw [h, hΩ₀, zero_smul]
  jacobi a b c := by
    rw [familyBracket_swap δ Ω hΩ (familyBracket δ Ω a b) c,
      familyBracket_familyBracket δ Ω hΩ, familyBracket_familyBracket δ Ω hΩ,
      familyBracket_familyBracket δ Ω hΩ, familyTriple_comm δ Ω hΩ hδ c a b,
      familyTriple_comm δ Ω hΩ hδ c b a, familyTriple_comm δ Ω hΩ hδ b c a]
    abel
  leibniz a b c := by
    simp only [familyBracket_apply, Derivation.leibniz, smul_eq_mul, mul_add, smul_add,
      Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
    rw [add_comm]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_ <;>
      congr 1 <;> ring

end Family

/-- A Poisson bracket carried along an isomorphism of algebras. -/
def transport {B : Type*} [CommRing B] [Algebra R B] (P : PoissonAlgebra R A) (e : A ≃ₐ[R] B) :
    PoissonAlgebra R B where
  bracket := LinearMap.mk₂ R (fun a b => e (P.bracket (e.symm a) (e.symm b)))
    (fun a a' b => by simp) (fun r a b => by simp) (fun a b b' => by simp)
    (fun r a b => by simp)
  bracket_self a := by simp [P.bracket_self]
  jacobi a b c := by simp [P.jacobi (e.symm a)]
  leibniz a b c := by simp [P.leibniz]

/-- The carried bracket of two images. -/
theorem transport_bracket_apply {B : Type*} [CommRing B] [Algebra R B] (P : PoissonAlgebra R A)
    (e : A ≃ₐ[R] B) (a b : A) :
    (P.transport e).bracket (e a) (e b) = e (P.bracket a b) := by
  change e (P.bracket (e.symm (e a)) (e.symm (e b))) = _
  rw [e.symm_apply_apply, e.symm_apply_apply]

open MvPolynomial

/-- A family of coordinates of a field of rational functions and an alternating matrix of scalars
give a Poisson bracket that is log-canonical in the coordinates with that matrix. -/
theorem exists_bracket_eq_smul_mul {K F ι : Type*} [Field K] [Field F] [Algebra K F] [Fintype ι]
    {x : ι → F} (hx : AlgebraicIndependent K x)
    (hxt : IntermediateField.adjoin K (Set.range x) = ⊤) (Ω : ι → ι → K)
    (hΩ : ∀ i j, Ω i j = -Ω j i) (hΩ₀ : ∀ i, Ω i i = 0) :
    ∃ P : PoissonAlgebra K F, ∀ i j, P.bracket (x i) (x j) = Ω i j • (x i * x j) := by
  classical
  let L := FractionRing (MvPolynomial ι K)
  let ε : ι → Derivation K (MvPolynomial ι K) (MvPolynomial ι K) := fun i =>
    (X i : MvPolynomial ι K) • pderiv i
  have hεX : ∀ i j, ε i (X j) = if i = j then X j else 0 := by
    intro i j
    simp only [ε, Derivation.smul_apply, pderiv_X, smul_eq_mul, Pi.single_apply]
    rcases eq_or_ne i j with h | h
    · subst h
      simp
    · simp [h, h.symm]
  have hε : ∀ i j p, ε i (ε j p) = ε j (ε i p) := by
    intro i j p
    have h0 : ⁅ε i, ε j⁆ = 0 := MvPolynomial.derivation_ext fun l => by
      rw [Derivation.commutator_apply, hεX, hεX, apply_ite (ε i), apply_ite (ε j), map_zero,
        map_zero, hεX, hεX, Derivation.coe_zero, Pi.zero_apply]
      by_cases hi : i = l <;> by_cases hj : j = l <;> simp [hi, hj]
    exact sub_eq_zero.1 (by rw [← Derivation.commutator_apply, h0, Derivation.coe_zero,
      Pi.zero_apply])
  let δ : ι → Derivation K L L := fun i => Derivation.fractionRing L (ε i)
  have hδX : ∀ i j, δ i (algebraMap (MvPolynomial ι K) L (X j)) =
      if i = j then algebraMap (MvPolynomial ι K) L (X j) else 0 := by
    intro i j
    rw [Derivation.fractionRing_algebraMap, hεX, apply_ite (algebraMap (MvPolynomial ι K) L),
      map_zero]
  let P := ofDerivationFamily δ Ω hΩ hΩ₀
    fun i j a => Derivation.fractionRing_comm L (ε i) (ε j) (hε i j) a
  refine ⟨P.transport (hx.coordEquiv hxt), fun i j => ?_⟩
  rw [← hx.coordEquiv_X hxt i, ← hx.coordEquiv_X hxt j, transport_bracket_apply, ← map_mul,
    ← map_smul]
  congr 1
  change familyBracket δ Ω (algebraMap (MvPolynomial ι K) L (X i))
    (algebraMap (MvPolynomial ι K) L (X j)) = _
  rw [familyBracket_apply, Finset.sum_eq_single i, Finset.sum_eq_single j, hδX, hδX, if_pos rfl,
    if_pos rfl]
  all_goals first
    | exact fun h => absurd (Finset.mem_univ _) h
    | exact fun b _ hb => by simp [hδX, hb]

end PoissonAlgebra
