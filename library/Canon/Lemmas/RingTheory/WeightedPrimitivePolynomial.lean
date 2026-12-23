/-
Polynomial bialgebras with primitive variables, graded by weights.
-/
import Canon.RingTheory.Bialgebra.FilteredGraded
import Canon.RingTheory.Bialgebra.PrimitiveElement
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Polynomial algebras with primitive variables

The polynomial algebra in variables `X i` is a bialgebra in which every variable is primitive.
Weights on the variables grade it.  Over a field of characteristic zero its primitive elements
are the linear forms, so it is the symmetric algebra on its primitive elements.

The bialgebra structure and its gradings are definitions, to be made local instances where they are used.
-/

noncomputable section

open TensorProduct

namespace MvPolynomial.PrimitiveVariables

variable (σ R : Type*) [CommRing R]

/-- The bialgebra structure on a polynomial algebra with primitive variables. -/
@[instance_reducible]
def bialgebra : Bialgebra R (MvPolynomial σ R) :=
  Bialgebra.ofAlgHom (aeval fun i => X i ⊗ₜ[R] 1 + 1 ⊗ₜ[R] X i) (aeval fun _ => 0)
    (by
      refine algHom_ext fun i => ?_
      simp [TensorProduct.add_tmul, TensorProduct.tmul_add, Algebra.TensorProduct.one_def,
        add_assoc])
    (by refine algHom_ext fun i => ?_; simp)
    (by refine algHom_ext fun i => ?_; simp)

attribute [local instance] bialgebra

variable {σ R}

theorem comul_X (i : σ) :
    Coalgebra.comul (R := R) (X i : MvPolynomial σ R) = X i ⊗ₜ[R] 1 + 1 ⊗ₜ[R] X i :=
  aeval_X (fun i : σ => (X i : MvPolynomial σ R) ⊗ₜ[R] 1 + 1 ⊗ₜ[R] X i) i

theorem X_mem_primitiveSubmodule (i : σ) :
    (X i : MvPolynomial σ R) ∈ Bialgebra.primitiveSubmodule R (MvPolynomial σ R) :=
  comul_X i

private theorem tmul_mem {w : σ → ℕ} {p q n : ℕ} (h : p + q = n) {a b : MvPolynomial σ R}
    (ha : a ∈ weightedHomogeneousSubmodule R w p) (hb : b ∈ weightedHomogeneousSubmodule R w q) :
    a ⊗ₜ[R] b ∈ Submodule.tensorAntidiagonal (weightedHomogeneousSubmodule R w) n :=
  Submodule.mem_iSup_of_mem ((p, q) : ℕ × ℕ)
    (Submodule.mem_iSup_of_mem h (Submodule.apply_mem_map₂ _ ha hb))

private theorem mul_mem_antidiagonal (w : σ → ℕ) {m k : ℕ}
    {x y : MvPolynomial σ R ⊗[R] MvPolynomial σ R}
    (hx : x ∈ Submodule.tensorAntidiagonal (weightedHomogeneousSubmodule R w) m)
    (hy : y ∈ Submodule.tensorAntidiagonal (weightedHomogeneousSubmodule R w) k) :
    x * y ∈ Submodule.tensorAntidiagonal (weightedHomogeneousSubmodule R w) (m + k) := by
  refine Submodule.mul_le.1 ?_ x hx y hy
  simp only [Submodule.tensorAntidiagonal, Submodule.iSup_mul, Submodule.mul_iSup]
  refine iSup₂_le fun rs hrs => iSup₂_le fun pq hpq => ?_
  rw [Submodule.map₂_eq_span_image2, Submodule.map₂_eq_span_image2, Submodule.span_mul_span,
    Submodule.span_le]
  rintro _ ⟨_, ⟨a, ha, b, hb, rfl⟩, _, ⟨c, hc, d, hd, rfl⟩, rfl⟩
  show (a ⊗ₜ[R] b) * (c ⊗ₜ[R] d) ∈ _
  rw [Algebra.TensorProduct.tmul_mul_tmul]
  refine tmul_mem (p := pq.1 + rs.1) (q := pq.2 + rs.2) (by omega) ?_ ?_
  · exact weightedHomogeneousSubmodule_mul w _ _ (Submodule.mul_mem_mul ha hc)
  · exact weightedHomogeneousSubmodule_mul w _ _ (Submodule.mul_mem_mul hb hd)

private theorem comul_monomial_mem (w : σ → ℕ) (d : σ →₀ ℕ) (c : R) :
    Coalgebra.comul (R := R) (monomial d c) ∈
      Submodule.tensorAntidiagonal (weightedHomogeneousSubmodule R w) (Finsupp.weight w d) := by
  have h1 : (1 : MvPolynomial σ R) ∈ weightedHomogeneousSubmodule R w 0 :=
    isWeightedHomogeneous_one R w
  have hX : ∀ i, (X i : MvPolynomial σ R) ∈ weightedHomogeneousSubmodule R w (w i) :=
    isWeightedHomogeneous_X R w
  induction d using Finsupp.induction generalizing c with
  | zero =>
    rw [map_zero, monomial_zero', ← algebraMap_eq, ← Bialgebra.comulAlgHom_apply,
      AlgHom.commutes, Algebra.algebraMap_eq_smul_one, Algebra.TensorProduct.one_def]
    exact Submodule.smul_mem _ _ (tmul_mem (zero_add 0) h1 h1)
  | @single_add a b f _ hb0 ih =>
    rw [map_add, show monomial (Finsupp.single a b + f) c = X a ^ b * monomial f c by
      rw [← monomial_single_add], ← Bialgebra.comulAlgHom_apply, map_mul, map_pow,
      Bialgebra.comulAlgHom_apply, Bialgebra.comulAlgHom_apply, comul_X, Finsupp.weight_single]
    refine mul_mem_antidiagonal w ?_ (ih c)
    clear ih hb0
    induction b with
    | zero =>
      rw [pow_zero, zero_smul, Algebra.TensorProduct.one_def]
      exact tmul_mem (zero_add 0) h1 h1
    | succ b hb =>
      rw [pow_succ, succ_nsmul]
      exact mul_mem_antidiagonal w hb
        (add_mem (tmul_mem (add_zero _) (hX a) h1) (tmul_mem (zero_add _) h1 (hX a)))

/-- The polynomial algebra with primitive variables, graded by weights of the variables, is a
graded bialgebra. -/
@[instance_reducible]
def gradedBialgebra (w : σ → ℕ) :
    GradedBialgebra (weightedHomogeneousSubmodule R w) where
  toGradedRing := weightedGradedAlgebra R w
  comul_mem n a ha := by
    rw [as_sum a, map_sum]
    refine Submodule.sum_mem _ fun d hd => ?_
    rw [← ha (mem_support_iff.1 hd)]
    exact comul_monomial_mem w d _
  counit_eq_zero k hk a ha := by
    show aeval (fun _ => (0 : R)) a = 0
    rw [aeval_zero']
    simp only [constantCoeff_eq, Algebra.algebraMap_self, RingHom.id_apply]
    exact IsWeightedHomogeneous.coeff_eq_zero ha 0 (by rw [map_zero]; exact fun h => hk h.symm)

variable {K : Type*} [Field K] [CharZero K]

/-- Over a field of characteristic zero the primitive polynomials are the linear forms. -/
theorem primitiveSubmodule_eq_span :
    Bialgebra.primitiveSubmodule K (MvPolynomial σ K) =
      Submodule.span K (Set.range (X : σ → MvPolynomial σ K)) := by
  classical
  refine le_antisymm (fun p hp => ?_)
    (Submodule.span_le.2 (Set.range_subset_iff.2 X_mem_primitiveSubmodule))
  have hφ : ∀ q : MvPolynomial σ K,
      LinearMap.mul' K _ (Coalgebra.comul (R := K) q) = aeval (fun i => (2 : K) • X i) q := by
    have h : (Algebra.TensorProduct.lmul' K).comp (Bialgebra.comulAlgHom K _) =
        aeval fun i => (2 : K) • (X i : MvPolynomial σ K) := by
      refine MvPolynomial.algHom_ext fun i => ?_
      simp [comul_X, two_smul]
    intro q
    rw [← h, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply,
      ← Algebra.TensorProduct.lmul'_toLinearMap]
    rfl
  have hmon : ∀ (d : σ →₀ ℕ) (c : K),
      aeval (fun i => (2 : K) • (X i : MvPolynomial σ K)) (monomial d c) =
        monomial d ((2 : K) ^ d.degree * c) := by
    intro d c
    rw [aeval_monomial, algebraMap_eq, monomial_eq]
    simp only [Finsupp.prod, Finset.prod_pow_eq_pow_sum, Finset.prod_mul_distrib, mul_pow,
      Finsupp.degree_apply, smul_eq_C_mul, map_mul, map_pow]
    ring
  have hcoeff : ∀ q : MvPolynomial σ K, ∀ d, coeff d (aeval (fun i => (2 : K) • X i) q) =
      (2 : K) ^ d.degree * coeff d q := by
    intro q d
    induction q using MvPolynomial.induction_on' with
    | monomial e c =>
      rw [hmon, coeff_monomial, coeff_monomial]
      split_ifs with h
      · rw [h]
      · rw [mul_zero]
    | add a b ha hb => rw [map_add, coeff_add, coeff_add, ha, hb, mul_add]
  have hp2 : aeval (fun i => (2 : K) • X i) p = (2 : K) • p := by
    rw [← hφ, show Coalgebra.comul (R := K) p = p ⊗ₜ[K] 1 + 1 ⊗ₜ[K] p from hp]
    simp [two_smul]
  rw [as_sum p]
  refine Submodule.sum_mem _ fun d hd => ?_
  have h2 := hcoeff p d
  rw [hp2, coeff_smul, smul_eq_mul] at h2
  have hd1 : d.degree = 1 := by
    have h3 : (2 : K) ^ 1 = (2 : K) ^ d.degree := by
      rw [pow_one]; exact mul_right_cancel₀ (mem_support_iff.1 hd) h2
    have h4 : ((2 ^ 1 : ℕ) : K) = ((2 ^ d.degree : ℕ) : K) := by simpa using h3
    exact (Nat.pow_right_injective (le_refl 2) (Nat.cast_injective h4)).symm
  obtain ⟨i, rfl⟩ : d ∈ Set.range fun i : σ => Finsupp.single i (1 : ℕ) := by
    rw [Finsupp.range_single_one]
    exact hd1
  rw [show monomial (Finsupp.single i 1) (coeff (Finsupp.single i 1) p) =
    coeff (Finsupp.single i 1) p • (X i : MvPolynomial σ K) by rw [X, smul_monomial, smul_eq_mul,
      mul_one]]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

/-- Over a field of characteristic zero the polynomial algebra is the symmetric algebra on its
primitive elements. -/
theorem isSymmetricAlgebra :
    IsSymmetricAlgebra (Bialgebra.primitiveSubmodule K (MvPolynomial σ K)).subtype := by
  let P := Bialgebra.primitiveSubmodule K (MvPolynomial σ K)
  let inv : MvPolynomial σ K →ₐ[K] SymmetricAlgebra K P :=
    aeval fun i => SymmetricAlgebra.ι K P ⟨X i, X_mem_primitiveSubmodule i⟩
  show Function.Bijective (SymmetricAlgebra.lift P.subtype)
  have hlin : ∀ (q : MvPolynomial σ K) (hq : q ∈ P), inv q = SymmetricAlgebra.ι K P ⟨q, hq⟩ := by
    intro q hq
    have hs : q ∈ Submodule.span K (Set.range (X : σ → MvPolynomial σ K)) := by
      rw [← primitiveSubmodule_eq_span]; exact hq
    have hle : Submodule.span K (Set.range (X : σ → MvPolynomial σ K)) ≤ P :=
      primitiveSubmodule_eq_span.ge
    induction hs using Submodule.span_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; simp [inv]
    | zero =>
      rw [map_zero, show (⟨0, hq⟩ : P) = 0 from rfl, map_zero]
    | add x y hx hy ihx ihy =>
      rw [map_add, ihx (hle hx), ihy (hle hy), ← map_add]; rfl
    | smul c x hx ih =>
      rw [map_smul, ih (hle hx), ← map_smul]; rfl
  have hl : inv.comp (SymmetricAlgebra.lift P.subtype) = AlgHom.id K _ := by
    refine SymmetricAlgebra.algHom_ext (LinearMap.ext fun x => ?_)
    simpa using hlin x.1 x.2
  have hr : (SymmetricAlgebra.lift P.subtype).comp inv = AlgHom.id K _ := by
    refine MvPolynomial.algHom_ext fun i => ?_
    simp [inv]
  exact Function.bijective_iff_has_inverse.2
    ⟨inv, fun x => DFunLike.congr_fun hl x, fun x => DFunLike.congr_fun hr x⟩

end MvPolynomial.PrimitiveVariables

end
