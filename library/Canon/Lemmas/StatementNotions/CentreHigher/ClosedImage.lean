import Canon.Lemmas.RingTheory.OpenOrbit
import Canon.Lemmas.ShortProofs.GoodLocus.FreeOrbit

/-!
# The image of a matrix representation of an affine group is closed

An invertible matrix that satisfies all equations between the coefficients of a matrix
representation of a connected affine group is the matrix of a point of the group.

## Main results

* `StatementNotions.CentreHigher.exists_map_eq`
-/

noncomputable section

open AffineGroup MvPolynomial ShortProofs.GoodLocus

namespace StatementNotions.CentreHigher

/-- Surjective endomorphisms of a Noetherian ring that keep an ideal reflect it. -/
theorem comap_le_of_le_comap {R : Type*} [CommRing R] [IsNoetherianRing R] {τ : R →+* R}
    (hτ : Function.Surjective τ) {I : Ideal R} (h : I ≤ I.comap τ) : I.comap τ ≤ I := by
  let J : ℕ →o Ideal R :=
    ⟨fun n => I.comap (τ ^ n), monotone_nat_of_le_succ fun n x hx => by
      rw [Ideal.mem_comap, pow_succ', RingHom.mul_def, RingHom.comp_apply]
      exact h hx⟩
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.2 ‹IsNoetherianRing R› J
  intro x hx
  obtain ⟨y, rfl⟩ : ∃ y, (τ ^ n) y = x := by
    rw [RingHom.coe_pow]
    exact hτ.iterate n x
  have hy : y ∈ J (n + 1) := by
    change (τ ^ (n + 1)) y ∈ I
    rwa [pow_succ', RingHom.mul_def, RingHom.comp_apply]
  exact (hn (n + 1) n.le_succ).ge hy

variable {k ι : Type*} [Field k]

section Values

variable {B : Type*} [CommRing B] [Algebra k B]

/-- The values of polynomials at a matrix. -/
abbrev valueAt (M : Matrix ι ι B) : MvPolynomial (ι × ι) k →ₐ[k] B :=
  aeval fun p => M p.1 p.2

theorem valueAt_comp {C : Type*} [CommRing C] [Algebra k C] (f : B →ₐ[k] C) (M : Matrix ι ι B) :
    f.comp (valueAt M) = valueAt (M.map f) :=
  algHom_ext fun p => by simp

end Values

variable [Fintype ι]

/-- The polynomials at the product with a matrix on the left. -/
def leftMul (S : Matrix ι ι k) : MvPolynomial (ι × ι) k →ₐ[k] MvPolynomial (ι × ι) k :=
  aeval fun p => ∑ j, C (S p.1 j) * X (j, p.2)

/-- The polynomials at the product with a matrix on the right. -/
def rightMul (S : Matrix ι ι k) : MvPolynomial (ι × ι) k →ₐ[k] MvPolynomial (ι × ι) k :=
  aeval fun p => ∑ j, X (p.1, j) * C (S j p.2)

theorem valueAt_comp_leftMul (S M : Matrix ι ι k) :
    (valueAt M).comp (leftMul S) = valueAt (S * M) :=
  algHom_ext fun p => by simp [leftMul, Matrix.mul_apply]

theorem valueAt_comp_rightMul (S M : Matrix ι ι k) :
    (valueAt M).comp (rightMul S) = valueAt (M * S) :=
  algHom_ext fun p => by simp [rightMul, Matrix.mul_apply]

theorem leftMul_surjective [DecidableEq ι] {S : Matrix ι ι k} (hS : IsUnit S) :
    Function.Surjective (leftMul S) := by
  obtain ⟨S, rfl⟩ := hS
  have h : (leftMul S.1).comp (leftMul S⁻¹.1) = AlgHom.id k _ := algHom_ext fun p => by
    have h (j : ι) : ∑ i, S⁻¹.1 p.1 i * S.1 i j = (1 : Matrix ι ι k) p.1 j :=
      congrFun (congrFun S.inv_mul p.1) j
    simp only [leftMul, AlgHom.comp_apply, aeval_X, map_sum, map_mul, Finset.mul_sum, aeval_C,
      algebraMap_eq, ← mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, ← C_mul, ← map_sum, h, Matrix.one_apply]
    simp
  exact fun P => ⟨leftMul S⁻¹.1 P, DFunLike.congr_fun h P⟩

variable {H : Type*} [CommRing H] [HopfAlgebra k H] [IsAlgClosed k] [IsDomain H]
  [Algebra.FiniteType k H] {N : Matrix ι ι H}

omit [Fintype ι] in
/-- Functions on the group that are polynomials in the matrices of a representation. -/
theorem valueAt_eq_zero_iff {P : MvPolynomial (ι × ι) k} :
    valueAt N P = 0 ↔ ∀ x : Points k H k, valueAt (N.map x.hom) P = 0 := by
  have h (x : Points k H k) : x.hom (valueAt N P) = valueAt (N.map x.hom) P :=
    DFunLike.congr_fun (valueAt_comp x.hom N) P
  refine ⟨fun hP x => ?_, fun hP => ext_points (k := k) fun x => ?_⟩
  · rw [← h, hP, map_zero]
  · rw [h, hP, map_zero]

variable (hN : ∀ x y : Points k H k, N.map (x * y).hom = N.map x.hom * N.map y.hom)

include hN

/-- The equations of a matrix representation hold at products with its matrices. -/
theorem valueAt_mul_eq_zero {T : Matrix ι ι k}
    (h : ∀ P : MvPolynomial (ι × ι) k, valueAt N P = 0 → valueAt T P = 0) (x : Points k H k)
    {P : MvPolynomial (ι × ι) k} (hP : valueAt N P = 0) : valueAt (T * N.map x.hom) P = 0 := by
  rw [← valueAt_comp_rightMul, AlgHom.comp_apply]
  refine h _ (valueAt_eq_zero_iff.2 fun y => ?_)
  rw [← AlgHom.comp_apply, valueAt_comp_rightMul, ← hN]
  exact valueAt_eq_zero_iff.1 hP _

/-- **The image of a matrix representation is closed** in the invertible matrices. -/
theorem exists_map_eq [DecidableEq ι] (hN1 : N.map (1 : Points k H k).hom = 1) {T : Matrix ι ι k}
    (hT : IsUnit T)
    (h : ∀ P : MvPolynomial (ι × ι) k, valueAt N P = 0 → valueAt T P = 0) :
    ∃ x : Points k H k, N.map x.hom = T := by
  obtain ⟨f, hf, hU⟩ := OpenOrbit.exists_basicOpen_subset_range_comap
    (valueAt N : MvPolynomial (ι × ι) k →ₐ[k] H)
  obtain ⟨x, hx⟩ : ∃ x : Points k H k, valueAt (T * N.map x.hom) f ≠ 0 := by
    by_contra hx
    push Not at hx
    have key {P : MvPolynomial (ι × ι) k}
        (hP : ∀ x : Points k H k, valueAt (T * N.map x.hom) P = 0) :
        valueAt N (leftMul T P) = 0 := valueAt_eq_zero_iff.2 fun x => by
      rw [← AlgHom.comp_apply, valueAt_comp_leftMul, hP]
    exact hf (comap_le_of_le_comap (τ := (leftMul T).toRingHom) (I := RingHom.ker (valueAt N))
      (leftMul_surjective hT) (fun P hP => key fun x => valueAt_mul_eq_zero hN h x hP) (key hx))
  obtain ⟨y, hy⟩ := OpenOrbit.exists_eq_comp_of_mem_range_comap _
    (valueAt (T * N.map x.hom)) (hU _ (fun P hP => valueAt_mul_eq_zero hN h x hP) hx)
  refine ⟨Points.of y * x⁻¹, ?_⟩
  have h1 : N.map y = T * N.map x.hom := Matrix.ext fun a b => by
    have := DFunLike.congr_fun hy (X (a, b))
    simpa using this.symm
  rw [hN, Points.hom_of, h1, mul_assoc, ← hN, mul_inv_cancel, hN1, mul_one]

end StatementNotions.CentreHigher
