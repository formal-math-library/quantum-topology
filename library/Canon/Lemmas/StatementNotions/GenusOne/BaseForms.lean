/-
The forms that define a base locus, and the vector fields that keep them.
-/
import Canon.Lemmas.StatementNotions.GenusOne.BaseLocus
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# Vector fields and the base locus of a lattice of rank one

A derivation `ξ` of the function field that acts on the homogeneous coordinates by a matrix `A` and
a common factor, and on the lattice up to a factor, keeps the forms that define the base locus: on
the polynomials it is the linear vector field of `A`.

## Main definitions and results

* `StatementNotions.GenusOne.linearField`: the linear vector field of a matrix.
* `StatementNotions.GenusOne.aeval_linearField_mem`: it keeps the polynomials that define the base
  locus.
-/

noncomputable section

open IsLocalRing MvPolynomial

namespace StatementNotions.GenusOne

section LinearField

variable {k ι : Type*} [Field k] [Fintype ι]

/-- The linear vector field of a matrix, as a derivation of the polynomials. -/
def linearField (A : Matrix ι ι k) : Derivation k (MvPolynomial ι k) (MvPolynomial ι k) :=
  mkDerivation k fun i => ∑ j, A i j • X j

theorem linearField_apply (A : Matrix ι ι k) (f : MvPolynomial ι k) :
    linearField A f = ∑ i, pderiv i f * ∑ j, A i j • X j := by
  classical
  induction f using MvPolynomial.induction_on with
  | C a => simp [linearField]
  | add f g hf hg => simp only [map_add, hf, hg, add_mul, Finset.sum_add_distrib]
  | mul_X f i hf =>
    have hi : ∑ j, f * Pi.single (M := fun _ => MvPolynomial ι k) j 1 i * ∑ l, A j l • X l =
        f * ∑ l, A i l • X l := by
      rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj.symm]) (by simp)]
      simp
    simp only [Derivation.leibniz, hf, pderiv_X, smul_eq_mul, add_mul, Finset.sum_add_distrib, hi]
    rw [linearField, mkDerivation_X, Finset.mul_sum (a := X i)]
    simp only [mul_assoc]

/-- The linear vector field of a matrix keeps the degree. -/
theorem isHomogeneous_linearField (A : Matrix ι ι k) {f : MvPolynomial ι k} {n : ℕ}
    (hf : f.IsHomogeneous n) : (linearField A f).IsHomogeneous n := by
  rw [linearField_apply]
  refine IsHomogeneous.sum _ _ _ fun i _ => ?_
  have hi : (∑ j, A i j • X j : MvPolynomial ι k).IsHomogeneous 1 :=
    IsHomogeneous.sum _ _ _ fun j _ => by
      rw [smul_eq_C_mul]
      exact (isHomogeneous_X k j).C_mul _
  rcases n with - | n
  · rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hf
    rw [hf, pderiv_C, zero_mul]
    exact isHomogeneous_zero _ _ _
  · exact hf.pderiv.mul hi

/-- A derivation of a field on the value of a homogeneous polynomial of degree `n`, if it acts on
the variables by a matrix and a common factor. -/
theorem aeval_linearField {K : Type*} [Field K] [Algebra k K] (ξ : Derivation k K K) {x : ι → K}
    {A : Matrix ι ι k} {θ : K} (hx : ∀ j, ξ (x j) = ∑ l, A j l • x l + θ * x j)
    {f : MvPolynomial ι k} {n : ℕ} (hf : f.IsHomogeneous n) :
    aeval x (linearField A f) = ξ (aeval x f) - n * θ * aeval x f := by
  have h₁ (f : MvPolynomial ι k) : ξ (aeval x f) = ∑ i, aeval x (pderiv i f) * ξ (x i) := by
    classical
    induction f using MvPolynomial.induction_on with
    | C a => simp
    | add f g hf hg => simp only [map_add, hf, hg, add_mul, Finset.sum_add_distrib]
    | mul_X f i hf =>
      have hi : ∑ j, aeval x f * aeval x (Pi.single (M := fun _ => MvPolynomial ι k) j 1 i) *
          ξ (x j) = aeval x f * ξ (x i) := by
        rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj.symm]) (by simp)]
        simp
      simp only [map_mul, map_add, aeval_X, Derivation.leibniz, hf, pderiv_X, smul_eq_mul, add_mul,
        Finset.sum_add_distrib, hi]
      rw [Finset.mul_sum]
      simp only [mul_assoc]
  have h₂ := congrArg (aeval x) hf.sum_X_mul_pderiv
  simp only [map_sum, map_mul, aeval_X, nsmul_eq_mul, map_natCast] at h₂
  rw [h₁, linearField_apply, map_sum, mul_right_comm, ← h₂, Finset.sum_mul,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hx, map_mul, map_sum]
  simp only [map_smul, aeval_X]
  ring

end LinearField

variable {R k K ι : Type*} [CommRing R] [Field k] [Field K] [Algebra R K] [Algebra k K] {x : ι → K}
  (ξ : Derivation k K K) {θ : K}

/-- A derivation that acts on the coordinates up to a common factor `θ` acts on the forms of degree
`n` up to the factor `n θ`. -/
theorem derivation_sub_mem_pow
    (hR : ∀ r : R, ∃ r' : R, ξ (algebraMap R K r) = algebraMap R K r')
    (hx : ∀ j, ξ (x j) - θ * x j ∈ Submodule.span R (Set.range x)) {n : ℕ} {m : K}
    (hm : m ∈ Submodule.span R (Set.range x) ^ n) :
    ξ m - n * θ * m ∈ Submodule.span R (Set.range x) ^ n := by
  have hsmul (r : R) (m c : K) : ∃ r' : R,
      ξ (r • m) - c * r • m = r' • m + r • (ξ m - c * m) := by
    obtain ⟨r', hr'⟩ := hR r
    refine ⟨r', ?_⟩
    rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, Derivation.leibniz, hr', smul_eq_mul,
      smul_eq_mul]
    ring
  have hM {m : K} (hm : m ∈ Submodule.span R (Set.range x)) :
      ξ m - θ * m ∈ Submodule.span R (Set.range x) := by
    induction hm using Submodule.span_induction with
    | mem m hm =>
      obtain ⟨j, rfl⟩ := hm
      exact hx j
    | zero => simp
    | add m m' _ _ hm hm' =>
      rw [map_add, mul_add, add_sub_add_comm]
      exact add_mem hm hm'
    | smul r m hm hm' =>
      obtain ⟨r', hr'⟩ := hsmul r m θ
      rw [hr']
      exact add_mem (Submodule.smul_mem _ _ hm) (Submodule.smul_mem _ _ hm')
  induction n generalizing m with
  | zero =>
    rw [pow_zero, Submodule.mem_one] at hm ⊢
    obtain ⟨r, rfl⟩ := hm
    obtain ⟨r', hr'⟩ := hR r
    exact ⟨r', by simp [hr']⟩
  | succ n ih =>
    rw [pow_succ] at hm ⊢
    refine Submodule.mul_induction_on hm (fun a ha c hc => ?_) fun a c ha hc => ?_
    · have : ξ (a * c) - (n + 1 : ℕ) * θ * (a * c) =
          (ξ a - n * θ * a) * c + a * (ξ c - θ * c) := by
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
        push_cast
        ring
      rw [this]
      exact add_mem (Submodule.mul_mem_mul (ih ha) hc) (Submodule.mul_mem_mul ha (hM hc))
    · rw [map_add, mul_add, add_sub_add_comm]
      exact add_mem ha hc

/-- The forms that define the base locus are stable under such a derivation, if it acts on the
lattice `D` up to a factor. -/
theorem derivation_sub_mem_traceForms_sup [IsLocalRing R]
    (hR : ∀ r : R, ∃ r' : R, ξ (algebraMap R K r) = algebraMap R K r')
    (hR' : ∀ r ∈ maximalIdeal R, ∃ r' ∈ maximalIdeal R,
      ξ (algebraMap R K r) = algebraMap R K r') {η : K}
    (hx : ∀ j, ξ (x j) - θ * x j ∈ Submodule.span R (Set.range x)) {D : Submodule R K}
    (hD : ∀ d ∈ D, ξ d + η * d ∈ D) {n : ℕ} {m : K}
    (hm : m ∈ traceForms R x D n ⊔ maximalIdeal R • Submodule.span R (Set.range x) ^ n) :
    ξ m - n * θ * m ∈
      traceForms R x D n ⊔ maximalIdeal R • Submodule.span R (Set.range x) ^ n := by
  obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.1 hm
  rw [map_add, mul_add, add_sub_add_comm]
  refine add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
  · refine Submodule.mul_induction_on ha (fun l hl d hd => ?_) fun a c ha hc => ?_
    · have hl' : ξ l - n * θ * l - η * l ∈ Submodule.span R (Set.range x) ^ n / D := by
        refine Submodule.mem_div_iff_forall_mul_mem.2 fun d hd => ?_
        have : (ξ l - n * θ * l - η * l) * d =
            (ξ (l * d) - n * θ * (l * d)) - l * (ξ d + η * d) := by
          rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
          ring
        rw [this]
        have hl := Submodule.mem_div_iff_forall_mul_mem.1 hl
        exact sub_mem (derivation_sub_mem_pow ξ hR hx (hl d hd)) (hl _ (hD d hd))
      have : ξ (l * d) - n * θ * (l * d) =
          (ξ l - n * θ * l - η * l) * d + l * (ξ d + η * d) := by
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
        ring
      rw [this]
      exact add_mem (Submodule.mul_mem_mul hl' hd) (Submodule.mul_mem_mul hl (hD d hd))
    · rw [map_add, mul_add, add_sub_add_comm]
      exact add_mem ha hc
  · refine Submodule.smul_induction_on hc (fun r hr c hc => ?_) fun a c ha hc => ?_
    · obtain ⟨r', hr', h⟩ := hR' r hr
      have : ξ (r • c) - n * θ * r • c = r' • c + r • (ξ c - n * θ * c) := by
        rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, Derivation.leibniz, h,
          smul_eq_mul, smul_eq_mul]
        ring
      rw [this]
      exact add_mem (Submodule.smul_mem_smul hr' hc)
        (Submodule.smul_mem_smul hr (derivation_sub_mem_pow ξ hR hx hc))
    · rw [map_add, mul_add, add_sub_add_comm]
      exact add_mem ha hc

/-- **The polynomials that define the base locus** are stable under the linear vector field of a
matrix `A`, if a derivation of the function field acts on the coordinates by `A` and a common
factor, and on the lattice `D` up to a factor. -/
theorem aeval_linearField_mem [IsLocalRing R] [Algebra k R] [IsScalarTower k R K] [Fintype ι]
    (hR : ∀ r : R, ∃ r' : R, ξ (algebraMap R K r) = algebraMap R K r')
    (hR' : ∀ r ∈ maximalIdeal R, ∃ r' ∈ maximalIdeal R,
      ξ (algebraMap R K r) = algebraMap R K r') {A : Matrix ι ι k} {η : K}
    (hx : ∀ j, ξ (x j) = ∑ l, A j l • x l + θ * x j) {D : Submodule R K}
    (hD : ∀ d ∈ D, ξ d + η * d ∈ D) {n : ℕ} {f : MvPolynomial ι k} (hf : f.IsHomogeneous n)
    (hfx : aeval x f ∈
      traceForms R x D n ⊔ maximalIdeal R • Submodule.span R (Set.range x) ^ n) :
    aeval x (linearField A f) ∈
      traceForms R x D n ⊔ maximalIdeal R • Submodule.span R (Set.range x) ^ n := by
  rw [aeval_linearField ξ hx hf]
  refine derivation_sub_mem_traceForms_sup ξ hR hR' (fun j => ?_) hD hfx
  rw [hx, add_sub_cancel_right]
  refine sum_mem fun l _ => ?_
  rw [← IsScalarTower.algebraMap_smul R (A j l) (x l)]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)

end StatementNotions.GenusOne
