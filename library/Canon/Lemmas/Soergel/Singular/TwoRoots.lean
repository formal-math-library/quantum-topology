import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Group.Submonoid.Membership
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Adjoin.Basic

/-!
# The top coefficient after adjoining a root, and after adjoining two roots

For a monic polynomial `P` over a commutative ring `R` the ring `R[z]/(P z)` is free on the powers
of `z`, and taking the coefficient of the top power is the integral over the fibres of a
projective bundle.  Adjoining a second root, of `P / (T - z)`, gives the ring of a two-step flag
bundle, and the composite of the two coefficients vanishes on everything symmetric in the two
roots; this is why the differentials of the crossing complexes of singular Soergel bimodules
square to zero.

## Main results

* `Soergel.RootCoefficient.twoRootCoeff_aeval_mul_aeval`: on `f(z₁) g(z₂)` the composite
  coefficient is the determinant of the two top coefficients of `f` and `g` modulo `P`.
* `Soergel.RootCoefficient.twoRootCoeff_symmetric`: it kills the symmetric expressions.
-/

open Polynomial

noncomputable section

namespace Soergel.RootCoefficient

variable {R : Type*} [CommRing R] {P : R[X]}

/-- The coefficient of `z ^ c` in the normal form modulo `P` of an element of `R[z]/(P z)`. -/
def rootCoeff (hP : P.Monic) (c : ℕ) : AdjoinRoot P →ₗ[R] R :=
  lcoeff R c ∘ₗ AdjoinRoot.modByMonicHom hP

/-- The coefficient of a class is the coefficient of the remainder. -/
theorem rootCoeff_mk (hP : P.Monic) (c : ℕ) (f : R[X]) :
    rootCoeff hP c (AdjoinRoot.mk P f) = (f %ₘ P).coeff c := by
  simp [rootCoeff]

/-- The coefficient is linear over the ground ring. -/
theorem rootCoeff_algebraMap_mul (hP : P.Monic) (c : ℕ) (r : R) (x : AdjoinRoot P) :
    rootCoeff hP c (algebraMap R (AdjoinRoot P) r * x) = r * rootCoeff hP c x := by
  rw [← Algebra.smul_def, map_smul, smul_eq_mul]

/-- The coefficient commutes with a change of the ground ring. -/
theorem rootCoeff_map {S : Type*} [CommRing S] (φ : R →+* S) {Q : S[X]} (hP : P.Monic)
    (hQ : Q.Monic) (h : Q = P.map φ) (c : ℕ) (x : AdjoinRoot P) :
    rootCoeff hQ c (AdjoinRoot.map φ P Q (h ▸ dvd_rfl) x) = φ (rootCoeff hP c x) := by
  induction x using AdjoinRoot.induction_on with
  | ih f =>
    have hmk : ∀ F : S[X], AdjoinRoot.mk Q F =
        F.eval₂ (AdjoinRoot.of Q) (AdjoinRoot.root Q) := fun F => by
      rw [← AdjoinRoot.aeval_eq, aeval_def, AdjoinRoot.algebraMap_eq]
    rw [rootCoeff_mk, AdjoinRoot.map, AdjoinRoot.lift_mk, ← eval₂_map, ← hmk, rootCoeff_mk, h,
      ← map_modByMonic φ hP, coeff_map]

/-- The next to top coefficient of a remainder of a polynomial of at most the degree of the
divisor. -/
theorem coeff_modByMonic_of_natDegree_le {Q f : R[X]} {n : ℕ} (hQ : Q.Monic)
    (hn : Q.natDegree = n + 1) (hf : f.natDegree ≤ n + 1) :
    (f %ₘ Q).coeff n = f.coeff n - f.coeff (n + 1) * Q.coeff n := by
  nontriviality R
  have h := div_modByMonic_unique (C (f.coeff (n + 1))) (f - C (f.coeff (n + 1)) * Q) hQ
    ⟨by ring, ?_⟩
  · rw [h.2, coeff_sub, coeff_C_mul]
  · rw [degree_eq_natDegree hQ.ne_zero, hn, degree_lt_iff_coeff_zero]
    intro m hm
    rcases eq_or_lt_of_le hm with rfl | hlt
    · rw [coeff_sub, coeff_C_mul, ← hn, hQ.coeff_natDegree, mul_one, sub_self]
    · rw [coeff_sub, coeff_C_mul, coeff_eq_zero_of_natDegree_lt (by omega),
        coeff_eq_zero_of_natDegree_lt (p := Q) (by omega), mul_zero, sub_zero]

variable (P) in
/-- `P / (T - z)` over `R[z]/(P z)`. -/
def quotientPoly : (AdjoinRoot P)[X] :=
  (P.map (algebraMap R (AdjoinRoot P))) /ₘ (X - C (AdjoinRoot.root P))

/-- The polynomial splits off the root. -/
theorem X_sub_C_mul_quotientPoly :
    (X - C (AdjoinRoot.root P)) * quotientPoly P = P.map (algebraMap R (AdjoinRoot P)) := by
  rw [quotientPoly, mul_divByMonic_eq_iff_isRoot, IsRoot, eval_map, AdjoinRoot.algebraMap_eq,
    AdjoinRoot.eval₂_root]

/-- The quotient by the root is monic. -/
theorem monic_quotientPoly (hP : P.Monic) : (quotientPoly P).Monic :=
  (monic_X_sub_C (AdjoinRoot.root P)).of_mul_monic_left
    (X_sub_C_mul_quotientPoly (P := P) ▸ hP.map _)

/-- The quotient by the root has one degree less. -/
theorem natDegree_quotientPoly [Nontrivial (AdjoinRoot P)] (hP : P.Monic) {D : ℕ}
    (hD : P.natDegree = D + 1) : (quotientPoly P).natDegree = D := by
  have h := (monic_X_sub_C (AdjoinRoot.root P)).natDegree_mul (monic_quotientPoly hP)
  rw [X_sub_C_mul_quotientPoly, hP.natDegree_map, hD, natDegree_X_sub_C] at h
  omega

/-- The coefficient below the top of the quotient by the root. -/
theorem coeff_quotientPoly [Nontrivial (AdjoinRoot P)] (hP : P.Monic) {D : ℕ}
    (hD : P.natDegree = D + 2) :
    (quotientPoly P).coeff D =
      algebraMap R (AdjoinRoot P) (P.coeff (D + 1)) + AdjoinRoot.root P := by
  have h := congrArg (fun F : (AdjoinRoot P)[X] => F.coeff (D + 1))
    (X_sub_C_mul_quotientPoly (P := P))
  have ht : (quotientPoly P).coeff (D + 1) = 1 := by
    have := (monic_quotientPoly hP).coeff_natDegree
    rwa [natDegree_quotientPoly hP hD] at this
  simp only [sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul, ht, mul_one, coeff_map] at h
  exact sub_eq_iff_eq_add.mp h

/-- The coefficient at one less than the degree, taken after adjoining one root, of the
coefficient at one less again, taken after adjoining the second. -/
def twoRootCoeff (hP : P.Monic) (D : ℕ) (x : AdjoinRoot (quotientPoly P)) : R :=
  rootCoeff hP (D + 1) (rootCoeff (monic_quotientPoly hP) D x)

/-- The composite coefficient is additive. -/
theorem twoRootCoeff_sum (hP : P.Monic) (D : ℕ) {σ : Type*} (s : Finset σ)
    (x : σ → AdjoinRoot (quotientPoly P)) :
    twoRootCoeff hP D (∑ i ∈ s, x i) = ∑ i ∈ s, twoRootCoeff hP D (x i) := by
  simp [twoRootCoeff]

/-- The first of the two roots. -/
def rootOne (P : R[X]) : AdjoinRoot (quotientPoly P) := AdjoinRoot.root _

/-- The second of the two roots. -/
def rootTwo (P : R[X]) : AdjoinRoot (quotientPoly P) :=
  algebraMap (AdjoinRoot P) _ (AdjoinRoot.root P)

/-- The first root is a root of `P`. -/
theorem aeval_rootOne : aeval (rootOne P) P = 0 := by
  rw [rootOne, ← aeval_map_algebraMap (AdjoinRoot P), ← X_sub_C_mul_quotientPoly, map_mul,
    AdjoinRoot.aeval_eq (quotientPoly P), AdjoinRoot.mk_self, mul_zero]

/-- The second root is a root of `P`. -/
theorem aeval_rootTwo : aeval (rootTwo P) P = 0 := by
  rw [rootTwo, aeval_algebraMap_apply, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, map_zero]

/-- On `f(z₁) g(z₂)` the composite coefficient is the determinant of the two top coefficients of
the remainders of `f` and `g` modulo `P`. -/
theorem twoRootCoeff_aeval_mul_aeval (hP : P.Monic) {D : ℕ} (hD : P.natDegree = D + 2)
    (f g : R[X]) :
    twoRootCoeff hP D (aeval (rootOne P) f * aeval (rootTwo P) g) =
      (f %ₘ P).coeff D * (g %ₘ P).coeff (D + 1) -
        (f %ₘ P).coeff (D + 1) * (g %ₘ P).coeff D := by
  nontriviality R
  have hP1 : P ≠ 1 := by
    rintro rfl
    simp at hD
  have hW : Nontrivial (AdjoinRoot P) := by
    refine nontrivial_of_ne 1 0 fun h => ?_
    rw [← map_one (AdjoinRoot.mk P)] at h
    exact AdjoinRoot.mk_ne_zero_of_natDegree_lt hP one_ne_zero
      (by rw [natDegree_one, hD]; omega) h
  have hlt : ∀ h : R[X], (h %ₘ P).natDegree ≤ D + 1 := fun h => by
    have := natDegree_modByMonic_lt h hP hP1
    omega
  rw [← aeval_modByMonic_eq_self_of_root (p := f) (aeval_rootOne (P := P)),
    ← aeval_modByMonic_eq_self_of_root (p := g) (aeval_rootTwo (P := P))]
  set F := f %ₘ P
  set G := g %ₘ P
  have hx : aeval (rootOne P) F * aeval (rootTwo P) G =
      algebraMap (AdjoinRoot P) _ (AdjoinRoot.mk P G) *
        AdjoinRoot.mk (quotientPoly P) (F.map (algebraMap R (AdjoinRoot P))) := by
    rw [rootTwo, aeval_algebraMap_apply, AdjoinRoot.aeval_eq, rootOne,
      ← aeval_map_algebraMap (AdjoinRoot P), AdjoinRoot.aeval_eq, mul_comm]
  rw [twoRootCoeff, hx, rootCoeff_algebraMap_mul, rootCoeff_mk,
    coeff_modByMonic_of_natDegree_le (monic_quotientPoly hP) (natDegree_quotientPoly hP hD)
      (natDegree_map_le.trans (hlt f)),
    coeff_map, coeff_map, coeff_quotientPoly hP hD]
  have h2 : AdjoinRoot.mk P G * (algebraMap R (AdjoinRoot P) (F.coeff D) -
        algebraMap R (AdjoinRoot P) (F.coeff (D + 1)) *
          (algebraMap R (AdjoinRoot P) (P.coeff (D + 1)) + AdjoinRoot.root P)) =
      (F.coeff D - F.coeff (D + 1) * P.coeff (D + 1)) • AdjoinRoot.mk P G -
        F.coeff (D + 1) • AdjoinRoot.mk P (X * G) := by
    rw [map_mul, AdjoinRoot.mk_X, Algebra.smul_def, Algebra.smul_def, map_sub, map_mul]
    ring
  have hG : G %ₘ P = G := by
    rw [modByMonic_eq_self_iff hP, degree_eq_natDegree hP.ne_zero, hD]
    exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast Nat.lt_succ_of_le (hlt g))
  rw [h2, map_sub, map_smul, map_smul, rootCoeff_mk, rootCoeff_mk, hG,
    coeff_modByMonic_of_natDegree_le (n := D + 1) hP hD
      (natDegree_mul_le.trans (by
        have hg := hlt g
        rw [natDegree_X]
        simp only [G]
        omega)),
    coeff_X_mul, coeff_X_mul, smul_eq_mul, smul_eq_mul]
  ring

/-- The subalgebra of the expressions symmetric in the two roots. -/
def symmetricPart (P : R[X]) : Subalgebra R (AdjoinRoot (quotientPoly P)) :=
  Algebra.adjoin R {rootOne P + rootTwo P, rootOne P * rootTwo P}

/-- The composite coefficient kills `f(z₁) f(z₂) x` for `x` symmetric in the two roots. -/
theorem twoRootCoeff_symmetric (hP : P.Monic) {D : ℕ} (hD : P.natDegree = D + 2) (f : R[X])
    {x : AdjoinRoot (quotientPoly P)} (hx : x ∈ symmetricPart P) :
    twoRootCoeff hP D (aeval (rootOne P) f * aeval (rootTwo P) f * x) = 0 := by
  rw [symmetricPart, ← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span] at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨e, h, rfl⟩ := (Submonoid.mem_closure_pair _ _ _).mp hy
    set z := rootOne P
    set z' := rootTwo P
    set a := aeval z f
    set b := aeval z' f
    have hG : ∀ u v : ℕ, twoRootCoeff hP D ((a * z ^ u) * (b * z' ^ v)) =
        ((f * X ^ u) %ₘ P).coeff D * ((f * X ^ v) %ₘ P).coeff (D + 1) -
          ((f * X ^ u) %ₘ P).coeff (D + 1) * ((f * X ^ v) %ₘ P).coeff D := fun u v => by
      rw [← twoRootCoeff_aeval_mul_aeval hP hD]
      simp [a, b, z, z']
    have hexp : a * b * ((z + z') ^ e * (z * z') ^ h) = ∑ j ∈ Finset.range (e + 1),
        algebraMap R _ ((e.choose j : ℕ) : R) * ((a * z ^ (j + h)) * (b * z' ^ (e - j + h))) := by
      rw [add_pow, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_natCast]
      ring
    rw [hexp, twoRootCoeff_sum]
    have hsmul : ∀ (r : R) (y : AdjoinRoot (quotientPoly P)),
        twoRootCoeff hP D (algebraMap R _ r * y) = r * twoRootCoeff hP D y := fun r y => by
      rw [IsScalarTower.algebraMap_apply R (AdjoinRoot P), twoRootCoeff, rootCoeff_algebraMap_mul,
        rootCoeff_algebraMap_mul, ← twoRootCoeff]
    simp only [hsmul, hG]
    refine Finset.sum_involution (fun j _ => e - j) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_range] at hj
      rw [Nat.choose_symm (by omega), show e - (e - j) = j by omega]
      ring
    · intro j hj hne heq
      apply hne
      rw [heq]
      ring
    · intro j hj
      simp only [Finset.mem_range] at hj ⊢
      omega
    · intro j hj
      simp only [Finset.mem_range] at hj
      omega
  | zero => simp [twoRootCoeff]
  | add y y' _ _ h h' =>
    simp only [twoRootCoeff] at h h' ⊢
    simp only [mul_add, map_add, h, h', add_zero]
  | smul r y _ h =>
    rw [Algebra.smul_def, IsScalarTower.algebraMap_apply R (AdjoinRoot P)]
    simp only [twoRootCoeff] at h ⊢
    rw [mul_left_comm, rootCoeff_algebraMap_mul, rootCoeff_algebraMap_mul, h, mul_zero]

end Soergel.RootCoefficient
