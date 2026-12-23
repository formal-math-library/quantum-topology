import Canon.Lemmas.WFoam.Weight.Strands
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.Trace

/-!
# Polynomial weight systems of arrow diagrams on strands

For a Lie algebra `g` with a finite basis and a representation `ρ` by matrices, the arrow
diagrams on `n` strands act on the matrices of polynomial functions of `n` elements
`ξ₀, …, ξ_{n-1}` of `g`: a tail on strand `i` with colour `a` multiplies by the coordinate
`a` of `ξ_i`, a head on strand `i` with colour `c` differentiates along
`ξ_i ↦ [ξ_i, e_c]`, and on one selected strand it also multiplies by `ρ (e_c)` from the left.
For a unimodular `g` this is a weight system (`WFoamB.WeightSystem.isRep_polynomial`).
-/

namespace WFoamB

namespace WeightSystem

open MvPolynomial

variable {n : ℕ} {K : Type*} [Field K] {g : Type*} [LieRing g] [LieAlgebra K g]
  {κ : Type*} [Fintype κ] (bg : Module.Basis κ K g) {m : Type*} [Fintype m] [DecidableEq m]

/-- The structure constants of a Lie algebra in a basis. -/
noncomputable def structConst (c d b : κ) : K :=
  bg.repr ⁅bg c, bg d⁆ b

variable (n) in
/-- The derivation of the polynomials in the coordinates of `ξ₀, …, ξ_{n-1}` along
`ξ_i ↦ [ξ_i, e_c]`. -/
noncomputable def coadDer (i : Fin n) (c : κ) :
    Derivation K (MvPolynomial (Fin n × κ) K) (MvPolynomial (Fin n × κ) K) :=
  mkDerivation K fun p => if p.1 = i then ∑ b, structConst bg b c p.2 • X (i, b) else 0

/-- A matrix with constant entries. -/
noncomputable def constMatrix {σ : Type*} (A : Matrix m m K) : Matrix m m (MvPolynomial σ K) :=
  A.map (C : K →+* MvPolynomial σ K)

/-- The operator of a head: differentiation along `ξ_i ↦ [ξ_i, e_c]` and, on the strand `r`,
multiplication from the left by `ρ (e_c)`. -/
noncomputable def headOp (ρ : g →ₗ[K] Matrix m m K) (r : Option (Fin n)) (i : Fin n) (c : κ) :
    Module.End K (Matrix m m (MvPolynomial (Fin n × κ) K)) :=
  (coadDer n bg i c).toLinearMap.mapMatrix +
    if r = some i then LinearMap.mulLeft K (constMatrix (ρ (bg c))) else 0

/-- The generic element `ξ_i` in the representation `ρ`. -/
noncomputable def genericMatrix (ρ : g →ₗ[K] Matrix m m K) (i : Fin n) :
    Matrix m m (MvPolynomial (Fin n × κ) K) :=
  ∑ a, (X (i, a) : MvPolynomial (Fin n × κ) K) • constMatrix (ρ (bg a))

omit [Fintype m] [DecidableEq m] in
/-- Constant matrices depend linearly on the matrix. -/
theorem constMatrix_smul {σ : Type*} (x : K) (A : Matrix m m K) :
    (constMatrix (x • A) : Matrix m m (MvPolynomial σ K)) = x • constMatrix A := by
  ext p q
  simp [constMatrix, MvPolynomial.smul_eq_C_mul]

omit [DecidableEq m] in
/-- Constant matrices multiply as the matrices do. -/
theorem constMatrix_mul {σ : Type*} (A B : Matrix m m K) :
    (constMatrix (A * B) : Matrix m m (MvPolynomial σ K)) = constMatrix A * constMatrix B :=
  Matrix.map_mul

omit [Fintype m] [DecidableEq m] in
/-- Constant matrices of a difference. -/
theorem constMatrix_sub {σ : Type*} (A B : Matrix m m K) :
    (constMatrix (A - B) : Matrix m m (MvPolynomial σ K)) = constMatrix A - constMatrix B := by
  ext p q
  simp [constMatrix]

omit [Fintype m] [DecidableEq m] in
/-- A bracket expanded in the basis, as a combination of constant matrices. -/
theorem sum_structConst_smul (ρ : g →ₗ[K] Matrix m m K) {σ : Type*} (c d : κ) :
    ∑ b, structConst bg c d b • (constMatrix (ρ (bg b)) : Matrix m m (MvPolynomial σ K)) =
      constMatrix (ρ ⁅bg c, bg d⁆) := by
  conv_rhs => rw [← bg.sum_repr ⁅bg c, bg d⁆, map_sum]
  ext p q
  simp [constMatrix, structConst, Matrix.sum_apply, MvPolynomial.smul_eq_C_mul]

omit [DecidableEq m] in
/-- A derivation applied entrywise satisfies the Leibniz rule for products of matrices. -/
theorem mapMatrix_derivation_mul {R : Type*} [CommRing R] [Algebra K R] (δ : Derivation K R R)
    (Y Z : Matrix m m R) :
    δ.toLinearMap.mapMatrix (Y * Z) =
      δ.toLinearMap.mapMatrix Y * Z + Y * δ.toLinearMap.mapMatrix Z := by
  ext p q
  simp only [LinearMap.mapMatrix_apply, Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply,
    Derivation.coeFn_coe, map_sum, Derivation.leibniz,
    smul_eq_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

omit [Fintype m] [DecidableEq m] in
/-- A derivation applied entrywise to a multiple of a matrix. -/
theorem mapMatrix_derivation_smul {R : Type*} [CommRing R] [Algebra K R] (δ : Derivation K R R)
    (x : R) (Y : Matrix m m R) :
    δ.toLinearMap.mapMatrix (x • Y) = δ x • Y + x • δ.toLinearMap.mapMatrix Y := by
  ext p q
  simp only [LinearMap.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
    Derivation.coeFn_coe, Derivation.leibniz, smul_eq_mul]
  ring

omit [Fintype m] [DecidableEq m] in
/-- A derivation of the polynomials kills constant matrices. -/
theorem mapMatrix_derivation_constMatrix {σ : Type*}
    (δ : Derivation K (MvPolynomial σ K) (MvPolynomial σ K)) (A : Matrix m m K) :
    δ.toLinearMap.mapMatrix (constMatrix A) = 0 := by
  ext p q
  simp [constMatrix]

omit [Fintype κ] in
/-- A sum of derivations is applied termwise. -/
theorem derivation_sum_apply {R : Type*} [CommRing R] [Algebra K R] {ι : Type*} (t : Finset ι)
    (D : ι → Derivation K R R) (x : R) : (∑ i ∈ t, D i) x = ∑ i ∈ t, D i x := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert i t hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Derivation.add_apply, ih]

/-- The derivation of a coordinate. -/
theorem coadDer_X (i j : Fin n) (c a : κ) :
    coadDer n bg i c (X (j, a)) =
      if j = i then ∑ b, structConst bg b c a • X (i, b) else 0 :=
  mkDerivation_X _ _ _

/-- The derivations of different strands commute. -/
theorem coadDer_comm {i j : Fin n} (h : i ≠ j) (c d : κ) (x : MvPolynomial (Fin n × κ) K) :
    coadDer n bg i c (coadDer n bg j d x) = coadDer n bg j d (coadDer n bg i c x) := by
  have hz : ⁅coadDer n bg i c, coadDer n bg j d⁆ =
      (0 : Derivation K (MvPolynomial (Fin n × κ) K) (MvPolynomial (Fin n × κ) K)) := by
    refine MvPolynomial.derivation_ext fun p => ?_
    obtain ⟨k, a⟩ := p
    rw [Derivation.commutator_apply, coadDer_X, coadDer_X]
    by_cases hki : k = i
    · subst hki
      simp [if_neg h, map_sum, coadDer_X]
    · by_cases hkj : k = j
      · subst hkj
        simp [if_neg h.symm, map_sum, coadDer_X]
      · simp [if_neg hki, if_neg hkj]
  have := congrArg (fun D : Derivation K _ _ => D x) hz
  simpa [Derivation.commutator_apply, sub_eq_zero] using this

/-- The derivations of one strand represent the Lie algebra. -/
theorem coadDer_lie (i : Fin n) (c d : κ) (x : MvPolynomial (Fin n × κ) K) :
    coadDer n bg i c (coadDer n bg i d x) - coadDer n bg i d (coadDer n bg i c x) =
      ∑ b, structConst bg c d b • coadDer n bg i b x := by
  have hz : ⁅coadDer n bg i c, coadDer n bg i d⁆ =
      ∑ b, structConst bg c d b • coadDer n bg i b := by
    refine MvPolynomial.derivation_ext fun p => ?_
    obtain ⟨k, a⟩ := p
    rw [Derivation.commutator_apply, derivation_sum_apply]
    simp only [Derivation.smul_apply, coadDer_X]
    by_cases hki : k = i
    · subst hki
      simp only [if_true, map_sum, Derivation.map_smul, coadDer_X, Finset.smul_sum, smul_smul]
      conv_lhs => congr <;> rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [← Finset.sum_smul, ← sub_smul]
      refine congrArg (· • _) ?_
      have hr : ∀ (u : g) (e : κ), bg.repr ⁅u, bg e⁆ a =
          ∑ x, bg.repr u x * structConst bg x e a := by
        intro u e
        conv_lhs => rw [← bg.sum_repr u]
        rw [sum_lie, map_sum, Finsupp.finsetSum_apply]
        exact Finset.sum_congr rfl fun x _ => by
          rw [smul_lie, map_smul, Finsupp.smul_apply, smul_eq_mul, structConst]
      have hl : bg.repr ⁅bg b, ⁅bg c, bg d⁆⁆ a =
          ∑ x, structConst bg c d x * structConst bg b x a := by
        conv_lhs => rw [← bg.sum_repr ⁅bg c, bg d⁆]
        rw [lie_sum, map_sum, Finsupp.finsetSum_apply]
        exact Finset.sum_congr rfl fun x _ => by
          rw [lie_smul, map_smul, Finsupp.smul_apply, smul_eq_mul, structConst, structConst]
      rw [← hl, leibniz_lie, map_add, Finsupp.add_apply, ← lie_skew (bg c) ⁅bg b, bg d⁆,
        map_neg, Finsupp.neg_apply, hr, hr]
      simp only [structConst, mul_comm]
      abel
    · simp [if_neg hki]
  have := congrArg (fun D : Derivation K _ _ => D x) hz
  simpa [Derivation.commutator_apply, derivation_sum_apply] using this

/-- The derivation of a generic element. -/
theorem mapMatrix_coadDer_genericMatrix {ρ : g →ₗ[K] Matrix m m K}
    (hρ : ∀ x y, ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x) (i j : Fin n) (c : κ) :
    (coadDer n bg i c).toLinearMap.mapMatrix (genericMatrix bg ρ j) =
      if j = i then genericMatrix bg ρ i * constMatrix (ρ (bg c)) -
        constMatrix (ρ (bg c)) * genericMatrix bg ρ i else 0 := by
  unfold genericMatrix
  simp only [map_sum, mapMatrix_derivation_smul, mapMatrix_derivation_constMatrix, smul_zero,
    add_zero, coadDer_X]
  by_cases h : j = i
  · subst h
    simp only [if_true, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
      ← Finset.sum_sub_distrib, ← smul_sub, ← constMatrix_mul, ← constMatrix_sub, ← hρ,
      Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← sum_structConst_smul bg ρ, Finset.smul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [smul_assoc, smul_comm]
  · simp [if_neg h]

/-- For a unimodular Lie algebra the tail and head operators form a weight system. -/
theorem isRep_polynomial {ρ : g →ₗ[K] Matrix m m K}
    (hρ : ∀ x y, ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x)
    (hg : ∀ x : g, LinearMap.trace K g (LieAlgebra.ad K g x) = 0) (r : Option (Fin n)) :
    IsRep (fun i a => Algebra.lsmul K K (Matrix m m (MvPolynomial (Fin n × κ) K))
      (X (i, a) : MvPolynomial (Fin n × κ) K))
      (headOp bg ρ r) fun c d b => bg.repr ⁅bg c, bg d⁆ b where
  antisymm c d b := by
    rw [← lie_skew (bg c) (bg d), map_neg, Finsupp.neg_apply]
  unimodular b := by
    classical
    rw [← hg (bg b), LinearMap.trace_eq_matrix_trace K bg]
    simp [Matrix.trace, LinearMap.toMatrix_apply]
  commute_T i j a b := by
    refine LinearMap.ext fun Y => ?_
    simp only [Module.End.mul_apply, Algebra.lsmul_coe]
    exact smul_comm _ _ Y
  commute_HT i j h a b := by
    refine LinearMap.ext fun Y => ?_
    simp only [Module.End.mul_apply, Algebra.lsmul_coe, headOp, LinearMap.add_apply,
      mapMatrix_derivation_smul, coadDer_X, if_neg h.symm, zero_smul, zero_add, smul_add]
    refine congrArg₂ (· + ·) rfl ?_
    split_ifs
    · simp
    · simp
  commute_HH i j h a b := by
    refine LinearMap.ext fun Y => ?_
    have e : (coadDer n bg i a).toLinearMap.mapMatrix ((coadDer n bg j b).toLinearMap.mapMatrix Y) =
        (coadDer n bg j b).toLinearMap.mapMatrix
          ((coadDer n bg i a).toLinearMap.mapMatrix Y) := by
      ext p q
      exact congrArg (MvPolynomial.coeff _) (coadDer_comm bg h a b _)
    simp only [Module.End.mul_apply, headOp, LinearMap.add_apply, map_add, e]
    split_ifs with h1 h2
    · exact absurd (Option.some.inj (h1.symm.trans h2)) h
    all_goals
      simp only [LinearMap.mulLeft_apply, LinearMap.zero_apply, map_zero, add_zero,
        mapMatrix_derivation_mul, mapMatrix_derivation_constMatrix, zero_mul, zero_add]
  lie_HT i c a := by
    refine LinearMap.ext fun Y => ?_
    simp only [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, Algebra.lsmul_coe, headOp, LinearMap.add_apply,
      mapMatrix_derivation_smul, coadDer_X, structConst, if_true, Finset.sum_smul, smul_add, smul_assoc]
    split_ifs
    · simp only [LinearMap.mulLeft_apply, mul_smul_comm]
      abel
    · simp only [LinearMap.zero_apply, smul_zero]
      abel
  lie_HH i c d := by
    refine LinearMap.ext fun Y => ?_
    have e : (coadDer n bg i c).toLinearMap.mapMatrix ((coadDer n bg i d).toLinearMap.mapMatrix Y) -
        (coadDer n bg i d).toLinearMap.mapMatrix ((coadDer n bg i c).toLinearMap.mapMatrix Y) =
        ∑ b, bg.repr ⁅bg c, bg d⁆ b • (coadDer n bg i b).toLinearMap.mapMatrix Y := by
      ext p q
      simp only [Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply,
        LinearMap.mapMatrix_apply, Matrix.map_apply, Derivation.coeFn_coe, coadDer_lie, structConst]
    simp only [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, headOp, LinearMap.add_apply, map_add, smul_add,
      Finset.sum_add_distrib, ← e]
    split_ifs
    · have e' : ∑ b, bg.repr ⁅bg c, bg d⁆ b •
          ((constMatrix (ρ (bg b)) : Matrix m m (MvPolynomial (Fin n × κ) K)) * Y) =
          constMatrix (ρ (bg c)) * (constMatrix (ρ (bg d)) * Y) -
            constMatrix (ρ (bg d)) * (constMatrix (ρ (bg c)) * Y) := by
        have hc := sum_structConst_smul bg ρ (σ := Fin n × κ) c d
        simp only [structConst] at hc
        simp only [← smul_mul_assoc, ← Finset.sum_mul, hc, hρ, constMatrix_sub,
          constMatrix_mul, sub_mul, mul_assoc]
      simp only [LinearMap.mulLeft_apply, e', mapMatrix_derivation_mul,
        mapMatrix_derivation_constMatrix, zero_mul, zero_add]
      abel
    · simp only [LinearMap.zero_apply, map_zero, smul_zero, Finset.sum_const_zero]
      abel

end WeightSystem

end WFoamB
