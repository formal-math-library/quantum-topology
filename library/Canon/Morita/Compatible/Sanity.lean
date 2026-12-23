/-
Tests for compatible Morita contexts: the condition in terms of the two pairings, with no
choice of a decomposition of `ε⁻¹ (1)`; the condition of the source for one decomposition; the
identity context and the context of an isomorphism of algebras; the trace of matrices, a form
on matrices that is not symmetric, the two projections of a product of two fields, the context
between a ring and its matrix algebras, the inverse context, and the condition on the two
pairings alone, with no hypothesis of symmetry.
-/
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.NormNum
import Canon.Lemmas.Morita.Commutator
import Canon.Lemmas.Morita.MatrixContext
import Canon.Morita.Companion
import Canon.Morita.Compatible

namespace Morita.CompatibleSanity

open CategoryTheory Bicategory MulOpposite Bimodule
open scoped Matrix

/-- A Morita context `(M, N, ε, η)` is compatible with forms `l_A` and `l_B` exactly when `l_B`
is symmetric and the two pairings have the same values under the forms:
`l_B (η⁻¹ (m ⊗ n)) = l_A (ε (n ⊗ m))`. No decomposition of `ε⁻¹ (1)` enters. -/
theorem isCompatible_iff (k : Type) [CommRing k] (A B : Alg2 k) (f : Context A B)
    (lA : A.carrier →ₗ[k] k) (lB : B.carrier →ₗ[k] k) :
    f.IsCompatible lA lB ↔ (∀ x y : B.carrier, lB (x * y) = lB (y * x)) ∧
      ∀ (m : f.M.carrier) (n : f.N.carrier),
        lB (f.unit.inv (tmul f.M.str f.N.str m n)) =
          lA (f.counit.hom (tmul f.N.str f.M.str n m)) := by
  constructor
  · intro h
    obtain ⟨r, n', m', hdec⟩ := Tensor.exists_sum_tmul (s := f.N.str) (t := f.M.str)
      (f.counit.inv (1 : A.carrier))
    refine ⟨fun x y => ?_, fun m n =>
      h (f.pairA n m) r n' m' hdec (f.pairB m n) (f.mk_pairB_eq_sum hdec m n)⟩
    have h₁ := h 0 r n' m' hdec (x * y - y * x) (by
      rw [Submodule.Quotient.eq, f.sum_pairB_rsmul_zero n' m', sub_zero]
      exact Alg2.mul_sub_mul_mem_commutator x y)
    rw [map_zero, map_sub, sub_eq_zero] at h₁
    exact h₁
  · rintro ⟨hB, h⟩ a r n m hdec b hb
    exact (Alg2.eq_of_mk_commutator_eq hB hb).trans (f.map_sum_pairB_rsmul h hdec a)

/-- The condition of the source: for symmetric forms and one decomposition
`ε⁻¹ (1) = ∑ nᵢ ⊗ mᵢ`, a Morita context is compatible with `l_A` and `l_B` exactly when `l_B`
takes the value `l_A a` on the representative `∑ η⁻¹ (mᵢ · a ⊗ nᵢ)` of the class attached to
`a`, for every `a`. -/
theorem isCompatible_iff_sum (k : Type) [CommRing k] (A B : Alg2 k) (f : Context A B)
    (lA : A.carrier →ₗ[k] k) (lB : B.carrier →ₗ[k] k)
    (hB : ∀ x y : B.carrier, lB (x * y) = lB (y * x)) (r : ℕ) (n : Fin r → f.N.carrier)
    (m : Fin r → f.M.carrier)
    (hdec : f.counit.inv (1 : A.carrier) = ∑ i, tmul f.N.str f.M.str (n i) (m i)) :
    f.IsCompatible lA lB ↔ ∀ a : A.carrier,
      lB (∑ i, f.unit.inv (tmul f.M.str f.N.str (f.M.str.rsmul (op a) (m i)) (n i))) = lA a := by
  constructor
  · intro h a
    exact h a r n m hdec _ rfl
  · intro h a r' n' m' hdec' b hb
    have hp : ∀ (x : f.M.carrier) (y : f.N.carrier), lB (f.pairB x y) = lA (f.pairA y x) :=
      fun x y => (Alg2.eq_of_mk_commutator_eq hB (f.mk_pairB_eq_sum hdec x y)).trans
        (h (f.pairA y x))
    exact (Alg2.eq_of_mk_commutator_eq hB hb).trans (f.map_sum_pairB_rsmul hp hdec' a)

/-- The identity Morita context of `A` is compatible with two forms on `A` exactly when they
are one symmetric form. -/
theorem isCompatible_refl_iff (k : Type) [CommRing k] (A : Alg2 k)
    (lA lB : A.carrier →ₗ[k] k) :
    (Context.refl A).IsCompatible lA lB ↔
      lA = lB ∧ ∀ x y : A.carrier, lB (x * y) = lB (y * x) := by
  rw [isCompatible_iff]
  constructor
  · rintro ⟨hB, h⟩
    refine ⟨LinearMap.ext fun a => ?_, hB⟩
    have h₁ : lB (a * 1) = lA (1 * a) := h a (1 : A.carrier)
    rw [mul_one, one_mul] at h₁
    exact h₁.symm
  · rintro ⟨rfl, hB⟩
    exact ⟨hB, fun (m : A.carrier) (n : A.carrier) => hB m n⟩

/-- The Morita context of an isomorphism of algebras `e : A ≃ B` is compatible with forms `l_A`
and `l_B` exactly when `l_B` is symmetric and `l_B ∘ e = l_A`. -/
theorem isCompatible_ofAlgEquiv_iff (k : Type) [CommRing k] (A B : Alg2 k)
    (e : A.carrier ≃ₐ[k] B.carrier) (lA : A.carrier →ₗ[k] k) (lB : B.carrier →ₗ[k] k) :
    (Context.ofAlgEquiv e).IsCompatible lA lB ↔
      (∀ x y : B.carrier, lB (x * y) = lB (y * x)) ∧ ∀ a : A.carrier, lB (e a) = lA a := by
  rw [isCompatible_iff]
  constructor
  · rintro ⟨hB, h⟩
    refine ⟨hB, fun a => ?_⟩
    have h₁ : lB (e (a * 1)) = lA (1 * a) := h a (1 : A.carrier)
    rw [mul_one, one_mul] at h₁
    exact h₁
  · rintro ⟨hB, h⟩
    refine ⟨hB, fun (m : A.carrier) (n : A.carrier) => ?_⟩
    show lB (e (m * n)) = lA (n * m)
    rw [map_mul, hB, ← map_mul, h]

/-- The identity Morita context of the `2 × 2` rational matrices is compatible with the trace
and itself. -/
theorem isCompatible_refl_trace :
    (Context.refl (Alg2.of ℚ (Matrix (Fin 2) (Fin 2) ℚ))).IsCompatible
      (Matrix.traceLinearMap (Fin 2) ℚ ℚ) (Matrix.traceLinearMap (Fin 2) ℚ ℚ) :=
  (isCompatible_refl_iff ℚ _ _ _).2 ⟨rfl, fun x y => Matrix.trace_mul_comm x y⟩

/-- The identity Morita context of the `2 × 2` rational matrices is not compatible with the
form `x ↦ x₀₁`, which is not symmetric, and itself. -/
theorem not_isCompatible_refl_entry :
    ¬ (Context.refl (Alg2.of ℚ (Matrix (Fin 2) (Fin 2) ℚ))).IsCompatible
      (Matrix.entryLinearMap ℚ ℚ 0 1) (Matrix.entryLinearMap ℚ ℚ 0 1) := by
  intro h
  have h₁ : (!![0, 1; 0, 0] * !![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℚ) 0 1 =
      (!![0, 0; 0, 1] * !![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ) 0 1 :=
    ((isCompatible_refl_iff ℚ _ _ _).1 h).2 !![0, 1; 0, 0] !![0, 0; 0, 1]
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h₁

/-- The identity Morita context of the rational numbers is compatible with the identity form
and itself, and not with the identity form and its double. -/
theorem isCompatible_refl_rat :
    (Context.refl (Alg2.of ℚ ℚ)).IsCompatible LinearMap.id LinearMap.id ∧
      ¬ (Context.refl (Alg2.of ℚ ℚ)).IsCompatible LinearMap.id ((2 : ℚ) • LinearMap.id) := by
  refine ⟨(isCompatible_refl_iff ℚ _ _ _).2 ⟨rfl, fun x y => mul_comm x y⟩, fun h => ?_⟩
  have h₁ := LinearMap.congr_fun ((isCompatible_refl_iff ℚ _ _ _).1 h).1 (1 : ℚ)
  norm_num at h₁

/-- The exchange of the two factors of `ℚ × ℚ`, an isomorphism of algebras. -/
def swap : (ℚ × ℚ) ≃ₐ[ℚ] (ℚ × ℚ) :=
  AlgEquiv.ofRingEquiv (f := RingEquiv.prodComm) fun _ => rfl

/-- The Morita context of the exchange of the two factors of `ℚ × ℚ` is compatible with the
first projection on the source and the second projection on the target, and not with the first
projection on both. -/
theorem isCompatible_swap :
    (Context.ofAlgEquiv (A := Alg2.of ℚ (ℚ × ℚ)) (B := Alg2.of ℚ (ℚ × ℚ)) swap).IsCompatible
        (LinearMap.fst ℚ ℚ ℚ) (LinearMap.snd ℚ ℚ ℚ) ∧
      ¬ (Context.ofAlgEquiv (A := Alg2.of ℚ (ℚ × ℚ)) (B := Alg2.of ℚ (ℚ × ℚ))
        swap).IsCompatible (LinearMap.fst ℚ ℚ ℚ) (LinearMap.fst ℚ ℚ ℚ) := by
  refine ⟨(isCompatible_ofAlgEquiv_iff ℚ _ _ _ _ _).2 ⟨fun x y => mul_comm _ _, fun a => rfl⟩,
    fun h => ?_⟩
  have h₁ : (0 : ℚ) = 1 := ((isCompatible_ofAlgEquiv_iff ℚ _ _ _ _ _).1 h).2 ((1, 0) : ℚ × ℚ)
  exact zero_ne_one h₁

/-- A decomposition `ε⁻¹ (1) = ∑ nᵢ ⊗ mᵢ`, as the definition takes it, exists for every Morita
context. -/
theorem exists_decomposition (k : Type) [CommRing k] (A B : Alg2 k) (f : Context A B) :
    ∃ (r : ℕ) (n : Fin r → f.N.carrier) (m : Fin r → f.M.carrier),
      f.counit.inv (1 : A.carrier) = ∑ i, tmul f.N.str f.M.str (n i) (m i) :=
  Tensor.exists_sum_tmul _

/-- Along the Morita context between a commutative ring `k` and the matrix algebra `M_ι(k)`
given by the column vectors and the row vectors, a form `l'` on the matrices is compatible with
a form `l` on `k` exactly when `l' = l ∘ tr`. -/
theorem isCompatible_matrix_iff (k : Type) [CommRing k] (ι : Type) [Fintype ι] [DecidableEq ι]
    [Inhabited ι] (l : k →ₗ[k] k) (l' : Matrix ι ι k →ₗ[k] k) :
    (Context.matrix k ι).IsCompatible l l' ↔ l' = l ∘ₗ Matrix.traceLinearMap ι k k := by
  rw [isCompatible_iff]
  constructor
  · rintro ⟨-, h⟩
    refine LinearMap.ext fun X => ?_
    calc l' X = l' (∑ j, Matrix.vecMulVec (X *ᵥ Pi.single j 1) (Pi.single j (1 : k))) := by
          rw [Context.sum_vecMulVec_mulVec_single]
      _ = ∑ j, l (Pi.single j 1 ⬝ᵥ (X *ᵥ Pi.single j 1)) := by
          rw [map_sum]
          exact Finset.sum_congr rfl fun j _ => h (X *ᵥ Pi.single j 1) (Pi.single j 1)
      _ = l (Matrix.trace X) := by
          rw [← map_sum]
          refine congrArg l (Finset.sum_congr rfl fun j _ => ?_)
          rw [single_one_dotProduct, Matrix.mulVec_single_one]
          rfl
  · rintro rfl
    refine ⟨fun X Y => congrArg l (Matrix.trace_mul_comm X Y), fun (m n : ι → k) => ?_⟩
    show l (Matrix.trace (Matrix.vecMulVec m n)) = l (n ⬝ᵥ m)
    rw [Matrix.trace_vecMulVec, dotProduct_comm]

/-- The recipe of the source for the Morita context between `k` and `M_ι(k)`: there
`ε⁻¹ (1) = e ⊗ e` for a basis vector `e`, the class attached to `a` is that of the matrix with
the one entry `a` at the diagonal place of `e`, and a symmetric form `l'` on the matrices is
compatible with `l` exactly when it takes the value `l a` on that matrix, for every `a`. -/
theorem isCompatible_matrix_iff_single (k : Type) [CommRing k] (ι : Type) [Fintype ι]
    [DecidableEq ι] [Inhabited ι] (l : k →ₗ[k] k) (l' : Matrix ι ι k →ₗ[k] k)
    (hl' : ∀ X Y : Matrix ι ι k, l' (X * Y) = l' (Y * X)) :
    (Context.matrix k ι).IsCompatible l l' ↔
      ∀ a : k, l' (Matrix.single default default a) = l a := by
  rw [isCompatible_iff_sum k _ _ (Context.matrix k ι) l l' hl' 1 (fun _ => Pi.single default 1)
    (fun _ => Pi.single default 1) (by
      rw [Fin.sum_univ_one]
      exact Context.matrix_counit_inv_one)]
  refine forall_congr' fun a => ?_
  rw [Fin.sum_univ_one]
  have h : (Matrix.vecMulVec (a • Pi.single default 1) (Pi.single default 1) : Matrix ι ι k) =
      Matrix.single default default a := by
    ext i j
    by_cases hi : i = default <;> by_cases hj : j = default <;>
      simp [Matrix.vecMulVec_apply, hi, hj, eq_comm]
  exact Eq.congr_left (congrArg l' h)

/-- Along the Morita context between `ℚ` and the `2 × 2` rational matrices, the trace is
compatible with the identity form of `ℚ`, and the normalised trace `tr / 2` is not. -/
theorem isCompatible_matrix_trace :
    (Context.matrix ℚ (Fin 2)).IsCompatible LinearMap.id (Matrix.traceLinearMap (Fin 2) ℚ ℚ) ∧
      ¬ (Context.matrix ℚ (Fin 2)).IsCompatible LinearMap.id
        ((2⁻¹ : ℚ) • Matrix.traceLinearMap (Fin 2) ℚ ℚ) := by
  refine ⟨(isCompatible_matrix_iff ℚ (Fin 2) _ _).2 (LinearMap.id_comp _).symm, fun h => ?_⟩
  have h₁ := LinearMap.congr_fun ((isCompatible_matrix_iff ℚ (Fin 2) _ _).1 h)
    (1 : Matrix (Fin 2) (Fin 2) ℚ)
  simp [Matrix.trace] at h₁

/-- Compatibility is symmetric in the two algebras: if a Morita context between `A` and `B` is
compatible with `l_A` and `l_B` and `l_A` is symmetric, then the inverse context, between `B`
and `A`, is compatible with `l_B` and `l_A`. -/
theorem isCompatible_symm (k : Type) [CommRing k] (A B : Alg2 k) (f : Context A B)
    (lA : A.carrier →ₗ[k] k) (lB : B.carrier →ₗ[k] k)
    (hA : ∀ x y : A.carrier, lA (x * y) = lA (y * x)) (h : f.IsCompatible lA lB) :
    f.symm.IsCompatible lB lA :=
  (isCompatible_iff k B A f.symm lB lA).2
    ⟨hA, fun n m => (((isCompatible_iff k A B f lA lB).1 h).2 m n).symm⟩

/-- A Morita context `(M, N, ε, η)` is compatible with forms `l_A` and `l_B` exactly when the
two pairings have the same values under the forms, `l_A (ε (n ⊗ m)) = l_B (η⁻¹ (m ⊗ n))`, which
is the condition `l_A ∘ ε = l_B ∘ η⁻¹ ∘ β` on `N ⊗ M` with the exchange `β` of the two factors:
the symmetry of `l_B` follows from these equalities and need not be asked. -/
theorem isCompatible_iff_pairing (k : Type) [CommRing k] (A B : Alg2 k)
    (f : Context A B) (lA : A.carrier →ₗ[k] k) (lB : B.carrier →ₗ[k] k) :
    f.IsCompatible lA lB ↔
      ∀ (n : f.N.carrier) (m : f.M.carrier),
        lA (f.counit.hom (tmul f.N.str f.M.str n m)) =
          lB (f.unit.inv (tmul f.M.str f.N.str m n)) := by
  rw [isCompatible_iff]
  constructor
  · exact fun h n m => (h.2 m n).symm
  · exact fun h => ⟨Context.symmetric_of_pairing fun m n => (h n m).symm,
      fun m n => (h n m).symm⟩

end Morita.CompatibleSanity
