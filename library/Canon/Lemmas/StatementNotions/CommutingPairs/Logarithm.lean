/-
The logarithm of a unipotent point of an affine group.
-/
import Canon.Lemmas.RingTheory.Nilpotent.Log
import Canon.Lemmas.RingTheory.Nilpotent.PolynomialSequence
import Canon.Lemmas.StatementNotions.CommutingPairs.TangentMatrix

/-!
# Logarithms of unipotent points

A point of an affine group over an algebra of finite dimension is unipotent if its matrix is. Then
it is the exponential of a tangent vector at the unit with coefficients in the algebra: the powers
of the point depend polynomially on the exponent, and the tangent vector is the linear part.

## Main results

* `StatementNotions.CommutingPairs.exists_logarithm`
-/

noncomputable section

open AffineGroup HopfAlgebra TensorProduct

namespace StatementNotions.CommutingPairs

open scoped IsMulCommutative in
/-- A unipotent element of an algebra is the exponential of a nilpotent one, and what commutes with
the former commutes with the latter. -/
theorem exists_exp_eq {B : Type*} [Ring B] [Algebra ℚ B] {u : B} (hu : IsNilpotent (u - 1)) :
    ∃ a : B, IsNilpotent a ∧ IsNilpotent.exp a = u ∧ ∀ b, Commute b u → Commute b a := by
  obtain ⟨a, ha, h⟩ := IsNilpotent.exists_exp_eq
    (u := (⟨u, Algebra.self_mem_adjoin_singleton ℚ u⟩ : Algebra.adjoin ℚ {u}))
      (hu.imp fun n hn ↦ Subtype.ext hn)
  exact ⟨a, ha.map (Algebra.adjoin ℚ {u}).val, (IsNilpotent.map_exp ha
    (Algebra.adjoin ℚ {u}).val).symm.trans (congrArg Subtype.val h), fun b hb ↦
      Algebra.commute_of_mem_adjoin_singleton_of_commute a.2 hb⟩

variable {N : ℕ} {H : Type} [CommRing H] [HopfAlgebra ℂ H] {c : Fin N → Fin N → H}
  {R : Type} [CommRing R] [Algebra ℂ R]

/-- A derivation at the unit with values in an algebra of finite dimension is a tangent vector with
coefficients. -/
theorem exists_value_eq [Module.Finite ℂ R] (D : H →ₗ[ℂ] R) (hD : ∀ a b, D (a * b) =
    Coalgebra.counit (R := ℂ) a • D b + Coalgebra.counit (R := ℂ) b • D a) :
    ∃ a : R ⊗[ℂ] PointDerivation ℂ H, ∀ h, value ((PointDerivation.toForm ℂ H).flip h) a = D h := by
  let r := Module.finBasis ℂ R
  refine ⟨∑ k, r k ⊗ₜ PointDerivation.mk (r.coord k ∘ₗ D) fun a b ↦ ?_, fun h ↦ ?_⟩
  · simp [hD, mul_comm]
  · simp only [value, map_sum, LinearMap.lTensor_tmul, LinearMap.flip_apply, rid_tmul]
    exact r.sum_repr (D h)

/-- The powers of an exponential. -/
theorem exp_pow {B : Type*} [Ring B] [Algebra ℚ B] {a : B} {n : ℕ} (ha : a ^ n = 0) (k : ℕ) :
    IsNilpotent.exp a ^ k = ∑ i ∈ Finset.range n, (k : ℚ) ^ i • (i.factorial : ℚ)⁻¹ • a ^ i := by
  have h : IsNilpotent.exp a ^ k = IsNilpotent.exp ((k : ℚ) • a) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih, ← IsNilpotent.exp_add_of_commute ((Commute.refl a).smul_left _)
        ⟨n, by rw [smul_pow, ha, smul_zero]⟩ ⟨n, ha⟩, Nat.cast_succ, add_smul, one_smul]
  rw [h, IsNilpotent.exp_eq_sum (k := n) (by rw [smul_pow, ha, smul_zero])]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_pow, smul_comm]

/-- **The logarithm of a unipotent point** over an algebra of finite dimension. -/
theorem exists_logarithm (hc : FDComod.IsComatrix (k := ℂ) c)
    (hgen : Algebra.adjoin ℂ (Set.range fun p : Fin N × Fin N ↦ c p.1 p.2) = ⊤)
    [Module.Finite ℂ R] (u : Points ℂ H R) (hu : IsNilpotent (pointMatrix c u - 1)) :
    ∃ (a : R ⊗[ℂ] PointDerivation ℂ H) (n : ℕ), tangentMatrix c a ^ n = 0 ∧
      pointMatrix c u = ∑ i ∈ Finset.range n, (i.factorial : ℂ)⁻¹ • tangentMatrix c a ^ i ∧
      ∀ M, Commute M (pointMatrix c u) → Commute M (tangentMatrix c a) := by
  let _ : Algebra ℚ R := ((algebraMap ℂ R).comp (algebraMap ℚ ℂ)).toAlgebra
  have : IsScalarTower ℚ ℂ R := .of_algebraMap_eq' rfl
  obtain ⟨A, ⟨n, hn⟩, hA, hA'⟩ := exists_exp_eq hu
  have hn' : A ^ (n + 2) = 0 := pow_eq_zero_of_le (Nat.le_add_right n 2) hn
  have hpow (k : ℕ) : pointMatrix c (u ^ k) = pointMatrix c u ^ k := by
    induction k with
    | zero => rw [pow_zero, pow_zero, pointMatrix_one hc]
    | succ k ih => rw [pow_succ, pow_succ, pointMatrix_mul hc, ih]
  let F (h : H) (k : ℕ) : R := (u ^ k).hom h
  let P (i j : Fin N) : Polynomial R := ∑ m ∈ Finset.range (n + 2),
    Polynomial.monomial m ((m.factorial : ℚ)⁻¹ • (A ^ m) i j)
  have hP (i j : Fin N) (k : ℕ) : (P i j).eval (k : R) = F (c i j) k := by
    change _ = pointMatrix c (u ^ k) i j
    rw [hpow, ← hA, exp_pow hn', Matrix.sum_apply, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Polynomial.eval_monomial, Matrix.smul_apply, Matrix.smul_apply,
      Algebra.smul_def ((k : ℚ) ^ m), map_pow, map_natCast, mul_comm]
  have hF (h : H) : IsPolynomialSequence (F h) := by
    have hh : h ∈ Algebra.adjoin ℂ (Set.range fun p : Fin N × Fin N ↦ c p.1 p.2) := hgen ▸ trivial
    induction hh using Algebra.adjoin_induction with
    | mem h hh =>
      obtain ⟨p, rfl⟩ := hh
      exact ⟨P p.1 p.2, hP p.1 p.2⟩
    | algebraMap z => exact (funext fun k ↦ (u ^ k).hom.commutes z : F _ = _) ▸ .const _
    | add a b _ _ ha hb => exact (funext fun k ↦ map_add (u ^ k).hom a b : F _ = _) ▸ ha.add hb
    | mul a b _ _ ha hb => exact (funext fun k ↦ map_mul (u ^ k).hom a b : F _ = _) ▸ ha.mul hb
  choose Q hQ using hF
  have hQ' {q : Polynomial R} {h : H} (hq : ∀ k : ℕ, q.eval (k : R) = F h k) : Q h = q :=
    IsPolynomialSequence.eq_of_eval_eq fun k ↦ (hQ h k).trans (hq k).symm
  let D : H →ₗ[ℂ] R :=
    { toFun := fun h ↦ (Q h).coeff 1
      map_add' := fun a b ↦ by
        rw [hQ' (q := Q a + Q b) fun k ↦ by simp [hQ, F], Polynomial.coeff_add]
      map_smul' := fun z a ↦ by
        rw [hQ' (q := z • Q a) fun k ↦ by simp [hQ, F], Polynomial.coeff_smul, RingHom.id_apply] }
  have h0 (a : H) : (Q a).coeff 0 = algebraMap ℂ R (Coalgebra.counit a) := by
    rw [Polynomial.coeff_zero_eq_eval_zero, ← Nat.cast_zero, hQ]
    simp [F]
  obtain ⟨a, ha⟩ := exists_value_eq D fun a b ↦ by
    change (Q (a * b)).coeff 1 = _ • (Q b).coeff 1 + _ • (Q a).coeff 1
    rw [hQ' (q := Q a * Q b) fun k ↦ by simp [hQ, F], Polynomial.mul_coeff_one, h0, h0,
      Algebra.smul_def, Algebra.smul_def, mul_comm ((Q a).coeff 1)]
  have hA'' : tangentMatrix c a = A := by
    ext i j
    refine (ha (c i j)).trans ?_
    change (Q (c i j)).coeff 1 = _
    rw [hQ' (hP i j)]
    simp [P, Polynomial.coeff_monomial]
  refine ⟨a, n, hA'' ▸ hn, ?_, hA'' ▸ hA'⟩
  rw [hA'', ← hA, IsNilpotent.exp_eq_sum hn]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [← algebraMap_smul ℂ (i.factorial : ℚ)⁻¹ (A ^ i)]; simp

end StatementNotions.CommutingPairs

end
