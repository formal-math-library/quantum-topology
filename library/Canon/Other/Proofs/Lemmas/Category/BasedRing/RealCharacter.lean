import Canon.Other.Proofs.Lemmas.Category.BasedRing.Basic
import Canon.Other.Proofs.Lemmas.Category.BasedRing.RegularTrace

/-!
# Characters fixed by the involution, negative on an element of order two

Distinct characters of a commutative based ring are orthogonal. When a basis element `g` of
square one sends no basis element to its dual, the element `(1 - g) * ∑ b i * b i` is fixed by
the involution and not zero, so some character does not vanish on it. That character is `-1` at
`g` and, by orthogonality, is fixed by the involution.
-/

open Module Matrix

namespace Canon.BasedRing

open IsBasedInvolution (starMap)

variable {ι A : Type*} [CommRing A] [Fintype ι] [DecidableEq ι] {b : Basis ι ℤ A}
  {σ : ι → ι}
  {k : Type*} [Field k]

omit [DecidableEq ι] in
/-- Distinct characters are orthogonal. -/
theorem sum_map_dual_mul_map_eq_zero (h : IsBasedInvolution b σ) (φ χ : A →+* k) {j : ι}
    (hj : φ (b j) ≠ χ (b j)) : ∑ i, φ (b (σ i)) * χ (b i) = 0 := by
  classical
  have hexp : ∀ (ψ : A →+* k) (m n : ι),
      ψ (b m) * ψ (b n) = ∑ l, (b.repr (b m * b n) l : k) * ψ (b l) := fun ψ m n => by
    rw [← map_mul]
    conv_lhs => rw [← b.sum_repr (b m * b n)]
    simp only [map_sum, zsmul_eq_mul, map_mul, map_intCast]
  have key : φ (b j) * ∑ i, φ (b (σ i)) * χ (b i) =
      χ (b j) * ∑ i, φ (b (σ i)) * χ (b i) := by
    calc φ (b j) * ∑ i, φ (b (σ i)) * χ (b i)
        = ∑ i, ∑ m, (b.repr (b j * b (σ i)) (σ m) : k) * (φ (b (σ m)) * χ (b i)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← mul_assoc, hexp, Finset.sum_mul, ← Equiv.sum_comp h.involutive.toPerm]
          exact Finset.sum_congr rfl fun m _ => by rw [Function.Involutive.coe_toPerm]; ring
      _ = ∑ m, ∑ i, (b.repr (b j * b m) i : k) * (φ (b (σ m)) * χ (b i)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun i _ => ?_
          rw [h.repr_mul_cyclic, h.repr_dual_mul, mul_comm (b i), h.repr_dual_mul]
      _ = _ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [mul_left_comm, hexp, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
  exact (mul_eq_mul_right_iff.1 key).resolve_left hj

/-- The matrix of the image of an element under the involution is the transpose. -/
theorem leftMulMatrix_starMap (h : IsBasedInvolution b σ) (x : A) :
    Algebra.leftMulMatrix b (starMap b σ x) = (Algebra.leftMulMatrix b x)ᵀ := by
  rw [← b.sum_repr x]
  simp only [map_sum, map_zsmul, Matrix.transpose_sum, Matrix.transpose_smul, starMap,
    Basis.constr_basis]
  refine Finset.sum_congr rfl fun i _ => congrArg (b.repr x i • ·) ?_
  ext m n
  rw [Matrix.transpose_apply, Algebra.leftMulMatrix_eq_repr_mul, Algebra.leftMulMatrix_eq_repr_mul,
    h.repr_dual_mul]

/-- A basis element of square one which sends no basis element to its dual is `-1` at a character
which is fixed by the involution and whose squares at the basis do not sum to zero. -/
theorem exists_ringHom_eq_neg_one [IsAlgClosed k] [CharZero k] (h : IsBasedInvolution b σ)
    {e g : ι} (he : b e = 1) (hg : b g * b g = 1) {π : ι → ι}
    (hπ : ∀ i, b g * b i = b (π i)) (hne : ∀ i, π i ≠ σ i) :
    ∃ χ : A →+* k, χ (b g) = -1 ∧ (∀ i, χ (b (σ i)) = χ (b i)) ∧
      ∑ i, χ (b i) * χ (b i) ≠ 0 := by
  have hfix : σ e = e := b.injective (by
    have := h.constr_one
    rwa [← he, starMap, Basis.constr_basis] at this)
  have hτ : ∀ x, unitTrace b x = b.repr x e := fun x => by
    rw [← h.unitTrace_mul_dual x e, hfix, he, mul_one]
  have hcoef : ∀ i j, b.repr (b i * b j) e = if i = σ j then 1 else 0 := fun i j => by
    rw [← hτ, h.unitTrace_mul]
    convert rfl
  have hgσ : σ g = g := by
    have h1 := hcoef g g
    rw [hg, ← he, b.repr_self, Finsupp.single_eq_same] at h1
    by_contra hgg
    rw [if_neg (Ne.symm hgg)] at h1
    exact one_ne_zero h1
  set q := (1 - b g) * ∑ i, b i * b i with hq
  have hstar : starMap b σ q = q := by
    rw [hq, h.constr_mul_rev, map_sub, h.constr_one, map_sum, mul_comm]
    conv_rhs => rw [← Equiv.sum_comp h.involutive.toPerm]
    simp only [h.constr_mul_rev, starMap, Basis.constr_basis, hgσ, Function.Involutive.coe_toPerm]
  set L := Algebra.leftMulMatrix b q
  have hL : Lᵀ = L := by rw [← leftMulMatrix_starMap h, hstar]
  have hpos : 0 < L e e := by
    rw [show L e e = b.repr (q * b e) e from Algebra.leftMulMatrix_eq_repr_mul _ _ _ _, he,
      mul_one, hq, sub_mul, one_mul, Finset.mul_sum,
      ← Finset.sum_sub_distrib, map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_pos' (fun i _ => ?_) ⟨e, Finset.mem_univ _, ?_⟩ <;>
      rw [map_sub, Finsupp.sub_apply, hcoef, ← mul_assoc, hπ, hcoef, if_neg (hne _), sub_zero]
    · split_ifs <;> norm_num
    · rw [if_pos hfix.symm]; norm_num
  have htr : (scalarLeftMul b k (q * q)).trace ≠ 0 := by
    have hint : 0 < (L * L).trace := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      refine Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun j _ => ?_)
        ⟨e, Finset.mem_univ _, Finset.sum_pos' (fun j _ => ?_)
          ⟨e, Finset.mem_univ _, mul_pos hpos hpos⟩⟩ <;>
        rw [show L j _ = L _ j from congrFun (congrFun hL _) j] <;> exact mul_self_nonneg _
    have hcast : (scalarLeftMul b k (q * q)).trace = (((L * L).trace : ℤ) : k) := by
      simp [L, Matrix.trace, Matrix.mul_apply]
    rw [hcast]
    exact Int.cast_ne_zero.2 hint.ne'
  obtain ⟨μ, hμ, hμ0⟩ : ∃ μ ∈ (scalarLeftMul b k (q * q)).charpoly.roots, μ ≠ 0 := by
    by_contra! hall
    exact htr (by rw [Matrix.trace_eq_sum_roots_charpoly, Multiset.sum_eq_zero hall])
  obtain ⟨χ, hχ⟩ := exists_ringHom_of_isRoot_charpoly (b := b) (q * q) (μ := μ)
    (Matrix.mem_spectrum_iff_isRoot_charpoly.2
      ((Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).1 hμ))
  have hq0 : χ q ≠ 0 := fun h0 => hμ0 (by rw [← hχ, map_mul, h0, mul_zero])
  rw [hq, map_mul, map_sub, map_one, mul_ne_zero_iff, map_sum] at hq0
  simp only [map_mul] at hq0
  have hsq : χ (b g) = -1 := by
    refine (mul_self_eq_one_iff.1 ?_).resolve_left fun h1 => hq0.1 (by rw [h1, sub_self])
    rw [← map_mul, hg, map_one]
  refine ⟨χ, hsq, fun j => ?_, hq0.2⟩
  let φ : A →+* k := χ.comp
    { toFun := starMap b σ
      map_one' := h.constr_one
      map_mul' := fun x y => by rw [h.constr_mul_rev, mul_comm]
      map_zero' := map_zero _
      map_add' := map_add _ }
  by_contra hj
  refine hq0.2 ?_
  rw [← sum_map_dual_mul_map_eq_zero h φ χ (j := j) (by simpa [φ, starMap] using hj)]
  exact Finset.sum_congr rfl fun i _ => by simp [φ, starMap, h.involutive i]

end Canon.BasedRing
