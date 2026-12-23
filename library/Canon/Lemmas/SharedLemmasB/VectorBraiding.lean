/-
The braiding of the vector representations of types B, C and D in closed form.
-/
import Canon.Lemmas.FurtherTheory.ClassicalRMatrix.UniversalRMatrix
import Canon.Lemmas.QuantumInvariant.BraidingWord

/-!
# The braiding of a vector representation

`QuantumGroup.braiding` is the product formula along a reduced word of the longest element. On the
vector representation of a quantum group of type `B`, `C` or `D` it is the standard R-matrix of the
series.

## Main results

* `SharedLemmasB.braiding_eq_rMatrix`: the braiding of the vector representation.
-/

open QuantumGroup FurtherTheory.ClassicalRMatrix
open ClassicalSeries (A)
open scoped Kronecker TensorProduct

universe u

namespace SharedLemmasB

/-- The matrix on pairs of an element of the tensor square is its Kronecker matrix. -/
theorem pairMatrix_eq_kroneckerAlgEquiv {k U ι : Type*} [Field k] [Semiring U] [Algebra k U]
    [Fintype ι] [DecidableEq ι] (π : U →ₐ[k] Matrix ι ι k) (X : U ⊗[k] U) :
    pairMatrix π X = Matrix.kroneckerAlgEquiv ι ι k (Algebra.TensorProduct.map π π X) := by
  induction X using TensorProduct.induction_on with
  | zero => ext; simp [pairMatrix]
  | tmul u v => ext; simp [pairMatrix, Matrix.kroneckerAlgEquiv_apply]
  | add u v hu hv =>
    rw [map_add, map_add, ← hu, ← hv]
    ext; simp [pairMatrix]

variable {K : Type u} [Field K] {S : ClassicalSeries} {n : ℕ} {s : Kˣ}
  {π : Uq K (s ^ (S.cartanDatum n).index) (RootDatum.rootLattice (S.cartanDatum n)) →ₐ[K]
    Matrix (Fin (S.dim n)) (Fin (S.dim n)) K}
  (hπ : S.IsVectorRepresentation n (s ^ (S.cartanDatum n).index) π) (hn : S.minParam ≤ n)

include hπ hn

/-- The basis vectors are weight vectors. -/
theorem isWeightVector_single (a : Fin (S.dim n)) :
    IsWeightVector (S.cartanDatum n) s π (coordinate S n a) (Pi.single a 1) := by
  intro i
  rw [← LatticeDatum.rootLattice_root, (hπ i).1, d_mul_coordinate hn]
  ext x
  rcases eq_or_ne x a with rfl | h
  · simp
  · simp [h]

/-- The support of a weight vector consists of basis vectors of the same weight. -/
theorem coordinate_eq_of_isWeightVector
    (ht : ∀ m : ℕ, m ≠ 0 → (s ^ (S.cartanDatum n).index) ^ m ≠ 1) {κ : Fin (S.rank n) → ℤ}
    {z : Fin (S.dim n) → K} (hz : IsWeightVector (S.cartanDatum n) s π κ z) {a : Fin (S.dim n)}
    (ha : z a ≠ 0) : coordinate S n a = κ := by
  funext i
  have h := congrFun (hz i) a
  rw [← LatticeDatum.rootLattice_root, (hπ i).1, Matrix.mulVec_diagonal, Pi.smul_apply,
    smul_eq_mul, ← d_mul_coordinate hn] at h
  have e := Units.val_inj.1 (mul_right_cancel₀ ha h)
  by_contra hne
  set x := ((S.cartanDatum n).d i : ℤ) * coordinate S n a i - ((S.cartanDatum n).d i : ℤ) * κ i
    with hx
  have hx0 : x ≠ 0 := by
    rw [hx, ← mul_sub]
    exact mul_ne_zero (by exact_mod_cast ((S.cartanDatum n).d_pos i).ne') (sub_ne_zero.2 hne)
  have h1 : (s ^ (S.cartanDatum n).index) ^ x = 1 := by rw [hx, zpow_sub, e, mul_inv_cancel]
  refine ht _ (Int.natAbs_ne_zero.2 hx0) ?_
  rcases Int.natAbs_eq x with e' | e'
  · rw [← zpow_natCast, ← e', h1]
  · rw [e', zpow_neg, inv_eq_one, zpow_natCast] at h1
    exact h1

/-- A weight vector is a multiple of a basis vector. -/
theorem eq_smul_single_of_isWeightVector
    (ht : ∀ m : ℕ, m ≠ 0 → (s ^ (S.cartanDatum n).index) ^ m ≠ 1) {κ : Fin (S.rank n) → ℤ}
    {z : Fin (S.dim n) → K} (hz : IsWeightVector (S.cartanDatum n) s π κ z) {a : Fin (S.dim n)}
    (ha : z a ≠ 0) : z = z a • Pi.single a 1 := by
  funext x
  rcases eq_or_ne x a with rfl | h
  · simp
  · rw [Pi.smul_apply, Pi.single_eq_of_ne h, smul_zero]
    by_contra hx
    exact h (coordinate_injective hn ((coordinate_eq_of_isWeightVector hπ hn ht hz hx).trans
      (coordinate_eq_of_isWeightVector hπ hn ht hz ha).symm))

/-- The only basis vector in the support of a singular weight vector is the last one. -/
theorem eq_last_of_isSingular
    (ht : ∀ m : ℕ, m ≠ 0 → (s ^ (S.cartanDatum n).index) ^ m ≠ 1) {κ : Fin (S.rank n) → ℤ}
    {z : Fin (S.dim n) → K} (hz : IsWeightVector (S.cartanDatum n) s π κ z)
    (hs : IsSingular (S.cartanDatum n) s π z) {a : Fin (S.dim n)} (ha : z a ≠ 0) :
    (a : ℕ) + 1 = S.dim n := by
  by_contra hne
  obtain ⟨i, r, hr⟩ := exists_vectorE_ne_zero hn (s ^ (S.cartanDatum n).index) (a := a) (by omega)
  have h := congrFun (hs i) r
  rw [(hπ i).2.1, eq_smul_single_of_isWeightVector hπ hn ht hz ha, Matrix.mulVec_smul,
    Matrix.mulVec_single_one] at h
  exact mul_ne_zero ha hr h

omit hn in
/-- The last basis vector is singular. -/
theorem isSingular_single_last (hn : S.minParam ≤ n) {a : Fin (S.dim n)}
    (ha : (a : ℕ) + 1 = S.dim n) :
    IsSingular (S.cartanDatum n) s π (Pi.single a 1) := by
  intro i
  rw [(hπ i).2.1, Matrix.mulVec_single_one]
  funext r
  by_contra h
  have := Fin.lt_def.1 (vectorE_shift hn h).1
  omega

/-- The weight spaces span. -/
theorem iSup_weightVectors_eq_top : ⨆ μ, weightVectors (S.cartanDatum n) s π μ = ⊤ := by
  rw [eq_top_iff, ← (Pi.basisFun K (Fin (S.dim n))).span_eq, Submodule.span_le]
  rintro _ ⟨a, rfl⟩
  rw [Pi.basisFun_apply]
  exact Submodule.mem_iSup_of_mem (coordinate S n a) (isWeightVector_single hπ hn a)

/-- The last basis vector generates. -/
theorem singularSpan_eq_top_of_isVectorRepresentation (ht : (s ^ (S.cartanDatum n).index) ^ 4 ≠ 1) :
    singularSpan (S.cartanDatum n) s π = ⊤ := by
  have key : ∀ (m : ℕ) (a : Fin (S.dim n)), (a : ℕ) + m + 1 = S.dim n →
      Pi.single a 1 ∈ singularSpan (S.cartanDatum n) s π := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro a ha
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · exact mem_singularSpan_of_isSingular (isWeightVector_single hπ hn a)
          (isSingular_single_last hπ hn (by omega))
      obtain ⟨i, r, hr⟩ := exists_vectorE_ne_zero hn (s ^ (S.cartanDatum n).index) (a := a)
        (by omega)
      have hlt := Fin.lt_def.1 (vectorE_shift hn hr).1
      have hrt := r.isLt
      have e := F_mulVec_mem_singularSpan i (ih (m + a - r) (by omega) r (by omega))
      have hF := (vectorF_ne_zero_iff ht i a r).2 hr
      have e' : (π (Uq.F K (s ^ (S.cartanDatum n).index)
          (RootDatum.rootLattice (S.cartanDatum n)) i)).mulVec (Pi.single r 1) =
          S.vectorF n (s ^ (S.cartanDatum n).index) i a r • Pi.single a 1 := by
        rw [(hπ i).2.2, Matrix.mulVec_single_one]
        funext x
        rcases eq_or_ne x a with rfl | hx
        · simp
        · rw [Pi.smul_apply, Pi.single_eq_of_ne hx, smul_zero]
          by_contra h
          refine hx (vectorWeight_injective hn fun l => ?_)
          have := (vectorE_shift hn ((vectorF_ne_zero_iff ht i x r).1 h)).2 l
          have := (vectorE_shift hn hr).2 l
          omega
      rw [e'] at e
      simpa [smul_smul, inv_mul_cancel₀ hF] using Submodule.smul_mem _
        (S.vectorF n (s ^ (S.cartanDatum n).index) i a r)⁻¹ e
  rw [eq_top_iff, ← (Pi.basisFun K (Fin (S.dim n))).span_eq, Submodule.span_le]
  rintro _ ⟨a, rfl⟩
  rw [Pi.basisFun_apply]
  exact key (S.dim n - 1 - a) a (by omega)

/-- The standard R-matrix, with the two factors of its source exchanged, commutes with the lowering
operators of the tensor square. -/
theorem rMatrix_submatrix_mul_tensorF (hS : S ≠ A)
    (ht : ((s ^ (S.cartanDatum n).index) ^ S.scale) ^ 2 ≠ 1) (i : Fin (S.rank n)) :
    (S.rMatrix n (s ^ (S.cartanDatum n).index)).submatrix id Prod.swap *
        tensorF (S.cartanDatum n) s π i =
      tensorF (S.cartanDatum n) s π i *
        (S.rMatrix n (s ^ (S.cartanDatum n).index)).submatrix id Prod.swap := by
  obtain ⟨d, hd⟩ := ClassicalSeries.exists_isVector (n := n) hS ht
  have h := ClassicalSeries.intertwine_rMatrix hS hd
    (ClassicalSeries.IsVectorRepresentation.intertwines_gauge hS hn hd hπ .braid)
    (Uq.F K (s ^ (S.cartanDatum n).index) (RootDatum.rootLattice (S.cartanDatum n)) i)
  change S.rMatrix n _ * pairMatrix π _ = pairMatrix π _ * S.rMatrix n _ at h
  rw [pairMatrix_eq_kroneckerAlgEquiv, pairMatrix_eq_kroneckerAlgEquiv] at h
  have hc : ∀ X, Algebra.TensorProduct.map π π (TensorProduct.comm K _ _ X) =
      Algebra.TensorProduct.comm K _ _ (Algebra.TensorProduct.map π π X) := fun X => by
    induction X using TensorProduct.induction_on with
    | zero => simp
    | tmul u v => simp
    | add u v hu hv => simp only [map_add, hu, hv]
  rw [hc] at h
  have h' := submatrix_swap_mul_comm (K := K) (R := (Matrix.kroneckerAlgEquiv _ _ K).symm
      (S.rMatrix n (s ^ (S.cartanDatum n).index)))
    (X := Algebra.TensorProduct.map π π (Uq.comul K (s ^ (S.cartanDatum n).index)
      (RootDatum.rootLattice (S.cartanDatum n))
      (Uq.F K (s ^ (S.cartanDatum n).index) (RootDatum.rootLattice (S.cartanDatum n)) i)))
    ((Matrix.kroneckerAlgEquiv _ _ K).injective (by
      rw [map_mul, map_mul, AlgEquiv.apply_symm_apply]
      exact h))
  rwa [AlgEquiv.apply_symm_apply, ← tensorF_eq] at h'

/-- **The braiding of the vector representation.** Outside type `A` the braiding along a reduced
word of the longest element is the standard R-matrix of the series, with the two factors of its
source exchanged. -/
theorem braiding_eq_rMatrix (hS : S ≠ A)
    (ht : ∀ m : ℕ, m ≠ 0 → (s ^ (S.cartanDatum n).index) ^ m ≠ 1) {w₀ : List (Fin (S.rank n))}
    (hw₀ : (S.cartanDatum n).IsLongestWord w₀) :
    braiding (S.cartanDatum n) s π π w₀ =
      (S.rMatrix n (s ^ (S.cartanDatum n).index)).submatrix id Prod.swap := by
  have hsc : S.scale ≠ 0 := by rcases S with _ | (_ | _) | _ <;> simp [ClassicalSeries.scale]
  have hW := iSup_weightVectors_eq_top hπ hn
  have hρ := singularSpan_eq_top_of_isVectorRepresentation hπ hn (ht 4 four_ne_zero)
  refine eq_of_mul_tensorF_of_mulVec_of_singularSpan hW hρ (braiding_mul_tensorF ht hW hW hw₀)
    (rMatrix_submatrix_mul_tensorF hπ hn hS (by
      rw [← pow_mul]; exact ht _ (mul_ne_zero hsc two_ne_zero))) fun κ ν z y hz hy hys => ?_
  rw [braiding_mulVec_of_isSingular ht hW hW hw₀ hz hy hys]
  by_cases hz0 : z = 0
  · funext p
    simp [hz0, Matrix.mulVec, dotProduct]
  by_cases hy0 : y = 0
  · funext p
    simp [hy0, Matrix.mulVec, dotProduct]
  obtain ⟨e, he⟩ := Function.ne_iff.1 hz0
  obtain ⟨top, htop⟩ := Function.ne_iff.1 hy0
  have htop' := eq_last_of_isSingular hπ hn ht hy hys htop
  rw [← coordinate_eq_of_isWeightVector hπ hn ht hz he,
    ← coordinate_eq_of_isWeightVector hπ hn ht hy htop,
    eq_smul_single_of_isWeightVector hπ hn ht hz he,
    eq_smul_single_of_isWeightVector hπ hn ht hy htop]
  have hval := zpow_scaledWeightForm_last (s := s) hn htop' e
  have hrev : top ≠ top.rev := fun h => by
    have h' := congrArg Fin.val h
    have := ClassicalSeries.two_mul_le_dim (n := n) hS
    have : 0 < n := lt_of_lt_of_le
      (by rcases S with _ | (_ | _) | _ <;> simp [ClassicalSeries.minParam]) hn
    rw [Fin.val_rev] at h'
    omega
  rw [scaledWeightForm_of_ne_A hS hn top top, if_pos rfl, if_neg hrev, sub_zero, mul_one, sub_self,
    zpow_zero, Units.val_one, one_mul] at hval
  have hcomm : (S.cartanDatum n).scaledWeightForm (coordinate S n e) (coordinate S n top) =
      (S.cartanDatum n).scaledWeightForm (coordinate S n top) (coordinate S n e) := by
    rw [scaledWeightForm_of_ne_A hS hn, scaledWeightForm_of_ne_A hS hn]
    simp only [eq_comm (a := e), Fin.rev_eq_iff]
  have hpure : ∀ (i j : Fin (S.dim n)) (a b : K),
      (fun p : Fin (S.dim n) × Fin (S.dim n) => (a • Pi.single i 1 : Fin (S.dim n) → K) p.1 *
        (b • Pi.single j 1 : Fin (S.dim n) → K) p.2) = (a * b) • Pi.single (i, j) 1 := by
    intro i j a b
    funext p
    by_cases h₁ : p.1 = i <;> by_cases h₂ : p.2 = j <;> simp [Pi.single_apply, Prod.ext_iff, h₁, h₂]
  rw [hcomm, ← hval, hpure, hpure, Matrix.mulVec_smul, Matrix.mulVec_single_one, smul_comm,
    mul_comm (z e)]
  congr 1
  funext p
  obtain ⟨x, y⟩ := p
  have hlt : ¬ top < x := fun h => by have := Fin.lt_def.1 h; omega
  simp only [ClassicalSeries.rMatrix, Matrix.of_apply, Matrix.col_apply, Matrix.submatrix_apply, id,
    Prod.swap_prod_mk, hlt, false_and, and_false, if_false, add_zero, sub_zero]
  by_cases h : x = top ∧ y = e
  · simp [h.1, h.2]
  · rw [Pi.smul_apply, Pi.single_eq_of_ne fun h' => h (Prod.ext_iff.1 h'), smul_zero]
    exact (if_neg fun h' => h ⟨h'.1.symm, h'.2.symm⟩).symm

end SharedLemmasB
