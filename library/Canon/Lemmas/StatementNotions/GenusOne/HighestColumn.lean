/-
Lower root points and the coordinates of a highest weight vector.
-/
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.SplitStructure.BigCellOpen

/-!
# The image of a highest weight vector under lower root points

Lemmas only.  A product of lower root points whose roots are not orthogonal to a highest weight is
determined by the image of the highest weight vector: its coordinates are polynomials in those of
the image.

## Main results

* `HopfAlgebra.RootDecomposition.exists_rootMat_ne_zero`: a lowering vector does not kill a highest
  weight vector with a positive label.
* `HopfAlgebra.RootDecomposition.exists_column_polynomial`: the polynomials.
-/

noncomputable section

open WithConv RootPairing

universe u

namespace HopfAlgebra.RootDecomposition

variable {k H X : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H] [AddCommGroup X]
  [Module.Free ℤ X] {φ : H →ₐc[k] AddMonoidAlgebra k X} {ι Y : Type*} [AddCommGroup Y]
  {R : RootDatum ι X Y} (F : RootDecomposition φ R) {n : ℕ} (V : WeightRep φ n)

omit [Module.Free ℤ X] in
/-- A lowering root vector does not kill a highest weight vector with a positive label. -/
theorem exists_rootMat_ne_zero {i : ι} {q : Fin n}
    (h : ∀ p, F.rootMat V (R.reflectionPerm i i) p q = 0) (hq : R.coroot' i (V.χ q) ≠ 0) :
    ∃ p, F.rootMat V i p q ≠ 0 := by
  by_contra! h0
  have h1 := congrArg (fun M ↦ M q q)
    (V.formMat_lie (F.rootVec i) (F.rootVec (R.reflectionPerm i i)))
  rw [F.lie_neg, V.formMat_torusLie] at h1
  change Matrix.diagonal _ q q = (F.rootMat V i * F.rootMat V (R.reflectionPerm i i) -
    F.rootMat V (R.reflectionPerm i i) * F.rootMat V i) q q at h1
  rw [Matrix.diagonal_apply_eq, corootMap_apply, Matrix.sub_apply, Matrix.mul_apply,
    Matrix.mul_apply, Finset.sum_eq_zero fun p _ ↦ by rw [h p, mul_zero],
    Finset.sum_eq_zero fun p _ ↦ by rw [h0 p, mul_zero], sub_zero, Int.cast_eq_zero] at h1
  exact hq h1

/-- **The coordinates of a product of root points** are polynomials in the coordinates of the image
of a basis vector that no root vector kills. -/
theorem mem_of_forall_column_mem {A : Type*} [CommRing A] [Algebra k A] (g : X →+ ℤ)
    (S : Subalgebra k A) (x : ι → A) (l : List ι) (hnd : l.Nodup)
    (hl : ∀ i ∈ l, 0 < g (R.root i)) {q : Fin n} (hq : ∀ i ∈ l, ∃ p, F.rootMat V i p q ≠ 0)
    (hS : ∀ p, V.mat (l.map fun i ↦ rootPoint (F.rootCurve i) (x i)).prod p q ∈ S) :
    ∀ i ∈ l, x i ∈ S := by
  classical
  suffices h : ∀ d : ℕ, ∀ i ∈ l, (g (R.root i)).toNat < d → x i ∈ S from
    fun i hi ↦ h _ i hi (Nat.lt_succ_self _)
  intro d
  induction d with
  | zero => exact fun i _ h ↦ absurd h (Nat.not_lt_zero _)
  | succ d ih =>
    intro i hi hid
    obtain ⟨p, hp⟩ := hq i hi
    have hpq (j : ι) (hj : F.rootMat V j p q ≠ 0) : V.χ p = V.χ q + R.root j := by
      have h := F.rootMat_pow_eq_zero_or V j 1 p q
      rw [pow_one, one_smul] at h
      exact h.resolve_left hj
    have h := (F.hasLeadingTerm_mat_prod V g S (hl i hi) x l hl fun j hj hje ↦
      ih j hj (by have := hl j hj; omega)).2.2 p q (by
        show g (V.χ p) - g (V.χ q) = g (R.root i)
        rw [hpq i hp, map_add, add_sub_cancel_left])
    have h1 : (l.map fun j ↦ F.rootMat V j p q • x j).sum = F.rootMat V i p q • x i := by
      rw [← List.sum_toFinset _ hnd, Finset.sum_eq_single i]
      · intro j _ hji
        by_contra h0
        have h2 := (hpq j fun h ↦ h0 (by rw [h, zero_smul])).symm.trans (hpq i hp)
        exact hji (R.root.injective (add_left_cancel h2))
      · exact fun h ↦ absurd (List.mem_toFinset.2 hi) h
    have h2 := sub_mem (hS p) h
    rw [sub_sub_cancel, Matrix.of_apply, h1] at h2
    rw [← inv_smul_smul₀ hp (x i)]
    exact S.smul_mem h2 _

/-- The same with universal polynomials. -/
theorem exists_column_polynomial (g : X →+ ℤ) (l : List ι) (hnd : l.Nodup)
    (hl : ∀ i ∈ l, 0 < g (R.root i)) {q : Fin n} (hq : ∀ i ∈ l, ∃ p, F.rootMat V i p q ≠ 0) :
    ∃ G : ι → MvPolynomial (Fin n) k, ∀ {A : Type*} [CommRing A] [Algebra k A] (x : ι → A),
      ∀ i ∈ l, x i = MvPolynomial.aeval
        (fun p ↦ V.mat (l.map fun i ↦ rootPoint (F.rootCurve i) (x i)).prod p q) (G i) := by
  let z := fun p ↦ V.mat (l.map fun i ↦ rootPoint (F.rootCurve i)
    (MvPolynomial.X i : MvPolynomial ι k)).prod p q
  have h := F.mem_of_forall_column_mem V g (MvPolynomial.aeval z).range
    (MvPolynomial.X : ι → MvPolynomial ι k) l hnd hl hq fun p ↦ ⟨MvPolynomial.X p, by simp [z]⟩
  choose! G hG using h
  refine ⟨G, fun {A _ _} x i hi ↦ ?_⟩
  have h1 := congrArg (MvPolynomial.aeval x) (hG i hi)
  rw [MvPolynomial.aeval_X] at h1
  rw [← h1]
  change MvPolynomial.aeval x (MvPolynomial.aeval z (G i)) = _
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  congr 2
  funext p
  refine congrArg (fun g ↦ V.mat g p q) (?_ : pointsMap k H (MvPolynomial.aeval x) _ = _)
  rw [map_list_prod, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun i _ ↦
    (pointsMap_rootPoint _ _ _).trans (by rw [MvPolynomial.aeval_X]))

end HopfAlgebra.RootDecomposition

end
