/-
Eigenvectors of a matrix that moves by commutators.
-/
import Canon.Lemmas.RingTheory.EtaleDerivation
import Canon.Lemmas.StatementNotions.GenusOne.ConjugationField
import Canon.Lemmas.StatementNotions.GenusOne.HighestLine

/-!
# Eigenvectors along the fields of the conjugation action

Lemmas only.  If a derivation moves a matrix by commutators, then its eigenvalues are constant, and
the eigenvectors of simple eigenvalues move by the same matrix, up to factors.  So do the
coordinates of the flags that the general point of a group keeps.

## Main results

* `StatementNotions.GenusOne.apply_eigenvalue_eq_zero`
* `StatementNotions.GenusOne.exists_apply_eq_sum_add`
* `StatementNotions.GenusOne.exists_conjugationField_coordinates`
-/

open HopfAlgebra Module
open Multiplicative (ofAdd)
open scoped Matrix

universe u

namespace StatementNotions.GenusOne

section Eigenvectors

variable {k K ι : Type*} [Field k] [Field K] [Algebra k K] [Fintype ι] (ξ : Derivation k K K)
  {M : Matrix ι ι K} {A : Matrix ι ι k}
  (hM : ∀ i j, ξ (M i j) = ∑ l, (A i l • M l j - A l j • M i l))

include hM

/-- A derivation of the vectors that commutes with the matrix. -/
private theorem exists_derivation : ∃ D : (ι → K) →+ (ι → K),
    (∀ x j, D x j = ξ (x j) - ∑ l, A j l • x l) ∧
      (∀ (c : K) x, D (c • x) = ξ c • x + c • D x) ∧ ∀ x, M *ᵥ D x = D (M *ᵥ x) := by
  let B : Matrix ι ι K := A.map (algebraMap k K)
  have hB (x : ι → K) : (fun j => ξ (x j) - ∑ l, A j l • x l) = ξ ∘ x - B *ᵥ x :=
    funext fun j => congrArg (ξ (x j) - ·) (Finset.sum_congr rfl fun l _ => Algebra.smul_def _ _)
  have h (x : ι → K) : ξ ∘ (M *ᵥ x) = (B * M - M * B) *ᵥ x + M *ᵥ (ξ ∘ x) := by
    have h1 : B * M - M * B = M.map ξ := by
      ext i j
      simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.mul_apply, hM, Algebra.smul_def,
        Finset.sum_sub_distrib, mul_comm (M _ _), B]
    ext j
    simp [h1, Matrix.mulVec, dotProduct, ξ.leibniz, Finset.sum_add_distrib, mul_comm, add_comm]
  refine ⟨AddMonoidHom.mk' (fun x j => ξ (x j) - ∑ l, A j l • x l) fun x y => ?_, fun _ _ => rfl,
    fun c x => ?_, fun x => ?_⟩
  · ext j
    simp only [Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib]
    ring
  · ext j
    simp only [AddMonoidHom.mk'_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ξ.leibniz,
      mul_sub, Finset.mul_sum, mul_smul_comm]
    ring
  · refine (congrArg (M *ᵥ ·) (hB x)).trans (.trans ?_ (hB (M *ᵥ x)).symm)
    rw [h, Matrix.mulVec_sub, Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    abel

/-- **Eigenvalues are constant** if the matrix moves by commutators. -/
theorem apply_eigenvalue_eq_zero [CharZero K] {μ : K} {x : ι → K} (hx0 : x ≠ 0)
    (hx : M *ᵥ x = μ • x) : ξ μ = 0 := by
  obtain ⟨D, -, hD, hDM⟩ := exists_derivation ξ hM
  by_contra hμ
  let N : End K (ι → K) := M.mulVecLin - μ • 1
  have hN (v : ι → K) : N v = M *ᵥ v - μ • v := rfl
  have h1 (v : ι → K) : N (D v) = D (N v) + ξ μ • v := by
    rw [hN, hN, map_sub, hD, hDM]
    abel
  have h2 (e : ℕ) (v : ι → K) : (N ^ (e + 1)) (D v) =
      D ((N ^ (e + 1)) v) + ((e + 1 : ℕ) : K) • ξ μ • (N ^ e) v := by
    induction e generalizing v with
    | zero => simp [h1]
    | succ e ih =>
      rw [pow_succ N (e + 1), End.mul_apply, End.mul_apply, h1, map_add, ih, map_smul,
        ← End.mul_apply (N ^ e), ← pow_succ, Nat.cast_succ (e + 1), add_smul, one_smul, add_assoc]
  have h3 (e : ℕ) : ∃ v, (N ^ (e + 1)) v = 0 ∧ (N ^ e) v ≠ 0 := by
    induction e with
    | zero => exact ⟨x, by simp [hN, hx], by simpa⟩
    | succ e ih =>
      obtain ⟨v, hv, hv'⟩ := ih
      refine ⟨D v, ?_, ?_⟩
      · rw [h2, pow_succ', End.mul_apply, hv, map_zero, map_zero, smul_zero, smul_zero, add_zero]
      · rw [h2, hv, map_zero, zero_add]
        exact smul_ne_zero (Nat.cast_ne_zero.2 e.succ_ne_zero) (smul_ne_zero hμ hv')
  obtain ⟨v, hv, hv'⟩ := h3 (finrank K (ι → K))
  exact hv' ((End.ker_pow_eq_ker_pow_finrank_of_le (f := N) (Nat.le_succ _)).le hv)

/-- Eigenvectors of simple eigenvalues move by the matrix, up to a factor. -/
theorem exists_apply_eq_sum_add [CharZero K] {μ : K} {x : ι → K} (hx0 : x ≠ 0)
    (hx : M *ᵥ x = μ • x) (hs : ∀ y, M *ᵥ y = μ • y → ∃ c : K, y = c • x) :
    ∃ θ, ∀ j, ξ (x j) = ∑ l, A j l • x l + θ * x j := by
  obtain ⟨D, h, hD, hDM⟩ := exists_derivation ξ hM
  obtain ⟨θ, hθ⟩ := hs (D x) (by
    rw [hDM, hx, hD, apply_eigenvalue_eq_zero ξ hM hx0 hx, zero_smul, zero_add])
  exact ⟨θ, fun j => sub_eq_iff_eq_add'.1 ((h x j).symm.trans (congrFun hθ j))⟩

end Eigenvectors

/-- **The coordinates of the flag** of the general point move by the representation. -/
theorem exists_conjugationField_coordinates {k H L : Type u} [Field k] [CharZero k] [CommRing H]
    [HopfAlgebra k H] {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : CellDatum k H ι X Y)
    (b : D.P.Base) {r : Y} (hr : ∀ i, b.IsPos i → 0 < D.P.root' i r) {n : ℕ}
    (V : WeightRep D.torus n) [Field L] [Algebra k L] [Algebra H L] [IsScalarTower k H L]
    [Algebra.FormallyEtale H L] {g y : Points k H L} (hy : y ∈ D.borel b L)
    (hgy : (g * y * g⁻¹).toAlgHom = IsScalarTower.toAlgHom k H L)
    (hy' : ∀ t, V.IsFlagged r y t → Function.Injective t) {d : ℕ} {c : Fin d → Fin d → H}
    (hc : FDComod.IsComatrix (k := k) c) {χ : Fin d → X}
    (hχ : ∀ i j, D.torus (c i j) = if i = j then AddMonoidAlgebra.single (χ i) 1 else 0)
    {i₀ : Fin d} (hi₀ : ∀ i ≠ i₀, D.P.toLinearMap (χ i) r < D.P.toLinearMap (χ i₀) r)
    {x : Fin d → L} {a : L} (hx : ∀ j, x j = a * g.toAlgHom (c j i₀)) (v : PointDerivation k H) :
    ∃ θ, ∀ j, v.conjugationField.etaleExtension L (x j) =
      ∑ l, PointDerivation.toForm k H v (c j l) • x l + θ * x j := by
  obtain rfl | hx0 := eq_or_ne x 0
  · exact ⟨0, by simp⟩
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  obtain ⟨t, ht, h₁, h₂⟩ := exists_repMatrix_mem_flagAlgebra hc hχ V hr hy
  have ht' {i : Fin d} (hi : i ≠ i₀) : t (ofAdd (χ i)) ≠ t (ofAdd (χ i₀)) := fun h =>
    (hi₀ i hi).ne (congrArg (fun x => D.P.toLinearMap x r) (hy' t ht h))
  let M : Matrix (Fin d) (Fin d) L := Matrix.of fun i j => algebraMap H L (c i j)
  have hM : M = repMatrix c (g * y * g⁻¹) :=
    Matrix.ext fun i j => (DFunLike.congr_fun hgy (c i j)).symm
  have hxg : x = a • repMatrix c g *ᵥ Pi.single i₀ 1 := by
    ext j
    simp [hx, repMatrix]
  have ha : a ≠ 0 := fun h => hx0 (by rw [hxg, h, zero_smul])
  have hcol : repMatrix c y *ᵥ Pi.single i₀ 1 = t (ofAdd (χ i₀)) • Pi.single i₀ 1 := by
    ext i
    rw [Matrix.mulVec_single_one, Matrix.col_apply, Pi.smul_apply, Pi.single_apply]
    split_ifs with h
    · rw [h, h₂, smul_eq_mul, mul_one]
    · rw [h₁ i i₀ h (hi₀ i h).le, smul_zero]
  refine exists_apply_eq_sum_add _ (M := M)
    (A := Matrix.of fun i j => PointDerivation.toForm k H v (c i j)) (fun i j => ?_) hx0
    (μ := t (ofAdd (χ i₀))) ?_ fun z hz => ?_
  · simp only [M, Matrix.of_apply, Derivation.etaleExtension_algebraMap,
      PointDerivation.conjugationField_comatrix hc, map_sum, map_sub, Algebra.smul_def, map_mul,
      ← IsScalarTower.algebraMap_apply]
  · rw [hxg, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hM, ← repMatrix_mul hc,
      inv_mul_cancel_right, repMatrix_mul hc, ← Matrix.mulVec_mulVec, hcol, Matrix.mulVec_smul,
      smul_comm]
  · -- the coordinates of `z` in the frame of the flag
    let w : Fin d → L := repMatrix c g⁻¹ *ᵥ z
    have hzw : z = repMatrix c g *ᵥ w := by
      rw [Matrix.mulVec_mulVec, ← repMatrix_mul hc, mul_inv_cancel, repMatrix_one hc,
        Matrix.one_mulVec]
    have hw : repMatrix c y *ᵥ w = t (ofAdd (χ i₀)) • w := by
      have h1 : repMatrix c g⁻¹ * M = repMatrix c y * repMatrix c g⁻¹ := by
        rw [hM, ← repMatrix_mul hc, mul_assoc, inv_mul_cancel_left, repMatrix_mul hc]
      rw [Matrix.mulVec_mulVec, ← h1, ← Matrix.mulVec_mulVec, hz, Matrix.mulVec_smul]
    have hw0 : ∀ i ≠ i₀, w i = 0 := by
      by_contra! h0
      obtain ⟨i, ⟨hi, hwi⟩, hmin⟩ := Set.exists_min_image {i | i ≠ i₀ ∧ w i ≠ 0}
        (fun i => D.P.toLinearMap (χ i) r) (Set.toFinite _) h0
      have h1 := congrFun hw i
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single i, h₂, Pi.smul_apply, smul_eq_mul] at h1
      · exact ht' hi (mul_right_cancel₀ hwi h1)
      · intro j _ hj
        obtain h | h := le_or_gt (D.P.toLinearMap (χ i) r) (D.P.toLinearMap (χ j) r)
        · rw [h₁ i j hj.symm h, zero_mul]
        · have hj0 : j ≠ i₀ := by
            rintro rfl
            exact (hi₀ i hi).not_gt h
          rw [not_not.1 fun h' => (hmin j ⟨hj0, h'⟩).not_gt h, mul_zero]
      · simp
    refine ⟨w i₀ / a, ?_⟩
    have hw1 : w = w i₀ • Pi.single i₀ 1 := by
      ext i
      obtain rfl | hi := eq_or_ne i i₀
      · simp
      · simp [hw0 i hi, hi]
    rw [hxg, smul_smul, div_mul_cancel₀ _ ha, ← Matrix.mulVec_smul, ← hw1, ← hzw]

end StatementNotions.GenusOne
