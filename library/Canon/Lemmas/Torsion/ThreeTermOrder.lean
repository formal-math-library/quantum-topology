/-
The torsion of a complex of length three as an order of its first homology.
-/
import Canon.Lemmas.RingTheory.ModuleOrder
import Canon.Lemmas.Torsion.ThreeTerm
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# The torsion of a complex of length three and the order of its first homology

Let `A 0`, `A 1`, `A 2` be the matrices of a complex `R^{N 3} → R^{N 2} → R^{N 1} → R^{N 0}`
over a domain `R` with `N 1 = r + N 0` and `N 2 = N 3 + r`, and let `π ≠ 0` be such that the
image of the first differential is free, on the columns of a matrix `A 0 * B` of determinant
`π`, and such that `π` is a greatest common divisor of the completed maximal minors of `A 2`,
in the strong sense that it divides them all and lies in the ideal they generate.  Then the
first homology is presented by `[A 1 | B]`, and the torsion `τ` over a field containing `R`
satisfies `τ π² = Δ` for an order `Δ` of the first homology.

This is the shape of the chain complex of the infinite cyclic covering of a closed
three-manifold, with `π = t - 1`.

## Main results

* `Matrix.det_mul_det_fromCols_eq`: an exchange of the last columns of a determinant.
* `Torsion.presentationMatrix`: the matrix `[A 1 | B]`.
* `Torsion.isPresentationMatrix_presentationMatrix`: it presents the first homology.
* `Torsion.exists_isOrder_acyclicTorsion_mul_sq_eq`: `τ π² = Δ`.
-/

universe u v

namespace Matrix

variable {n ι₁ ι₂ : Type*} [Fintype n] [DecidableEq n] [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂]
  [DecidableEq ι₂] {K : Type*} [Field K]

/-- The exchange of the last columns of a determinant when `[U | E]` is invertible. -/
private theorem det_mul_det_fromCols_eq_of_ne_zero (U : Matrix (ι₁ ⊕ ι₂) ι₁ K)
    (B E : Matrix (ι₁ ⊕ ι₂) ι₂ K) (A : Matrix ι₂ (ι₁ ⊕ ι₂) K) (hAU : A * U = 0)
    (h : (fromCols U E).det ≠ 0) :
    (A * E).det * (fromCols U B).det = (A * B).det * (fromCols U E).det := by
  set Z := (fromCols U E)⁻¹ * B with hZ
  have hB : U * Z.toRows₁ + E * Z.toRows₂ = B := by
    rw [← fromCols_mul_fromRows, fromRows_toRows, hZ, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 h), Matrix.one_mul]
  have hAB : A * B = A * E * Z.toRows₂ := by
    rw [← hB, Matrix.mul_add, ← Matrix.mul_assoc, hAU, Matrix.zero_mul, zero_add,
      Matrix.mul_assoc]
  have hUB : fromCols U B = fromCols U E * fromBlocks 1 Z.toRows₁ 0 Z.toRows₂ := by
    rw [fromCols_mul_fromBlocks, Matrix.mul_one, Matrix.mul_zero, add_zero, hB]
  rw [hUB, det_mul, det_fromBlocks_zero₂₁, det_one, one_mul, hAB, det_mul (A * E)]
  ring

/-- **An exchange of the last columns of a determinant.**  Let `U` have `p` columns and `B`, `E`
have `q` columns, all of height `p + q`, and let the `q` rows of `A` kill the columns of `U`.
Then `det (A E) det [U | B] = det (A B) det [U | E]`. -/
theorem det_mul_det_fromCols_eq (e : ι₁ ⊕ ι₂ ≃ n) (U : Matrix n ι₁ K) (B E : Matrix n ι₂ K)
    (A : Matrix ι₂ n K) (hAU : A * U = 0) :
    (A * E).det * ((fromCols U B).submatrix id e.symm).det =
      (A * B).det * ((fromCols U E).submatrix id e.symm).det := by
  have hmul : ∀ W : Matrix n ι₂ K, A.submatrix id e * W.submatrix e id = A * W := fun W => by
    rw [submatrix_mul_equiv A W id e id, submatrix_id_id]
  have hdet : ∀ W : Matrix n ι₂ K, ((fromCols U W).submatrix id e.symm).det =
      (fromCols (U.submatrix e id) (W.submatrix e id)).det := fun W => by
    rw [← det_submatrix_equiv_self e]
    congr 1
    ext i (j | j) <;> simp
  have hAU' : A.submatrix id e * U.submatrix e id = 0 := by
    rw [submatrix_mul_equiv A U id e id, submatrix_id_id, hAU]
  rw [hdet, hdet, ← hmul E, ← hmul B]
  by_cases hE : (fromCols (U.submatrix e id) (E.submatrix e id)).det = 0
  · by_cases hB : (fromCols (U.submatrix e id) (B.submatrix e id)).det = 0
    · rw [hE, hB, mul_zero, mul_zero]
    · exact (det_mul_det_fromCols_eq_of_ne_zero _ _ _ _ hAU' hB).symm
  · exact det_mul_det_fromCols_eq_of_ne_zero _ _ _ _ hAU' hE

end Matrix

namespace Torsion

open Matrix

variable {R : Type v} [CommRing R] {N : ℕ → ℕ}
  (A : ∀ i, Matrix (Fin (N i)) (Fin (N (i + 1))) R)
  (B : Matrix (Fin (N 1)) (Fin (N 0)) R)

/-- The matrix `[A 1 | B]`: the columns of the second differential followed by the columns of
`B`. -/
def presentationMatrix : Matrix (Fin (N 1)) (Fin (N 2 + N 0)) R :=
  Matrix.of fun i => Fin.append (A 1 i) (B i)

/-- The product of `[A 1 | B]` with a vector. -/
theorem presentationMatrix_mulVec (x : Fin (N 2) → R) (y : Fin (N 0) → R) :
    (presentationMatrix A B).mulVec (Fin.append x y) = (A 1).mulVec x + B.mulVec y := by
  funext i
  simp [presentationMatrix, mulVec, dotProduct, Fin.sum_univ_add]

/-- **A presentation of the first homology.**  If the columns of `D = A 0 * B` are independent
and span the image of `A 0`, the module of the cycles of degree `1` modulo boundaries is
presented by `[A 1 | B]`. -/
theorem isPresentationMatrix_presentationMatrix (hA : A 0 * A 1 = 0)
    (hinj : Function.Injective (A 0 * B).mulVec) (Q : Matrix (Fin (N 0)) (Fin (N 1)) R)
    (hQ : A 0 * B * Q = A 0) {H : Type*} [AddCommGroup H] [Module R H]
    (q : LinearMap.ker (A 0).mulVecLin →ₗ[R] H) (hq : Function.Surjective q)
    (hker : ∀ z, q z = 0 ↔ (z : Fin (N 1) → R) ∈ LinearMap.range (A 1).mulVecLin) :
    Module.IsPresentationMatrix R H (presentationMatrix A B) := by
  have hsub : ∀ x : Fin (N 1) → R, (A 0).mulVec (x - B.mulVec (Q.mulVec x)) = 0 := fun x => by
    rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, hQ, sub_self]
  let pr : (Fin (N 1) → R) →ₗ[R] LinearMap.ker (A 0).mulVecLin :=
    LinearMap.codRestrict _ (LinearMap.id - B.mulVecLin.comp Q.mulVecLin) fun x => hsub x
  have hpr : ∀ x, (pr x : Fin (N 1) → R) = x - B.mulVec (Q.mulVec x) := fun x => rfl
  refine ⟨q.comp pr, fun h => ?_, le_antisymm (fun x hx => ?_) ?_⟩
  · obtain ⟨z, rfl⟩ := hq h
    refine ⟨z, congrArg q (Subtype.ext ?_)⟩
    have hz : Q.mulVec (z : Fin (N 1) → R) = 0 := hinj (by
      rw [mulVec_mulVec, hQ, mulVec_zero]
      exact z.2)
    rw [hpr, hz, mulVec_zero, sub_zero]
  · obtain ⟨w, hw⟩ := (hker _).1 hx
    refine ⟨Fin.append w (Q.mulVec x), ?_⟩
    change (presentationMatrix A B).mulVec _ = x
    rw [presentationMatrix_mulVec, show (A 1).mulVec w = _ from hw, hpr, sub_add_cancel]
  · rintro _ ⟨w, rfl⟩
    obtain ⟨x, y, rfl⟩ : ∃ x y, Fin.append x y = w :=
      ⟨_, _, Fin.append_castAdd_natAdd⟩
    have hQA : Q.mulVec ((A 1).mulVec x + B.mulVec y) = y := hinj (by
      rw [mulVec_mulVec, hQ, mulVec_add, mulVec_mulVec, mulVec_mulVec, hA, zero_mulVec,
        zero_add])
    refine (hker _).2 ⟨x, ?_⟩
    rw [hpr, mulVecLin_apply, mulVecLin_apply, presentationMatrix_mulVec, hQA, add_sub_cancel_right]

variable {r : ℕ} (h₁ : r + N 0 = N 1)

/-- The columns of `[A 1 | B]` selected by `r` columns of `A 1` and all those of `B`. -/
def selectColumns (T : Fin r → Fin (N 2)) (j : Fin (N 1)) : Fin (N 2 + N 0) :=
  Fin.append (fun a => Fin.castAdd (N 0) (T a)) (Fin.natAdd (N 2)) (Fin.cast h₁.symm j)

/-- The selection of columns is injective when that of the columns of `A 1` is. -/
theorem selectColumns_injective {T : Fin r → Fin (N 2)} (hT : Function.Injective T) :
    Function.Injective (selectColumns h₁ T) := by
  intro i j hij
  apply Fin.cast_injective h₁.symm
  revert hij
  unfold selectColumns
  generalize Fin.cast h₁.symm i = a
  generalize Fin.cast h₁.symm j = b
  induction a using Fin.addCases <;> induction b using Fin.addCases <;>
    simp [Fin.ext_iff] <;> intro h <;> first | omega | exact Fin.ext_iff.1 (hT (Fin.ext h))

omit [CommRing R] in
/-- The selected square matrix is `[A 1 | T , B]`. -/
theorem presentationMatrix_submatrix_selectColumns (T : Fin r → Fin (N 2)) :
    (presentationMatrix A B).submatrix id (selectColumns h₁ T) =
      (fromCols ((A 1).submatrix id T) B).submatrix id
        (finSumFinEquiv.trans (finCongr h₁)).symm := by
  ext i j
  obtain ⟨a, rfl⟩ := (finSumFinEquiv.trans (finCongr h₁)).surjective j
  cases a <;> simp [presentationMatrix, selectColumns]

/-- The completed matrix `[A 1 | T , E_s]`. -/
theorem appendSingleMatrix_eq_fromCols (T : Fin r → Fin (N 2)) (s : Fin (N 0) → Fin (N 1)) :
    appendSingleMatrix h₁ (fun a i => A 1 i (T a)) s =
      (fromCols ((A 1).submatrix id T)
        ((1 : Matrix (Fin (N 1)) (Fin (N 1)) R).submatrix id s)).submatrix id
          (finSumFinEquiv.trans (finCongr h₁)).symm := by
  ext i j
  obtain ⟨a, rfl⟩ := (finSumFinEquiv.trans (finCongr h₁)).surjective j
  cases a <;> simp [appendSingleMatrix, Matrix.one_apply]

include h₁ in
/-- A non-zero maximal minor of `[A 1 | B]` is, up to sign, one that takes all columns of
`B`. -/
theorem exists_det_submatrix_eq_mul_det_selectColumns [IsDomain R] (hA : A 0 * A 1 = 0)
    (s : Fin (N 0) → Fin (N 1)) (hs : ((A 0).submatrix id s).det ≠ 0)
    (c : Fin (N 1) ↪ Fin (N 2 + N 0))
    (hc : ((presentationMatrix A B).submatrix id c).det ≠ 0) :
    ∃ (T : Fin r → Fin (N 2)) (ε : ℤˣ), ((presentationMatrix A B).submatrix id c).det =
      ((ε : ℤ) : R) * ((presentationMatrix A B).submatrix id (selectColumns h₁ T)).det := by
  classical
  set P := (presentationMatrix A B).submatrix id c with hP
  -- all the columns of `B` are selected
  have hall : ∀ k, Fin.natAdd (N 2) k ∈ Set.range c := by
    intro k
    by_contra hk
    let S : Matrix (Fin (N 0)) (Fin (N 1)) R :=
      Matrix.of fun k' j => if c j = Fin.natAdd (N 2) k' then 1 else 0
    have hS : A 0 * P = A 0 * B * S := by
      ext i j
      rw [Matrix.mul_assoc, mul_apply, mul_apply]
      have hcol : ∀ a, ((presentationMatrix A B) a (c j)) =
          Fin.append (A 1 a) (B a) (c j) := fun a => rfl
      simp only [hP, submatrix_apply, id_eq, hcol, mul_apply]
      obtain ⟨x, hx⟩ : ∃ x, c j = x := ⟨_, rfl⟩
      induction x using Fin.addCases with
      | left a =>
        have h0 : ∀ k', ¬ c j = Fin.natAdd (N 2) k' := fun k' h => by
          have := hx.symm.trans h
          simp [Fin.ext_iff] at this
          omega
        rw [hx] at h0
        simp only [hx, Fin.append_left, S, of_apply, h0, if_false, mul_zero,
          Finset.sum_const_zero]
        exact congrFun (congrFun hA i) a
      | right b =>
        simp [hx, S]
    have h1 : P.det • A 0 = A 0 * B * (S * P.adjugate) := by
      rw [← Matrix.mul_assoc, ← hS, Matrix.mul_assoc, mul_adjugate, Matrix.mul_smul,
        Matrix.mul_one]
    have h2 : P.det ^ N 0 * ((A 0).submatrix id s).det = 0 := by
      have h3 : P.det • (A 0).submatrix id s =
          A 0 * B * ((S * P.adjugate).submatrix id s) := by
        ext i j
        exact congrFun (congrFun h1 i) (s j)
      have h4 := congrArg Matrix.det h3
      rw [det_smul, Fintype.card_fin, det_mul] at h4
      rw [h4, det_eq_zero_of_row_eq_zero (A := (S * P.adjugate).submatrix id s) k fun j => ?_, mul_zero]
      simp only [submatrix_apply, id_eq, mul_apply]
      refine Finset.sum_eq_zero fun l _ => ?_
      have : ¬ c l = Fin.natAdd (N 2) k := fun h => hk ⟨l, h⟩
      simp [S, this]
    exact mul_ne_zero (pow_ne_zero _ hc) hs h2
  -- the columns of `A 1` that are selected
  set F : Finset (Fin (N 2)) := Finset.univ.filter fun a => Fin.castAdd (N 0) a ∈ Set.range c
  have himg : Finset.univ.image c =
      F.image (Fin.castAdd (N 0)) ∪ Finset.univ.image (Fin.natAdd (N 2)) := by
    ext x
    induction x using Fin.addCases with
    | left a =>
      simp only [F, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_filter, Set.mem_range]
      refine ⟨fun ⟨j, hj⟩ => Or.inl ⟨a, ⟨j, hj⟩, rfl⟩, ?_⟩
      rintro (⟨a', ⟨j, hj⟩, ha⟩ | ⟨k, hk⟩)
      · exact ⟨j, hj.trans ha⟩
      · exfalso
        simp [Fin.ext_iff] at hk
        omega
    | right b =>
      have := hall b
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union]
      exact iff_of_true this (Or.inr ⟨b, rfl⟩)
  have hcard : F.card = r := by
    have h := congrArg Finset.card himg
    rw [Finset.card_image_of_injective _ c.injective, Finset.card_union_of_disjoint,
      Finset.card_image_of_injective _ (Fin.castAdd_injective _ _),
      Finset.card_image_of_injective _ (Fin.natAdd_injective _ _), Finset.card_univ,
      Fintype.card_fin, Finset.card_univ, Fintype.card_fin] at h
    · omega
    · rw [Finset.disjoint_left]
      simp [Fin.ext_iff]
      omega
  let T : Fin r → Fin (N 2) := F.orderEmbOfFin hcard
  have hT : ∀ j, selectColumns h₁ T j ∈ Set.range c := by
    intro j
    unfold selectColumns
    generalize Fin.cast h₁.symm j = a
    induction a using Fin.addCases with
    | left a =>
      rw [Fin.append_left]
      exact (Finset.mem_filter.1 (F.orderEmbOfFin_mem hcard a)).2
    | right b =>
      rw [Fin.append_right]
      exact hall b
  choose σ hσ using hT
  have hinj : Function.Injective σ := fun i j h =>
    selectColumns_injective h₁ (F.orderEmbOfFin hcard).injective (by rw [← hσ i, ← hσ j, h])
  let e := Equiv.ofBijective σ (Finite.injective_iff_bijective.1 hinj)
  refine ⟨T, Equiv.Perm.sign e, ?_⟩
  have h1 : (presentationMatrix A B).submatrix id (selectColumns h₁ T) = P.submatrix id e := by
    ext i j
    simp only [hP, submatrix_apply, id_eq, e, Equiv.ofBijective_apply, hσ]
  rw [h1, det_permute', ← mul_assoc, ← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one,
    one_mul]

/-- **The torsion of a complex of length three and the order of its first homology.**  Over a
domain `R` inside a field, let the image of `A 0` be spanned by the columns of `A 0 * B`, a
matrix of determinant `π ≠ 0`, and let `π` divide all the determinants `det [A 2 , E_t]` and lie
in the ideal they generate.  Then `τ π² = Δ` for an order `Δ` of the first homology. -/
theorem exists_isOrder_acyclicTorsion_mul_sq_eq [IsDomain R] {K : Type u} [Field K] (ι : R →+* K)
    (hι : Function.Injective ι) (hA : ∀ i, A i * A (i + 1) = 0) (hN : ∀ i, 3 < i → N i = 0)
    (h₂ : N 3 + r = N 2) (π : R) (hπ : π ≠ 0) (hB : (A 0 * B).det = π)
    (Q : Matrix (Fin (N 0)) (Fin (N 1)) R) (hQ : A 0 * B * Q = A 0)
    (h0 : ∃ s : Fin (N 0) → Fin (N 1), ((A 0).submatrix id s).det ≠ 0)
    (h3 : π ∈ Ideal.span (Set.range fun t : Fin r → Fin (N 2) =>
      (appendSingleMatrix h₂ (fun a i => A 2 i a) t).det))
    (h3' : ∀ t : Fin r → Fin (N 2), π ∣ (appendSingleMatrix h₂ (fun a i => A 2 i a) t).det)
    {H : Type*} [AddCommGroup H] [Module R H]
    (q : LinearMap.ker (A 0).mulVecLin →ₗ[R] H) (hq : Function.Surjective q)
    (hker : ∀ z, q z = 0 ↔ (z : Fin (N 1) → R) ∈ LinearMap.range (A 1).mulVecLin)
    (h₁ : r + N 0 = N 1) :
    ∃ Δ : R, Module.IsOrderB R H Δ ∧
      acyclicTorsion (matrixComplex (fun i => (A i).map ι) (map_mul_map_eq_zero ι hA))
        (matrixBasis _ _ fun _ => Equiv.refl _) * ι π ^ 2 = ι Δ := by
  classical
  set τ := acyclicTorsion (matrixComplex (fun i => (A i).map ι) (map_mul_map_eq_zero ι hA))
    (matrixBasis _ _ fun _ => Equiv.refl _)
  set P := presentationMatrix A B
  let g : (Fin r → Fin (N 2)) → R := fun T => (P.submatrix id (selectColumns h₁ T)).det
  let m : (Fin r → Fin (N 2)) → R := fun T =>
    (appendSingleMatrix h₂ (fun a i => A 2 i a) T).det
  obtain ⟨s, hs⟩ := h0
  have hmapdet : ∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) R), (M.map ι).det = ι M.det := fun M =>
    (ι.map_det M).symm
  have hιπ : ι π ≠ 0 := fun h => hπ (hι (h.trans (map_zero ι).symm))
  have hms : (((A 0).map ι).submatrix id s).det = ι ((A 0).submatrix id s).det := by
    rw [submatrix_map, hmapdet]
  have hms0 : (((A 0).map ι).submatrix id s).det ≠ 0 := by
    rw [hms]
    exact fun h => hs (hι (h.trans (map_zero ι).symm))
  have hm : ∀ T, (appendSingleMatrix h₂ (fun a i => ((A 2).map ι) i a) T).det = ι (m T) :=
    fun T => by
      rw [← hmapdet, appendSingleMatrix_map]
      rfl
  obtain ⟨a, ha⟩ := (Ideal.mem_span_range_iff_exists_fun).1 h3
  obtain ⟨T₀, hT₀⟩ : ∃ T, m T ≠ 0 := by
    by_contra h
    refine hπ (ha.symm.trans (Finset.sum_eq_zero fun T _ => ?_))
    exact mul_eq_zero_of_right _ (not_not.1 fun hT => h ⟨T, hT⟩)
  -- the minors of the presentation matrix
  have hg : ∀ T, ι (g T) = ι π * τ * ι (m T) := by
    intro T
    have hthree := acyclicTorsion_matrixComplex_mul_det_mul_det (fun i => (A i).map ι)
      (map_mul_map_eq_zero ι hA) hN h₁ h₂
      (surjective_mulVec_of_det_submatrix_ne_zero _ s hms0)
      (injective_mulVec_of_det_appendSingleMatrix_ne_zero h₂ _ T₀
        (by rw [hm]; exact fun h => hT₀ (hι (h.trans (map_zero ι).symm)))) s T
    rw [hm, hms] at hthree
    have hex := det_mul_det_fromCols_eq (finSumFinEquiv.trans (finCongr h₁))
      (((A 1).map ι).submatrix id T) (B.map ι)
      ((1 : Matrix (Fin (N 1)) (Fin (N 1)) K).submatrix id s) ((A 0).map ι) (by
        rw [← submatrix_id_id ((A 0).map ι), ← submatrix_mul _ _ _ _ _ Function.bijective_id,
          map_mul_map_eq_zero ι hA 0]
        rfl)
    rw [← appendSingleMatrix_eq_fromCols (fun i => (A i).map ι) h₁ T s,
      ← presentationMatrix_submatrix_selectColumns (fun i => (A i).map ι) (B.map ι) h₁ T,
      Matrix.map_mul.symm, hmapdet, hB] at hex
    have hE : (A 0).map ι * (1 : Matrix (Fin (N 1)) (Fin (N 1)) K).submatrix id s =
        ((A 0).map ι).submatrix id s := by
      rw [← submatrix_id_id ((A 0).map ι), ← submatrix_mul _ _ _ _ _ Function.bijective_id,
        Matrix.mul_one]
      simp
    have hP : (presentationMatrix (fun i => (A i).map ι) (B.map ι)).submatrix id
        (selectColumns h₁ T) = (P.submatrix id (selectColumns h₁ T)).map ι := by
      ext i j
      simp only [submatrix_apply, map_apply, id_eq, P]
      generalize selectColumns h₁ T j = x
      induction x using Fin.addCases <;> simp [presentationMatrix]
    rw [hE, hms, hP, hmapdet, ← hthree] at hex
    exact mul_left_cancel₀ (hms ▸ hms0) (hex.trans (by ring))
  refine ⟨∑ T, a T * g T, ?_, ?_⟩
  · rw [Module.isOrder_iff_of_isPresentationMatrix P
      (isPresentationMatrix_presentationMatrix A B (hA 0)
        (fun x y h => sub_eq_zero.1 (eq_zero_of_mulVec_eq_zero (hB.symm ▸ hπ)
          (by rw [mulVec_sub, h, sub_self]))) Q hQ q hq hker)]
    refine ⟨fun c => ?_, fun e he => Finset.dvd_sum fun T _ => dvd_mul_of_dvd_right ?_ _⟩
    · by_cases hc : (P.submatrix id c).det = 0
      · rw [hc]
        exact dvd_zero _
      obtain ⟨T, ε, hε⟩ :=
        exists_det_submatrix_eq_mul_det_selectColumns A B h₁ (hA 0) s hs c hc
      rw [hε]
      refine dvd_mul_of_dvd_right ?_ _
      obtain ⟨k, hk⟩ := h3' T
      refine ⟨k, hι ?_⟩
      change ι (g T) = _
      rw [hg, show m T = π * k from hk, map_mul, map_mul, map_sum]
      calc ι π * τ * (ι π * ι k) = (ι π * τ * ι π) * ι k := by ring
        _ = (ι π * τ * ι (∑ T, a T * m T)) * ι k := by rw [show ∑ T, a T * m T = π from ha]
        _ = _ := by
          rw [map_sum, Finset.mul_sum]
          exact congrArg (· * _) (Finset.sum_congr rfl fun T _ => by
            rw [map_mul, map_mul, hg]; ring)
    · by_cases hT : Function.Injective T
      · exact he ⟨_, selectColumns_injective h₁ hT⟩
      · obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.1 hT
        rw [show g T = 0 from det_zero_of_column_eq
          (i := Fin.cast h₁ (Fin.castAdd (N 0) i)) (j := Fin.cast h₁ (Fin.castAdd (N 0) j))
          (by simpa [Fin.ext_iff] using Fin.val_ne_of_ne hne) (fun k => by
            simp [selectColumns, hij])]
        exact dvd_zero e
  · rw [map_sum]
    calc τ * ι π ^ 2 = ι π * τ * ι (∑ T, a T * m T) := by
          rw [show ∑ T, a T * m T = π from ha]; ring
      _ = _ := by
        rw [map_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun T _ => by rw [map_mul, map_mul, hg]; ring

end Torsion
