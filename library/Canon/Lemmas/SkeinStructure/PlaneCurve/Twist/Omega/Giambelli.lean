/-
The determinant of hooks is a Schur function.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.GoodPair
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Omega.HookShift
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# The formula of Giambelli

Let the diagonal of `μ` have `d` cells.  The matrix of Jacobi and Trudi times the unitriangular
matrix of the signed elementary functions has the hooks in the first `d` rows and unit vectors in
the others, at the places which are no leg lengths.  So `s_μ` is the determinant of the hooks with
`rowLen i - i` cells of content at least zero and `colLen i - i - 1` below, up to the sign of the
cells below the diagonal.

## Main results

* `SkeinStructure.PlaneCurve.exists_diagonal_length`.
* `SkeinStructure.PlaneCurve.hookDet_eq_schur`: the formula of Giambelli.
-/

open Finset
open SymmetricFunction (complete schur)

noncomputable section

namespace SkeinStructure.PlaneCurve

variable {μ : YoungDiagram} {d : ℕ}

/-- The cells of the diagonal are the first ones. -/
theorem exists_diagonal_length (μ : YoungDiagram) : ∃ d, ∀ i, (i, i) ∈ μ ↔ i < d := by
  have hex : ∃ i, (i, i) ∉ μ := ⟨μ.rowLen 0, fun h => by
    have h0 := YoungDiagram.mem_iff_lt_rowLen.1 (μ.up_left_mem (Nat.zero_le _) le_rfl h)
    omega⟩
  refine ⟨Nat.find hex, fun i => ⟨fun hi => ?_, fun hi => not_not.1 (Nat.find_min hex hi)⟩⟩
  by_contra hle
  exact Nat.find_spec hex (μ.up_left_mem (not_lt.1 hle) (not_lt.1 hle) hi)

variable (hd : ∀ i, (i, i) ∈ μ ↔ i < d)
include hd

/-- A row through the diagonal reaches it. -/
theorem lt_rowLen_of_lt {i : ℕ} (hi : i < d) : i < μ.rowLen i :=
  YoungDiagram.mem_iff_lt_rowLen.1 ((hd i).2 hi)

/-- A column through the diagonal reaches it. -/
theorem lt_colLen_of_lt {i : ℕ} (hi : i < d) : i < μ.colLen i :=
  YoungDiagram.mem_iff_lt_colLen.1 ((hd i).2 hi)

/-- A row below the diagonal does not reach it. -/
theorem rowLen_le_of_le {i : ℕ} (hi : d ≤ i) : μ.rowLen i ≤ i := by
  by_contra h
  have := (hd i).1 (YoungDiagram.mem_iff_lt_rowLen.2 (not_le.1 h))
  omega

/-- The upper parts of the hooks decrease. -/
theorem strictAnti_rowLen_sub : StrictAnti fun i : Fin d => μ.rowLen i - (i : ℕ) := by
  intro i j hij
  have h : (i : ℕ) < j := hij
  have := μ.rowLen_anti _ _ h.le
  have := lt_rowLen_of_lt hd j.isLt
  simp only
  omega

/-- The lower parts of the hooks decrease. -/
theorem strictAnti_colLen_sub : StrictAnti fun i : Fin d => μ.colLen i - (i : ℕ) - 1 := by
  intro i j hij
  have h : (i : ℕ) < j := hij
  have := μ.colLen_anti _ _ h.le
  have := lt_colLen_of_lt hd j.isLt
  simp only
  omega

/-- The cells below the diagonal, column by column. -/
theorem schurSign_eq_prod :
    schurSign μ = ∏ i : Fin d, (-1) ^ (μ.colLen i - (i : ℕ) - 1) := by
  rw [prod_pow_eq_pow_sum, schurSign]
  congr 1
  have hs : (μ.cells.filter fun p => p.2 < p.1) =
      (univ : Finset (Fin d)).biUnion fun i =>
        (Ico ((i : ℕ) + 1) (μ.colLen i)).map
          ⟨fun r => (r, (i : ℕ)), fun a b h => by simpa using h⟩ := by
    ext ⟨r, c⟩
    simp only [mem_filter, YoungDiagram.mem_cells, mem_biUnion, mem_univ, true_and, mem_map,
      mem_Ico]
    refine ⟨fun ⟨h, hlt⟩ => ?_, ?_⟩
    · have hc : c < d := (hd c).1 (μ.up_left_mem hlt.le le_rfl h)
      exact ⟨⟨c, hc⟩, r, ⟨hlt, YoungDiagram.mem_iff_lt_colLen.1 h⟩, rfl⟩
    · rintro ⟨i, a, ⟨h1, h2⟩, h⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact ⟨YoungDiagram.mem_iff_lt_colLen.2 h2, h1⟩
  rw [hs, card_biUnion fun i _ j _ hij => ?_]
  · exact sum_congr rfl fun i _ => by rw [card_map, Nat.card_Ico]; omega
  · simp only [Function.onFun, disjoint_left, mem_map]
    rintro _ ⟨a, -, rfl⟩ ⟨b, -, h⟩
    exact hij (Fin.ext (Prod.mk.inj h).2.symm)

omit hd in
/-- A row of the matrix of Jacobi and Trudi against a signed column of elementary functions. -/
theorem sum_complete_mul_signed (N : ℕ) (m : ℤ) (k : Fin N) :
    ∑ j : Fin N, complete ℤ (m + (j : ℕ)) *
        (if j ≤ k then (-1) ^ ((k : ℕ) - j) * elementary ((k : ℕ) - j) else 0) =
      ∑ l ∈ range ((k : ℕ) + 1),
        (-1) ^ l * elementary l * complete ℤ (m + ((k : ℕ) - l : ℕ)) := by
  simp only [mul_ite, mul_zero, Fin.le_def]
  rw [Fin.sum_univ_eq_sum_range (fun j => if j ≤ (k : ℕ) then complete ℤ (m + (j : ℕ)) *
      ((-1) ^ ((k : ℕ) - j) * elementary ((k : ℕ) - j)) else 0), ← sum_filter,
    ← sum_range_reflect (fun l => (-1) ^ l * elementary l * complete ℤ (m + ((k : ℕ) - l : ℕ)))]
  have hr : (range N).filter (fun j => j ≤ (k : ℕ)) = range ((k : ℕ) + 1) := by
    ext j
    have := k.isLt
    simp only [mem_filter, mem_range]
    omega
  rw [hr]
  refine sum_congr rfl fun j hj => ?_
  have := mem_range.1 hj
  rw [show (k : ℕ) + 1 - 1 - j = k - j by omega, show (k : ℕ) - (k - j) = j by omega]
  ring

/-- **The formula of Giambelli.** -/
theorem hookDet_eq_schur :
    hookDet (fun i : Fin d => μ.rowLen i - (i : ℕ)) (fun i => μ.colLen i - (i : ℕ) - 1) =
      schurSign μ • schur ℤ μ := by
  classical
  have hdN : d ≤ μ.colLen 0 := by
    cases d with
    | zero => exact Nat.zero_le _
    | succ e =>
      exact (lt_colLen_of_lt hd e.lt_succ_self).trans_le (μ.colLen_anti _ _ (Nat.zero_le _))
  let N := μ.colLen 0
  let place : Fin N → Fin N := fun i =>
    if h : (i : ℕ) < d then ⟨μ.colLen i - (i : ℕ) - 1, by
      have := lt_colLen_of_lt hd h
      have := μ.colLen_anti _ _ (Nat.zero_le (i : ℕ))
      omega⟩
    else ⟨(i : ℕ) - μ.rowLen i, by omega⟩
  have hupper : ∀ i : Fin N, (i : ℕ) < d → (place i : ℕ) = μ.colLen i - (i : ℕ) - 1 :=
    fun i h => by simp [place, h]
  have hlower : ∀ i : Fin N, ¬ (i : ℕ) < d → (place i : ℕ) = (i : ℕ) - μ.rowLen i :=
    fun i h => by simp [place, h]
  have hcross : ∀ j i : ℕ, j < d → d ≤ i → μ.colLen j - j - 1 ≠ i - μ.rowLen i := by
    intro j i hj hi heq
    have h1 := lt_colLen_of_lt hd hj
    have h2 := rowLen_le_of_le hd hi
    by_cases hc : i < μ.colLen j
    · have := YoungDiagram.mem_iff_lt_rowLen.1 (YoungDiagram.mem_iff_lt_colLen.2 hc)
      omega
    · have : μ.rowLen i ≤ j := by
        by_contra h
        exact hc (YoungDiagram.mem_iff_lt_colLen.1
          (YoungDiagram.mem_iff_lt_rowLen.2 (not_le.1 h)))
      omega
  have hlt : ∀ i k : Fin N, i < k →
      (place i < place k ↔ ¬ (i : ℕ) < d ∨ ((¬ (k : ℕ) < d) ∧ place i < place k)) := by
    intro i k hik
    have hik' : (i : ℕ) < k := hik
    by_cases hi : (i : ℕ) < d
    · by_cases hk : (k : ℕ) < d
      · refine iff_of_false ?_ (by simp [hi, hk])
        rw [Fin.lt_def, hupper i hi, hupper k hk]
        have := strictAnti_colLen_sub hd (show (⟨i, hi⟩ : Fin d) < ⟨k, hk⟩ from hik')
        simp only at this
        omega
      · simp [hi, hk]
    · refine iff_of_true ?_ (Or.inl hi)
      rw [Fin.lt_def, hlower i hi, hlower k (by omega)]
      have := rowLen_le_of_le hd (not_lt.1 hi)
      have := μ.rowLen_anti _ _ hik'.le
      omega
  have hinj : Function.Injective place := by
    intro i k h
    by_contra hne
    have hv : (place i : ℕ) = place k := congrArg Fin.val h
    by_cases hi : (i : ℕ) < d <;> by_cases hk : (k : ℕ) < d
    · rw [hupper i hi, hupper k hk] at hv
      exact hne (Fin.ext (congrArg (fun x : Fin d => (x : ℕ))
        ((strictAnti_colLen_sub hd).injective
          (show μ.colLen (⟨i, hi⟩ : Fin d) - _ - 1 = μ.colLen (⟨k, hk⟩ : Fin d) - _ - 1 from hv))))
    · rw [hupper i hi, hlower k hk] at hv
      exact hcross _ _ hi (not_lt.1 hk) hv
    · rw [hlower i hi, hupper k hk] at hv
      exact hcross _ _ hk (not_lt.1 hi) hv.symm
    · rcases lt_or_gt_of_ne hne with hik | hki
      · exact ((hlt i k hik).2 (Or.inl hi)).ne h
      · exact ((hlt k i hki).2 (Or.inl hk)).ne h.symm
  let σ : Equiv.Perm (Fin N) := Equiv.ofBijective place (Finite.injective_iff_bijective.1 hinj)
  have hsign : ((Equiv.Perm.sign σ : ℤˣ) : ℤ) = schurSign μ := by
    rw [schurSign_eq_prod hd, σ.sign_eq_prod_prod_Ioi, Units.coe_prod]
    have hstep : ∀ i : Fin N, ((∏ j ∈ Ioi i, if σ i < σ j then (1 : ℤˣ) else -1 : ℤˣ) : ℤ) =
        if (i : ℕ) < d then (-1) ^ (place i : ℕ) else 1 := by
      intro i
      rw [prod_ite, prod_const_one, one_mul, prod_const]
      split_ifs with hi
      · have hc : ((Ioi i).filter fun j => ¬ σ i < σ j) = univ.filter fun j => σ j < σ i := by
          ext j
          simp only [mem_filter, mem_Ioi, mem_univ, true_and, σ, Equiv.ofBijective_apply]
          refine ⟨fun h => lt_of_le_of_ne (not_lt.1 h.2) fun e => h.1.ne' (hinj e),
            fun h => ⟨?_, h.le.not_gt⟩⟩
          rcases lt_trichotomy i j with hij | rfl | hji
          · exact hij
          · exact absurd h (lt_irrefl _)
          · have hj : (j : ℕ) < d := lt_trans (Fin.lt_def.1 hji) hi
            have := (hlt j i hji).1 h
            simp [hj, hi] at this
        rw [hc, ← card_map σ.toEmbedding,
          show (univ.filter fun j => σ j < σ i).map σ.toEmbedding = Iio (σ i) by
            ext x; simp [Finset.mem_map_equiv], Fin.card_Iio]
        simp [σ]
      · have hc : ((Ioi i).filter fun j => ¬ σ i < σ j) = ∅ :=
          filter_eq_empty_iff.2 fun j hj h => h ((hlt i j (mem_Ioi.1 hj)).2 (Or.inl hi))
        rw [hc, card_empty, pow_zero, Units.val_one]
    rw [prod_congr rfl fun i _ => hstep i, prod_ite, prod_const_one, mul_one]
    have hm : (univ.filter fun i : Fin N => (i : ℕ) < d) = univ.map (Fin.castLEEmb hdN) := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_map]
      exact ⟨fun h => ⟨⟨i, h⟩, rfl⟩, fun ⟨j, hj⟩ => hj ▸ j.isLt⟩
    rw [hm, prod_map]
    exact prod_congr rfl fun j _ => by rw [hupper _ j.isLt]; rfl
  let E : Matrix (Fin N) (Fin N) (MvPolynomial ℕ ℤ) := Matrix.of fun j k =>
    if j ≤ k then (-1) ^ ((k : ℕ) - j) * elementary ((k : ℕ) - j) else 0
  have hE : E.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular fun i j (hij : id j < id i) => by
      simp [E, not_le.2 (show j < i from hij)]]
    exact prod_eq_one fun i _ => by simp [E]
  let R : Matrix (Fin N) (Fin N) (MvPolynomial ℕ ℤ) := Matrix.of fun i k =>
    if (i : ℕ) < d then hookValue (μ.rowLen i - (i : ℕ)) k else if k = place i then 1 else 0
  have hJT : (Matrix.of fun i j : Fin N =>
      complete ℤ ((μ.rowLen i : ℤ) - (i : ℕ) + (j : ℕ))) * E = R := by
    ext1 i k
    simp only [Matrix.mul_apply, Matrix.of_apply, E, R, sum_complete_mul_signed]
    split_ifs with hi hk
    · refine sum_congr rfl fun l hl => ?_
      have := mem_range.1 hl
      have := lt_rowLen_of_lt hd hi
      congr 2
      omega
    all_goals
      have hle := rowLen_le_of_le hd (not_lt.1 hi)
      have hp := hlower i hi
    · have := congrArg Fin.val hk
      rw [sum_eq_single 0]
      · simp [show (μ.rowLen i : ℤ) - (i : ℕ) + ((k : ℕ) : ℕ) = 0 by omega]
      · intro l hl hl0
        have := mem_range.1 hl
        rw [complete, if_pos (by omega), mul_zero]
      · simp
    · have hne : (k : ℕ) ≠ (i : ℕ) - μ.rowLen i := fun e => hk (Fin.ext (e.trans hp.symm))
      rcases Nat.lt_or_ge (k : ℕ) ((i : ℕ) - μ.rowLen i) with hlt' | hge
      · refine sum_eq_zero fun l hl => ?_
        rw [complete, if_pos (by omega), mul_zero]
      · obtain ⟨p, hp'⟩ : ∃ p, (k : ℕ) = ((i : ℕ) - μ.rowLen i) + p :=
          ⟨_, (Nat.add_sub_cancel' hge).symm⟩
        have h0 := hookValue_zero p
        rw [if_neg (by omega), hookValue] at h0
        rw [← h0, ← sum_subset (range_subset_range.2 (show p + 1 ≤ (k : ℕ) + 1 by omega))
          fun l hl hl' => by
            simp only [mem_range] at hl hl'
            rw [complete, if_pos (by omega), mul_zero]]
        refine sum_congr rfl fun l hl => ?_
        have := mem_range.1 hl
        congr 2
        omega
  have hdet : schur ℤ μ = R.det := by
    rw [← hJT, Matrix.det_mul, hE, mul_one]
    rfl
  obtain ⟨e, he⟩ : ∃ e, N = d + e := Nat.exists_eq_add_of_le hdN
  let eq' : Fin d ⊕ Fin e ≃ Fin N := finSumFinEquiv.trans (finCongr he.symm)
  have hval : ∀ j : Fin d, (σ (eq' (Sum.inl j)) : ℕ) = μ.colLen j - (j : ℕ) - 1 := fun j =>
    hupper _ j.isLt
  have hblock : (R.submatrix id σ).submatrix eq' eq' = Matrix.fromBlocks
      (Matrix.of fun i j : Fin d => hookValue (μ.rowLen i - (i : ℕ)) (μ.colLen j - (j : ℕ) - 1))
      (Matrix.of fun (i : Fin d) (j : Fin e) =>
        hookValue (μ.rowLen i - (i : ℕ)) (σ (eq' (Sum.inr j)))) 0 1 := by
    ext1 i j
    rcases i with i | i
    · have hi : (eq' (Sum.inl i) : ℕ) < d := i.isLt
      rcases j with j | j <;> simp [R, hval, show (eq' (Sum.inl i) : ℕ) = i from rfl]
    · have hi : ¬ (eq' (Sum.inr i) : ℕ) < d := by simp [eq']
      have hR : ∀ k, R (eq' (Sum.inr i)) (σ k) = if k = eq' (Sum.inr i) then 1 else 0 := fun k => by
        simp [R, hi, σ, hinj.eq_iff]
      rcases j with j | j
      · simp [hR, eq'.injective.eq_iff]
      · simp [hR, eq'.injective.eq_iff, Matrix.one_apply, eq_comm]
  have h := Matrix.det_submatrix_equiv_self eq' (R.submatrix id σ)
  rw [hblock, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one, Matrix.det_permute',
    hsign, ← hdet] at h
  rw [zsmul_eq_mul]
  exact h

end SkeinStructure.PlaneCurve

end
