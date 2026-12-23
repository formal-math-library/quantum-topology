/-
The product of a Schur function with `h₁`.
-/
import Canon.Lemmas.SymmetricFunction.SchurBasis
import Canon.Lemmas.Young.AlcoveResidues
import Canon.Lemmas.Young.Covers

/-!
# The rule of Pieri for one cell

## Main results

* `SkeinStructure.complete_one_mul_schur`: `h₁ s_μ` is the sum of `s_ν` over the diagrams `ν`
  with one cell more than `μ`.
-/

namespace SkeinStructure

open SymmetricFunction MvPolynomial Finset

variable (R : Type*) [CommRing R]

/-- The product of `h₁` and the Schur function of `μ` is the sum of the Schur functions of the
diagrams with one cell more that contain `μ`. -/
theorem complete_one_mul_schur (μ : YoungDiagram) :
    complete R 1 * schur R μ = ∑ ν ∈ μ.upperCovers, schur R ν := by
  classical
  set h : ℕ → MvPolynomial ℕ R := fun k => complete R (k : ℤ) with hh
  set N := μ.colLen 0 with hN
  have h0 : h 0 = 1 := by simp [hh, complete]
  have hX : ∀ j, (RingHom.id (MvPolynomial ℕ R)) (X j) = h (j + 1) := fun j => by
    simp only [hh, complete]
    rw [if_neg (by omega), if_neg (by omega)]
    simp
  set a : Fin (N + 1) → ℕ := fun i => μ.rowLen i with ha
  have hzero : ∀ i, N ≤ i → μ.rowLen i = 0 := fun i hi => by
    by_contra hc
    have hm : (i, 0) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.2 (Nat.pos_of_ne_zero hc)
    exact absurd (YoungDiagram.mem_iff_lt_colLen.1 hm) (not_lt.2 hi)
  have hlast : a (Fin.last N) = 0 := hzero N le_rfl
  have hmono : Antitone a := fun i j hij => μ.rowLen_anti _ _ hij
  rw [show schur R μ = JacobiTrudi.jtDet h fun i : Fin N => a i.castSucc from
      JacobiTrudi.map_schur (RingHom.id _) h0 hX μ le_rfl,
    show complete R 1 = h 1 from rfl, JacobiTrudi.mul_jtDet_eq_sum_strip h a hmono hlast]
  -- a cover of `μ` adds `1` to one term of `a`
  have key : ∀ ν ∈ μ.upperCovers, ∃ i : Fin (N + 1), ∀ j : ℕ,
      ν.rowLen j = μ.rowLen j + if j = (i : ℕ) then 1 else 0 := by
    intro ν hν
    obtain ⟨hle, hcard⟩ := YoungDiagram.mem_upperCovers.1 hν
    obtain ⟨x, hx, hins, h1, h2⟩ := YoungDiagram.exists_cell_of_le_of_card hle hcard
    have hadd : μ.IsAddable x := ⟨hx, h1, h2⟩
    have hxN : x.1 ≤ N := by
      by_contra hc
      have h3 := hadd.rowLen_lt (by omega)
      rw [hzero (x.1 - 1) (by omega)] at h3
      omega
    refine ⟨⟨x.1, by omega⟩, fun j => ?_⟩
    rw [YoungDiagram.rowLen_of_cells_eq_insert hadd hins]
    split_ifs <;> rfl
  have hval : ∀ ν ∈ μ.upperCovers, schur R ν =
      JacobiTrudi.jtDet h (a + fun i : Fin (N + 1) => ν.rowLen i - μ.rowLen i) := by
    intro ν hν
    obtain ⟨i, hi⟩ := key ν hν
    have hcol : ν.colLen 0 ≤ N + 1 := by
      by_contra hc
      have hm := YoungDiagram.mem_iff_lt_rowLen.1
        (YoungDiagram.mem_iff_lt_colLen.2 (not_le.1 hc) : (N + 1, 0) ∈ ν)
      rw [hi, hzero (N + 1) (by omega), if_neg (by omega)] at hm
      exact absurd hm (lt_irrefl 0)
    refine (JacobiTrudi.map_schur (RingHom.id _) h0 hX ν hcol).trans (congrArg _ ?_)
    funext j
    simp only [Pi.add_apply, ha, hi]
    omega
  symm
  refine sum_bij (fun ν _ => fun i : Fin (N + 1) => ν.rowLen i - μ.rowLen i)
    (fun ν hν => ?_) (fun ν hν ν' hν' he => ?_) (fun d hd => ?_) hval
  · obtain ⟨i, hi⟩ := key ν hν
    refine mem_filter.2 ⟨mem_piAntidiag.2 ⟨?_, fun j _ => mem_univ j⟩, fun j => ?_⟩
    · simp [hi, Fin.val_inj]
    · have h1 := μ.rowLen_anti (j : ℕ) (j + 1) (Nat.le_succ _)
      have h2 := ν.rowLen_anti (j : ℕ) (j + 1) (Nat.le_succ _)
      have h3 := hi (j : ℕ)
      have h4 := hi ((j : ℕ) + 1)
      simp only [ha, Fin.val_succ, Fin.val_castSucc]
      split_ifs at h3 h4 <;> omega
  · obtain ⟨i, hi⟩ := key ν hν
    obtain ⟨i', hi'⟩ := key ν' hν'
    have hii : i = i' := by
      have h1 : ν.rowLen i - μ.rowLen i = ν'.rowLen i - μ.rowLen i := congrFun he i
      rw [hi, hi', if_pos rfl] at h1
      refine Fin.ext ?_
      split_ifs at h1 with h2 <;> omega
    subst hii
    refine YoungDiagram.ext (Finset.ext fun c => ?_)
    rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells,
      show c = (c.1, c.2) from rfl, YoungDiagram.mem_iff_lt_rowLen,
      YoungDiagram.mem_iff_lt_rowLen, hi, hi']
  · obtain ⟨hd1, hd2⟩ := mem_filter.1 hd
    have hsum : ∑ i, d i = 1 := (mem_piAntidiag.1 hd1).1
    obtain ⟨i, hi, huniq⟩ : ∃ i, d i = 1 ∧ ∀ j, j ≠ i → d j = 0 := by
      obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero (by omega : ∑ i, d i ≠ 0)
      rw [← add_sum_erase _ _ (mem_univ i)] at hsum
      exact ⟨i, by omega, fun j hj => sum_eq_zero_iff.1 (by omega : ∑ k ∈ univ.erase i, d k = 0) j
        (mem_erase.2 ⟨hj, mem_univ j⟩)⟩
    have hadd : μ.IsAddable ((i : ℕ), μ.rowLen i) := by
      refine ⟨fun hm => lt_irrefl _ (YoungDiagram.mem_iff_lt_rowLen.1 hm), ?_, ?_⟩
      · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
        · exact Or.inl rfl
        · right
          have := hd2 j
          rw [hi] at this
          rw [YoungDiagram.mem_iff_lt_rowLen]
          simp only [ha, Fin.val_castSucc, Fin.val_succ, Nat.add_sub_cancel] at this ⊢
          omega
      · rcases Nat.eq_zero_or_pos (μ.rowLen i) with h' | h'
        · exact Or.inl h'
        · exact Or.inr (YoungDiagram.mem_iff_lt_rowLen.2 (Nat.sub_lt h' Nat.one_pos))
    set ν := μ.insertCell ((i : ℕ), μ.rowLen i) hadd.2.1 hadd.2.2 with hν
    have hins : ν.cells = insert ((i : ℕ), μ.rowLen i) μ.cells := rfl
    refine ⟨ν, YoungDiagram.mem_upperCovers.2 ⟨?_, ?_⟩, ?_⟩
    · exact YoungDiagram.cells_subset_iff.1 (hins ▸ subset_insert _ _)
    · exact card_insert_of_notMem fun hm => hadd.1 ((YoungDiagram.mem_cells _).1 hm)
    · funext j
      rw [YoungDiagram.rowLen_of_cells_eq_insert hadd hins]
      rcases eq_or_ne j i with rfl | hj
      · rw [if_pos rfl, hi]
        omega
      · rw [if_neg fun e => hj (Fin.ext e), huniq j hj]
        omega

end SkeinStructure
