/-
Eigenvalues of an operator which a twist carries to a commutator.
-/
import Canon.Combinatorics.Young.ContentSum
import Canon.Lemmas.Young.Covers
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Eigenvalues forced by a twist

Let `A` add one cell to vectors `e μ` indexed by diagrams, let the twist `T` multiply `e μ` by
`u ^ |μ| q ^ c(μ)`, `c(μ)` the content sum, and let `B` commute with `T`.  If `[A, B] = d C` with
`C` the conjugate of `A` by `T` and `e ∅` is an eigenvector of `B`, then all `e μ` are: the
commutator at `μ` is a relation between eigenvectors of `T` for the covers of `μ`, whose
eigenvalues differ as the contents of addable cells do.

## Main results

* `SkeinStructure.Meridian.content_eq_iff_of_upperCovers`: covers of a diagram are told apart by
  their content sums.
* `SkeinStructure.Meridian.apply_eq_smul_of_twist`: the eigenvalues of `B`.
-/

noncomputable section

namespace SkeinStructure.Meridian

open YoungDiagram

/-- Two diagrams covering the same one are equal when their content sums are. -/
theorem content_eq_iff_of_upperCovers {μ ν ν' : YoungDiagram} (h : ν ∈ μ.upperCovers)
    (h' : ν' ∈ μ.upperCovers) : ν.contentSum = ν'.contentSum ↔ ν = ν' := by
  refine ⟨fun heq => ?_, fun heq => by rw [heq]⟩
  obtain ⟨hle, hc⟩ := mem_upperCovers.1 h
  obtain ⟨hle', hc'⟩ := mem_upperCovers.1 h'
  obtain ⟨a, ha, hins, -, -⟩ := exists_cell_of_le_of_card hle hc
  obtain ⟨b, hb, hins', -, -⟩ := exists_cell_of_le_of_card hle' hc'
  have key : ∀ {ν : YoungDiagram} {a b : ℕ × ℕ}, ν.cells = insert b μ.cells → a ∉ μ →
      a.1 ≤ b.1 → a.2 ≤ b.2 → a = b := fun {ν a b} hν ha h1 h2 => by
    have hm := ν.isLowerSet (show a ≤ b from ⟨h1, h2⟩) (by simp [hν])
    simpa [hν, ha] using hm
  rw [contentSum, contentSum, hins, hins', Finset.sum_insert (by simpa using ha),
    Finset.sum_insert (by simpa using hb), add_left_inj] at heq
  have hab : a = b := by
    rcases le_total a.1 b.1 with h1 | h1
    · exact key hins' ha h1 (by omega)
    · exact (key hins hb h1 (by omega)).symm
  exact YoungDiagram.ext (by rw [hins, hins', hab])

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {T A B C : Module.End K V}
  {e : YoungDiagram → V} {d α : K} {u q : Kˣ}

/-- An operator which commutes with the twist and whose bracket with the operator adding a cell
is `d` times the twisted one multiplies `e μ` by `α - d u ∑ q ^ content`. -/
theorem apply_eq_smul_of_twist (hq : ∀ n : ℤ, n ≠ 0 → q ^ n ≠ 1)
    (hbr : A * B - B * A = d • C) (hTB : T * B = B * T) (hTA : T * A = C * T)
    (hT : ∀ μ : YoungDiagram, T (e μ) = ((u ^ μ.card * q ^ μ.contentSum : Kˣ) : K) • e μ)
    (hA : ∀ μ : YoungDiagram, A (e μ) = ∑ ν ∈ μ.upperCovers, e ν)
    (hbot : B (e ⊥) = α • e ⊥) (μ : YoungDiagram) :
    B (e μ) = (α + -(d * u) * ∑ a ∈ μ.cells, ((q ^ ((a.2 : ℤ) - a.1) : Kˣ) : K)) • e μ := by
  classical
  induction hn : μ.card generalizing μ with
  | zero => rw [eq_bot_of_card_eq_zero hn, hbot, cells_bot, Finset.sum_empty, mul_zero, add_zero]
  | succ n ih =>
    obtain ⟨c, hc, hmax⟩ := μ.cells.exists_maximal (Finset.card_pos.1 (by
      have : μ.cells.card = n + 1 := hn
      omega))
    have hout : ∀ b, c ≤ b → b ≠ c → b ∉ μ := fun b h1 h2 hm =>
      h2 (le_antisymm (hmax ((mem_cells _).2 hm) h1) h1)
    set l := μ.eraseCell c (hout _ ⟨Nat.le_succ _, le_rfl⟩ (by simp [Prod.ext_iff]))
      (hout _ ⟨le_rfl, Nat.le_succ _⟩ (by simp [Prod.ext_iff])) with hl
    have hlc : l.card = n := by
      have h1 : l.cells = μ.cells.erase c := rfl
      have h2 : μ.cells.card = n + 1 := hn
      show l.cells.card = n
      rw [h1, Finset.card_erase_of_mem hc, h2, Nat.add_sub_cancel]
    have hcov : μ ∈ l.upperCovers :=
      mem_upperCovers.2 ⟨cells_subset_iff.1 (Finset.erase_subset _ _), by omega⟩
    set f : YoungDiagram → K := fun ν => ((u ^ ν.card * q ^ ν.contentSum : Kˣ) : K)
    set k : YoungDiagram → K := fun ν =>
      α + -(d * u) * ∑ a ∈ ν.cells, ((q ^ ((a.2 : ℤ) - a.1) : Kˣ) : K)
    have hk : ∀ ν ∈ l.upperCovers, k ν = k l - d * (f ν / f l) := fun ν hν => by
      obtain ⟨hle, hcard⟩ := mem_upperCovers.1 hν
      obtain ⟨a, ha, hins, -, -⟩ := exists_cell_of_le_of_card hle hcard
      have ha' : a ∉ l.cells := by simpa using ha
      have hf : f ν / f l = u * ((q ^ ((a.2 : ℤ) - a.1) : Kˣ) : K) := by
        rw [div_eq_iff (Units.ne_zero _)]
        simp only [f, ← Units.val_mul]
        rw [hcard, contentSum, hins, Finset.sum_insert ha', zpow_add, pow_succ', mul_mul_mul_comm]
        rfl
      simp only [k]
      rw [hins, Finset.sum_insert ha', hf]
      ring
    have hC : C (e l) = ∑ ν ∈ l.upperCovers, (f ν / f l) • e ν := by
      have h := LinearMap.congr_fun hTA (e l)
      simp only [Module.End.mul_apply, hA, map_sum, hT, map_smul] at h
      calc C (e l) = (f l)⁻¹ • f l • C (e l) := by
            rw [inv_smul_smul₀ (Units.ne_zero _)]
        _ = (f l)⁻¹ • ∑ ν ∈ l.upperCovers, f ν • e ν := congrArg _ h.symm
        _ = _ := by simp only [Finset.smul_sum, smul_smul, inv_mul_eq_div]
    have hsum : ∑ ν ∈ l.upperCovers, (B (e ν) - k ν • e ν) = 0 := by
      have h := LinearMap.congr_fun hbr (e l)
      simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply, hC, ih l hlc,
        map_smul, hA, map_sum, Finset.smul_sum, smul_smul] at h
      rw [Finset.sum_congr rfl fun ν hν => by rw [hk ν hν, sub_smul]]
      simp only [Finset.sum_sub_distrib, ← h]
      abel
    have hmem : ∀ ν, B (e ν) - k ν • e ν ∈ T.eigenspace (f ν) := fun ν => by
      rw [Module.End.mem_eigenspace_iff, map_sub, map_smul, ← Module.End.mul_apply, hTB,
        Module.End.mul_apply, hT, map_smul, smul_comm (k ν), smul_sub]
    have hinj : Function.Injective fun ν : l.upperCovers => f ν := fun ν ν' hνν' => by
      have h1 := (mem_upperCovers.1 ν.2).2
      have h2 := (mem_upperCovers.1 ν'.2).2
      have h3 : q ^ (ν : YoungDiagram).contentSum = q ^ (ν' : YoungDiagram).contentSum := by
        have := Units.ext (α := K) hνν'
        rwa [h1, h2, mul_right_inj] at this
      refine Subtype.ext ((content_eq_iff_of_upperCovers ν.2 ν'.2).1 ?_)
      by_contra hne
      exact hq _ (sub_ne_zero.2 hne) (by rw [zpow_sub, h3, mul_inv_cancel])
    exact sub_eq_zero.1 <| iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _ |>.1
      (T.eigenspaces_iSupIndep.comp hinj) Finset.univ (fun ν => B (e ν) - k ν • e ν)
      (fun ν _ => hmem _) (by rwa [Finset.sum_coe_sort l.upperCovers fun ν => B (e ν) - k ν • e ν])
      ⟨μ, hcov⟩ (Finset.mem_univ _)

end SkeinStructure.Meridian
