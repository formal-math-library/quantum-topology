import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Topology.Order.Compact

/-!
# Perron's theorem for matrices with positive entries

The part of the Perron–Frobenius theorem that the theory of fusion rings needs: a matrix with
positive entries has an eigenvector with positive entries, this vector is unique up to scaling
among non-negative ones, and an eigenvalue with positive eigenvector bounds all others.
-/

noncomputable section

namespace Canon.PerronFrobenius

open Matrix Finset

variable {n : Type*} [Fintype n] {M : Matrix n n ℝ}

theorem mem_spectrum_iff_exists_eigenvector [DecidableEq n] {μ : ℝ} :
    μ ∈ spectrum ℝ M ↔ ∃ v, v ≠ 0 ∧ M *ᵥ v = μ • v := by
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum]
  constructor
  · intro h
    obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    exact ⟨v, hv.2, by simpa using hv.apply_eq_smul⟩
  · rintro ⟨v, hv, h⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector
      (Module.End.hasEigenvector_iff.2
        ⟨Module.End.mem_eigenspace_iff.2 (by simpa using h), hv⟩)

theorem mem_spectrum_transpose [DecidableEq n] {μ : ℝ} :
    μ ∈ spectrum ℝ Mᵀ ↔ μ ∈ spectrum ℝ M := by
  simp only [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_transpose]

/-- An eigenvalue with positive eigenvector of a non-negative matrix dominates all real
eigenvalues in absolute value. -/
theorem abs_le_of_pos_eigenvector (hM : ∀ i j, 0 ≤ M i j) {R v : n → ℝ} {d μ : ℝ}
    (hR : ∀ i, 0 < R i) (hd : M *ᵥ R = d • R) (hv : v ≠ 0) (hμ : M *ᵥ v = μ • v) :
    |μ| ≤ d := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hv
  have : Nonempty n := ⟨j⟩
  obtain ⟨i, -, hi⟩ :=
    exists_max_image univ (fun k => |v k| / R k) univ_nonempty
  set C : ℝ := |v i| / R i with hC
  have hCpos : 0 < C :=
    lt_of_lt_of_le (div_pos (abs_pos.2 hj) (hR j)) (hi j (mem_univ j))
  have hvi : |v i| = C * R i := by rw [hC, div_mul_cancel₀ _ (hR i).ne']
  have h1 : |μ| * (C * R i) ≤ C * (d * R i) := by
    calc |μ| * (C * R i) = |(M *ᵥ v) i| := by rw [hμ, Pi.smul_apply, smul_eq_mul, abs_mul, hvi]
      _ ≤ ∑ k, |M i k * v k| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ k, C * (M i k * R k) := by
        refine sum_le_sum fun k _ => ?_
        rw [abs_mul, abs_of_nonneg (hM i k), mul_left_comm]
        exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (hR k)).1 (hi k (mem_univ k))) (hM i k)
      _ = C * (M *ᵥ R) i := by rw [← mul_sum]; rfl
      _ = C * (d * R i) := by rw [hd, Pi.smul_apply, smul_eq_mul]
  nlinarith [mul_pos hCpos (hR i)]

theorem mulVec_pos (hM : ∀ i j, 0 < M i j) {v : n → ℝ} (hv : ∀ i, 0 ≤ v i) (hv0 : v ≠ 0)
    (i : n) : 0 < (M *ᵥ v) i := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hv0
  exact sum_pos' (fun k _ => mul_nonneg (hM i k).le (hv k))
    ⟨j, mem_univ j, mul_pos (hM i j) (lt_of_le_of_ne (hv j) (Ne.symm hj))⟩

/-- A non-negative eigenvector of a positive matrix has positive entries. -/
theorem eigenvector_pos (hM : ∀ i j, 0 < M i j) {v : n → ℝ} {μ : ℝ} (hv : ∀ i, 0 ≤ v i)
    (hv0 : v ≠ 0) (hμ : M *ᵥ v = μ • v) (i : n) : 0 < v i := by
  have h := mulVec_pos hM hv hv0 i
  rw [hμ, Pi.smul_apply, smul_eq_mul] at h
  exact lt_of_le_of_ne (hv i) fun hi => by simp [← hi] at h

/-- Non-negative eigenvectors of a positive matrix are multiples of one positive eigenvector. -/
theorem exists_eq_smul_of_pos (hM : ∀ i j, 0 < M i j) {R v : n → ℝ} {d μ : ℝ}
    (hR : ∀ i, 0 < R i) (hd : M *ᵥ R = d • R) (hv : ∀ i, 0 ≤ v i) (hμ : M *ᵥ v = μ • v) :
    ∃ c : ℝ, v = c • R := by
  by_cases hv0 : v = 0
  · exact ⟨0, by simp [hv0]⟩
  have hvpos := eigenvector_pos hM hv hv0 hμ
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.1 hv0
  have : Nonempty n := ⟨j₀⟩
  have hR0 : R ≠ 0 := fun h => (hR j₀).ne' (congrFun h j₀)
  have hμd : μ = d := by
    have h1 := abs_le_of_pos_eigenvector (fun i j => (hM i j).le) hR hd hv0 hμ
    have h2 := abs_le_of_pos_eigenvector (fun i j => (hM i j).le) hvpos hμ hR0 hd
    exact le_antisymm ((le_abs_self μ).trans h1) ((le_abs_self d).trans h2)
  obtain ⟨i, -, hi⟩ := exists_min_image univ (fun k => v k / R k) univ_nonempty
  refine ⟨v i / R i, ?_⟩
  set w : n → ℝ := v - (v i / R i) • R with hw
  have hwnonneg : ∀ k, 0 ≤ w k := fun k => by
    simp only [hw, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_nonneg]
    exact (le_div_iff₀ (hR k)).1 (hi k (mem_univ k))
  have hwi : w i = 0 := by
    simp only [hw, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [div_mul_cancel₀ _ (hR i).ne', sub_self]
  have hwd : M *ᵥ w = d • w := by
    rw [hw, mulVec_sub, mulVec_smul, hμ, hd, hμd, smul_sub, smul_comm]
  by_contra hne
  exact (eigenvector_pos hM hwnonneg (sub_ne_zero.2 hne) hwd i).ne' hwi

/-- A matrix with positive entries has a positive eigenvalue with positive eigenvector. -/
theorem exists_pos_eigenvector [Nonempty n] (hM : ∀ i j, 0 < M i j) :
    ∃ (R : n → ℝ) (d : ℝ), 0 < d ∧ (∀ i, 0 < R i) ∧ M *ᵥ R = d • R := by
  classical
  set B : ℝ := ∑ i, ∑ j, M i j with hB
  let K : Set ((n → ℝ) × ℝ) :=
    {p | (p.1 ∈ stdSimplex ℝ n ∧ p.2 ∈ Set.Icc 0 B) ∧ ∀ i, p.2 * p.1 i ≤ (M *ᵥ p.1) i}
  have hclosed : IsClosed {p : (n → ℝ) × ℝ | ∀ i, p.2 * p.1 i ≤ (M *ᵥ p.1) i} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le (by fun_prop) (by
      simp only [mulVec, dotProduct]; fun_prop)
  have hK : IsCompact K :=
    (((isCompact_stdSimplex ℝ n).prod isCompact_Icc).inter_right hclosed).of_isClosed_subset
      ((((isClosed_stdSimplex ℝ n).prod isClosed_Icc)).inter hclosed) (fun _ h => h)
  obtain ⟨i₀⟩ := ‹Nonempty n›
  have hB0 : 0 ≤ B := sum_nonneg fun i _ => sum_nonneg fun j _ => (hM i j).le
  have hKne : K.Nonempty := ⟨(Pi.single i₀ 1, 0),
    ⟨single_mem_stdSimplex ℝ i₀, Set.left_mem_Icc.2 hB0⟩, fun i => by
      rw [zero_mul]
      exact sum_nonneg fun k _ => mul_nonneg (hM i k).le (single_mem_stdSimplex ℝ i₀ |>.1 k)⟩
  obtain ⟨⟨x, t⟩, ⟨⟨hx, ht⟩, hle⟩, hmax⟩ :=
    hK.exists_isMaxOn hKne continuous_snd.continuousOn
  have hx0 : x ≠ 0 := fun h => by simpa [h] using hx.2
  have hz : ∀ i, 0 < (M *ᵥ x) i := mulVec_pos hM hx.1 hx0
  have heq : M *ᵥ x = t • x := by
    by_contra hne
    set y : n → ℝ := M *ᵥ x - t • x with hy
    have hy0 : ∀ i, 0 ≤ y i := fun i => by simpa [hy] using hle i
    set z : n → ℝ := M *ᵥ x with hzdef
    have hstrict : ∀ i, t * z i < (M *ᵥ z) i := fun i => by
      have := mulVec_pos hM hy0 (sub_ne_zero.2 hne) i
      rw [hy, mulVec_sub, mulVec_smul, ← hzdef] at this
      simpa using this
    set s : ℝ := ∑ i, z i with hs
    have hspos : 0 < s := sum_pos (fun i _ => hz i) univ_nonempty
    set x' : n → ℝ := s⁻¹ • z with hx'
    have hx'mem : x' ∈ stdSimplex ℝ n :=
      ⟨fun i => by simpa [hx'] using mul_nonneg (inv_nonneg.2 hspos.le) (hz i).le, by
        simp only [hx', Pi.smul_apply, smul_eq_mul, ← mul_sum, ← hs]
        exact inv_mul_cancel₀ hspos.ne'⟩
    have hx'pos : ∀ i, 0 < x' i := fun i => by
      simpa [hx'] using mul_pos (inv_pos.2 hspos) (hz i)
    have hstrict' : ∀ i, t < (M *ᵥ x') i / x' i := fun i => by
      rw [lt_div_iff₀ (hx'pos i), hx', mulVec_smul]
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [mul_left_comm]
      exact mul_lt_mul_of_pos_left (hstrict i) (inv_pos.2 hspos)
    obtain ⟨i, -, hi⟩ :=
      exists_min_image univ (fun i => (M *ᵥ x') i / x' i) univ_nonempty
    set t' : ℝ := (M *ᵥ x') i / x' i
    have hle' : ∀ k, t' * x' k ≤ (M *ᵥ x') k := fun k =>
      (le_div_iff₀ (hx'pos k)).1 (hi k (mem_univ k))
    have ht'B : t' ≤ B := by
      calc t' = ∑ k, t' * x' k := by rw [← mul_sum, hx'mem.2, mul_one]
        _ ≤ ∑ k, (M *ᵥ x') k := sum_le_sum fun k _ => hle' k
        _ ≤ B := sum_le_sum fun k _ => sum_le_sum fun j _ =>
          mul_le_of_le_one_right (hM k j).le
            ((single_le_sum (fun l _ => hx'mem.1 l) (mem_univ j)).trans_eq hx'mem.2)
    exact absurd (hmax (show (x', t') ∈ K from
      ⟨⟨hx'mem, ht.1.trans (hstrict' i).le, ht'B⟩, hle'⟩)) (not_le.2 (hstrict' i))
  have hxpos := eigenvector_pos hM hx.1 hx0 heq
  refine ⟨x, t, ?_, hxpos, heq⟩
  have := hz i₀
  rw [heq, Pi.smul_apply, smul_eq_mul] at this
  exact (pos_iff_pos_of_mul_pos this).2 (hxpos i₀)

end Canon.PerronFrobenius
