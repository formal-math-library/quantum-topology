import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.Sequences
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Analysis.Complex.Basic

/-!
# The Frobenius–Perron theorem for real matrices with nonnegative entries

For a real square matrix `B` on a finite nonempty index type we consider the *Collatz–Wielandt
set* `cwSet B` of all numbers `t ≥ 0` for which some point `x` of the standard simplex satisfies
`t • x ≤ B *ᵥ x` entrywise, and its supremum `perronRoot B`.

Main results, for `B` with entries `≥ 0`:

* `exists_eigenvector_mem_stdSimplex`: `perronRoot B` is an eigenvalue of `B` with an eigenvector
  in the standard simplex (entries `≥ 0`, sum `1`);
* `norm_le_perronRoot`: every complex eigenvalue of `B` has absolute value at most
  `perronRoot B`;
* `eq_perronRoot_of_pos_eigenvector`: the eigenvalue of an eigenvector with entries `> 0` is
  `perronRoot B`;
* for `B` with entries `> 0`: `eigenvector_pos`, `eigenvector_unique` (the
  eigenspace of `perronRoot B` is a line) and `norm_lt_perronRoot` (every other complex
  eigenvalue is strictly smaller in absolute value).

The proof does not use Brouwer's fixed point theorem: for matrices with positive entries a
maximiser of the Collatz–Wielandt quotient is an eigenvector, and the general case follows by
adding `1 / (N + 1)` to every entry and extracting a convergent subsequence.
-/

open Finset Matrix Filter Topology

namespace PerronFrobenius

variable {n : Type*} [Fintype n]

/-- The Collatz–Wielandt set of a real square matrix `B`: the numbers `t ≥ 0` such that
`t * x i ≤ (B *ᵥ x) i` for all `i`, for some `x` in the standard simplex. -/
def cwSet (B : Matrix n n ℝ) : Set ℝ :=
  {t | 0 ≤ t ∧ ∃ x ∈ stdSimplex ℝ n, ∀ i, t * x i ≤ (B *ᵥ x) i}

/-- The Perron root of a real square matrix: the supremum of its Collatz–Wielandt set.  For a
matrix with entries `≥ 0` on a nonempty index type this is its largest nonnegative real
eigenvalue and its spectral radius. -/
noncomputable def perronRoot (B : Matrix n n ℝ) : ℝ :=
  sSup (cwSet B)

/-- The entries of `B *ᵥ x` depend continuously on `x`. -/
theorem continuous_mulVec_apply (B : Matrix n n ℝ) (i : n) :
    Continuous fun x : n → ℝ => (B *ᵥ x) i := by
  simp only [Matrix.mulVec, dotProduct]
  fun_prop

/-- A point of the standard simplex has entries at most `1`. -/
theorem le_one_of_mem_stdSimplex {x : n → ℝ} (hx : x ∈ stdSimplex ℝ n) (i : n) : x i ≤ 1 := by
  rw [← hx.2]
  exact Finset.single_le_sum (fun j _ => hx.1 j) (Finset.mem_univ i)

/-- Every element of the Collatz–Wielandt set is bounded by the sum of the absolute values of the
entries of the matrix. -/
theorem le_sum_abs_of_mem_cwSet (B : Matrix n n ℝ) {t : ℝ} (ht : t ∈ cwSet B) :
    t ≤ ∑ i, ∑ j, |B i j| := by
  obtain ⟨-, x, hx, h⟩ := ht
  calc t = ∑ i, t * x i := by rw [← Finset.mul_sum, hx.2, mul_one]
    _ ≤ ∑ i, (B *ᵥ x) i := Finset.sum_le_sum fun i _ => h i
    _ ≤ ∑ i, ∑ j, |B i j| := by
        refine Finset.sum_le_sum fun i _ => ?_
        simp only [Matrix.mulVec, dotProduct]
        refine Finset.sum_le_sum fun j _ => ?_
        calc B i j * x j ≤ |B i j| * x j :=
              mul_le_mul_of_nonneg_right (le_abs_self _) (hx.1 j)
          _ ≤ |B i j| * 1 :=
              mul_le_mul_of_nonneg_left (le_one_of_mem_stdSimplex hx j) (abs_nonneg _)
          _ = |B i j| := mul_one _

/-- The Collatz–Wielandt set is bounded above. -/
theorem bddAbove_cwSet (B : Matrix n n ℝ) : BddAbove (cwSet B) :=
  ⟨_, fun _ ht => le_sum_abs_of_mem_cwSet B ht⟩

/-- The Collatz–Wielandt set is compact. -/
theorem isCompact_cwSet (B : Matrix n n ℝ) : IsCompact (cwSet B) := by
  set C : ℝ := ∑ i, ∑ j, |B i j|
  set K : Set (ℝ × (n → ℝ)) :=
    (Set.Icc 0 C ×ˢ stdSimplex ℝ n) ∩ ⋂ i, {p | p.1 * p.2 i ≤ (B *ᵥ p.2) i} with hK
  have hKc : IsCompact K := by
    refine ((isCompact_Icc.prod (isCompact_stdSimplex ℝ n)).inter_right ?_)
    refine isClosed_iInter fun i => isClosed_le ?_ ?_
    · exact continuous_fst.mul ((continuous_apply i).comp continuous_snd)
    · exact (continuous_mulVec_apply B i).comp continuous_snd
  have : cwSet B = Prod.fst '' K := by
    ext t
    constructor
    · intro ht
      obtain ⟨h0, x, hx, h⟩ := id ht
      exact ⟨(t, x), ⟨⟨⟨h0, le_sum_abs_of_mem_cwSet B ht⟩, hx⟩, Set.mem_iInter.2 h⟩, rfl⟩
    · rintro ⟨⟨t, x⟩, ⟨⟨⟨h0, -⟩, hx⟩, h⟩, rfl⟩
      exact ⟨h0, x, hx, Set.mem_iInter.1 h⟩
  rw [this]
  exact hKc.image continuous_fst

/-- For a matrix with entries `≥ 0` on a nonempty index type, `0` lies in the Collatz–Wielandt
set. -/
theorem zero_mem_cwSet [Nonempty n] {B : Matrix n n ℝ} (hB : ∀ i j, 0 ≤ B i j) :
    (0 : ℝ) ∈ cwSet B := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty n›
  refine ⟨le_rfl, Pi.single i₀ 1, single_mem_stdSimplex ℝ i₀, fun i => ?_⟩
  rw [zero_mul]
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_nonneg fun j _ => mul_nonneg (hB i j) (by
    by_cases h : j = i₀
    · subst h; simp
    · simp [h])

/-- The Perron root belongs to the Collatz–Wielandt set. -/
theorem perronRoot_mem_cwSet [Nonempty n] {B : Matrix n n ℝ} (hB : ∀ i j, 0 ≤ B i j) :
    perronRoot B ∈ cwSet B :=
  (isCompact_cwSet B).sSup_mem ⟨0, zero_mem_cwSet hB⟩

/-- The Perron root of a matrix with entries `≥ 0` is `≥ 0`. -/
theorem perronRoot_nonneg [Nonempty n] {B : Matrix n n ℝ} (hB : ∀ i j, 0 ≤ B i j) :
    0 ≤ perronRoot B :=
  (perronRoot_mem_cwSet hB).1

/-- Every element of the Collatz–Wielandt set is at most the Perron root. -/
theorem le_perronRoot (B : Matrix n n ℝ) {t : ℝ} (ht : t ∈ cwSet B) : t ≤ perronRoot B :=
  le_csSup (bddAbove_cwSet B) ht

/-- A point of the standard simplex on a nonempty index type has a positive entry. -/
theorem exists_pos_of_mem_stdSimplex {x : n → ℝ} (hx : x ∈ stdSimplex ℝ n) : ∃ j, 0 < x j := by
  by_contra hcon
  push Not at hcon
  have h0 : ∑ j, x j ≤ 0 := Finset.sum_nonpos fun j _ => hcon j
  rw [hx.2] at h0
  exact absurd h0 (by norm_num)

/-- A matrix with entries `> 0` sends a vector with entries `≥ 0` and one entry `> 0` to a vector
with entries `> 0`. -/
theorem mulVec_pos {B : Matrix n n ℝ} (hB : ∀ i j, 0 < B i j) {x : n → ℝ} (hx : ∀ j, 0 ≤ x j)
    {j₀ : n} (hj₀ : 0 < x j₀) (i : n) : 0 < (B *ᵥ x) i := by
  simp only [Matrix.mulVec, dotProduct]
  calc 0 < B i j₀ * x j₀ := mul_pos (hB i j₀) hj₀
    _ ≤ ∑ j, B i j * x j :=
        Finset.single_le_sum (f := fun j => B i j * x j)
          (fun j _ => mul_nonneg (hB i j).le (hx j)) (Finset.mem_univ j₀)

/-- The key step of the Frobenius–Perron theorem.  If `B` has entries `> 0` and a point `x` of the
standard simplex satisfies `perronRoot B • x ≤ B *ᵥ x` entrywise, then `x` is an eigenvector:
`B *ᵥ x = perronRoot B • x`. -/
theorem mulVec_eq_of_le [Nonempty n] {B : Matrix n n ℝ} (hB : ∀ i j, 0 < B i j) {x : n → ℝ}
    (hx : x ∈ stdSimplex ℝ n) (h : ∀ i, perronRoot B * x i ≤ (B *ᵥ x) i) :
    B *ᵥ x = perronRoot B • x := by
  by_contra hne
  have hB' : ∀ i j, 0 ≤ B i j := fun i j => (hB i j).le
  set lam := perronRoot B with hlam
  have hlam0 : 0 ≤ lam := perronRoot_nonneg hB'
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, lam * x i₀ < (B *ᵥ x) i₀ := by
    by_contra hcon
    push Not at hcon
    exact hne (funext fun i => le_antisymm (by simpa using hcon i) (by simpa using h i))
  set y : n → ℝ := B *ᵥ x with hy
  obtain ⟨j₀, hj₀⟩ := exists_pos_of_mem_stdSimplex hx
  have hypos : ∀ i, 0 < y i := mulVec_pos hB hx.1 hj₀
  -- the vector `w = y - lam • x` has entries `≥ 0` and a positive entry
  set w : n → ℝ := y - lam • x with hw
  have hw0 : ∀ j, 0 ≤ w j := fun j => by
    simp only [hw, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linarith [h j]
  have hwi₀ : 0 < w i₀ := by
    simp only [hw, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  have hBw : ∀ i, 0 < (B *ᵥ w) i := mulVec_pos hB hw0 hwi₀
  have hBw' : ∀ i, (B *ᵥ w) i = (B *ᵥ y) i - lam * y i := fun i => by
    rw [hw, Matrix.mulVec_sub, Matrix.mulVec_smul]
    simp [hy]
  -- normalise `y`
  set s : ℝ := ∑ i, y i with hs
  have hspos : 0 < s := Finset.sum_pos (fun i _ => hypos i) Finset.univ_nonempty
  set y' : n → ℝ := s⁻¹ • y with hy'
  have hy'mem : y' ∈ stdSimplex ℝ n := by
    refine ⟨fun i => ?_, ?_⟩
    · simp only [hy', Pi.smul_apply, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.2 hspos.le) (hypos i).le
    · simp only [hy', Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      exact inv_mul_cancel₀ hspos.ne'
  have hgap : ∀ i, 0 < (B *ᵥ y') i - lam * y' i := fun i => by
    have : (B *ᵥ y') i - lam * y' i = s⁻¹ * (B *ᵥ w) i := by
      rw [hy', Matrix.mulVec_smul, hBw']
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    rw [this]
    exact mul_pos (inv_pos.2 hspos) (hBw i)
  obtain ⟨i₁, -, hi₁⟩ := Finset.exists_min_image Finset.univ
    (fun i => (B *ᵥ y') i - lam * y' i) Finset.univ_nonempty
  set δ : ℝ := (B *ᵥ y') i₁ - lam * y' i₁ with hδ
  have hδpos : 0 < δ := hgap i₁
  have hmem : lam + δ ∈ cwSet B := by
    refine ⟨by linarith, y', hy'mem, fun i => ?_⟩
    have h1 : δ ≤ (B *ᵥ y') i - lam * y' i := hi₁ i (Finset.mem_univ i)
    have h2 : δ * y' i ≤ δ := by
      calc δ * y' i ≤ δ * 1 :=
            mul_le_mul_of_nonneg_left (le_one_of_mem_stdSimplex hy'mem i) hδpos.le
        _ = δ := mul_one _
    calc (lam + δ) * y' i = lam * y' i + δ * y' i := by ring
      _ ≤ lam * y' i + δ := by linarith
      _ ≤ (B *ᵥ y') i := by linarith
  have := le_perronRoot B hmem
  linarith

/-- **Frobenius–Perron theorem, positive matrices (existence).**  A real square matrix `B` with
entries `> 0` has an eigenvector in the standard simplex all of whose entries are `> 0`, with
eigenvalue `perronRoot B`, and `perronRoot B > 0`. -/
theorem exists_pos_eigenvector [Nonempty n] {B : Matrix n n ℝ} (hB : ∀ i j, 0 < B i j) :
    ∃ x ∈ stdSimplex ℝ n, (∀ i, 0 < x i) ∧ B *ᵥ x = perronRoot B • x ∧ 0 < perronRoot B := by
  have hB' : ∀ i j, 0 ≤ B i j := fun i j => (hB i j).le
  obtain ⟨-, x, hx, h⟩ := perronRoot_mem_cwSet hB'
  have heq := mulVec_eq_of_le hB hx h
  obtain ⟨j₀, hj₀⟩ := exists_pos_of_mem_stdSimplex hx
  have hpos : ∀ i, 0 < perronRoot B * x i := fun i => by
    have := mulVec_pos hB hx.1 hj₀ i
    rw [heq] at this
    simpa using this
  have hlam : 0 < perronRoot B := by
    obtain ⟨i⟩ := ‹Nonempty n›
    exact pos_of_mul_pos_left (hpos i) (hx.1 i)
  exact ⟨x, hx, fun i => pos_of_mul_pos_right (hpos i) hlam.le, heq, hlam⟩

/-- The Collatz–Wielandt set grows when the entries of the matrix grow. -/
theorem cwSet_mono {B B' : Matrix n n ℝ} (h : ∀ i j, B i j ≤ B' i j) : cwSet B ⊆ cwSet B' := by
  rintro t ⟨h0, x, hx, ht⟩
  refine ⟨h0, x, hx, fun i => (ht i).trans ?_⟩
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (h i j) (hx.1 j)

/-- The Perron root is monotone in the entries of the matrix. -/
theorem perronRoot_mono [Nonempty n] {B B' : Matrix n n ℝ} (hB : ∀ i j, 0 ≤ B i j)
    (h : ∀ i j, B i j ≤ B' i j) : perronRoot B ≤ perronRoot B' :=
  csSup_le_csSup (bddAbove_cwSet B') ⟨0, zero_mem_cwSet hB⟩ (cwSet_mono h)

/-- An eigenvector in the standard simplex has its eigenvalue in the Collatz–Wielandt set, as
soon as the eigenvalue is `≥ 0`. -/
theorem mem_cwSet_of_eigenvector {B : Matrix n n ℝ} {x : n → ℝ} (hx : x ∈ stdSimplex ℝ n)
    {t : ℝ} (ht : 0 ≤ t) (h : B *ᵥ x = t • x) : t ∈ cwSet B :=
  ⟨ht, x, hx, fun i => by rw [h]; simp⟩

/-- **Frobenius–Perron theorem (existence).**  A real square matrix `B` with entries `≥ 0`, on a
nonempty finite index type, has an eigenvector in the standard simplex (entries `≥ 0` with sum
`1`) whose eigenvalue is `perronRoot B`. -/
theorem exists_eigenvector_mem_stdSimplex [Nonempty n] {B : Matrix n n ℝ}
    (hB : ∀ i j, 0 ≤ B i j) : ∃ x ∈ stdSimplex ℝ n, B *ᵥ x = perronRoot B • x := by
  -- perturb `B` by adding `1 / (N + 1)` to every entry
  set ε : ℕ → ℝ := fun N => 1 / ((N : ℝ) + 1) with hε
  have hεpos : ∀ N, 0 < ε N := fun N => by positivity
  have hεle : ∀ N, ε N ≤ ε 0 := fun N => by
    simp only [hε, Nat.cast_zero, zero_add, div_one]
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    linarith
  set BN : ℕ → Matrix n n ℝ := fun N => Matrix.of fun i j => B i j + ε N with hBN
  have hBNpos : ∀ N i j, 0 < BN N i j := fun N i j => by
    simp only [hBN, Matrix.of_apply]
    linarith [hB i j, hεpos N]
  have hBle : ∀ N i j, B i j ≤ BN N i j := fun N i j => by
    simp only [hBN, Matrix.of_apply]
    linarith [hεpos N]
  have hBN0 : ∀ N i j, BN N i j ≤ BN 0 i j := fun N i j => by
    simp only [hBN, Matrix.of_apply]
    linarith [hεle N]
  choose x hx hxpos hxeq hlpos using fun N => exists_pos_eigenvector (hBNpos N)
  set l : ℕ → ℝ := fun N => perronRoot (BN N) with hl
  have hmem : ∀ N, (l N, x N) ∈ Set.Icc (0 : ℝ) (l 0) ×ˢ stdSimplex ℝ n := fun N =>
    ⟨⟨(hlpos N).le, perronRoot_mono (fun i j => (hBNpos N i j).le) (hBN0 N)⟩, hx N⟩
  obtain ⟨⟨l', x'⟩, hmem', φ, hφ, hlim⟩ :=
    (isCompact_Icc.prod (isCompact_stdSimplex ℝ n)).tendsto_subseq hmem
  have hl' : Tendsto (fun k => l (φ k)) atTop (𝓝 l') :=
    (continuous_fst.tendsto _).comp hlim
  have hx' : Tendsto (fun k => x (φ k)) atTop (𝓝 x') :=
    (continuous_snd.tendsto _).comp hlim
  have hεlim : Tendsto (fun k => ε (φ k)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
  have hx'mem : x' ∈ stdSimplex ℝ n := hmem'.2
  -- the entries of the perturbed product
  have hsplit : ∀ N i, (BN N *ᵥ x N) i = (B *ᵥ x N) i + ε N := fun N i => by
    simp only [hBN, Matrix.mulVec, dotProduct, Matrix.of_apply, add_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, (hx N).2, mul_one]
  have heq : B *ᵥ x' = l' • x' := by
    funext i
    have h1 : Tendsto (fun k => (B *ᵥ x (φ k)) i + ε (φ k)) atTop (𝓝 ((B *ᵥ x') i + 0)) :=
      (((continuous_mulVec_apply B i).tendsto x').comp hx').add hεlim
    have h2 : Tendsto (fun k => l (φ k) * x (φ k) i) atTop (𝓝 (l' * x' i)) :=
      hl'.mul (((continuous_apply i).tendsto x').comp hx')
    have h3 : (fun k => (B *ᵥ x (φ k)) i + ε (φ k)) = fun k => l (φ k) * x (φ k) i := by
      funext k
      rw [← hsplit, hxeq]
      simp [hl]
    rw [h3] at h1
    have := tendsto_nhds_unique h1 h2
    simpa using this
  have hl'0 : 0 ≤ l' := hmem'.1.1
  have h4 : l' ≤ perronRoot B := le_perronRoot B (mem_cwSet_of_eigenvector hx'mem hl'0 heq)
  have h5 : perronRoot B ≤ l' :=
    ge_of_tendsto' hl' fun k => perronRoot_mono hB (hBle (φ k))
  exact ⟨x', hx'mem, by rw [heq, le_antisymm h4 h5]⟩

/-- A vector `u ≠ 0` with entries `≥ 0` and `t • u ≤ B *ᵥ u` entrywise, `t ≥ 0`, puts `t` in the
Collatz–Wielandt set (normalise `u` to have sum `1`). -/
theorem mem_cwSet_of_le {B : Matrix n n ℝ} {u : n → ℝ} (hu : ∀ i, 0 ≤ u i) (hu0 : u ≠ 0) {t : ℝ}
    (ht : 0 ≤ t) (h : ∀ i, t * u i ≤ (B *ᵥ u) i) : t ∈ cwSet B := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hu0
  have hi₀' : 0 < u i₀ := lt_of_le_of_ne (hu i₀) (Ne.symm hi₀)
  set s : ℝ := ∑ i, u i with hs
  have hspos : 0 < s :=
    Finset.sum_pos' (fun i _ => hu i) ⟨i₀, Finset.mem_univ i₀, hi₀'⟩
  refine ⟨ht, s⁻¹ • u, ⟨fun i => ?_, ?_⟩, fun i => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 hspos.le) (hu i)
  · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact inv_mul_cancel₀ hspos.ne'
  · rw [Matrix.mulVec_smul]
    simp only [Pi.smul_apply, smul_eq_mul]
    calc t * (s⁻¹ * u i) = s⁻¹ * (t * u i) := by ring
      _ ≤ s⁻¹ * (B *ᵥ u) i := mul_le_mul_of_nonneg_left (h i) (inv_nonneg.2 hspos.le)

/-- **Frobenius–Perron theorem (domination), entrywise form.**  Let `B` be a real square matrix
with entries `≥ 0`.  If a complex vector `z ≠ 0` satisfies `∑ j, B i j * z j = μ * z i` for all
`i`, then `‖μ‖ ≤ perronRoot B`. -/
theorem norm_le_perronRoot_of_sum_eq [Nonempty n] {B : Matrix n n ℝ} (hB : ∀ i j, 0 ≤ B i j)
    {μ : ℂ} {z : n → ℂ} (hz : z ≠ 0) (h : ∀ i, ∑ j, (B i j : ℂ) * z j = μ * z i) :
    ‖μ‖ ≤ perronRoot B := by
  refine le_perronRoot B (mem_cwSet_of_le (u := fun i => ‖z i‖) (fun i => norm_nonneg _) ?_
    (norm_nonneg μ) fun i => ?_)
  · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hz
    exact Function.ne_iff.mpr ⟨i₀, by simpa using hi₀⟩
  · simp only [Matrix.mulVec, dotProduct]
    calc ‖μ‖ * ‖z i‖ = ‖∑ j, (B i j : ℂ) * z j‖ := by rw [h i, norm_mul]
      _ ≤ ∑ j, ‖(B i j : ℂ) * z j‖ := norm_sum_le _ _
      _ = ∑ j, B i j * ‖z j‖ := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hB i j)]

/-- **Frobenius–Perron theorem (domination).**  Every complex eigenvalue `μ` of a real square
matrix `B` with entries `≥ 0` satisfies `‖μ‖ ≤ perronRoot B`. -/
theorem norm_le_perronRoot [Nonempty n] {B : Matrix n n ℝ} (hB : ∀ i j, 0 ≤ B i j) {μ : ℂ}
    {z : n → ℂ} (hz : z ≠ 0) (h : B.map Complex.ofReal *ᵥ z = μ • z) : ‖μ‖ ≤ perronRoot B :=
  norm_le_perronRoot_of_sum_eq hB hz fun i => by
    have := congrFun h i
    simpa [Matrix.mulVec, dotProduct] using this

/-- Every real eigenvalue `μ` of a real square matrix `B` with entries `≥ 0` satisfies
`|μ| ≤ perronRoot B`. -/
theorem abs_le_perronRoot [Nonempty n] {B : Matrix n n ℝ} (hB : ∀ i j, 0 ≤ B i j) {μ : ℝ}
    {z : n → ℝ} (hz : z ≠ 0) (h : B *ᵥ z = μ • z) : |μ| ≤ perronRoot B := by
  have hz' : (fun i => (z i : ℂ)) ≠ 0 := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hz
    exact Function.ne_iff.mpr ⟨i₀, by simpa using hi₀⟩
  have := norm_le_perronRoot_of_sum_eq hB (μ := (μ : ℂ)) hz' fun i => by
    have := congrFun h i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
    rw [← Complex.ofReal_mul, ← this]
    push_cast
    rfl
  simpa using this

/-- A nonnegative eigenvalue with a nonzero eigenvector having entries `≥ 0` lies in the
Collatz–Wielandt set, hence is at most the Perron root. -/
theorem le_perronRoot_of_nonneg_eigenvector {B : Matrix n n ℝ} {μ : ℝ} {v : n → ℝ}
    (hv : ∀ i, 0 ≤ v i) (hv0 : v ≠ 0) (hμ : 0 ≤ μ) (h : B *ᵥ v = μ • v) : μ ≤ perronRoot B :=
  le_perronRoot B (mem_cwSet_of_le hv hv0 hμ fun i => by rw [h]; simp)

/-- If `B *ᵥ v = μ • v` for a vector `v` with entries `> 0`, then every element of the
Collatz–Wielandt set of the transpose of `B` is at most `μ`. -/
theorem le_of_mem_cwSet_transpose {B : Matrix n n ℝ} {μ : ℝ} {v : n → ℝ} (hv : ∀ i, 0 < v i)
    (h : B *ᵥ v = μ • v) {t : ℝ} (ht : t ∈ cwSet Bᵀ) : t ≤ μ := by
  obtain ⟨-, x, hx, hx'⟩ := ht
  obtain ⟨j₀, hj₀⟩ := exists_pos_of_mem_stdSimplex hx
  have hpos : 0 < x ⬝ᵥ v :=
    Finset.sum_pos' (fun i _ => mul_nonneg (hx.1 i) (hv i).le)
      ⟨j₀, Finset.mem_univ j₀, mul_pos hj₀ (hv j₀)⟩
  have h1 : t * (x ⬝ᵥ v) ≤ (Bᵀ *ᵥ x) ⬝ᵥ v := by
    simp only [dotProduct, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hx' i) (hv i).le
  have h2 : (Bᵀ *ᵥ x) ⬝ᵥ v = μ * (x ⬝ᵥ v) := by
    rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, h, dotProduct_smul, smul_eq_mul]
  rw [h2] at h1
  exact le_of_mul_le_mul_right h1 hpos

/-- A real eigenvalue of a square matrix is also an eigenvalue of its transpose. -/
theorem exists_eigenvector_transpose [DecidableEq n] {B : Matrix n n ℝ} {μ : ℝ} {z : n → ℝ}
    (hz : z ≠ 0) (h : B *ᵥ z = μ • z) : ∃ w : n → ℝ, w ≠ 0 ∧ Bᵀ *ᵥ w = μ • w := by
  have h1 : ∃ v ≠ 0, (B - μ • (1 : Matrix n n ℝ)) *ᵥ v = 0 :=
    ⟨z, hz, by rw [Matrix.sub_mulVec, h, Matrix.smul_mulVec, Matrix.one_mulVec, sub_self]⟩
  rw [Matrix.exists_mulVec_eq_zero_iff] at h1
  have h2 : (Bᵀ - μ • (1 : Matrix n n ℝ)).det = 0 := by
    rw [← h1, ← Matrix.det_transpose (B - μ • (1 : Matrix n n ℝ))]
    simp [Matrix.transpose_sub, Matrix.transpose_smul]
  rw [← Matrix.exists_mulVec_eq_zero_iff] at h2
  obtain ⟨w, hw, hw'⟩ := h2
  refine ⟨w, hw, ?_⟩
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hw'
  exact hw'

/-- The Perron root of a matrix with entries `≥ 0` equals that of its transpose. -/
theorem perronRoot_transpose [Nonempty n] {B : Matrix n n ℝ} (hB : ∀ i j, 0 ≤ B i j) :
    perronRoot Bᵀ = perronRoot B := by
  classical
  have key : ∀ {A : Matrix n n ℝ}, (∀ i j, 0 ≤ A i j) → perronRoot A ≤ perronRoot Aᵀ := by
    intro A hA
    obtain ⟨x, hx, hxeq⟩ := exists_eigenvector_mem_stdSimplex hA
    have hx0 : x ≠ 0 := by
      obtain ⟨j₀, hj₀⟩ := exists_pos_of_mem_stdSimplex hx
      exact Function.ne_iff.mpr ⟨j₀, hj₀.ne'⟩
    obtain ⟨w, hw, hweq⟩ := exists_eigenvector_transpose hx0 hxeq
    exact (le_abs_self _).trans (abs_le_perronRoot (fun i j => hA j i) hw hweq)
  refine le_antisymm ?_ (key hB)
  have := key (A := Bᵀ) fun i j => hB j i
  rwa [Matrix.transpose_transpose] at this

/-- **Frobenius–Perron theorem, part (3).**  If a real square matrix `B` with entries `≥ 0` has
an eigenvector `v` all of whose entries are `> 0`, then its eigenvalue is `perronRoot B`. -/
theorem eq_perronRoot_of_pos_eigenvector [Nonempty n] {B : Matrix n n ℝ} (hB : ∀ i j, 0 ≤ B i j)
    {μ : ℝ} {v : n → ℝ} (hv : ∀ i, 0 < v i) (h : B *ᵥ v = μ • v) : μ = perronRoot B := by
  have hμ : 0 ≤ μ := by
    obtain ⟨i⟩ := ‹Nonempty n›
    have h1 : 0 ≤ (B *ᵥ v) i := by
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_nonneg fun j _ => mul_nonneg (hB i j) (hv j).le
    rw [h] at h1
    simp only [Pi.smul_apply, smul_eq_mul] at h1
    exact nonneg_of_mul_nonneg_left h1 (hv i)
  have hv0 : v ≠ 0 := by
    obtain ⟨i⟩ := ‹Nonempty n›
    exact Function.ne_iff.mpr ⟨i, (hv i).ne'⟩
  refine le_antisymm (le_perronRoot_of_nonneg_eigenvector (fun i => (hv i).le) hv0 hμ h) ?_
  rw [← perronRoot_transpose hB]
  exact le_of_mem_cwSet_transpose hv h (perronRoot_mem_cwSet fun i j => hB j i)

/-- An eigenvector with entries `≥ 0` of a matrix with entries `> 0` has entries `> 0`, and its
eigenvalue is `> 0`. -/
theorem pos_of_nonneg_eigenvector {B : Matrix n n ℝ} (hB : ∀ i j, 0 < B i j) {μ : ℝ} {w : n → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hw0 : w ≠ 0) (h : B *ᵥ w = μ • w) : 0 < μ ∧ ∀ i, 0 < w i := by
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hw0
  have hj₀' : 0 < w j₀ := lt_of_le_of_ne (hw j₀) (Ne.symm hj₀)
  have hpos : ∀ i, 0 < μ * w i := fun i => by
    have := mulVec_pos hB hw hj₀' i
    rw [h] at this
    simpa using this
  have hμ : 0 < μ := pos_of_mul_pos_left (hpos j₀) (hw j₀)
  exact ⟨hμ, fun i => pos_of_mul_pos_right (hpos i) hμ.le⟩

/-- **Frobenius–Perron theorem, part (2), uniqueness.**  Let `B` be a real square matrix with
entries `> 0` and `v` an eigenvector with entries `> 0`, of eigenvalue `μ`.  Then every
eigenvector `w` of eigenvalue `μ` is a scalar multiple of `v`: the eigenspace is a line. -/
theorem eigenvector_unique {B : Matrix n n ℝ} (hB : ∀ i j, 0 < B i j) {μ : ℝ} {v w : n → ℝ}
    (hv : ∀ i, 0 < v i) (hveq : B *ᵥ v = μ • v) (hweq : B *ᵥ w = μ • w) : ∃ c : ℝ, w = c • v := by
  rcases isEmpty_or_nonempty n with hn | hn
  · exact ⟨0, funext fun i => (hn.false i).elim⟩
  obtain ⟨i₁, -, hi₁⟩ := Finset.exists_min_image Finset.univ (fun i => w i / v i)
    Finset.univ_nonempty
  set c : ℝ := w i₁ / v i₁ with hc
  refine ⟨c, ?_⟩
  set u : n → ℝ := w - c • v with hu
  have hu0 : ∀ i, 0 ≤ u i := fun i => by
    have h1 : c ≤ w i / v i := hi₁ i (Finset.mem_univ i)
    have h2 : c * v i ≤ w i := (le_div_iff₀ (hv i)).1 h1
    simp only [hu, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  have hui₁ : u i₁ = 0 := by
    simp only [hu, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hc]
    rw [div_mul_cancel₀ _ (hv i₁).ne']
    exact sub_self _
  have hueq : B *ᵥ u = μ • u := by
    rw [hu, Matrix.mulVec_sub, Matrix.mulVec_smul, hveq, hweq, smul_sub, smul_comm]
  by_contra hne
  have hune : u ≠ 0 := fun h0 => hne (by
    have : w - c • v = 0 := h0
    exact sub_eq_zero.1 this)
  have := (pos_of_nonneg_eigenvector hB hu0 hune hueq).2 i₁
  rw [hui₁] at this
  exact lt_irrefl _ this

/-- A complex number `w` with `‖w‖ + δ ≤ ‖w + δ‖` for a real `δ > 0` is a nonnegative real
number. -/
theorem eq_norm_of_norm_add_le {w : ℂ} {δ : ℝ} (hδ : 0 < δ) (h : ‖w‖ + δ ≤ ‖w + δ‖) :
    w = (‖w‖ : ℂ) := by
  have h1 : (‖w‖ + δ) ^ 2 ≤ ‖w + δ‖ ^ 2 :=
    pow_le_pow_left₀ (by positivity) h 2
  have h2 : ‖w + δ‖ ^ 2 = (w.re + δ) * (w.re + δ) + w.im * w.im := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp
  have h3 : ‖w‖ ^ 2 = w.re * w.re + w.im * w.im := by
    rw [Complex.sq_norm, Complex.normSq_apply]
  have h4 : ‖w‖ ≤ w.re := by nlinarith [norm_nonneg w]
  have h5 : w.re = ‖w‖ := le_antisymm (Complex.re_le_norm w) h4
  have h6 : w.im = 0 := by
    have : w.im * w.im = 0 := by linear_combination -h3 - (w.re + ‖w‖) * h5
    exact mul_self_eq_zero.1 this
  apply Complex.ext
  · simp [h5]
  · simp [h6]

/-- **Frobenius–Perron theorem, part (2), strict domination, entrywise form.**  Let `B` be a real
square matrix with entries `> 0`.  If a complex vector `z ≠ 0` satisfies
`∑ j, B i j * z j = μ * z i` for all `i` and `μ ≠ perronRoot B`, then `‖μ‖ < perronRoot B`. -/
theorem norm_lt_perronRoot_of_sum_eq [Nonempty n] {B : Matrix n n ℝ} (hB : ∀ i j, 0 < B i j)
    {μ : ℂ} {z : n → ℂ} (hz : z ≠ 0) (h : ∀ i, ∑ j, (B i j : ℂ) * z j = μ * z i)
    (hμ : μ ≠ (perronRoot B : ℂ)) : ‖μ‖ < perronRoot B := by
  classical
  have hB' : ∀ i j, 0 ≤ B i j := fun i j => (hB i j).le
  set lam := perronRoot B with hlam
  obtain ⟨v, -, hvpos, hveq, -⟩ := exists_pos_eigenvector hB
  -- subtract the smallest diagonal entry from the diagonal
  obtain ⟨i₁, -, hi₁⟩ := Finset.exists_min_image Finset.univ (fun i => B i i)
    Finset.univ_nonempty
  set δ : ℝ := B i₁ i₁ with hδ
  have hδpos : 0 < δ := hB i₁ i₁
  set B₁ : Matrix n n ℝ := Matrix.of fun i j => B i j - if i = j then δ else 0 with hB₁
  have hB₁nn : ∀ i j, 0 ≤ B₁ i j := fun i j => by
    simp only [hB₁, Matrix.of_apply]
    split_ifs with hij
    · subst hij
      linarith [hi₁ i (Finset.mem_univ i)]
    · simpa using hB' i j
  have hB₁v : B₁ *ᵥ v = (lam - δ) • v := by
    funext i
    have := congrFun hveq i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
    simp only [hB₁, Matrix.mulVec, dotProduct, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, Pi.smul_apply, smul_eq_mul,
      this, hlam]
  have hroot : lam - δ = perronRoot B₁ := eq_perronRoot_of_pos_eigenvector hB₁nn hvpos hB₁v
  have hB₁z : ∀ i, ∑ j, (B₁ i j : ℂ) * z j = (μ - δ) * z i := fun i => by
    simp only [hB₁, Matrix.of_apply, Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib, h i]
    congr 1
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Ne.symm hji]
    · simp
  have hdom : ‖μ - δ‖ ≤ lam - δ := hroot ▸ norm_le_perronRoot_of_sum_eq hB₁nn hz hB₁z
  have hle : ‖μ‖ ≤ lam := norm_le_perronRoot_of_sum_eq hB' hz h
  refine lt_of_le_of_ne hle fun heq => hμ ?_
  have h1 : ‖μ - δ‖ + δ ≤ ‖(μ - δ) + δ‖ := by
    rw [sub_add_cancel, heq]
    linarith
  have h2 := eq_norm_of_norm_add_le hδpos h1
  have h3 : μ = ((‖μ - δ‖ + δ : ℝ) : ℂ) := by
    push_cast
    rw [← h2]
    ring
  have h4 : ‖μ‖ = ‖μ - δ‖ + δ := by
    conv_lhs => rw [h3]
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [h3, ← h4, heq]

/-- **Frobenius–Perron theorem, part (2), strict domination.**  Every complex eigenvalue `μ` of
a real square matrix `B` with entries `> 0`, other than `perronRoot B`, satisfies
`‖μ‖ < perronRoot B`. -/
theorem norm_lt_perronRoot [Nonempty n] {B : Matrix n n ℝ} (hB : ∀ i j, 0 < B i j) {μ : ℂ}
    {z : n → ℂ} (hz : z ≠ 0) (h : B.map Complex.ofReal *ᵥ z = μ • z)
    (hμ : μ ≠ (perronRoot B : ℂ)) : ‖μ‖ < perronRoot B :=
  norm_lt_perronRoot_of_sum_eq hB hz (fun i => by
    have := congrFun h i
    simpa [Matrix.mulVec, dotProduct] using this) hμ

end PerronFrobenius
