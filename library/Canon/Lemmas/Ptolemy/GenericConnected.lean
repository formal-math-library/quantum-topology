/-
Smooth paths of generic tuples of cosets.
-/
import Canon.Lemmas.Ptolemy.GenericTuple
import Canon.Ptolemy.Variety
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Smooth paths of generic tuples of cosets

Any two generic quadruples of cosets of `N` in `SL(n, ℂ)` are joined by a smooth path of generic
quadruples, along which logarithms of the coordinates continue smoothly: in the complex line
through two quadruples of representatives the bad points are finitely many roots of a polynomial,
which a parabola avoids, and a determinant is put back to `1` by scaling the last column, which
no coordinate uses.  Each coordinate has a small loop around its zero set along which its
logarithm, and no other, rises by `2πi`.

## Main results

* `Ptolemy.IsCosetLog`: logarithms of the coordinates of four cosets.
* `Ptolemy.exists_smooth_log`: a smooth logarithm of a smooth path in `ℂ \ {0}`.
* `Ptolemy.exists_cosetLog_path`: generic quadruples are joined by smooth paths with logarithms.
* `Ptolemy.exists_cosetLog_meridian`: a loop around the zero set of one coordinate.
-/

noncomputable section

open Finset Matrix
open scoped ContDiff

namespace Ptolemy

variable {n : ℕ}

/-- The numbers `ℓ` are logarithms of the coordinates of the four cosets `q`. -/
def IsCosetLog (q : Fin 4 → SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n)
    (ℓ : Index n → ℂ) : Prop :=
  ∀ p : Index n, Complex.exp (ℓ p) = cosetDet q p.1

theorem eq_single_of_sum_eq {t : Fin 4 → ℕ} (ht : ∑ i, t i = n) {i : Fin 4} (hi : t i = n) :
    t = Pi.single i n := by
  funext l
  rcases eq_or_ne l i with rfl | hl
  · simp [hi]
  · rw [Pi.single_eq_of_ne hl]
    have h := Finset.sum_le_univ_sum_of_nonneg (f := t) (fun _ => Nat.zero_le _)
      (s := {i, l})
    rw [Finset.sum_pair hl.symm, hi, ht] at h
    omega

/-- A smooth path in `ℂ \ {0}` has a smooth logarithm with any given value at `0`. -/
theorem exists_smooth_log {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (h0 : ∀ u, f u ≠ 0) {w : ℂ}
    (hw : Complex.exp w = f 0) :
    ∃ L : ℝ → ℂ, ContDiff ℝ ∞ L ∧ L 0 = w ∧ ∀ u, Complex.exp (L u) = f u := by
  obtain ⟨hd, hf'⟩ := contDiff_infty_iff_deriv.1 hf
  have hc : ContDiff ℝ ∞ fun x => deriv f x / f x := by
    simp only [div_eq_mul_inv]
    exact hf'.mul (hf.inv h0)
  let L : ℝ → ℂ := fun u => w + ∫ x in (0 : ℝ)..u, deriv f x / f x
  have hL : ∀ u, HasDerivAt L (deriv f u / f u) u := fun u =>
    ((hc.continuous.integral_hasStrictDerivAt 0 u).hasDerivAt).const_add w
  have hL' : deriv L = fun x => deriv f x / f x := funext fun u => (hL u).deriv
  refine ⟨L, contDiff_infty_iff_deriv.2 ⟨fun u => (hL u).differentiableAt, hL'.symm ▸ hc⟩,
    by simp [L], fun u => ?_⟩
  have hder : ∀ x, HasDerivAt (fun x => f x * Complex.exp (-L x)) 0 x := fun x => by
    have h := (hd x).hasDerivAt.fun_mul ((hL x).fun_neg.cexp)
    have e : deriv f x * Complex.exp (-L x) +
        f x * (Complex.exp (-L x) * -(deriv f x / f x)) = 0 := by
      field_simp [h0 x]
      ring
    rwa [e] at h
  have h := is_const_of_deriv_eq_zero (fun x => (hder x).differentiableAt)
    (fun x => (hder x).deriv) u 0
  simp only [show L 0 = w by simp [L], Complex.exp_neg, hw, mul_inv_cancel₀ (h0 0)] at h
  field_simp at h
  exact h.symm

/-! ### Scaling columns -/

/-- The matrix with the column `j` multiplied by `a j`. -/
def scaleCols (a : ℕ → ℂ) (M : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun r c => a c * M r c

theorem det_scaleCols (a : ℕ → ℂ) (M : Matrix (Fin n) (Fin n) ℂ) :
    (scaleCols a M).det = (∏ c : Fin n, a c) * M.det :=
  det_mul_row (fun c : Fin n => a c) M

theorem colSeq_scaleCols (a : ℕ → ℂ) (M : Matrix (Fin n) (Fin n) ℂ) (j : ℕ) :
    colSeq (scaleCols a M) j = a j • colSeq M j := by
  by_cases h : j < n
  · ext r
    simp [colSeq, scaleCols, h]
  · simp [colSeq, h]

/-- The factor that puts the determinant back to `1`. -/
def detFactor (M : Matrix (Fin n) (Fin n) ℂ) (j : ℕ) : ℂ :=
  if j + 1 = n then M.det⁻¹ else 1

theorem det_scaleCols_detFactor [NeZero n] {M : Matrix (Fin n) (Fin n) ℂ} (h : M.det ≠ 0) :
    (scaleCols (detFactor M) M).det = 1 := by
  have hn := NeZero.pos n
  rw [det_scaleCols, Finset.prod_eq_single (f := fun c : Fin n => detFactor M c)
    (⟨n - 1, by omega⟩ : Fin n) (fun c _ hc => if_neg fun e => hc (Fin.ext (by simp; omega)))
    (fun h => absurd (Finset.mem_univ _) h)]
  simp [detFactor, show n - 1 + 1 = n by omega, h]

/-- A matrix with nonzero determinant, normalised in `SL(n, ℂ)` by its last column. -/
def normalizeDet [NeZero n] (M : Matrix (Fin n) (Fin n) ℂ) (h : M.det ≠ 0) :
    SpecialLinearGroup (Fin n) ℂ :=
  ⟨scaleCols (detFactor M) M, det_scaleCols_detFactor h⟩

/-- The coordinates at non-vertices do not see the last columns. -/
theorem cosetDet_normalizeDet [NeZero n] {M : Fin 4 → Matrix (Fin n) (Fin n) ℂ}
    (h : ∀ i, (M i).det ≠ 0) (p : Index n) :
    cosetDet (fun i => (normalizeDet (M i) (h i) :
      SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n)) p.1 =
      blockDet (fun i => colSeq (M i)) p.1 := by
  rw [← cosetDet_eq (A := fun i => normalizeDet (M i) (h i)) (fun _ _ => rfl) p.2.1]
  refine blockDet_congr p.2.1 fun i j hj => ?_
  have hle : p.1 i ≤ n := le_of_le_of_eq
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) p.2.1
  have := p.2.2 i
  simp only [normalizeDet, colSeq_scaleCols]
  rw [detFactor, if_neg (by omega), one_smul]

/-- Cosets are generic as soon as their coordinates at non-vertices are nonzero. -/
theorem cosetDet_ne_zero_of_index {q : Fin 4 → SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n}
    (h : ∀ p : Index n, cosetDet q p.1 ≠ 0) {t : Fin 4 → ℕ} (ht : ∑ i, t i = n) :
    cosetDet q t ≠ 0 := by
  by_cases hv : ∀ i, t i ≠ n
  · exact h ⟨t, ht, hv⟩
  · push Not at hv
    obtain ⟨i, hi⟩ := hv
    rw [eq_single_of_sum_eq ht hi, cosetDet_single]
    exact one_ne_zero

/-- The coordinates of cosets with logarithms are all nonzero. -/
theorem IsCosetLog.cosetDet_ne_zero
    {q : Fin 4 → SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n} {ℓ : Index n → ℂ}
    (h : IsCosetLog q ℓ) {t : Fin 4 → ℕ} (ht : ∑ i, t i = n) : cosetDet q t ≠ 0 :=
  cosetDet_ne_zero_of_index (fun p => h p ▸ Complex.exp_ne_zero _) ht

/-! ### Paths -/

theorem contDiff_det {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : E → Matrix (Fin n) (Fin n) ℂ}
    (hM : ∀ r c, ContDiff ℝ ∞ fun u => M u r c) : ContDiff ℝ ∞ fun u => (M u).det := by
  simp only [Matrix.det_apply']
  exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => hM _ _)

theorem contDiff_cosetDet {g : ℝ → Fin 4 → SpecialLinearGroup (Fin n) ℂ}
    (hg : ∀ i r c, ContDiff ℝ ∞ fun u => (g u i : Matrix (Fin n) (Fin n) ℂ) r c)
    {t : Fin 4 → ℕ} (ht : ∑ i, t i = n) :
    ContDiff ℝ ∞ fun u => cosetDet
      (fun i => (g u i : SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n)) t := by
  simp only [← cosetDet_eq (fun i (_ : t i ≠ 0) => rfl) ht]
  refine contDiff_det fun r k => ?_
  obtain ⟨i, j, hj, hk⟩ := exists_start_add (ht.symm ▸ k.2 : (k : ℕ) < ∑ l, t l)
  have hjn : j < n := lt_of_lt_of_le hj
    (ht ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  simp only [of_apply, hk, blockCol_start_add _ hj, colSeq_apply _ hjn]
  exact hg _ _ _

/-- **Connectedness**: smooth paths with logarithms between any two generic quadruples. -/
theorem exists_cosetLog_path [NeZero n]
    {q q' : Fin 4 → SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n} {ℓ : Index n → ℂ}
    (hℓ : IsCosetLog q ℓ) (hq' : ∀ t : Fin 4 → ℕ, ∑ i, t i = n → cosetDet q' t ≠ 0) :
    ∃ (g : ℝ → Fin 4 → SpecialLinearGroup (Fin n) ℂ) (L : ℝ → Index n → ℂ),
      (∀ i r c, ContDiff ℝ ∞ fun u => (g u i : Matrix (Fin n) (Fin n) ℂ) r c) ∧
      (∀ p, ContDiff ℝ ∞ fun u => L u p) ∧
      (∀ u, IsCosetLog (fun i => (g u i : SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n))
        (L u)) ∧
      (∀ i, (g 0 i : SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n) = q i) ∧
      (∀ i, (g 1 i : SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n) = q' i) ∧ L 0 = ℓ := by
  classical
  let A : Fin 4 → Matrix (Fin n) (Fin n) ℂ := fun i => ((q i).out : SpecialLinearGroup (Fin n) ℂ)
  let B : Fin 4 → Matrix (Fin n) (Fin n) ℂ := fun i => ((q' i).out : SpecialLinearGroup (Fin n) ℂ)
  let P : Fin 4 → Matrix (Fin n) (Fin n) (Polynomial ℂ) := fun i =>
    Matrix.of fun r c => Polynomial.C (A i r c) + Polynomial.X * Polynomial.C (B i r c - A i r c)
  let M : ℂ → Fin 4 → Matrix (Fin n) (Fin n) ℂ := fun z i =>
    Matrix.of fun r c => A i r c + z * (B i r c - A i r c)
  let S : Finset (Fin 4 → ℕ) :=
    (Fintype.piFinset fun _ : Fin 4 => range (n + 1)).filter fun t => ∑ i, t i = n
  have hS : ∀ t : Fin 4 → ℕ, ∑ i, t i = n → t ∈ S := fun t ht => by
    simp only [S, mem_filter, Fintype.mem_piFinset, mem_range]
    exact ⟨fun i => Nat.lt_succ_of_le
      (ht ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)), ht⟩
  let p : Polynomial ℂ := (∏ i, (P i).det) * ∏ t ∈ S,
    (Matrix.of fun r (k : Fin n) => blockCol (fun i j r => if h : j < n then P i r ⟨j, h⟩ else 0)
      t k r).det
  have heval : ∀ z i, (P i).map (Polynomial.eval z) = M z i := fun z i => by
    ext r c; simp [P, M]
  have hp : ∀ z, p.eval z = (∏ i, (M z i).det) *
      ∏ t ∈ S, blockDet (fun i => colSeq (M z i)) t := fun z => by
    simp only [p, Polynomial.eval_mul, Polynomial.eval_prod]
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ => ?_)
      (Finset.prod_congr rfl fun t _ => ?_)
    · rw [← Polynomial.coe_evalRingHom, RingHom.map_det, ← heval z i]
      rfl
    · rw [← Polynomial.coe_evalRingHom, RingHom.map_det, blockDet, seqDet]
      have ht' : ∑ i, t i = n := (Finset.mem_filter.1 ‹t ∈ S›).2
      congr 1
      ext r k
      obtain ⟨i, j, hj, hk⟩ := exists_start_add (ht'.symm ▸ k.2 : (k : ℕ) < ∑ l, t l)
      have hjn : j < n := lt_of_lt_of_le hj
        (ht' ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
      simp [hk, blockCol_start_add _ hj, colSeq_apply _ hjn, hjn, ← heval]
  have hM0 : M 0 = A := by funext i; ext r c; simp [M]
  have hM1 : M 1 = B := by funext i; ext r c; simp [M]
  have hp0 : p.eval 0 ≠ 0 := by
    rw [hp, hM0]
    refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.2 fun t ht => ?_)
    · simp [A, SpecialLinearGroup.det_coe]
    · exact hℓ.cosetDet_ne_zero (Finset.mem_filter.1 ht).2
  have hp1 : p.eval 1 ≠ 0 := by
    rw [hp, hM1]
    refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.2 fun t ht => ?_)
    · simp [B, SpecialLinearGroup.det_coe]
    · exact hq' t (Finset.mem_filter.1 ht).2
  -- a parabola through `0` and `1` that avoids the roots
  obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset
    (p.roots.toFinset.image fun r => r.im / (r.re * (1 - r.re)))
  let z : ℝ → ℂ := fun u => u + (s * (u * (1 - u)) : ℝ) * Complex.I
  have hz : ∀ u, p.eval (z u) ≠ 0 := fun u hu => by
    have hre : (z u).re = u := by simp [z]
    have him : (z u).im = s * (u * (1 - u)) := by simp [z]
    by_cases hu01 : u * (1 - u) = 0
    · rcases mul_eq_zero.1 hu01 with h | h
      · exact hp0 (by simpa [z, h] using hu)
      · exact hp1 (by simpa [z, show u = 1 by linarith] using hu)
    · refine hs (Finset.mem_image.2 ⟨z u, Multiset.mem_toFinset.2
        ((Polynomial.mem_roots fun h => hp0 (by simp [h])).2 hu), ?_⟩)
      rw [hre, him, mul_div_assoc, div_self hu01, mul_one]
  have hdet : ∀ u i, (M (z u) i).det ≠ 0 := fun u i h => hz u <| by
    rw [hp, Finset.prod_eq_zero (Finset.mem_univ i) h, zero_mul]
  let g : ℝ → Fin 4 → SpecialLinearGroup (Fin n) ℂ :=
    fun u i => normalizeDet (M (z u) i) (hdet u i)
  have hgen : ∀ u (t : Fin 4 → ℕ), ∑ i, t i = n → cosetDet
      (fun i => (g u i : SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n)) t ≠ 0 :=
    fun u t ht => cosetDet_ne_zero_of_index (fun p h => hz u <| by
      rw [cosetDet_normalizeDet] at h
      rw [hp, Finset.prod_eq_zero (hS p.1 p.2.1) h, mul_zero]) ht
  have hzc : ContDiff ℝ ∞ z := by
    refine Complex.ofRealCLM.contDiff.add (ContDiff.mul ?_ contDiff_const)
    exact Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul (contDiff_id.mul (contDiff_const.sub contDiff_id)))
  have hMc : ∀ i r c, ContDiff ℝ ∞ fun u => M (z u) i r c := fun i r c =>
    contDiff_const.add (hzc.mul contDiff_const)
  have hg : ∀ i r c, ContDiff ℝ ∞ fun u => (g u i : Matrix (Fin n) (Fin n) ℂ) r c := by
    intro i r c
    show ContDiff ℝ ∞ fun u => detFactor (M (z u) i) c * M (z u) i r c
    refine ContDiff.mul ?_ (hMc i r c)
    unfold detFactor
    split_ifs
    · exact (contDiff_det (hMc i)).inv fun u => hdet u i
    · exact contDiff_const
  have hend : ∀ u i, (M (z u) i).det = 1 →
      (g u i : Matrix (Fin n) (Fin n) ℂ) = M (z u) i := fun u i h => by
    ext r c
    simp [g, normalizeDet, scaleCols, detFactor, h]
  have h0 : ∀ i, g 0 i = (q i).out := fun i => Subtype.ext <| by
    rw [hend 0 i] <;> simp [z, hM0, A, SpecialLinearGroup.det_coe]
  have h1 : ∀ i, g 1 i = (q' i).out := fun i => Subtype.ext <| by
    rw [hend 1 i] <;> simp [z, hM1, B, SpecialLinearGroup.det_coe]
  have hstart : ∀ p : Index n, Complex.exp (ℓ p) = cosetDet
      (fun i => (g 0 i : SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n)) p.1 := fun p => by
    simp only [h0, QuotientGroup.out_eq', hℓ p]
  choose L hLc hL0 hL using fun p : Index n =>
    exists_smooth_log (contDiff_cosetDet hg p.2.1) (fun u => hgen u p.1 p.2.1) (hstart p)
  exact ⟨g, fun u p => L p u, hg, hLc, fun u p => hL p u, fun i => by rw [h0, QuotientGroup.out_eq'],
    fun i => by rw [h1, QuotientGroup.out_eq'], funext hL0⟩

/-! ### Columns on the moment curve -/

/-- The vector `(1, x, x², …)`. -/
def momentCol (n : ℕ) (x : ℂ) : Fin n → ℂ :=
  fun r => x ^ (r : ℕ)

/-- The parameter of the `j`-th column with label `a`. -/
def node (n a j : ℕ) : ℂ :=
  ((a * n + j : ℕ) : ℂ)

theorem eq_and_eq_of_node_eq {a b j l : ℕ} (hj : j < n) (hl : l < n)
    (h : node n a j = node n b l) : a = b ∧ j = l := by
  have hab := (Nat.cast_inj (R := ℂ)).1 h
  have h1 := congrArg (· / n) hab
  have h2 := congrArg (· % n) hab
  simp only [Nat.mul_comm _ n, Nat.mul_add_div (Nat.zero_lt_of_lt hj), Nat.div_eq_of_lt, hj, hl,
    add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt] at h1 h2
  exact ⟨h1, h2⟩

/-- Columns on the moment curve at different parameters are independent. -/
theorem det_momentCol_ne_zero {U : Fin n → ℂ} (hU : Function.Injective U) :
    (Matrix.of fun r k => momentCol n (U k) r).det ≠ 0 := by
  rw [show (Matrix.of fun r k => momentCol n (U k) r) = (vandermonde U).transpose by
    ext r k; simp [momentCol, vandermonde_apply], det_transpose]
  exact det_vandermonde_ne_zero_iff.2 hU

theorem le_of_sum_eq {t : Fin 4 → ℕ} (ht : ∑ i, t i = n) (i : Fin 4) : t i ≤ n :=
  le_of_le_of_eq (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) ht

/-- Blocks of moment columns with different labels have nonzero determinant. -/
theorem blockDet_momentCol_ne_zero {σ : Fin 4 → ℕ} (hσ : Function.Injective σ) {t : Fin 4 → ℕ}
    (ht : ∑ i, t i = n) :
    blockDet (fun i j => momentCol n (node n (σ i) j)) t ≠ 0 := by
  rw [blockDet, seqDet, show (Matrix.of fun r (k : Fin n) =>
      blockCol (fun i j => momentCol n (node n (σ i) j)) t k r) =
    Matrix.of fun r (k : Fin n) => momentCol n (blockCol (fun i => node n (σ i)) t k) r by
      ext r k; simp only [of_apply, blockCol]; split_ifs <;> rfl]
  refine det_momentCol_ne_zero fun k l hkl => ?_
  obtain ⟨i, j, hj, hk⟩ := exists_start_add (ht.symm ▸ k.2 : (k : ℕ) < ∑ l, t l)
  obtain ⟨i', j', hj', hl⟩ := exists_start_add (ht.symm ▸ l.2 : (l : ℕ) < ∑ l, t l)
  simp only [hk, hl, blockCol_start_add _ hj, blockCol_start_add _ hj'] at hkl
  obtain ⟨h1, rfl⟩ := eq_and_eq_of_node_eq (lt_of_lt_of_le hj (le_of_sum_eq ht i))
    (lt_of_lt_of_le hj' (le_of_sum_eq ht i')) hkl
  obtain rfl := hσ h1
  exact Fin.ext (hk.trans hl.symm)

theorem det_eq_blockDet_single (c : Fin 4 → ℕ → Fin n → ℂ) (i : Fin 4) :
    (Matrix.of fun r (j : Fin n) => c i j r).det = blockDet c (Pi.single i n) := by
  rw [blockDet, seqDet]
  congr 1
  ext r k
  have h := blockCol_start_add c (t := Pi.single i n) (i := i) (j := k) (by simp)
  rw [show blockStart (Pi.single i n) i = 0 from
    Finset.sum_eq_zero fun l _ => by by_cases hl : l = i <;> simp [hl], zero_add] at h
  simp [h]

theorem colSeq_of (c : ℕ → Fin n → ℂ) {j : ℕ} (h : j < n) :
    colSeq (Matrix.of fun r (l : Fin n) => c l r) j = c j := by
  ext r
  simp [colSeq, h]

/-- **Meridians**: around the zero set of each coordinate there is a smooth loop of generic
quadruples along which its logarithm rises by `2πi` and the other logarithms return. -/
theorem exists_cosetLog_meridian [NeZero n] (p : Index n) :
    ∃ (g : ℝ → Fin 4 → SpecialLinearGroup (Fin n) ℂ) (L : ℝ → Index n → ℂ),
      (∀ i r c, ContDiff ℝ ∞ fun u => (g u i : Matrix (Fin n) (Fin n) ℂ) r c) ∧
      (∀ q, ContDiff ℝ ∞ fun u => L u q) ∧
      (∀ u, IsCosetLog (fun i => (g u i : SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n))
        (L u)) ∧
      g 1 = g 0 ∧
      ∀ q, L 1 q = L 0 q + (if q = p then 1 else 0) * (2 * Real.pi * Complex.I) := by
  classical
  obtain ⟨i₀, hi₀⟩ : ∃ i, p.1 i ≠ 0 := by
    by_contra h
    push Not at h
    exact NeZero.ne n (by simpa [h] using p.2.1.symm)
  set j₀ := p.1 i₀ - 1 with hj₀
  let c : Fin 4 → ℕ → Fin n → ℂ := fun i j => momentCol n (node n i j)
  -- the columns with the last column in use at `i₀` replaced by `x`
  let cx : (Fin n → ℂ) → Fin 4 → ℕ → Fin n → ℂ := fun x i j =>
    if i = i₀ ∧ j = j₀ then x else c i j
  have hc : ∀ t : Fin 4 → ℕ, ∑ i, t i = n → blockDet c t ≠ 0 := fun t ht =>
    blockDet_momentCol_ne_zero Fin.val_injective ht
  have hout : ∀ (t : Fin 4 → ℕ) x, ∑ i, t i = n → t i₀ ≤ j₀ → blockDet (cx x) t = blockDet c t :=
    fun t x ht hle => blockDet_congr ht fun i j hj => if_neg fun h => by
      obtain ⟨rfl, rfl⟩ := h
      omega
  have hin : ∀ (t : Fin 4 → ℕ), ∑ i, t i = n → j₀ < t i₀ → ∃ (M : Matrix (Fin n) (Fin n) ℂ)
      (k₀ : Fin n), (∀ x, blockDet (cx x) t = (M.updateCol k₀ x).det) ∧
      (∀ i j, j < t i → ¬(i = i₀ ∧ j = j₀) → ∃ k, k ≠ k₀ ∧ ∀ r, M r k = c i j r) ∧
      ∀ y, (∀ i j, j < t i → ¬(i = i₀ ∧ j = j₀) → node n i j ≠ y) →
        (M.updateCol k₀ (momentCol n y)).det ≠ 0 := by
    intro t ht hlt
    have hk : ∀ i j, j < t i → blockStart t i + j < n := fun i j hj => by
      have := blockStart_add_le t i
      omega
    have hinj : ∀ i j i' j', j < t i → j' < t i' → blockStart t i + j = blockStart t i' + j' →
        i = i' ∧ j = j' := fun i j i' j' hj hj' e => by
      have h := congrArg (blockCol (fun a b => (a, b)) t) e
      rwa [blockCol_start_add _ hj, blockCol_start_add _ hj', Prod.mk.injEq] at h
    refine ⟨Matrix.of fun r k => blockCol c t k r, ⟨_, hk i₀ j₀ hlt⟩, fun x => ?_,
      fun i j hj hne => ⟨⟨_, hk i j hj⟩, fun e => hne (hinj _ _ _ _ hj hlt (congrArg Fin.val e)),
        fun r => by simp [blockCol_start_add _ hj]⟩, fun y hy => ?_⟩
    · rw [blockDet, seqDet]
      congr 1
      ext r k
      obtain ⟨i, j, hj, e⟩ := exists_start_add (ht.symm ▸ k.2 : (k : ℕ) < ∑ l, t l)
      rw [updateCol_apply, of_apply, of_apply, e, blockCol_start_add _ hj,
        blockCol_start_add _ hj]
      by_cases h : i = i₀ ∧ j = j₀
      · obtain ⟨rfl, rfl⟩ := h
        rw [if_pos (Fin.ext e)]
        simp [cx]
      · rw [if_neg fun e' => h (hinj _ _ _ _ hj hlt (e.symm.trans (congrArg Fin.val e')))]
        simp [cx, h]
    · let U : Fin n → ℂ := fun k => if (k : ℕ) = blockStart t i₀ + j₀ then y else
        blockCol (fun i => node n i) t k
      rw [show ((Matrix.of fun r (k : Fin n) => blockCol c t k r).updateCol ⟨_, hk i₀ j₀ hlt⟩
          (momentCol n y)) = Matrix.of fun r k => momentCol n (U k) r by
        ext r k
        simp only [updateCol_apply, of_apply, U, Fin.ext_iff]
        split_ifs
        · rfl
        · unfold blockCol; split_ifs <;> rfl]
      refine det_momentCol_ne_zero fun k l hkl => Fin.ext ?_
      obtain ⟨i, j, hj, e⟩ := exists_start_add (ht.symm ▸ k.2 : (k : ℕ) < ∑ l, t l)
      obtain ⟨i', j', hj', e'⟩ := exists_start_add (ht.symm ▸ l.2 : (l : ℕ) < ∑ l, t l)
      simp only [U, e, e', blockCol_start_add _ hj, blockCol_start_add _ hj'] at hkl
      by_cases h : blockStart t i + j = blockStart t i₀ + j₀ <;>
        by_cases h' : blockStart t i' + j' = blockStart t i₀ + j₀ <;>
          simp only [h, h', if_true, if_false] at hkl
      · omega
      · exact absurd hkl.symm (hy _ _ hj' fun e'' => h' (e''.1 ▸ e''.2 ▸ rfl))
      · exact absurd hkl (hy _ _ hj fun e'' => h (e''.1 ▸ e''.2 ▸ rfl))
      · obtain ⟨h1, rfl⟩ := eq_and_eq_of_node_eq (lt_of_lt_of_le hj (le_of_sum_eq ht i))
          (lt_of_lt_of_le hj' (le_of_sum_eq ht i')) hkl
        obtain rfl := Fin.ext h1
        rw [e, e']
  let S : Finset (Fin 4 → ℕ) :=
    (Fintype.piFinset fun _ : Fin 4 => range (n + 1)).filter fun t =>
      ∑ i, t i = n ∧ j₀ < t i₀
  let T : Finset (Fin 4) := univ.filter fun i => i ≠ i₀ ∧ p.1 i ≠ 0
  have hsum : ∀ (t : Fin 4 → ℕ), ∑ i, t i = n → j₀ < t i₀ →
      ∀ (f : Fin 4 → ℂ) (x : Fin 4 → Fin n → ℂ) (z : ℂ) (y : Fin n → ℂ),
        blockDet (cx ((∑ i ∈ T, f i • x i) + z • y)) t =
          ∑ i ∈ T, f i * blockDet (cx (x i)) t + z * blockDet (cx y) t := by
    intro t ht hlt f x z y
    obtain ⟨M, k₀, hM, -, -⟩ := hin t ht hlt
    let D : (Fin n → ℂ) →ₗ[ℂ] ℂ :=
      { toFun := fun x => (M.updateCol k₀ x).det
        map_add' := det_updateCol_add M k₀
        map_smul' := fun a x => by simp [det_updateCol_smul] }
    simp only [hM]
    change D _ = _
    simp [map_add, map_sum, D]
  have hself : blockDet (cx (c i₀ j₀)) = blockDet c := by
    rw [show cx (c i₀ j₀) = c from funext fun i => funext fun j => by
      simp only [cx]; split_ifs with h <;> simp [h]]
  let P : (Fin 4 → ℕ) → Polynomial ℂ := fun t =>
    ∑ i ∈ T, Polynomial.C (blockDet (cx (c i (p.1 i - 1))) t) * Polynomial.X ^ (i : ℕ)
  have hP : ∀ t ∈ S, t ≠ p.1 → P t ≠ 0 := by
    intro t ht hne
    simp only [S, mem_filter] at ht
    obtain ⟨i, hi⟩ : ∃ i, t i < p.1 i := by
      by_contra h
      push Not at h
      refine hne (funext fun i => le_antisymm ?_ (h i))
      by_contra h'
      have := Finset.sum_lt_sum (f := p.1) (g := t) (fun i _ => h i)
        ⟨i, Finset.mem_univ i, not_le.1 h'⟩
      rw [ht.2.1, p.2.1] at this
      exact lt_irrefl _ this
    have hii : i ≠ i₀ := fun e => by subst e; omega
    have hiT : i ∈ T := by simp [T, hii]; omega
    intro h0
    have h1 := congrArg (fun P => Polynomial.coeff P i) h0
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_zero] at h1
    rw [Finset.sum_eq_single i (fun l _ hl => if_neg fun e => hl (Fin.ext e.symm))
      (fun h => absurd hiT h), if_pos rfl] at h1
    obtain ⟨M, k₀, hM, -, hy⟩ := hin t ht.2.1 ht.2.2
    refine hy (node n i (p.1 i - 1)) (fun i' j hj _ e => ?_) ((hM _).symm.trans h1)
    obtain ⟨e1, e2⟩ := eq_and_eq_of_node_eq (lt_of_lt_of_le hj (le_of_sum_eq ht.2.1 i'))
      (by have := le_of_sum_eq p.2.1 i; omega) e
    obtain rfl := Fin.ext e1
    omega
  obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset (S.biUnion fun t => (P t).roots.toFinset)
  let v : Fin n → ℂ := ∑ i ∈ T, s ^ (i : ℕ) • c i (p.1 i - 1)
  let a : (Fin 4 → ℕ) → ℂ := fun t => blockDet (cx v) t
  have hv : ∀ t z, ∑ i, t i = n → j₀ < t i₀ →
      blockDet (cx (v + z • c i₀ j₀)) t = a t + z * blockDet c t := by
    intro t z ht hlt
    have h0 := hsum t ht hlt (fun i => s ^ (i : ℕ)) (fun i => c i (p.1 i - 1)) 0 0
    simp only [zero_smul, add_zero, zero_mul] at h0
    simp only [v, a, hsum t ht hlt, h0, hself]
  have ha : ∀ t, ∑ i, t i = n → j₀ < t i₀ → t ≠ p.1 → a t ≠ 0 := by
    intro t ht hlt hne h
    have hS : t ∈ S := by
      simp only [S, mem_filter, Fintype.mem_piFinset, mem_range]
      exact ⟨fun i => Nat.lt_succ_of_le (le_of_sum_eq ht i), ht, hlt⟩
    refine hs (Finset.mem_biUnion.2 ⟨t, hS, Multiset.mem_toFinset.2
      ((Polynomial.mem_roots (hP t hS hne)).2 ?_)⟩)
    have h0 := hsum t ht hlt (fun i => s ^ (i : ℕ)) (fun i => c i (p.1 i - 1)) 0 0
    simp only [zero_smul, add_zero, zero_mul] at h0
    simp only [a, v, h0] at h
    rw [Polynomial.IsRoot.def, ← h]
    simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hap : a p.1 = 0 := by
    have h0 := hsum p.1 p.2.1 (by omega) (fun i => s ^ (i : ℕ)) (fun i => c i (p.1 i - 1)) 0 0
    simp only [zero_smul, add_zero, zero_mul] at h0
    simp only [a, v, h0]
    refine Finset.sum_eq_zero fun i hi => ?_
    obtain ⟨M, k₀, hM, hcol, -⟩ := hin p.1 p.2.1 (by omega)
    simp only [T, mem_filter] at hi
    obtain ⟨k, hk, e⟩ := hcol i (p.1 i - 1) (by omega) fun e => hi.2.1 e.1
    rw [hM, det_zero_of_column_eq hk fun r => by simp [hk, e r], mul_zero]
  -- a circle small enough
  let N : ℝ := 1 + ∑ t ∈ S, ‖blockDet c t / a t‖
  have hN : 0 < N := by positivity
  let z : ℝ → ℂ := fun u => (N⁻¹ : ℝ) * Complex.exp (u * (2 * Real.pi * Complex.I))
  have hznorm : ∀ u, ‖z u‖ = N⁻¹ := fun u => by
    simp [z, Complex.norm_exp, abs_of_pos, hN]
  have hz0 : ∀ u, z u ≠ 0 := fun u => by simp [z, hN.ne']
  have hsmall : ∀ u t, ∑ i, t i = n → j₀ < t i₀ →
      1 + z u * (blockDet c t / a t) ∈ Complex.slitPlane := by
    intro u t ht hlt
    have hS : t ∈ S := by
      simp only [S, mem_filter, Fintype.mem_piFinset, mem_range]
      exact ⟨fun i => Nat.lt_succ_of_le (le_of_sum_eq ht i), ht, hlt⟩
    have h1 : ‖z u * (blockDet c t / a t)‖ < 1 := by
      rw [norm_mul, hznorm, inv_mul_lt_iff₀ hN, mul_one]
      have := Finset.single_le_sum (f := fun t => ‖blockDet c t / a t‖)
        (fun _ _ => norm_nonneg _) hS
      simp only [N]
      linarith
    refine Complex.mem_slitPlane_iff.2 (Or.inl ?_)
    have := (abs_le.1 (Complex.abs_re_le_norm (z u * (blockDet c t / a t)))).1
    simp only [Complex.add_re, Complex.one_re]
    linarith
  have hzc : ContDiff ℝ ∞ z := contDiff_const.mul
    (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp
  have hz1 : z 1 = z 0 := by simp [z, Complex.exp_two_pi_mul_I]
  let M : ℝ → Fin 4 → Matrix (Fin n) (Fin n) ℂ := fun u i =>
    Matrix.of fun r l => cx (v + z u • c i₀ j₀) i l r
  have hval : ∀ u t, ∑ i, t i = n → j₀ < t i₀ → t ≠ p.1 →
      a t + z u * blockDet c t ≠ 0 := fun u t ht hlt hne => by
    rw [show a t + z u * blockDet c t = a t * (1 + z u * (blockDet c t / a t)) by
      field_simp [ha t ht hlt hne]]
    exact mul_ne_zero (ha t ht hlt hne) (Complex.slitPlane_ne_zero (hsmall u t ht hlt))
  have hdet : ∀ u i, (M u i).det ≠ 0 := by
    intro u i
    show (Matrix.of fun r (l : Fin n) => cx (v + z u • c i₀ j₀) i l r).det ≠ 0
    rw [det_eq_blockDet_single]
    have hs : ∑ l, (Pi.single i n : Fin 4 → ℕ) l = n := by simp
    by_cases hlt : j₀ < (Pi.single i n : Fin 4 → ℕ) i₀
    · rw [hv _ _ hs hlt]
      exact hval u _ hs hlt fun e => p.2.2 i (by rw [← e]; simp)
    · rw [hout _ _ hs (not_lt.1 hlt)]
      exact hc _ hs
  let L : ℝ → Index n → ℂ := fun u q =>
    if q = p then Complex.log ((N⁻¹ : ℝ) * blockDet c p.1) + u * (2 * Real.pi * Complex.I)
    else if j₀ < q.1 i₀ then
      Complex.log (a q.1) + Complex.log (1 + z u * (blockDet c q.1 / a q.1))
    else Complex.log (blockDet c q.1)
  refine ⟨fun u i => normalizeDet (M u i) (hdet u i), L, fun i r l => ?_, fun q => ?_,
    fun u q => ?_, ?_, fun q => ?_⟩
  · have hMc : ∀ i r l, ContDiff ℝ ∞ fun u => M u i r l := fun i r l => by
      show ContDiff ℝ ∞ fun u => cx (v + z u • c i₀ j₀) i l r
      simp only [cx]
      split_ifs
      · exact contDiff_const.add (hzc.mul contDiff_const)
      · exact contDiff_const
    show ContDiff ℝ ∞ fun u => detFactor (M u i) l * M u i r l
    refine ContDiff.mul ?_ (hMc i r l)
    unfold detFactor
    split_ifs
    · exact (contDiff_det (hMc i)).inv fun u => hdet u i
    · exact contDiff_const
  · simp only [L]
    split_ifs with h h'
    · exact contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const)
    · refine contDiff_const.add (contDiff_iff_contDiffAt.2 fun u => ?_)
      exact ((Complex.contDiffAt_log (hsmall u q.1 q.2.1 h')).restrict_scalars ℝ).comp u
        ((contDiff_const.add (hzc.mul contDiff_const)).contDiffAt)
    · exact contDiff_const
  · rw [cosetDet_normalizeDet, blockDet_congr (c' := cx (v + z u • c i₀ j₀)) q.2.1
      fun i j hj => colSeq_of _ (lt_of_lt_of_le hj (le_of_sum_eq q.2.1 i))]
    simp only [L]
    split_ifs with h h'
    · subst h
      rw [hv _ _ q.2.1 (by omega), hap, zero_add, Complex.exp_add,
        Complex.exp_log (mul_ne_zero (by simpa using hN.ne') (hc _ q.2.1))]
      simp only [z]
      ring
    · have hne : q.1 ≠ p.1 := fun e => h (Subtype.ext e)
      have ha' := ha q.1 q.2.1 h' hne
      rw [hv _ _ q.2.1 h', Complex.exp_add, Complex.exp_log ha',
        Complex.exp_log (Complex.slitPlane_ne_zero (hsmall u q.1 q.2.1 h'))]
      field_simp
    · rw [hout _ _ q.2.1 (not_lt.1 h'), Complex.exp_log (hc _ q.2.1)]
  · funext i
    simp only [M, hz1]
  · simp only [L]
    split_ifs <;> simp [hz1]

end Ptolemy

end
