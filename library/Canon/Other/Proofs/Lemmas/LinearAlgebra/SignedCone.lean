import Mathlib.Data.Sign.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Signed simplicial cones

The cone spanned by as many vectors as the dimension counts with the sign of their determinant at
the points of its interior. For vectors in an open half space the counts of the faces of one
vector more cancel, so the count of a chain of cones is constant on a convex set that the boundary
misses.

## Main results

* `Canon.sum_coneSign_succAbove`: the relation among the faces of one vector more.
* `Canon.coneChain_eq_of_convex`: a chain is constant on a convex set missed by its boundary.
-/

noncomputable section

open Finset Matrix

namespace Canon

variable {n : ℕ}

/-- The determinant with the `k`-th row replaced by `x`. -/
def coneMinor (v : Fin n → Fin n → ℝ) (x : Fin n → ℝ) (k : Fin n) : ℝ :=
  (Matrix.updateRow (Matrix.of v) k x).det

open Classical in
/-- The sign of the determinant on the interior of the cone spanned by the vectors, else zero. -/
def coneSign (v : Fin n → Fin n → ℝ) (x : Fin n → ℝ) : ℤ :=
  if ∀ k, 0 < (Matrix.of v).det * coneMinor v x k then (SignType.sign (Matrix.of v).det : ℤ) else 0

theorem coneMinor_sum (v : Fin n → Fin n → ℝ) (c : Fin n → ℝ) (k : Fin n) :
    coneMinor v (∑ l, c l • v l) k = c k * (Matrix.of v).det := by
  rw [coneMinor, show (∑ l, c l • v l) = ∑ l, c l • Matrix.of v l from rfl,
    Matrix.det_updateRow_sum, smul_eq_mul]

theorem exists_coords {v : Fin n → Fin n → ℝ} (hv : (Matrix.of v).det ≠ 0) (x : Fin n → ℝ) :
    ∃ c : Fin n → ℝ, ∑ l, c l • v l = x := by
  refine ⟨x ᵥ* (Matrix.of v)⁻¹, ?_⟩
  have h := Matrix.vecMul_vecMul x (Matrix.of v)⁻¹ (Matrix.of v)
  rw [Matrix.nonsing_inv_mul _ (Ne.isUnit hv), Matrix.vecMul_one] at h
  conv_rhs => rw [← h]
  ext j
  simp [Matrix.vecMul, dotProduct, Finset.sum_apply]

theorem coneSign_sum {v : Fin n → Fin n → ℝ} (hv : (Matrix.of v).det ≠ 0) (c : Fin n → ℝ) :
    coneSign v (∑ l, c l • v l) =
      if ∀ k, 0 < c k then (SignType.sign (Matrix.of v).det : ℤ) else 0 := by
  unfold coneSign
  refine if_congr (forall_congr' fun k => ?_) rfl rfl
  rw [coneMinor_sum, mul_left_comm]
  exact mul_pos_iff_of_pos_right (mul_self_pos.2 hv)

theorem coneSign_eq_zero_of_det_eq_zero [NeZero n] {v : Fin n → Fin n → ℝ}
    (hv : (Matrix.of v).det = 0) (x : Fin n → ℝ) : coneSign v x = 0 :=
  if_neg fun h => by simpa [hv] using h 0

/-- Positive multiples of the vectors have the same count. -/
theorem coneSign_smul {v : Fin n → Fin n → ℝ} {c : Fin n → ℝ} (hc : ∀ k, 0 < c k)
    {a : ℝ} (ha : 0 < a) (x : Fin n → ℝ) :
    coneSign (fun k => c k • v k) (a • x) = coneSign v x := by
  have hdet : (Matrix.of fun k => c k • v k).det = (∏ k, c k) * (Matrix.of v).det := by
    rw [← Matrix.det_mul_column c (Matrix.of v)]
    rfl
  have hminor : ∀ k, coneMinor (fun k => c k • v k) (a • x) k =
      (∏ l, Function.update c k a l) * coneMinor v x k := fun k => by
    rw [coneMinor, coneMinor, ← Matrix.det_mul_column]
    congr 1
    ext p q
    rcases eq_or_ne p k with rfl | hp <;> simp [*]
  have hP : 0 < ∏ k, c k := Finset.prod_pos fun k _ => hc k
  unfold coneSign
  refine if_congr (forall_congr' fun k => ?_) ?_ rfl
  · have hQ : 0 < ∏ l, Function.update c k a l := Finset.prod_pos fun l _ => by
      rcases eq_or_ne l k with rfl | hl <;> simp [*]
    rw [hdet, hminor, mul_mul_mul_comm]
    exact mul_pos_iff_of_pos_left (mul_pos hP hQ)
  · rw [hdet, sign_mul, sign_pos hP, one_mul]

/-- A linear map of positive determinant keeps the count. -/
theorem coneSign_map {A : Matrix (Fin n) (Fin n) ℝ} (hA : 0 < A.det) (v : Fin n → Fin n → ℝ)
    (x : Fin n → ℝ) : coneSign (fun k => A *ᵥ v k) (A *ᵥ x) = coneSign v x := by
  have hdet : ∀ u : Fin n → Fin n → ℝ,
      (Matrix.of fun k => A *ᵥ u k).det = A.det * (Matrix.of u).det := fun u => by
    rw [mul_comm, ← Matrix.det_transpose A, ← Matrix.det_mul]
    congr 1
    ext p q
    simp [Matrix.mulVec, Matrix.mul_apply, dotProduct, mul_comm]
  have hminor : ∀ k, coneMinor (fun k => A *ᵥ v k) (A *ᵥ x) k = A.det * coneMinor v x k :=
    fun k => by
      rw [coneMinor, coneMinor,
        show (Matrix.of v).updateRow k x = Matrix.of (Function.update v k x) from rfl, ← hdet]
      congr 1
      ext p q
      rcases eq_or_ne p k with rfl | hp <;> simp [*]
  unfold coneSign
  refine if_congr (forall_congr' fun k => ?_) ?_ rfl
  · rw [hdet, hminor, mul_mul_mul_comm]
    exact mul_pos_iff_of_pos_left (mul_pos hA hA)
  · rw [hdet, sign_mul, sign_pos hA, one_mul]

/-- Off the counted points the count is zero, and it is never more than one in absolute value. -/
theorem abs_coneSign_le (v : Fin n → Fin n → ℝ) (x : Fin n → ℝ) : |coneSign v x| ≤ 1 := by
  unfold coneSign
  split_ifs
  · cases SignType.sign (Matrix.of v).det <;> simp
  · simp

/-- Off the hyperplanes of the faces of the vectors. -/
def IsOffFaces (v : Fin n → Fin n → ℝ) (x : Fin n → ℝ) : Prop :=
  (Matrix.of v).det ≠ 0 → ∀ k, coneMinor v x k ≠ 0

theorem sum_det_succAbove_mul (v : Fin (n + 1) → Fin n → ℝ) (j : Fin n) :
    ∑ i : Fin (n + 1), (-1 : ℝ) ^ (i : ℕ) * v i j * (Matrix.of (v ∘ i.succAbove)).det = 0 := by
  have h := Matrix.det_succ_column_zero (Matrix.of fun i => Fin.cons (v i j) (v i) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
  rw [Matrix.det_zero_of_column_eq (i := 0) (j := j.succ) (Fin.succ_ne_zero j).symm
    fun i => by simp] at h
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h.symm
  congr 2

/-- In a half space the counts of the faces of one vector more than the dimension cancel. -/
theorem sum_coneSign_succAbove [NeZero n] (v : Fin (n + 1) → Fin n → ℝ)
    (τ : (Fin n → ℝ) →ₗ[ℝ] ℝ) (hτ : ∀ i, 0 < τ (v i)) {x : Fin n → ℝ}
    (hx : ∀ i : Fin (n + 1), IsOffFaces (v ∘ i.succAbove) x) :
    ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) * coneSign (v ∘ i.succAbove) x = 0 := by
  classical
  set d : Fin (n + 1) → ℝ := fun i => (Matrix.of (v ∘ i.succAbove)).det with hd
  set μ : Fin (n + 1) → ℝ := fun i => (-1) ^ (i : ℕ) * d i with hμ
  by_cases h0 : ∀ i, d i = 0
  · exact Finset.sum_eq_zero fun i _ => by rw [coneSign_eq_zero_of_det_eq_zero (h0 i), mul_zero]
  push Not at h0
  obtain ⟨i₀, hi₀⟩ := h0
  have hrel : ∑ i, μ i • v i = 0 := by
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [← sum_det_succAbove_mul v j]
    exact Finset.sum_congr rfl fun i _ => by simp only [hμ, hd]; ring
  obtain ⟨c, hc⟩ := exists_coords hi₀ x
  set t : Fin (n + 1) → ℝ := Fin.insertNth i₀ 0 c with ht
  have htx : ∑ i, t i • v i = x := by
    rw [Fin.sum_univ_succAbove _ i₀]
    simpa [ht, Function.comp] using hc
  have hμ0 : ∀ i, μ i = 0 ↔ d i = 0 := fun i => by simp [hμ]
  set s : Fin (n + 1) → ℝ := fun i => -t i / μ i with hs
  have hcoord : ∀ i, ∑ l, (t (i.succAbove l) + s i * μ (i.succAbove l)) • v (i.succAbove l) = x ∨
      μ i = 0 := fun i => by
    rcases eq_or_ne (μ i) 0 with h | h
    · exact Or.inr h
    left
    have hall : ∑ j, (t j + s i * μ j) • v j = x := by
      simp only [add_smul, Finset.sum_add_distrib, ← smul_smul, ← Finset.smul_sum, hrel, smul_zero,
        add_zero, htx]
    rwa [Fin.sum_univ_succAbove _ i, show t i + s i * μ i = 0 by simp only [hs]; field_simp; ring,
      zero_smul, zero_add] at hall
  have hne : ∀ i j, μ i ≠ 0 → j ≠ i → t j + s i * μ j ≠ 0 := fun i j hi hj h => by
    obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hj
    refine hx i ((hμ0 i).not.1 hi) l ?_
    rw [← (hcoord i).resolve_right hi]
    show coneMinor (v ∘ i.succAbove) _ l = 0
    rw [show (∑ l, (t (i.succAbove l) + s i * μ (i.succAbove l)) • v (i.succAbove l)) =
      ∑ l, (t (i.succAbove l) + s i * μ (i.succAbove l)) • (v ∘ i.succAbove) l from rfl,
      coneMinor_sum, h, zero_mul]
  have hterm : ∀ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) * coneSign (v ∘ i.succAbove) x =
      if ∀ j, j ≠ i → 0 < t j + s i * μ j then (SignType.sign (μ i) : ℤ) else 0 := fun i => by
    rcases eq_or_ne (μ i) 0 with h | h
    · rw [coneSign_eq_zero_of_det_eq_zero ((hμ0 i).1 h), mul_zero, h, sign_zero]
      simp
    have hd' : (Matrix.of (v ∘ i.succAbove)).det ≠ 0 := (hμ0 i).not.1 h
    conv_lhs => rw [← (hcoord i).resolve_right h,
      show (∑ l, (t (i.succAbove l) + s i * μ (i.succAbove l)) • v (i.succAbove l)) =
        ∑ l, (t (i.succAbove l) + s i * μ (i.succAbove l)) • (v ∘ i.succAbove) l from rfl,
      coneSign_sum hd']
    rw [mul_ite, mul_zero]
    refine if_congr ⟨fun hk j hj => ?_, fun hk k => hk _ (Fin.succAbove_ne i k)⟩ ?_ rfl
    · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hj
      exact hk l
    · show _ = ((SignType.sign (μ i)) : ℤ)
      simp only [hμ, hd]
      rcases Nat.even_or_odd (i : ℕ) with hev | hev <;>
        simp [hev.neg_one_pow, Left.sign_neg]
  simp only [hterm]
  -- both signs occur
  have hsum : ∑ i, μ i * τ (v i) = 0 := by
    simpa [map_sum] using congrArg τ hrel
  obtain ⟨p₀, hp₀⟩ : ∃ i, 0 < μ i := by
    obtain ⟨i, -, hi⟩ := Finset.exists_pos_of_sum_zero_of_exists_nonzero _ hsum
      ⟨i₀, Finset.mem_univ _, mul_ne_zero ((hμ0 i₀).not.2 hi₀) (hτ i₀).ne'⟩
    exact ⟨i, pos_of_mul_pos_left hi (hτ i).le⟩
  obtain ⟨q₀, hq₀⟩ : ∃ i, μ i < 0 := by
    obtain ⟨i, -, hi⟩ := Finset.exists_pos_of_sum_zero_of_exists_nonzero (fun i => -(μ i * τ (v i)))
      (by rw [Finset.sum_neg_distrib, hsum, neg_zero] : ∑ i, -(μ i * τ (v i)) = 0)
      ⟨i₀, Finset.mem_univ _, neg_ne_zero.2 (mul_ne_zero ((hμ0 i₀).not.2 hi₀) (hτ i₀).ne')⟩
    exact ⟨i, neg_of_mul_neg_left (neg_pos.1 hi) (hτ i).le⟩
  obtain ⟨p, hp, hpmax⟩ := Finset.exists_max_image (univ.filter fun i => 0 < μ i) s
    ⟨p₀, by simpa⟩
  obtain ⟨q, hq, hqmin⟩ := Finset.exists_min_image (univ.filter fun i => μ i < 0) s
    ⟨q₀, by simpa⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hq hpmax hqmin
  have hform : ∀ i j, μ j ≠ 0 → t j + s i * μ j = (s i - s j) * μ j := fun i j hj => by
    simp only [hs]; field_simp; ring
  let C : Prop := (∀ j, μ j = 0 → 0 < t j) ∧ s p < s q
  have hC : ∀ i, μ i ≠ 0 → ((∀ j, j ≠ i → 0 < t j + s i * μ j) ↔ C ∧ (i = p ∨ i = q)) := by
    intro i hi
    constructor
    · intro h
      have hz : ∀ j, μ j = 0 → 0 < t j := fun j hj => by
        simpa [hj] using h j (by rintro rfl; exact hi hj)
      rcases hi.lt_or_gt with hneg | hpos
      · have hiq : i = q := by
          by_contra hne'
          have := h q (Ne.symm hne')
          rw [hform i q hq.ne] at this
          have := hqmin i hneg
          nlinarith
        have := h p (by rintro rfl; linarith)
        rw [hform i p hp.ne'] at this
        refine ⟨⟨hz, ?_⟩, Or.inr hiq⟩
        subst hiq
        nlinarith
      · have hip : i = p := by
          by_contra hne'
          have := h p (Ne.symm hne')
          rw [hform i p hp.ne'] at this
          have := hpmax i hpos
          nlinarith
        have := h q (by rintro rfl; linarith)
        rw [hform i q hq.ne] at this
        refine ⟨⟨hz, ?_⟩, Or.inl hip⟩
        subst hip
        nlinarith
    · rintro ⟨⟨hz, hpq⟩, hi'⟩ j hj
      have h1 := hne i j hi hj
      rcases eq_or_ne (μ j) 0 with h | h
      · simpa [h] using hz j h
      rw [hform i j h] at h1 ⊢
      refine lt_of_le_of_ne ?_ (Ne.symm h1)
      rcases h.lt_or_gt with hneg | hpos
      · refine mul_nonneg_of_nonpos_of_nonpos ?_ hneg.le
        have := hqmin j hneg
        rcases hi' with rfl | rfl <;> linarith
      · refine mul_nonneg ?_ hpos.le
        have := hpmax j hpos
        rcases hi' with rfl | rfl <;> linarith
  have hpq : p ≠ q := fun h => by subst h; linarith
  rw [← Finset.sum_subset (Finset.subset_univ {p, q}) fun i _ hi => ?_, Finset.sum_pair hpq]
  · simp [hC p hp.ne', hC q hq.ne, sign_pos hp, sign_neg hq]
    split_ifs <;> simp
  · rcases eq_or_ne (μ i) 0 with h | h
    · simp [h]
    · rw [if_neg]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      rw [hC i h]
      tauto

/-- The formal boundary of a chain of tuples. -/
def tupleBoundary {V : Type*} (n : ℕ) :
    ((Fin (n + 1) → V) →₀ ℤ) →ₗ[ℤ] (Fin n → V) →₀ ℤ :=
  Finsupp.linearCombination ℤ fun v =>
    ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • Finsupp.single (v ∘ i.succAbove) 1

/-- The count at a point of a chain of cones. -/
def coneChain (x : Fin n → ℝ) : ((Fin n → Fin n → ℝ) →₀ ℤ) →ₗ[ℤ] ℤ :=
  Finsupp.linearCombination ℤ fun v => coneSign v x

/-- A chain is the join of its boundary with a point in general position. -/
theorem coneChain_eq_join {m : ℕ} (z : (Fin (m + 1) → Fin (m + 1) → ℝ) →₀ ℤ)
    (τ : (Fin (m + 1) → ℝ) →ₗ[ℝ] ℝ) (hz : ∀ v ∈ z.support, ∀ i, 0 < τ (v i))
    {o x : Fin (m + 1) → ℝ} (ho : 0 < τ o) (hx : ∀ v ∈ z.support, IsOffFaces v x)
    (hox : ∀ v ∈ z.support, ∀ i : Fin (m + 1), IsOffFaces (Fin.cons o (v ∘ i.succAbove)) x) :
    coneChain x z = Finsupp.linearCombination ℤ
      (fun w => coneSign (Fin.cons o w : Fin (m + 1) → Fin (m + 1) → ℝ) x) (tupleBoundary m z) := by
  have hb : tupleBoundary m z = ∑ v ∈ z.support, z v •
      ∑ i : Fin (m + 1), (-1 : ℤ) ^ (i : ℕ) • Finsupp.single (v ∘ i.succAbove) 1 := by
    rw [tupleBoundary, Finsupp.linearCombination_apply, Finsupp.sum]
  rw [hb, coneChain, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun v hv => ?_
  simp only [map_zsmul, map_sum, Finsupp.linearCombination_single, smul_eq_mul, one_mul]
  congr 1
  have hface : ∀ i : Fin (m + 1),
      (Fin.cons o v : Fin (m + 2) → Fin (m + 1) → ℝ) ∘ i.succ.succAbove =
        Fin.cons o (v ∘ i.succAbove) := fun i => by
    funext k
    refine Fin.cases ?_ (fun k => ?_) k <;> simp
  have h := sum_coneSign_succAbove (Fin.cons o v : Fin (m + 2) → Fin (m + 1) → ℝ) τ
    (fun i => Fin.cases (by simpa using ho) (fun k => by simpa using hz v hv k) i)
    (x := x) (fun i => Fin.cases (by simpa [Fin.succAbove_zero] using hx v hv)
      (fun k => by rw [hface]; exact hox v hv k) i)
  rw [Fin.sum_univ_succ] at h
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero, Fin.cons_comp_succ, hface,
    Fin.val_succ, pow_succ, mul_neg_one, neg_mul, Finset.sum_neg_distrib] at h
  linarith

/-- A vector is off the hyperplane spanned by independent vectors one fewer than the dimension. -/
def IsOffSpan {m : ℕ} (w : Fin m → Fin (m + 1) → ℝ) (x : Fin (m + 1) → ℝ) : Prop :=
  ∀ e, (Matrix.of (Fin.cons e w : Fin (m + 1) → Fin (m + 1) → ℝ)).det ≠ 0 →
    (Matrix.of (Fin.cons x w : Fin (m + 1) → Fin (m + 1) → ℝ)).det ≠ 0

/-- The determinant of the vectors with the `i`-th moved to the front and replaced. -/
theorem det_cons_comp_succAbove {m : ℕ} (v : Fin (m + 1) → Fin (m + 1) → ℝ) (i : Fin (m + 1))
    (e : Fin (m + 1) → ℝ) :
    (Matrix.of (Fin.cons e (v ∘ i.succAbove) : Fin (m + 1) → Fin (m + 1) → ℝ)).det =
      (-1) ^ (i : ℕ) * coneMinor v e i := by
  rw [coneMinor]
  have hM : (Matrix.of (Fin.cons e (v ∘ i.succAbove) : Fin (m + 1) → Fin (m + 1) → ℝ)) =
      (Matrix.updateRow (Matrix.of v) i e).submatrix (Fin.cycleRange i).symm id := by
    ext a b
    refine Fin.cases ?_ (fun a => ?_) a <;>
      simp [Fin.cycleRange_symm_zero, Fin.cycleRange_symm_succ, Fin.succAbove_ne]
  rw [hM, Matrix.det_permute, Equiv.Perm.sign_symm, Fin.sign_cycleRange]
  simp

/-- A vector off the spans of the faces of a tuple is off its faces. -/
theorem isOffFaces_of_isOffSpan {m : ℕ} {v : Fin (m + 1) → Fin (m + 1) → ℝ}
    {x : Fin (m + 1) → ℝ} (h : ∀ i : Fin (m + 1), IsOffSpan (v ∘ i.succAbove) x) :
    IsOffFaces v x := fun hv i hi => by
  have h' := h i (v i) (by
    rw [det_cons_comp_succAbove, coneMinor, show v i = Matrix.of v i from rfl,
      Matrix.updateRow_eq_self]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hv)
  rw [det_cons_comp_succAbove, hi, mul_zero] at h'
  exact h' rfl

/-- The members of the boundary are faces. -/
theorem exists_face_of_mem_tupleBoundary {V : Type*} {m : ℕ} {z : (Fin (m + 1) → V) →₀ ℤ}
    {w : Fin m → V} (hw : w ∈ (tupleBoundary m z).support) :
    ∃ v ∈ z.support, ∃ i : Fin (m + 1), v ∘ i.succAbove = w := by
  classical
  rw [tupleBoundary, Finsupp.linearCombination_apply, Finsupp.sum] at hw
  obtain ⟨v, hv, hw⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hw)
  obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum (Finsupp.support_smul hw))
  exact ⟨v, hv, i, (Finset.mem_singleton.1 (Finsupp.support_single_subset
    (Finsupp.support_smul hi))).symm⟩

/-- The count of a chain is constant on a convex set that the cones of its boundary miss. -/
theorem coneChain_eq_of_convex {m : ℕ} (z : (Fin (m + 1) → Fin (m + 1) → ℝ) →₀ ℤ)
    (τ : (Fin (m + 1) → ℝ) →ₗ[ℝ] ℝ) (hz : ∀ v ∈ z.support, ∀ i, 0 < τ (v i))
    {B : Set (Fin (m + 1) → ℝ)} (hB : Convex ℝ B)
    (hbd : ∀ w ∈ (tupleBoundary m z).support, ∀ c : Fin m → ℝ, (∀ k, 0 ≤ c k) →
      ∑ k, c k • w k ∉ B)
    {x y : Fin (m + 1) → ℝ} (hxB : x ∈ B) (hyB : y ∈ B) (hτx : 0 < τ x)
    (hx : ∀ v ∈ z.support, ∀ i : Fin (m + 1), IsOffSpan (v ∘ i.succAbove) x)
    (hy : ∀ v ∈ z.support, ∀ i : Fin (m + 1), IsOffSpan (v ∘ i.succAbove) y)
    (hxy : ∀ v ∈ z.support, ∀ i : Fin (m + 1), ∀ k : Fin m,
      (Matrix.of (Fin.cons x (v ∘ i.succAbove) : Fin (m + 1) → Fin (m + 1) → ℝ)).det ≠ 0 →
      coneMinor (Fin.cons x (v ∘ i.succAbove)) y k.succ ≠ 0) :
    coneChain x z = coneChain y z := by
  obtain ⟨ε, hε, hτo⟩ : ∃ ε : ℝ, 0 < ε ∧ 0 < τ (x + ε • (x - y)) := by
    have : Continuous fun ε : ℝ => τ x + ε * τ (x - y) := by fun_prop
    obtain ⟨ε, h1, h2⟩ := (((this.tendsto' 0 (τ x) (by simp)).eventually
      (lt_mem_nhds hτx)).filter_mono nhdsWithin_le_nhds |>.and
        (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0))).exists
    exact ⟨ε, h2, by simpa using h1⟩
  set o := x + ε • (x - y) with ho
  have hε1 : (1 + ε) ≠ 0 := by positivity
  have hxo : x = (1 + ε)⁻¹ • o + (ε * (1 + ε)⁻¹) • y := by
    rw [ho]
    match_scalars <;> first | (field_simp; ring) | field_simp
  have htop : ∀ (w : Fin m → Fin (m + 1) → ℝ) (a : Fin (m + 1) → ℝ),
      coneMinor (Fin.cons o w) a 0 =
        (Matrix.of (Fin.cons a w : Fin (m + 1) → Fin (m + 1) → ℝ)).det := fun w a => by
    rw [coneMinor]
    congr 1
    ext p q
    refine Fin.cases ?_ (fun p => ?_) p <;> simp
  -- the coordinates of the two points in the frame of `o` and a face
  have hcoord : ∀ v ∈ z.support, ∀ i : Fin (m + 1),
      (Matrix.of (Fin.cons o (v ∘ i.succAbove) : Fin (m + 1) → Fin (m + 1) → ℝ)).det ≠ 0 →
      ∃ c d : Fin (m + 1) → ℝ, (∀ l, c l ≠ 0) ∧ (∀ l, d l ≠ 0) ∧
        y = ∑ l, c l • (Fin.cons o (v ∘ i.succAbove) : Fin (m + 1) → Fin (m + 1) → ℝ) l ∧
        x = ∑ l, d l • (Fin.cons o (v ∘ i.succAbove) : Fin (m + 1) → Fin (m + 1) → ℝ) l ∧
        d 0 = (1 + ε * c 0) / (1 + ε) ∧ ∀ l : Fin m, d l.succ = ε * c l.succ / (1 + ε) := by
    intro v hv i h0
    obtain ⟨w, hw⟩ : ∃ w, w = v ∘ i.succAbove := ⟨_, rfl⟩
    rw [← hw] at h0 ⊢
    set u : Fin (m + 1) → Fin (m + 1) → ℝ := Fin.cons o w with hu
    obtain ⟨c, hc⟩ := exists_coords h0 y
    set d : Fin (m + 1) → ℝ := fun l =>
      (1 + ε)⁻¹ * (if l = 0 then 1 else 0) + ε * (1 + ε)⁻¹ * c l with hd
    have hx' : x = ∑ l, d l • u l := by
      conv_lhs => rw [hxo, ← hc]
      simp only [hd, add_smul, Finset.sum_add_distrib, Finset.smul_sum, smul_smul]
      congr 1
      rw [Finset.sum_eq_single 0 (fun b _ hb => by simp [hb]) (by simp)]
      simp [hu]
    have hxw := (hw ▸ hx v hv i) o h0
    have hyw := (hw ▸ hy v hv i) o h0
    have hd0 : d 0 = (1 + ε * c 0) / (1 + ε) := by simp [hd]; field_simp
    have hds : ∀ l : Fin m, d l.succ = ε * c l.succ / (1 + ε) := fun l => by
      simp [hd, Fin.succ_ne_zero]; field_simp
    have hcs : ∀ l : Fin m, c l.succ ≠ 0 := fun l hl => by
      have hminor : coneMinor u y l.succ = 0 := by
        rw [← hc, coneMinor_sum, hl, zero_mul]
      refine hxy v hv i l (hw ▸ hxw) (hw ▸ ?_)
      have hup : ∀ a : Fin (m + 1) → ℝ, coneMinor (Fin.cons a w) y l.succ =
          (Matrix.updateRow (Matrix.updateRow (Matrix.of u) l.succ y) 0 a).det := fun a => by
        rw [coneMinor]
        congr 1
        ext p q
        refine Fin.cases ?_ (fun p => ?_) p
        · simp [Matrix.updateRow_apply, (Fin.succ_ne_zero l).symm]
        · simp [Matrix.updateRow_apply, Fin.succ_ne_zero, hu]
      have hyy : coneMinor (Fin.cons y w) y l.succ = 0 :=
        Matrix.det_zero_of_row_eq (Fin.succ_ne_zero l).symm
          (by ext q; simp [Matrix.updateRow_apply, (Fin.succ_ne_zero l).symm])
      have hlin : coneMinor u y l.succ = (1 + ε) * coneMinor (Fin.cons x w) y l.succ +
          (-ε) * coneMinor (Fin.cons y w) y l.succ := by
        rw [hu, hup, hup, hup, ← Matrix.det_updateRow_smul, ← Matrix.det_updateRow_smul,
          ← Matrix.det_updateRow_add]
        congr 2
        rw [ho]
        module
      rw [hminor, hyy, mul_zero, add_zero] at hlin
      exact (mul_eq_zero.1 hlin.symm).resolve_left hε1
    refine ⟨c, d, fun l => ?_, fun l => ?_, hc.symm, hx', hd0, hds⟩
    · refine Fin.cases (fun h => hyw ?_) hcs l
      rw [← htop, ← hc, coneMinor_sum, h, zero_mul]
    · refine Fin.cases (fun h => hxw ?_) (fun l => ?_) l
      · rw [← htop, hx', coneMinor_sum, h, zero_mul]
      · rw [hds]
        exact div_ne_zero (mul_ne_zero hε.ne' (hcs l)) hε1
  have hoff : ∀ v ∈ z.support, ∀ i : Fin (m + 1),
      IsOffFaces (Fin.cons o (v ∘ i.succAbove)) x ∧
        IsOffFaces (Fin.cons o (v ∘ i.succAbove)) y := fun v hv i =>
    ⟨fun h0 l => by
      obtain ⟨c, d, -, hd, -, hx', -⟩ := hcoord v hv i h0
      rw [hx', coneMinor_sum]
      exact mul_ne_zero (hd l) h0,
    fun h0 l => by
      obtain ⟨c, d, hc, -, hy', -⟩ := hcoord v hv i h0
      rw [hy', coneMinor_sum]
      exact mul_ne_zero (hc l) h0⟩
  rw [coneChain_eq_join z τ hz hτo (fun v hv => isOffFaces_of_isOffSpan (hx v hv))
      (fun v hv i => (hoff v hv i).1),
    coneChain_eq_join z τ hz hτo (fun v hv => isOffFaces_of_isOffSpan (hy v hv))
      (fun v hv i => (hoff v hv i).2),
    Finsupp.linearCombination_apply, Finsupp.linearCombination_apply]
  refine Finsupp.sum_congr fun w hwb => ?_
  congr 1
  obtain ⟨v, hv, i, rfl⟩ := exists_face_of_mem_tupleBoundary hwb
  by_cases h0 : (Matrix.of (Fin.cons o (v ∘ i.succAbove) : Fin (m + 1) → Fin (m + 1) → ℝ)).det = 0
  · rw [coneSign_eq_zero_of_det_eq_zero h0, coneSign_eq_zero_of_det_eq_zero h0]
  obtain ⟨c, d, -, -, hy', hx', hd0, hds⟩ := hcoord v hv i h0
  rw [hy', hx', coneSign_sum h0, coneSign_sum h0]
  refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
  · have hcs : ∀ l : Fin m, 0 < c l.succ := fun l => by
      have := h l.succ
      rw [hds] at this
      exact pos_of_mul_pos_right ((div_pos_iff_of_pos_right (by positivity)).1 this) hε.le
    refine Fin.cases ?_ hcs
    by_contra hc0
    push Not at hc0
    have hd0' := h 0
    have hden : 0 < d 0 - c 0 := by linarith
    set θ := d 0 / (d 0 - c 0) with hθ
    have hθ0 : 0 ≤ θ := by positivity
    have hθ1 : θ ≤ 1 := by rw [hθ, div_le_one hden]; linarith
    refine hbd _ hwb (fun l => (1 - θ) * d l.succ + θ * c l.succ) (fun l => ?_) ?_
    · exact add_nonneg (mul_nonneg (by linarith) (h _).le) (mul_nonneg hθ0 (hcs l).le)
    convert hB hxB hyB (by linarith : (0 : ℝ) ≤ 1 - θ) hθ0 (by ring) using 1
    rw [hy', hx', Fin.sum_univ_succ, Fin.sum_univ_succ (f := fun l => c l • _)]
    simp only [Fin.cons_zero, Fin.cons_succ, smul_add, Finset.smul_sum, smul_smul]
    rw [show ∀ a b p q : Fin (m + 1) → ℝ, a + b + (p + q) = (a + p) + (b + q) from
      fun a b p q => by abel, ← add_smul,
      show (1 - θ) * d 0 + θ * c 0 = 0 by rw [hθ]; field_simp; ring, zero_smul, zero_add,
      ← Finset.sum_add_distrib]
    simp only [← add_smul]
  · refine Fin.cases ?_ fun l => ?_
    · rw [hd0]
      have := h 0
      positivity
    · rw [hds]
      have := h l.succ
      positivity

end Canon

end
