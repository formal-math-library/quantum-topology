/-
The points of a permutohedron as Jacobi matrices, with normal frames.
-/
import Canon.Lemmas.StatementNotions.KhovanovFlow.BandPoint
import Canon.Lemmas.StatementNotions.KhovanovFlow.Jacobi.Injective
import Canon.Lemmas.StatementNotions.KhovanovFlow.Jacobi.Normal

/-!
# The points of a permutohedron as Jacobi matrices, with normal frames

The Jacobi matrices with the eigenvalues `c` in `S`, a set of numbers below `n`, are the image of
the permutohedron on `S` under a smooth embedding into a space with one coordinate `yᵢ` for every
level.
The gradients of the eigenvalues form a frame of the normal bundle; this file turns it by the
orthogonal matrix of the eigenvectors, so that it fits on the faces.
-/

open Finset
open scoped ContDiff InnerProductSpace

namespace StatementNotions.KhovanovFlow

variable {n N a i j : ℕ} {p q δ : Fin n → ℝ} {A B S W : Finset (Fin n)} {c : Fin n}

/-- The eigenvalues. -/
def eigenvalue (n : ℕ) (c : Fin n) : ℝ :=
  c.1

theorem eigenvalue_add_one_le (S : Finset (Fin n)) :
    ∀ c ∈ S, ∀ t ∈ S, t < c → eigenvalue n t + 1 ≤ eigenvalue n c :=
  fun c _ t _ h => by
    unfold eigenvalue
    exact_mod_cast Nat.succ_le_of_lt h

theorem strictMonoOn_eigenvalue (S : Finset (Fin n)) : StrictMonoOn (eigenvalue n) S :=
  strictMonoOn_of_add_one_le (eigenvalue_add_one_le S)

/-- The Jacobi matrix of a point of the permutohedron on `S`, from the level `a` on. -/
noncomputable def cubePoint (N a : ℕ) (S : Finset (Fin n)) (p : Fin n → ℝ) :
    FlowSpace fun _ : Fin N => 1 :=
  bandPoint N a S.card
    (fun i => jacobi (eigenvalue n) (unitCoord (eigenvalue n) S p) S i i)
    fun i => jacobi (eigenvalue n) (unitCoord (eigenvalue n) S p) S i (i + 1)

/-- The entries of a row, with the signs that belong to the set `W`. -/
noncomputable def signedRow (W S : Finset (Fin n)) (p : Fin n → ℝ) (i : ℕ) (c : Fin n) : ℝ :=
  (-1) ^ {t ∈ W | c < t}.card * row (unitCoord (eigenvalue n) S p) S i c

/-- The `i`-th vector of the normal frame at a point of the permutohedron on `S`. -/
noncomputable def cubeFrame (N a : ℕ) (W S : Finset (Fin n)) (p : Fin n → ℝ) (i : ℕ) :
    FlowSpace fun _ : Fin N => 1 :=
  bandPoint N a S.card
    (fun l => jacobi (signedRow W S p i) (unitCoord (eigenvalue n) S p) S l l)
    fun l => 2 * jacobi (signedRow W S p i) (unitCoord (eigenvalue n) S p) S l (l + 1)

section Smooth

theorem contDiffOn_cubePoint :
    ContDiffOn ℝ ∞ (cubePoint N a S) (smoothDomain (eigenvalue n) S) := by
  have h (l l' : ℕ) : ContDiffOn ℝ ∞ (fun p => jacobi (eigenvalue n) (unitCoord (eigenvalue n) S p)
      S l l') (smoothDomain (eigenvalue n) S) := ContDiffOn.sum fun c hc =>
    contDiffOn_const.mul ((contDiffOn_row hc l).mul (contDiffOn_row hc l'))
  exact contDiffOn_bandPoint (fun l _ => h l l) fun l _ => h l (l + 1)

theorem contDiffOn_cubeFrame (i : ℕ) :
    ContDiffOn ℝ ∞ (fun p => cubeFrame N a W S p i) (smoothDomain (eigenvalue n) S) := by
  have h (l l' : ℕ) : ContDiffOn ℝ ∞ (fun p => jacobi (signedRow W S p i)
      (unitCoord (eigenvalue n) S p) S l l') (smoothDomain (eigenvalue n) S) :=
    ContDiffOn.sum fun c hc => (contDiffOn_const.mul (contDiffOn_row hc i)).mul
      ((contDiffOn_row hc l).mul (contDiffOn_row hc l'))
  exact contDiffOn_bandPoint (fun l _ => h l l) fun l _ => contDiffOn_const.mul (h l (l + 1))

variable (hp : IsPermutohedral p S)
include hp

theorem contDiffAt_cubePoint : ContDiffAt ℝ ∞ (cubePoint N a S) p :=
  contDiffOn_cubePoint.contDiffAt (hp.smoothDomain_mem_nhds (strictMonoOn_eigenvalue S))

theorem contDiffAt_cubeFrame (i : ℕ) : ContDiffAt ℝ ∞ (fun p => cubeFrame N a W S p i) p :=
  (contDiffOn_cubeFrame i).contDiffAt (hp.smoothDomain_mem_nhds (strictMonoOn_eigenvalue S))

theorem fderiv_cubePoint (δ : Fin n → ℝ) : fderiv ℝ (cubePoint N a S) p δ =
    bandPoint N a S.card
      (fun i => fderiv ℝ (fun p => jacobi (eigenvalue n) (unitCoord (eigenvalue n) S p) S i i) p δ)
      fun i => fderiv ℝ
        (fun p => jacobi (eigenvalue n) (unitCoord (eigenvalue n) S p) S i (i + 1)) p δ :=
  fderiv_bandPoint
    (fun i _ => (contDiffAt_jacobi (strictMonoOn_eigenvalue S) hp i i).differentiableAt (by simp))
    (fun i _ => (contDiffAt_jacobi (strictMonoOn_eigenvalue S) hp i
      (i + 1)).differentiableAt (by simp)) δ

end Smooth

/-- The Jacobi matrix depends on the coordinates of the point in `S` only. -/
theorem cubePoint_congr (h : ∀ c ∈ S, p c = q c) : cubePoint N a S p = cubePoint N a S q :=
  bandPoint_congr (fun i _ => jacobi_congr h _ i i) fun i _ => jacobi_congr h _ i (i + 1)

/-- The frame depends on the coordinates of the point in `S` only. -/
theorem cubeFrame_congr (h : ∀ c ∈ S, p c = q c) (i : ℕ) :
    cubeFrame N a W S p i = cubeFrame N a W S q i := by
  have h' (l l' : ℕ) : jacobi (signedRow W S p i) (unitCoord (eigenvalue n) S p) S l l' =
      jacobi (signedRow W S q i) (unitCoord (eigenvalue n) S q) S l l' := by
    rw [jacobi_congr h]
    exact sum_congr rfl fun c hc => by rw [signedRow, signedRow, row_congr h hc]
  exact bandPoint_congr (fun l _ => h' l l) fun l _ => congrArg (2 * ·) (h' l (l + 1))

section Face

variable (h : Disjoint A B) (hp : IsPermutohedral p (A ∪ B)) (h0 : slack p B = 0)
include h hp h0

theorem jacobi_union_upper (x : Fin n → ℝ) (i j : ℕ) :
    jacobi x (unitCoord (eigenvalue n) (A ∪ B) p) (A ∪ B) (B.card + i) (B.card + j) =
      jacobi x (unitCoord (eigenvalue n) A fun i => p i - B.card) A i j := by
  have h' := jacobi_upper (i := i) (j := j) (x := x) (hp.isNearFace subset_union_right h0)
    subset_union_right h0 (strictMonoOn_eigenvalue (A ∪ B))
  rwa [union_sdiff_cancel_right h] at h'

theorem row_union_upper (hc : c ∈ A) (i : ℕ) :
    row (unitCoord (eigenvalue n) (A ∪ B) p) (A ∪ B) (B.card + i) c =
      (-1) ^ {t ∈ B | c < t}.card *
        row (unitCoord (eigenvalue n) A fun i => p i - B.card) A i c := by
  have h' := row_upper (i := i) (c := c) (hp.isNearFace subset_union_right h0)
    subset_union_right h0 (strictMonoOn_eigenvalue (A ∪ B))
      (by rwa [union_sdiff_cancel_right h])
  rwa [union_sdiff_cancel_right h] at h'

/-- On a face, the Jacobi matrix has two blocks. -/
theorem cubePoint_union : cubePoint N a (A ∪ B) p =
    cubePoint N a B p + cubePoint N (a + B.card) A fun i => p i - B.card := by
  have hB : B ⊆ A ∪ B := subset_union_right
  have hn := hp.isNearFace hB h0
  rw [cubePoint, card_union_of_disjoint h, add_comm A.card, bandPoint_add fun i hi _ => ?_]
  · exact congrArg₂ _ (bandPoint_congr (fun i hi => jacobi_lower hn hB h0 hi hi)
      fun i hi => jacobi_lower hn hB h0 (by omega) hi)
      (bandPoint_congr (fun i _ => jacobi_union_upper h hp h0 _ i i)
        fun i _ => jacobi_union_upper h hp h0 _ i (i + 1))
  · rw [hi]
    exact jacobi_mixed (j := 0) hB h0 (by omega)

/-- On a face, the first vectors of the frame are those of the first factor. -/
theorem cubeFrame_union_lower (hi : i < B.card) :
    cubeFrame N a W (A ∪ B) p i = cubeFrame N a W B p i := by
  have hB : B ⊆ A ∪ B := subset_union_right
  have hn := hp.isNearFace hB h0
  have h₁ (l l' : ℕ) : jacobi (signedRow W (A ∪ B) p i)
      (unitCoord (eigenvalue n) (A ∪ B) p) (A ∪ B) (B.card + l) (B.card + l') = 0 := by
    rw [jacobi_union_upper h hp h0]
    refine sum_eq_zero fun c hc => ?_
    rw [signedRow, row_lower_of_notMem hB h0 hi (disjoint_left.mp h hc), mul_zero, zero_mul]
  have h₂ {l l' : ℕ} (hl : l < B.card) (hl' : l' < B.card) : jacobi (signedRow W (A ∪ B) p i)
      (unitCoord (eigenvalue n) (A ∪ B) p) (A ∪ B) l l' =
        jacobi (signedRow W B p i) (unitCoord (eigenvalue n) B p) B l l' := by
    rw [jacobi_lower hn hB h0 hl hl']
    exact sum_congr rfl fun c hc => by rw [signedRow, signedRow, row_lower hn hB h0 hi hc]
  rw [cubeFrame, card_union_of_disjoint h, add_comm A.card, bandPoint_add fun i hi _ => ?_]
  · refine (congrArg₂ _ (bandPoint_congr (fun l hl => h₂ hl hl) fun l hl => congrArg (2 * ·)
      (h₂ (by omega) hl)) ((bandPoint_congr (P' := 0) (Q' := 0) (fun l _ => h₁ l l)
        fun l _ => ?_).trans bandPoint_zero)).trans (add_zero _)
    exact mul_eq_zero_of_right _ (h₁ l (l + 1))
  · rw [hi]
    exact mul_eq_zero_of_right _ (jacobi_mixed (j := 0) hB h0 (by omega))

/-- On a face, the last vectors of the frame are those of the second factor. -/
theorem cubeFrame_union_upper (hW : Disjoint W B) (i : ℕ) :
    cubeFrame N a W (A ∪ B) p (B.card + i) =
      cubeFrame N (a + B.card) (W ∪ B) A (fun i => p i - B.card) i := by
  have hB : B ⊆ A ∪ B := subset_union_right
  have h₁ {l l' : ℕ} (hl : l < B.card) (hl' : l' < B.card) :
      jacobi (signedRow W (A ∪ B) p (B.card + i))
        (unitCoord (eigenvalue n) (A ∪ B) p) (A ∪ B) l l' = 0 := by
    rw [jacobi_lower (hp.isNearFace hB h0) hB h0 hl hl']
    refine sum_eq_zero fun c hc => ?_
    rw [signedRow, row_upper_of_mem hB h0 hc, mul_zero, zero_mul]
  have h₂ (l l' : ℕ) : jacobi (signedRow W (A ∪ B) p (B.card + i))
      (unitCoord (eigenvalue n) (A ∪ B) p) (A ∪ B) (B.card + l) (B.card + l') =
        jacobi (signedRow (W ∪ B) A (fun i => p i - B.card) i)
          (unitCoord (eigenvalue n) A fun i => p i - B.card) A l l' := by
    rw [jacobi_union_upper h hp h0]
    refine sum_congr rfl fun c hc => congrArg (· * _) ?_
    rw [signedRow, signedRow, row_union_upper h hp h0 hc, ← mul_assoc, ← pow_add, filter_union,
      card_union_of_disjoint (disjoint_filter_filter hW)]
  rw [cubeFrame, card_union_of_disjoint h, add_comm A.card, bandPoint_add fun i hi _ => ?_]
  · refine (congrArg₂ _ ((bandPoint_congr (P' := 0) (Q' := 0) (fun l hl => h₁ hl hl)
      fun l hl => ?_).trans bandPoint_zero) (bandPoint_congr (fun l _ => h₂ l l)
        fun l _ => congrArg (2 * ·) (h₂ l (l + 1)))).trans (zero_add _)
    exact mul_eq_zero_of_right _ (h₁ (by omega) hl)
  · rw [hi]
    exact mul_eq_zero_of_right _ (jacobi_mixed (j := 0) hB h0 (by omega))

end Face

section Neat

variable (hN : a + S.card ≤ N) (hp : IsPermutohedral p S)
include hN hp

/-- The Jacobi matrices immerse the permutohedron. -/
theorem eq_zero_of_fderiv_cubePoint (hδ : ∑ i ∈ S, δ i = 0)
    (h : fderiv ℝ (cubePoint N a S) p δ = 0) (hc : c ∈ S) : δ c = 0 := by
  rw [fderiv_cubePoint hp, ← bandPoint_zero (a := a) (m := S.card), bandPoint_eq_iff hN] at h
  exact eq_zero_of_fderiv_jacobi (eigenvalue_add_one_le S) hp hδ h.1 h.2 hc

/-- The Jacobi matrix determines the point of the permutohedron. -/
theorem eq_of_cubePoint_eq (hq : IsPermutohedral q S)
    (h : cubePoint N a S p = cubePoint N a S q) (hc : c ∈ S) : p c = q c := by
  have h := (bandPoint_eq_iff hN).mp h
  exact eq_of_jacobi_eq (eigenvalue_add_one_le S) hp hq h.1 h.2 hc

/-- The vectors of the frame are normal. -/
theorem inner_cubeFrame (hδ : ∑ i ∈ S, δ i = 0) (i : ℕ) :
    ⟪cubeFrame N a W S p i, fderiv ℝ (cubePoint N a S) p δ⟫_ℝ = 0 := by
  rw [fderiv_cubePoint hp, cubeFrame, inner_bandPoint hN]
  exact sum_jacobi_mul_fderiv (strictMonoOn_eigenvalue S) hp hδ _

/-- The vectors of the frame are linearly independent. -/
theorem eq_zero_of_sum_cubeFrame {y : ℕ → ℝ}
    (h : ∑ i ∈ range S.card, y i • cubeFrame N a W S p i = 0) (hi : i < S.card) : y i = 0 := by
  have hmono := strictMonoOn_eigenvalue S
  have hR (i) (hi : i < S.card) (j) (hj : j < S.card) := sum_row_unitCoord hmono hp hi hj
  have hsum (l l' : ℕ) : ∑ i ∈ range S.card, y i *
      jacobi (signedRow W S p i) (unitCoord (eigenvalue n) S p) S l l' =
        ∑ c ∈ S, (∑ i ∈ range S.card, y i * signedRow W S p i c) *
          (row (unitCoord (eigenvalue n) S p) S l c *
            row (unitCoord (eigenvalue n) S p) S l' c) := by
    simp_rw [jacobi, mul_sum, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun c _ => sum_congr rfl fun i _ => by ring
  unfold cubeFrame at h
  rw [sum_smul_bandPoint, ← bandPoint_zero (a := a) (m := S.card), bandPoint_eq_iff hN] at h
  have hx {c} (hc : c ∈ S) : ∑ i ∈ range S.card, y i * signedRow W S p i c = 0 := by
    refine eq_zero_of_sum_mul_row (x := fun c => ∑ i ∈ range S.card, y i * signedRow W S p i c) hR
      hmono.injOn (fun i j hij hj => jacobi_unitCoord_eq_zero hmono hp hij hj) (fun l hl => ?_)
        (fun l hl => ?_) hc
    · rw [← hsum]
      exact h.1 l hl
    · have h₁ := h.2 l hl
      simp_rw [mul_left_comm _ (2 : ℝ), ← mul_sum] at h₁
      rw [← hsum]
      exact (mul_eq_zero.mp h₁).resolve_left two_ne_zero
  rw [← sum_mul_sum_mul hR y hi]
  refine sum_eq_zero fun c hc => mul_eq_zero_of_right _ ?_
  have h₁ : (-1 : ℝ) ^ {t ∈ W | c < t}.card *
      ∑ i ∈ range S.card, row (unitCoord (eigenvalue n) S p) S i c * y i = 0 := by
    rw [← hx hc, mul_sum]
    exact sum_congr rfl fun i _ => by rw [signedRow]; ring
  exact (mul_eq_zero.mp h₁).resolve_left (pow_ne_zero _ (by norm_num))

omit hN in
/-- The permutohedron is perpendicular to the faces of the space. -/
theorem exists_fderiv_cubePoint_eq_single {i : Fin N} (h₁ : a < i) (h₂ : i < a + S.card)
    (h : cubePoint N a S p (.inl i) = 0) : ∃ δ : Fin n → ℝ, (∀ i ∉ S, δ i = 0) ∧
      ∑ i ∈ S, δ i = 0 ∧ fderiv ℝ (cubePoint N a S) p δ = EuclideanSpace.single (.inl i) 1 := by
  have h' : jacobi (eigenvalue n) (unitCoord (eigenvalue n) S p) S (i - a - 1) (i - a - 1 + 1) =
      0 := by
    rwa [cubePoint, bandPoint_inl, if_pos ⟨h₁, h₂⟩] at h
  obtain ⟨δ, hδ, hδ', h₃, h₄⟩ := exists_fderiv_jacobi_eq_single (eigenvalue_add_one_le S) hp
    (by omega) h'
  refine ⟨δ, hδ, hδ', ?_⟩
  rw [fderiv_cubePoint hp, bandPoint_congr h₃ h₄]
  ext κ
  rcases κ with j | k
  · rw [bandPoint_inl, PiLp.single_apply, ← ite_and]
    refine if_congr ?_ rfl rfl
    rw [Sum.inl.injEq, Fin.ext_iff]
    omega
  · rw [bandPoint_inr, PiLp.single_apply, ite_self, if_neg Sum.inr_ne_inl]

end Neat

end StatementNotions.KhovanovFlow
