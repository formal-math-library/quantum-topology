import Canon.Lemmas.TopologicalTheories.Subfactor.Uniqueness.TwoDTwoSquare

/-!
# The square with the smaller graph of `2D2` on all four sides

The square whose four graphs are the smaller graph of the `2D2` pair has a one-parameter family
of biunitary values up to gauge. In all of them the two vertices of depth three are exchanged
between the block at depth two and the blocks between the depths two and four in the same way:
one identity of degree four in the cells holds, which is invariant under gauge.

## Main definitions

* `FarTopology.Subfactor.twoDTwoSelfGraded`: the square.

## Main results

* `FarTopology.Subfactor.twoDTwoSelf_ne_zero`: the cells of the off-diagonal blocks are not zero.
* `FarTopology.Subfactor.twoDTwoSelf_exchange`: the identity.
-/

open scoped ComplexConjugate

noncomputable section

namespace FarTopology.Subfactor

open LambdaLattice SmallIndexSubfactors

/-- The square with the smaller graph of `2D2` as all four graphs. -/
abbrev twoDTwoSelfGraded : GradedSquare (Fin 4) (Fin 4) (Fin 4) (Fin 4) where
  top := twoDTwoBottom
  left := twoDTwoBottom
  right y u := twoDTwoBottom u y
  bottom z u := twoDTwoBottom u z
  wX := ![1, q4442Side, q4442Side, 1]
  wY := ![q4442Modulus, q4442Modulus * (1 + twoDTwoInv), q4442Modulus * (1 + twoDTwoInv),
    q4442Modulus]
  wZ := ![q4442Modulus, q4442Modulus * (1 + twoDTwoInv), q4442Modulus * (1 + twoDTwoInv),
    q4442Modulus]
  wU := ![1, q4442Side, q4442Side, 1]
  dX := ![0, 2, 4, 6]
  dY := ![1, 3, 3, 5]
  dZ := ![1, 3, 3, 5]
  dU := ![0, 2, 4, 6]
  x₀ := 0
  u₀ := 0
  dX_base := rfl
  dU_base := rfl
  even_dX := twoDTwoGraded.even_dU
  odd_dY := twoDTwoGraded.odd_dZ
  odd_dZ := twoDTwoGraded.odd_dZ
  even_dU := twoDTwoGraded.even_dU
  dist_top x y h := twoDTwoGraded.dist_bottom y x h
  dist_bottom := twoDTwoGraded.dist_bottom
  dist_left := by decide
  dist_right := by decide
  wX_pos := twoDTwoGraded.wU_pos
  wY_pos := twoDTwoGraded.wZ_pos
  wZ_pos := twoDTwoGraded.wZ_pos
  wU_pos := twoDTwoGraded.wU_pos

/-- Two numbers on two circles with centres on the real line, such that a product of four is
real, are conjugate. -/
private theorem eq_conj_of_circles {k k' : ℂ} {σ : ℝ} (hσ : σ ≠ 0)
    (hN : Complex.normSq k = Complex.normSq k')
    (hM : Complex.normSq (σ - k) = Complex.normSq (σ - k'))
    (hne : Complex.normSq k + Complex.normSq (σ - k) ≠ σ ^ 2)
    (hz : k * conj (σ - k) * (k' * conj (σ - k')) = conj k * (σ - k) * (conj k' * (σ - k'))) :
    k' = conj k := by
  obtain ⟨r, s⟩ := k
  obtain ⟨r', s'⟩ := k'
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_sub] at hN hM hne
  obtain rfl : r = r' := mul_left_cancel₀ hσ (by linear_combination (hN - hM) / 2)
  have hi := congrArg Complex.im hz
  simp only [Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sub_re,
    Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, zero_sub] at hi
  have h0 : σ * (σ * r - (r * r + s * s)) * (s + s') = 0 := by
    linear_combination hi / 2 - σ * s * hN
  rcases mul_eq_zero.1 h0 with h0 | h0
  · rcases mul_eq_zero.1 h0 with h0 | h0
    · exact absurd h0 hσ
    · exact absurd (by linear_combination (-2) * h0) hne
  · exact Complex.ext rfl (by simp only [Complex.conj_im]; linarith)

variable {W : Cells (Fin 4) (Fin 4) (Fin 4) (Fin 4)}

/-- The squared absolute value of the border of the block at depth two. -/
private def border : ℝ := (q4442Side ^ 2 - 1) / (2 * q4442Side ^ 2)

/-- The common sum of the squared absolute values over a middle edge. -/
private def middle : ℝ := (q4442Side + 1) ^ 2 / (2 * q4442Side ^ 2)

/-- The border and the middle compare. -/
private theorem border_middle :
    0 < border ∧ 1 - border ≠ 1 / q4442Side ^ 2 ∧ 1 - border < middle := by
  obtain ⟨hP, -⟩ := q4442_relations
  have h2 : 0 < q4442Side ^ 2 := by positivity
  refine ⟨div_pos (by nlinarith) (by positivity), fun h => ?_, ?_⟩
  · rw [border] at h
    field_simp at h
    nlinarith
  · rw [border, middle, sub_lt_iff_lt_add, ← add_div, one_lt_div (by positivity)]
    nlinarith

/-- The absolute values at the corners and borders. -/
private theorem outer_norms (hW : twoDTwoSelfGraded.toSquare.IsBiunitary W) :
    ‖W 1 1 0 0‖ ^ 2 = 1 / q4442Side ^ 2 ∧ ‖W 2 2 3 3‖ ^ 2 = 1 / q4442Side ^ 2 ∧
      ∀ a : Fin 4, a = 1 ∨ a = 2 → ‖W 1 1 a 0‖ ^ 2 = border ∧ ‖W 1 1 0 a‖ ^ 2 = border ∧
        ‖W 2 2 a 3‖ ^ 2 = border ∧ ‖W 2 2 3 a‖ ^ 2 = border := by
  obtain ⟨hP, hd, hP2, hd2, -⟩ := q4442_relations
  obtain ⟨-, hi2, hPi, -⟩ := twoDTwo_relations
  have n1 : ∀ {x u z y}, twoDTwoSelfGraded.left x z = true →
      twoDTwoSelfGraded.bottom z u = true →
      (∀ y', twoDTwoSelfGraded.IsCell x u z y' → y' = y) → ‖W x u z y‖ = 1 := hW.norm_eq_one
  have hP0 : q4442Side ≠ 0 := by linarith
  refine ⟨?_, ?_, fun a ha => ⟨?_, ?_, ?_, ?_⟩⟩
  · have h := hW.sum_norm_sq_X 0 0 1 (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_four, hW.eq_zero,
      n1 (x := 0) (u := 1) (z := 0) (y := 0) (by decide) (by decide) (by decide)] at h
    field_simp at h ⊢
    linear_combination h + hd2
  · have h := hW.sum_norm_sq_X 3 3 2 (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_four, hW.eq_zero,
      n1 (x := 3) (u := 2) (z := 3) (y := 3) (by decide) (by decide) (by decide)] at h
    field_simp at h ⊢
    linear_combination h + hd2
  all_goals rw [border]
  · have h := hW.sum_norm_sq_X a 0 1 (by rcases ha with rfl | rfl <;> decide) (by decide)
    rcases ha with rfl | rfl <;>
      simp (disch := decide) [Fin.sum_univ_four, hW.eq_zero] at h <;>
      field_simp at h ⊢ <;>
      grind
  · have h := hW.sum_norm_sq_X 0 a 1 (by decide) (by rcases ha with rfl | rfl <;> decide)
    rcases ha with rfl | rfl <;>
      simp (disch := decide) [Fin.sum_univ_four, hW.eq_zero] at h <;>
      field_simp at h ⊢ <;>
      grind
  · have h := hW.sum_norm_sq_X a 3 2 (by rcases ha with rfl | rfl <;> decide) (by decide)
    rcases ha with rfl | rfl <;>
      simp (disch := decide) [Fin.sum_univ_four, hW.eq_zero] at h <;>
      field_simp at h ⊢ <;>
      grind
  · have h := hW.sum_norm_sq_X 3 a 2 (by decide) (by rcases ha with rfl | rfl <;> decide)
    rcases ha with rfl | rfl <;>
      simp (disch := decide) [Fin.sum_univ_four, hW.eq_zero] at h <;>
      field_simp at h ⊢ <;>
      grind

/-- The absolute values in the middle blocks. -/
private theorem middle_norms (hW : twoDTwoSelfGraded.toSquare.IsBiunitary W) {a b : Fin 4}
    (ha : a = 1 ∨ a = 2) (hb : b = 1 ∨ b = 2) :
    ‖W 1 1 b a‖ ^ 2 + ‖W 1 2 b a‖ ^ 2 = middle ∧ ‖W 1 1 b a‖ ^ 2 + ‖W 2 1 b a‖ ^ 2 = middle ∧
      ‖W 1 2 b a‖ ^ 2 + ‖W 2 2 b a‖ ^ 2 = middle := by
  obtain ⟨hP, hd, hP2, hd2, -⟩ := q4442_relations
  obtain ⟨-, hi2, hPi, -⟩ := twoDTwo_relations
  have hP0 : q4442Side ≠ 0 := by linarith
  refine ⟨?_, ?_, ?_⟩ <;> rw [middle]
  · have h := hW.sum_norm_sq_U b a 1 (by rcases hb with rfl | rfl <;> decide)
      (by rcases ha with rfl | rfl <;> decide)
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      simp (disch := decide) [Fin.sum_univ_four, hW.eq_zero] at h <;>
      field_simp at h ⊢ <;>
      grind
  · have h := hW.sum_norm_sq_X b a 1 (by rcases hb with rfl | rfl <;> decide)
      (by rcases ha with rfl | rfl <;> decide)
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      simp (disch := decide) [Fin.sum_univ_four, hW.eq_zero] at h <;>
      field_simp at h ⊢ <;>
      grind
  · have h := hW.sum_norm_sq_X b a 2 (by rcases hb with rfl | rfl <;> decide)
      (by rcases ha with rfl | rfl <;> decide)
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      simp (disch := decide) [Fin.sum_univ_four, hW.eq_zero] at h <;>
      field_simp at h ⊢ <;>
      grind

/-- **The cells of the off-diagonal blocks are not zero.** -/
theorem twoDTwoSelf_ne_zero (hW : twoDTwoSelfGraded.toSquare.IsBiunitary W) {a b : Fin 4}
    (ha : a = 1 ∨ a = 2) (hb : b = 1 ∨ b = 2) :
    W 1 2 b a ≠ 0 ∧ W 2 1 b a ≠ 0 ∧ W 1 1 0 a ≠ 0 ∧ W 1 1 b 0 ≠ 0 ∧ W 2 2 b 3 ≠ 0 := by
  obtain ⟨hb0, -, hlt⟩ := border_middle
  obtain ⟨-, -, ho⟩ := outer_norms hW
  obtain ⟨m1, m2, -⟩ := middle_norms hW ha hb
  have hrow := hW.sum_norm_sq_Y 1 1 b (by rcases hb with rfl | rfl <;> decide)
    (by rcases hb with rfl | rfl <;> decide)
  have hle : ‖W 1 1 b a‖ ^ 2 ≤ 1 - border := by
    simp only [Fin.sum_univ_four, (ho b hb).1] at hrow
    rcases hb with rfl | rfl <;>
      simp (disch := decide) [hW.eq_zero] at hrow <;>
      rcases ha with rfl | rfl <;>
      nlinarith [sq_nonneg ‖W 1 1 1 1‖, sq_nonneg ‖W 1 1 1 2‖, sq_nonneg ‖W 1 1 2 1‖,
        sq_nonneg ‖W 1 1 2 2‖]
  have key : ∀ {w : ℂ} {r : ℝ}, ‖w‖ ^ 2 = r → 0 < r → w ≠ 0 := fun h hr h0 => by
    simp [h0] at h
    linarith
  exact ⟨key (eq_sub_of_add_eq' m1) (by linarith), key (eq_sub_of_add_eq' m2) (by linarith),
    key (ho a ha).2.1 hb0, key (ho b hb).1 hb0, key (ho b hb).2.2.1 hb0⟩

/-- The block at depth two, freed from the phases of its edges. -/
private def block (W : Cells (Fin 4) (Fin 4) (Fin 4) (Fin 4)) (b a : Fin 4) : ℂ :=
  W 1 1 b a * W 1 1 0 0 * conj (W 1 1 b 0) * conj (W 1 1 0 a)

/-- The block at depth four, freed from the phases of its edges. -/
private def block' (W : Cells (Fin 4) (Fin 4) (Fin 4) (Fin 4)) (b a : Fin 4) : ℂ :=
  W 2 2 b a * W 2 2 3 3 * conj (W 2 2 b 3) * conj (W 2 2 3 a)

/-- The two blocks are symmetric, and conjugate to one another. -/
private theorem blocks (hW : twoDTwoSelfGraded.toSquare.IsBiunitary W) :
    block W 2 2 = block W 1 1 ∧ block W 2 1 = block W 1 2 ∧
      block' W 2 2 = conj (block W 1 1) ∧ block' W 1 1 = conj (block W 1 1) ∧
      block' W 1 2 = conj (block W 1 2) ∧ block' W 2 1 = conj (block W 1 2) ∧
      block W 1 1 ≠ 0 ∧ block W 1 2 ≠ 0 := by
  obtain ⟨hb0, hb1, -⟩ := border_middle
  obtain ⟨hP, -⟩ := q4442_relations
  obtain ⟨h00, h33, ho⟩ := outer_norms hW
  set σ : ℝ := -(border / q4442Side ^ 2) with hσ
  have hσ0 : σ ≠ 0 := neg_ne_zero.2 (div_pos hb0 (by positivity)).ne'
  have h2 : ∀ {w : ℂ} {r : ℝ}, ‖w‖ ^ 2 = r → w * conj w = (r : ℂ) := fun h => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h]
  have hc : ((σ : ℝ) : ℂ) = -((border : ℂ) * ((1 / q4442Side ^ 2 : ℝ) : ℂ)) := by
    rw [hσ]; push_cast; ring
  have sums : ∀ b : Fin 4, b = 1 ∨ b = 2 →
      block W b 1 + block W b 2 = σ ∧ block W 1 b + block W 2 b = σ ∧
      block' W b 1 + block' W b 2 = σ ∧ block' W 1 b + block' W 2 b = σ := by
    intro b hb
    obtain ⟨o1, o2, o3, o4⟩ := ho b hb
    have r := hW.sum_Y 1 1 b 0 (by rcases hb with rfl | rfl <;> decide)
      (by rcases hb with rfl | rfl <;> decide) (by decide) (by decide)
    have c := hW.sum_Z 1 1 b 0 (by rcases hb with rfl | rfl <;> decide)
      (by rcases hb with rfl | rfl <;> decide) (by decide) (by decide)
    have r' := hW.sum_Y 2 2 b 3 (by rcases hb with rfl | rfl <;> decide)
      (by rcases hb with rfl | rfl <;> decide) (by decide) (by decide)
    have c' := hW.sum_Z 2 2 b 3 (by rcases hb with rfl | rfl <;> decide)
      (by rcases hb with rfl | rfl <;> decide) (by decide) (by decide)
    simp only [block, block', hc]
    rcases hb with rfl | rfl <;>
      simp (disch := decide) [Fin.sum_univ_four, hW.eq_zero] at r c r' c' <;>
      exact ⟨by linear_combination (conj (W 1 1 _ 0) * W 1 1 0 0) * r -
          (W 1 1 0 0 * conj (W 1 1 0 0)) * h2 o1 - (border : ℂ) * h2 h00,
        by linear_combination (conj (W 1 1 0 _) * W 1 1 0 0) * c -
          (W 1 1 0 0 * conj (W 1 1 0 0)) * h2 o2 - (border : ℂ) * h2 h00,
        by linear_combination (conj (W 2 2 _ 3) * W 2 2 3 3) * r' -
          (W 2 2 3 3 * conj (W 2 2 3 3)) * h2 o3 - (border : ℂ) * h2 h33,
        by linear_combination (conj (W 2 2 3 _) * W 2 2 3 3) * c' -
          (W 2 2 3 3 * conj (W 2 2 3 3)) * h2 o4 - (border : ℂ) * h2 h33⟩
  obtain ⟨a1, b1, c1, d1⟩ := sums 1 (.inl rfl)
  obtain ⟨a2, -, c2, -⟩ := sums 2 (.inr rfl)
  have e12 : block W 1 2 = σ - block W 1 1 := by linear_combination a1
  have e21 : block W 2 1 = σ - block W 1 1 := by linear_combination b1
  have e22 : block W 2 2 = block W 1 1 := by linear_combination a2 - e21
  have e12' : block' W 1 2 = σ - block' W 1 1 := by linear_combination c1
  have e21' : block' W 2 1 = σ - block' W 1 1 := by linear_combination d1
  have e22' : block' W 2 2 = block' W 1 1 := by linear_combination c2 - e21'
  set ν : ℝ := 1 / q4442Side ^ 2 * border ^ 2 with hν
  have nsq : ∀ a b : Fin 4, a = 1 ∨ a = 2 → b = 1 ∨ b = 2 →
      Complex.normSq (block W b a) = ‖W 1 1 b a‖ ^ 2 * ν ∧
      Complex.normSq (block' W b a) = ‖W 1 1 b a‖ ^ 2 * ν := by
    intro a b ha hb
    obtain ⟨m1, -, m3⟩ := middle_norms hW ha hb
    have hsame : ‖W 2 2 b a‖ ^ 2 = ‖W 1 1 b a‖ ^ 2 := by linarith
    simp only [block, block', map_mul, Complex.normSq_conj]
    simp only [Complex.normSq_eq_norm_sq, h00, h33,
      (ho b hb).1, (ho b hb).2.2.1, (ho a ha).2.1, (ho a ha).2.2.2, hsame, hν]
    constructor <;> ring
  obtain ⟨n1, n1'⟩ := nsq 1 1 (.inl rfl) (.inl rfl)
  obtain ⟨n2, n2'⟩ := nsq 2 1 (.inr rfl) (.inl rfl)
  rw [e12] at n2
  rw [e12'] at n2'
  have hne : Complex.normSq (block W 1 1) + Complex.normSq (σ - block W 1 1) ≠ σ ^ 2 := by
    have hrow := hW.sum_norm_sq_Y 1 1 1 (by decide) (by decide)
    simp only [Fin.sum_univ_four, (ho 1 (.inl rfl)).1] at hrow
    simp (disch := decide) [hW.eq_zero] at hrow
    rw [n1, n2, hν, hσ]
    intro h
    apply hb1
    have h0 : 1 / q4442Side ^ 2 * border ^ 2 ≠ 0 := by positivity
    refine mul_left_cancel₀ h0 ?_
    linear_combination h - 1 / q4442Side ^ 2 * border ^ 2 * hrow
  have hconj : block' W 1 1 = conj (block W 1 1) := by
    refine eq_conj_of_circles hσ0 (n1.trans n1'.symm) (n2.trans n2'.symm) hne ?_
    rw [← e12, ← e12']
    have rel : ∀ b a : Fin 4, b = 1 ∨ b = 2 → a = 1 ∨ a = 2 →
        W 1 1 b a * conj (W 1 2 b a) + W 2 1 b a * conj (W 2 2 b a) = 0 := by
      intro b a hb ha
      have h := hW.sum_X b a 1 2 (by rcases hb with rfl | rfl <;> decide)
        (by rcases ha with rfl | rfl <;> decide) (by rcases hb with rfl | rfl <;> decide)
        (by rcases ha with rfl | rfl <;> decide)
      rcases hb with rfl | rfl <;> rcases ha with rfl | rfl <;>
        simp (disch := decide) [Fin.sum_univ_four, hW.eq_zero] at h <;>
        exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (by linarith : q4442Side ≠ 0))
          (by linear_combination h)
    have hS := hW.sum_Z 1 2 1 2 (by decide) (by decide) (by decide) (by decide)
    have hT := hW.sum_Z 2 1 1 2 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_four, hW.eq_zero] at hS hT
    have hT0 : conj (W 2 1 1 1) * W 2 1 1 2 ≠ 0 :=
      mul_ne_zero ((map_ne_zero _).2 (twoDTwoSelf_ne_zero hW (.inl rfl) (.inl rfl)).2.1)
        (twoDTwoSelf_ne_zero hW (.inr rfl) (.inl rfl)).2.1
    have q11 := rel 1 1 (.inl rfl) (.inl rfl)
    have q12 := rel 1 2 (.inl rfl) (.inr rfl)
    have q21 := rel 2 1 (.inr rfl) (.inl rfl)
    have q22 := rel 2 2 (.inr rfl) (.inr rfl)
    have q11' := congrArg conj q11
    have q21' := congrArg conj q21
    have hT' := congrArg conj hT
    simp only [map_add, map_mul, Complex.conj_conj, map_zero] at q11' q21' hT'
    have hF : W 2 2 1 1 * conj (W 2 2 1 2) * (W 1 1 2 2 * conj (W 1 1 2 1)) =
        W 2 2 2 1 * conj (W 2 2 2 2) * (W 1 1 1 2 * conj (W 1 1 1 1)) := by
      refine mul_left_cancel₀ hT0 ?_
      linear_combination
        -(W 1 1 2 2 * conj (W 1 1 2 1)) * ((W 1 1 1 2 * conj (W 1 2 1 2)) * q11' -
            (conj (W 2 1 1 1) * W 2 2 1 1) * q12) -
          (W 1 1 1 2 * conj (W 1 1 1 1)) * ((W 1 1 2 2 * conj (W 1 2 2 2)) * q21' -
            (conj (W 2 1 2 1) * W 2 2 2 1) * q22) +
          (W 1 1 1 2 * conj (W 1 1 1 1) * (W 1 1 2 2 * conj (W 1 1 2 1))) * hS -
          (W 2 2 2 1 * conj (W 2 2 2 2) * (W 1 1 1 2 * conj (W 1 1 1 1))) * hT'
    have hc' : conj (block W 1 2) = conj (block W 2 1) := by rw [e12, e21]
    have he : block' W 1 1 * conj (block' W 1 2) * (block W 2 2 * conj (block W 2 1)) =
        block' W 2 1 * conj (block' W 2 2) * (block W 1 2 * conj (block W 1 1)) := by
      simp only [block, block', map_mul, Complex.conj_conj]
      have hb : conj (W 2 2 1 3) * W 2 2 1 3 = conj (W 2 2 2 3) * W 2 2 2 3 := by
        rw [mul_comm, h2 (ho 1 (.inl rfl)).2.2.1, mul_comm, h2 (ho 2 (.inr rfl)).2.2.1]
      have hb' : conj (W 1 1 1 0) * W 1 1 1 0 = conj (W 1 1 2 0) * W 1 1 2 0 := by
        rw [mul_comm, h2 (ho 1 (.inl rfl)).1, mul_comm, h2 (ho 2 (.inr rfl)).1]
      linear_combination (W 2 2 3 3 * conj (W 2 2 3 3) * conj (W 2 2 3 1) * W 2 2 3 2 *
        (W 1 1 0 0 * conj (W 1 1 0 0)) * W 1 1 0 1 * conj (W 1 1 0 2) *
        (conj (W 2 2 1 3) * W 2 2 1 3) * (conj (W 1 1 2 0) * W 1 1 2 0)) * hF +
        (W 2 2 3 3 * conj (W 2 2 3 3) * conj (W 2 2 3 1) * W 2 2 3 2 *
          (W 1 1 0 0 * conj (W 1 1 0 0)) * W 1 1 0 1 * conj (W 1 1 0 2) *
          (W 2 2 2 1 * conj (W 2 2 2 2) * (W 1 1 1 2 * conj (W 1 1 1 1)))) *
          ((conj (W 1 1 2 0) * W 1 1 2 0) * hb - (conj (W 2 2 2 3) * W 2 2 2 3) * hb')
    rw [e22, ← hc', e21', e22', ← e12'] at he
    linear_combination he
  refine ⟨e22, e21.trans e12.symm, e22'.trans hconj, hconj, ?_, ?_, fun h => hne ?_,
    fun h => hne ?_⟩
  · simp only [e12, e12', hconj, map_sub, Complex.conj_ofReal]
  · simp only [e12, e21', hconj, map_sub, Complex.conj_ofReal]
  · rw [h, map_zero, sub_zero, zero_add, Complex.normSq_ofReal, sq]
  · rw [e12] at h
    rw [h, map_zero, add_zero, ← sub_eq_zero.1 h, Complex.normSq_ofReal, sq]

/-- **The exchange of the vertices of depth three.** -/
theorem twoDTwoSelf_exchange (hW : twoDTwoSelfGraded.toSquare.IsBiunitary W) {a : Fin 4}
    (ha : a = 1 ∨ a = 2) :
    W 1 1 1 0 * conj (W 1 2 1 a) * (W 2 1 2 a * conj (W 2 2 2 3)) =
      W 1 1 2 0 * conj (W 1 2 2 a) * (W 2 1 1 a * conj (W 2 2 1 3)) := by
  obtain ⟨h22, h21, k22, k11, k12, k21, k0, k0'⟩ := blocks hW
  obtain ⟨hP, -⟩ := q4442_relations
  obtain ⟨h00, h33, ho⟩ := outer_norms hW
  obtain ⟨hb0, -⟩ := border_middle
  have rel : ∀ b : Fin 4, b = 1 ∨ b = 2 →
      W 1 1 b a * conj (W 1 2 b a) + W 2 1 b a * conj (W 2 2 b a) = 0 := by
    intro b hb
    have h := hW.sum_X b a 1 2 (by rcases hb with rfl | rfl <;> decide)
      (by rcases ha with rfl | rfl <;> decide) (by rcases hb with rfl | rfl <;> decide)
      (by rcases ha with rfl | rfl <;> decide)
    rcases hb with rfl | rfl <;> rcases ha with rfl | rfl <;>
      simp (disch := decide) [Fin.sum_univ_four, hW.eq_zero] at h <;>
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (by linarith : q4442Side ≠ 0))
        (by linear_combination h)
  have q1 := rel 1 (.inl rfl)
  have q2 := rel 2 (.inr rfl)
  have key : block W 2 a * conj (block' W 1 a) = block W 1 a * conj (block' W 2 a) := by
    rcases ha with rfl | rfl
    · rw [h21, k11, k21, Complex.conj_conj, Complex.conj_conj, mul_comm]
    · rw [h22, k12, k22, Complex.conj_conj, Complex.conj_conj, mul_comm]
  have h2 : ∀ {w : ℂ} {r : ℝ}, ‖w‖ ^ 2 = r → w * conj w = (r : ℂ) := fun h => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h]
  have hne : ∀ {w : ℂ} {r : ℝ}, ‖w‖ ^ 2 = r → 0 < r → w ≠ 0 := fun h hr h0 => by
    simp [h0] at h
    linarith
  have h0 : W 1 1 1 a ≠ 0 ∧ W 1 1 2 a ≠ 0 := by
    rcases ha with rfl | rfl
    · exact ⟨fun h => k0 (by simp [block, h]), fun h => k0' (by rw [← h21]; simp [block, h])⟩
    · exact ⟨fun h => k0' (by simp [block, h]), fun h => k0 (by rw [← h22]; simp [block, h])⟩
  have hν : 0 < 1 / q4442Side ^ 2 := by positivity
  have hC : W 1 1 0 0 * conj (W 1 1 0 a) * conj (W 2 2 3 3) * W 2 2 3 a ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (hne h00 hν) ((map_ne_zero _).2 (hne (ho a ha).2.1 hb0)))
      ((map_ne_zero _).2 (hne h33 hν))) (hne (ho a ha).2.2.2 hb0)
  simp only [block, block', map_mul, Complex.conj_conj] at key
  have cross : W 1 1 1 0 * W 1 1 2 a * (conj (W 2 2 1 a) * conj (W 2 2 2 3)) =
      W 1 1 2 0 * W 1 1 1 a * (conj (W 2 2 2 a) * conj (W 2 2 1 3)) := by
    obtain ⟨a1, -, b1, -⟩ := ho 1 (.inl rfl)
    obtain ⟨a2, -, b2, -⟩ := ho 2 (.inr rfl)
    have hβ : ((border : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hb0.ne'
    refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hβ hβ) hC) ?_
    have eL := congrArg₂ (· * ·) (h2 a2) (h2 b1)
    have eR := congrArg₂ (· * ·) (h2 a1) (h2 b2)
    linear_combination
      (W 1 1 1 0 * W 1 1 2 0 * conj (W 2 2 1 3) * conj (W 2 2 2 3)) * key -
        W 1 1 0 0 * conj (W 1 1 0 a) * conj (W 2 2 3 3) * W 2 2 3 a *
          (W 1 1 1 0 * W 1 1 2 a * (conj (W 2 2 1 a) * conj (W 2 2 2 3))) * eL +
        W 1 1 0 0 * conj (W 1 1 0 a) * conj (W 2 2 3 3) * W 2 2 3 a *
          (W 1 1 2 0 * W 1 1 1 a * (conj (W 2 2 2 a) * conj (W 2 2 1 3))) * eR
  refine mul_left_cancel₀ (mul_ne_zero h0.1 h0.2) ?_
  linear_combination (W 1 1 2 a * W 1 1 1 0 * W 2 1 2 a * conj (W 2 2 2 3)) * q1 -
    (W 1 1 1 a * W 1 1 2 0 * W 2 1 1 a * conj (W 2 2 1 3)) * q2 -
    (W 2 1 1 a * W 2 1 2 a) * cross

end FarTopology.Subfactor
