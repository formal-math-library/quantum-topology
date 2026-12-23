/-
Exchanging two neighbouring parts that follow one another in the same direction.
-/
import Canon.Lemmas.LowDimensionalTopology.UnknotBound.GridPicture.SplitJoin

/-!
# Exchanging parts that run the same way

Two neighbouring vertical parts that share a horizontal part and leave it to opposite sides stand
in different rows apart from the common one.  So they may be moved past each other, and the data
exchanged have plane isotopic pictures.

* `LowDimensionalTopology.GridPicture.IsPairData.planeIsotopic_exchange_of_straight`: the isotopy.
-/

open Real Set Grid.RoundStair

namespace LowDimensionalTopology.GridPicture

variable {n : ℕ} {K : ℝ} {a b lev : ℤ → ℝ} {D D' : Diagram.PlaneDiagram 1}

/-- Corner data read from a later corner on are corner data. -/
theorem isCorners_shift_index (h : IsCorners n K a b) (k : ℤ) :
    IsCorners n K (fun q => a (q + k)) fun q => b (q + k) where
  periodic_fst q := by rw [← h.periodic_fst (q + k)]; congr 1; ring
  periodic_snd q := by rw [← h.periodic_snd (q + k)]; congr 1; ring
  step_fst q := by simpa [add_right_comm q 1 k] using h.step_fst (q + k)
  step_snd q := by simpa [add_right_comm q 1 k] using h.step_snd (q + k)
  sep_fst q q' hq := by simpa using h.sep_fst (q + k) (q' + k) hq
  sep_snd q q' hq := by simpa using h.sep_snd (q + k) (q' + k) hq

namespace IsPairData

/-- The exchanged data are corner data. -/
theorem exists_isCorners_exchange (h : IsPairData n K a b) :
    ∃ K', IsCorners n K' (exchange n a (n - 2) (n - 1)) b := by
  have h3 := h.three_le
  have e₂ : a ((n : ℤ) - 1) = a (n - 2) + 1 := h.eq_fst
  refine exists_isCorners (by omega)
    (fun q => by simp only [exchange, h.corners.periodic_fst, classBump_add])
    h.corners.periodic_snd (fun q q' h0 h1 h0' h1' hne => ?_)
    fun q q' h0 h1 h0' h1' hne => (h.apart h0 h1 h0' h1' hne).2
  have d : ∀ r : ℤ, 0 ≤ r → r + 2 < n → 1 ≤ |a r - a (n - 2)| ∧ 1 ≤ |a r - (a (n - 2) + 1)| := by
    intro r r0 r1
    exact ⟨(h.apart r0 (by omega) (by omega) (by omega) (by omega)).1,
      e₂ ▸ (h.apart r0 (by omega) (by omega) (by omega) (by omega)).1⟩
  rw [h.exchange_eq q h0 h1, h.exchange_eq q' h0' h1']
  rcases (by omega : q + 2 = n ∨ q + 1 = n ∨ q + 2 < n) with g | g | g <;>
    rcases (by omega : q' + 2 = n ∨ q' + 1 = n ∨ q' + 2 < n) with g' | g' | g'
  · omega
  · rw [if_pos g, if_neg (by omega), if_pos g']; norm_num
  · rw [if_pos g, if_neg (by omega), if_neg (by omega), abs_sub_comm]; exact (d q' h0' g').2
  · rw [if_neg (by omega), if_pos g, if_pos g']; norm_num
  · omega
  · rw [if_neg (by omega), if_pos g, if_neg (by omega), if_neg (by omega), abs_sub_comm]
    exact (d q' h0' g').1
  · rw [if_neg (by omega), if_neg (by omega), if_pos g']; exact (d q h0 g).2
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos g']; exact (d q h0 g).1
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    exact (h.apart h0 h1 h0' h1' hne).1

/-- Moving the rest of a split part to the other side of the part before is a deformation, if the
two parts run the same way. -/
theorem isDeformable_straight (h : IsPairData n K a b)
    (hturn : ¬(b (n - 1) < b (n - 2) ↔ b (n - 1) < b 0)) :
    IsDeformable (n + 1) (splitColumns n a 3 (3 / 2)) (splitColumns n a 3 (-(3 / 2)))
      (splitRows n b) (splitRows n b) := by
  have h3 := h.three_le
  obtain ⟨K₁, h₁⟩ := h.exists_isCorners_split (va := 3) (vb := 3 / 2) (by norm_num) (by norm_num)
    (by norm_num)
  obtain ⟨z, o⟩ := h.rows_near
  obtain ⟨pA, pB, -⟩ := periodic_split n a b a 3 (3 / 2) 0
  obtain ⟨pA', -, -⟩ := periodic_split n a b a 3 (-(3 / 2)) 0
  have hN : (0 : ℤ) < ((n + 1 : ℕ) : ℤ) := by omega
  have cols : ∀ v : ℝ, splitColumns n a 3 v n = v := fun v => by
    rw [splitColumns_eq (by omega) le_rfl, if_neg (by omega), if_pos rfl]
  have wrap : splitRows n b ((n : ℤ) + 1) = splitRows n b 0 := by
    rw [← pB 0]; congr 1; omega
  have far2 := h.rows_far (q := (n : ℤ) - 2) (by omega) (by omega)
  -- the rows of the two parts leave the common row to opposite sides
  have side : Below (splitRows n b n) (splitRows n b (n + 1)) (splitRows n b (n - 2))
        (splitRows n b (n - 1)) ∨
      Below (splitRows n b (n - 2)) (splitRows n b (n - 1)) (splitRows n b n)
        (splitRows n b (n + 1)) := by
    have e2 : splitRows n b ((n : ℤ) - 2) = 10 * (b (n - 2) - b (n - 1)) := by
      rw [splitRows_eq (by omega) (by omega), if_neg (by omega)]
    have e0 : splitRows n b 0 = 10 * (b 0 - b (n - 1)) := by
      rw [splitRows_eq le_rfl (by omega), if_neg (by omega)]
    rw [e2] at far2
    simp only [Below, z, wrap, e2]
    rcases h.jog_side with ⟨u, v⟩ | ⟨u, v⟩ <;> rw [e0] at v <;> rw [u, e0]
    · rcases le_abs.1 far2 with e | e
      · exact absurd (iff_of_true (by linarith : b (n - 1) < b (n - 2)) (by linarith)) hturn
      · right
        exact (add_le_add (max_le (by linarith : _ ≤ (0 : ℝ)) le_rfl) le_rfl).trans
          (le_min (by norm_num) (by linarith))
    · rcases le_abs.1 far2 with e | e
      · left
        exact (add_le_add (max_le le_rfl (by linarith : _ ≤ (-1 : ℝ))) le_rfl).trans
          (le_min (by linarith) (by norm_num))
      · exact absurd (iff_of_false (by linarith : ¬ b (n - 1) < b (n - 2)) (by linarith)) hturn
  refine ⟨fun q q' => ?_, fun q q' => ?_⟩
  · by_cases hd : ((n + 1 : ℕ) : ℤ) ∣ q - q'
    · exact Or.inl hd
    refine Or.inr ?_
    have sep : 1 ≤ |splitColumns n a 3 (3 / 2) q - splitColumns n a 3 (3 / 2) q'| :=
      not_lt.1 fun e => hd (h₁.sep_fst _ _ e)
    have other : ∀ r : ℤ, ¬ ((n + 1 : ℕ) : ℤ) ∣ r - n →
        splitColumns n a 3 (-(3 / 2)) r = splitColumns n a 3 (3 / 2) r ∧
          ((10 ≤ |splitColumns n a 3 (3 / 2) r| ∨ splitColumns n a 3 (3 / 2) r = 3) ∨
            (splitColumns n a 3 (3 / 2) r = 0 ∧ splitRows n b r = splitRows n b (n - 2) ∧
              splitRows n b (r + 1) = splitRows n b (n - 1))) := by
      intro r hr
      obtain ⟨u, j, u0, u1, rfl⟩ :
          ∃ u j : ℤ, 0 ≤ u ∧ u < n ∧ r = u + ((n + 1 : ℕ) : ℤ) * j := by
        refine ⟨r % ((n + 1 : ℕ) : ℤ), r / ((n + 1 : ℕ) : ℤ), Int.emod_nonneg _ hN.ne', ?_,
          (Int.emod_add_mul_ediv _ _).symm⟩
        have := Int.emod_lt_of_pos r hN
        have : r % ((n + 1 : ℕ) : ℤ) ≠ n := fun e => hr (Int.ModEq.dvd
          (show (n : ℤ) % _ = r % _ by rw [e, Int.emod_eq_of_lt (by omega) (by omega)]))
        omega
      rw [add_right_comm, add_mul_eq pA, add_mul_eq pA', add_mul_eq pB, add_mul_eq pB,
        splitColumns_eq u0 u1.le, splitColumns_eq u0 u1.le]
      rcases (by omega : u + 1 = n ∨ u + 2 = n ∨ u + 2 < n) with g | g | g
      · rw [if_pos g, if_pos g]; exact ⟨rfl, Or.inl (Or.inr rfl)⟩
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        refine ⟨rfl, Or.inr ⟨?_, ?_⟩⟩
        · rw [splitPlace, show u = (n : ℤ) - 2 by omega, if_pos le_rfl, sub_self, mul_zero]
        · rw [show u = (n : ℤ) - 2 by omega, show (n : ℤ) - 2 + 1 = n - 1 by ring]
          exact ⟨rfl, rfl⟩
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        refine ⟨rfl, Or.inl (Or.inl ?_)⟩
        rcases h.place_far u0 g with ⟨e, -⟩ | ⟨e, -⟩
        · exact le_abs.2 (Or.inr (by linarith))
        · exact le_abs.2 (Or.inl e)
    have moved : ∀ r : ℤ, ((n + 1 : ℕ) : ℤ) ∣ r - n →
        splitColumns n a 3 (3 / 2) r = 3 / 2 ∧ splitColumns n a 3 (-(3 / 2)) r = -(3 / 2) ∧
          splitRows n b r = splitRows n b n ∧ splitRows n b (r + 1) = splitRows n b (n + 1) :=
      fun r hr => ⟨by rw [IsPassing.congr_of_dvd pA hr, cols],
        by rw [IsPassing.congr_of_dvd pA' hr, cols], IsPassing.congr_of_dvd pB hr,
        IsPassing.congr_of_dvd pB (by rwa [add_sub_add_right_eq_sub])⟩
    by_cases g : ((n + 1 : ℕ) : ℤ) ∣ q - n <;> by_cases g' : ((n + 1 : ℕ) : ℤ) ∣ q' - n
    · exact absurd (by simpa using dvd_sub g g') hd
    · obtain ⟨x, y, br, br'⟩ := moved q g
      obtain ⟨e, k⟩ := other q' g'
      rw [x, y, e, br, br']
      rcases k with (k | k) | ⟨k, kr, kr'⟩
      · rcases le_abs.1 k with k | k
        · exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
        · exact Or.inl ⟨by linarith, by linarith⟩
      · exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
      · rw [kr, kr']
        exact Or.inr (Or.inr (side.imp (fun s => ⟨s, s⟩) fun s => ⟨s, s⟩))
    · obtain ⟨x, y, br, br'⟩ := moved q' g'
      obtain ⟨e, k⟩ := other q g
      rw [x, y, e, br, br']
      rcases k with (k | k) | ⟨k, kr, kr'⟩
      · rcases le_abs.1 k with k | k
        · exact Or.inl ⟨by linarith, by linarith⟩
        · exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
      · exact Or.inl ⟨by linarith, by linarith⟩
      · rw [kr, kr']
        exact Or.inr (Or.inr (side.symm.imp (fun s => ⟨s, s⟩) fun s => ⟨s, s⟩))
    · rw [(other q g).1, (other q' g').1]
      rcases le_abs.1 sep with s | s
      · exact Or.inl ⟨s, s⟩
      · exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
  · by_cases hd : ((n + 1 : ℕ) : ℤ) ∣ q - q'
    · exact Or.inl hd
    rcases le_abs.1 (not_lt.1 fun e => hd (h₁.sep_snd _ _ e)) with s | s
    · exact Or.inr (Or.inl ⟨s, s⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith⟩))

/-- **Parts that run the same way.**  If the two parts leave the common row to opposite sides,
pictures of the data and of the exchanged data are plane isotopic. -/
theorem planeIsotopic_exchange_of_straight (h : IsPairData n K a b)
    (hturn : ¬(b (n - 1) < b (n - 2) ↔ b (n - 1) < b 0))
    (hvh : ∀ q p, lev (2 * q) ≠ lev (2 * p + 1)) (hD : IsPicture n a b lev D)
    (hD' : IsPicture n (exchange n a (n - 2) (n - 1)) b lev D') : D.PlaneIsotopic D' := by
  have h3 := h.three_le
  obtain ⟨Ke, he⟩ := h.exists_isCorners_exchange
  obtain ⟨K₂, h₂⟩ := h.exists_isCorners_split (va := 3) (vb := -(3 / 2)) (by norm_num)
    (by norm_num) (by norm_num)
  obtain ⟨E₁, hE₁⟩ := h.exists_split hvh (va := 3) (vb := 3 / 2) (by norm_num) (by norm_num)
    (by norm_num) (lev (2 * n - 2))
  obtain ⟨E₂, hE₂⟩ := h.exists_split hvh (va := 3) (vb := -(3 / 2)) (by norm_num) (by norm_num)
    (by norm_num) (lev (2 * n - 2))
  obtain ⟨E₃, hE₃⟩ := h.exists_split hvh (va := 3) (vb := -(3 / 2)) (by norm_num) (by norm_num)
    (by norm_num) (lev (2 * n - 4))
  have hl : IsLevels (n + 1) (splitColumns n a 3 (-(3 / 2))) (splitRows n b)
      (splitLevels n lev (lev (2 * n - 2))) := h.isLevels_split hvh _
  refine (h.planeIsotopic_join (by norm_num) (by norm_num) (by norm_num) hD hE₁).trans
    ((planeIsotopic_of_isDeformable hE₁ hE₂ (h.isDeformable_straight hturn) fun q p _ hx =>
      mul_self_pos.2 (sub_ne_zero.2 (hl.ne q p hx))).trans
    ((h.planeIsotopic_relevel h₂ hvh hE₂ hE₃).trans ?_))
  -- read from the corner before, the horizontal part of the common row is a jog
  obtain ⟨E₄, hE₄⟩ := exists_isPicture ((isLoose_of_isCorners h₂).shift_index (-1))
    ((h.isLevels_split hvh (c := lev (2 * n - 4)) _).shift_index (-1)) (Nat.succ_pos n)
  obtain ⟨-, -, -, hn, -, -, -, hle, -, -⟩ := id hD'
  obtain ⟨D₄, hD₄⟩ := exists_isPicture ((isLoose_of_isCorners he).shift_index (-1))
    (hle.shift_index (-1)) hn
  refine (hE₃.planeIsotopic_shift (-1) hE₄).trans (Diagram.PlaneDiagram.PlaneIsotopic.trans ?_
    (hD'.planeIsotopic_shift (-1) hD₄).symm)
  obtain ⟨pA, pB, pL⟩ := periodic_split n a b lev 3 (-(3 / 2)) (lev (2 * n - 4))
  have eA : ∀ q : ℤ, 0 ≤ q → q ≤ n → splitColumns n a 3 (-(3 / 2)) (q + -1) =
      if q = 0 then -(3 / 2) else if q = n then 3 else if q + 1 = n then 0
        else splitPlace n a (a (q - 1)) := by
    intro q q0 q1
    rcases (by omega : q = 0 ∨ (1 ≤ q ∧ q = n) ∨ (1 ≤ q ∧ q + 1 = n) ∨ (1 ≤ q ∧ q + 1 < n))
      with g | ⟨g, g'⟩ | ⟨g, g'⟩ | ⟨g, g'⟩
    · subst g
      rw [if_pos rfl, ← pA]
      rw [splitColumns_eq (by omega) (by omega), if_neg (by omega), if_pos (by omega)]
    · rw [if_neg (by omega), if_pos g', splitColumns_eq (by omega) (by omega), if_pos (by omega)]
    · rw [if_neg (by omega), if_neg (by omega), if_pos g', show q + -1 = (n : ℤ) - 2 by omega]
      exact h.place_zero
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
        splitColumns_eq (by omega) (by omega), if_neg (by omega), if_neg (by omega)]
      rfl
  have eB : ∀ q : ℤ, 0 ≤ q → q ≤ n → splitRows n b (q + -1) =
      if q = 0 then splitRows n b n else splitRows n b (q - 1) := by
    intro q q0 q1
    split_ifs with g
    · subst g
      rw [← pB]; congr 1; omega
    · rfl
  have hJ : IsJogColumn n K₂ (fun q => splitColumns n a 3 (-(3 / 2)) (q + -1))
      fun q => splitRows n b (q + -1) := by
    refine ⟨by omega, isCorners_shift_index h₂ (-1), ?_, fun q q0 q1 hs => ?_⟩
    · show Strictly (splitRows n b ((n : ℤ) + -1)) (splitRows n b ((n : ℤ) - 1 + -1))
        (splitRows n b ((0 : ℤ) + -1))
      rw [eB n (by omega) le_rfl, eB (n - 1) (by omega) (by omega), eB 0 le_rfl (by omega),
        if_neg (by omega), if_neg (by omega), if_pos rfl, h.rows_near.1,
        show (n : ℤ) - 1 - 1 = n - 2 by ring]
      have e2 : splitRows n b ((n : ℤ) - 2) = 10 * (b (n - 2) - b (n - 1)) := by
        rw [splitRows_eq (by omega) (by omega), if_neg (by omega)]
      have e0 : splitRows n b 0 = 10 * (b 0 - b (n - 1)) := by
        rw [splitRows_eq le_rfl (by omega), if_neg (by omega)]
      have far2 := h.rows_far (q := (n : ℤ) - 2) (by omega) (by omega)
      rw [e2] at far2 ⊢
      rcases h.jog_side with ⟨u, v⟩ | ⟨u, v⟩ <;> rw [e0] at v <;> rw [u]
      · rcases le_abs.1 far2 with e | e
        · exact absurd (iff_of_true (by linarith : b (n - 1) < b (n - 2)) (by linarith)) hturn
        · exact Or.inl ⟨by linarith, by norm_num⟩
      · rcases le_abs.1 far2 with e | e
        · exact Or.inr ⟨by norm_num, by linarith⟩
        · exact absurd (iff_of_false (by linarith : ¬ b (n - 1) < b (n - 2)) (by linarith)) hturn
    · simp only [eA q q0 (by omega), eA (n - 1) (by omega) (by omega), eA n (by omega) le_rfl] at hs
      rw [if_neg (show ¬ ((n : ℤ) - 1 = 0) by omega), if_neg (show ¬ ((n : ℤ) - 1 = n) by omega),
        if_pos (show (n : ℤ) - 1 + 1 = n by ring), if_neg (show ¬ ((n : ℤ) = 0) by omega),
        if_pos trivial] at hs
      split_ifs at hs with g g' g''
      · rcases hs with ⟨u, v⟩ | ⟨u, v⟩ <;> linarith
      · omega
      · omega
      · rcases h.place_far (q := q - 1) (by omega) (by omega) with ⟨e, -⟩ | ⟨e, -⟩ <;>
          rcases hs with ⟨u, v⟩ | ⟨u, v⟩ <;> linarith
  refine (hJ.planeIsotopic (isCorners_shift_index he (-1)) (fun r r' u v u' v' => ?_)
    (fun r r' u v u' v' => ?_) hD₄ hE₄ (fun m m0 m1 => ?_) ?_ ?_).symm
  · -- the columns
    have kind : ∀ w : ℤ, 0 ≤ w → w < n →
        (exchange n a (n - 2) (n - 1) (w + -1) = a (n - 2) ∧
          splitColumns n a 3 (-(3 / 2)) ((if w + 1 = n then (n : ℤ) else w) + -1) = -(3 / 2)) ∨
        (exchange n a (n - 2) (n - 1) (w + -1) = a (n - 2) + 1 ∧
          splitColumns n a 3 (-(3 / 2)) ((if w + 1 = n then (n : ℤ) else w) + -1) = 3) ∨
        (∃ t : ℤ, 0 ≤ t ∧ t + 2 < n ∧ exchange n a (n - 2) (n - 1) (w + -1) = a t ∧
          splitColumns n a 3 (-(3 / 2)) ((if w + 1 = n then (n : ℤ) else w) + -1) =
            splitPlace n a (a t)) := by
      intro w w0 w1
      rcases (by omega : w = 0 ∨ w + 1 = n ∨ (1 ≤ w ∧ w + 1 < n)) with g | g | ⟨g, g'⟩
      · subst g
        refine Or.inl ⟨?_, ?_⟩
        · rw [← he.periodic_fst, h.exchange_eq _ (by omega) (by omega), if_neg (by omega),
            if_pos (by omega)]
        · rw [if_neg (by omega), eA 0 le_rfl (by omega), if_pos rfl]
      · refine Or.inr (Or.inl ⟨?_, ?_⟩)
        · rw [h.exchange_eq _ (by omega) (by omega), if_pos (by omega)]
        · rw [if_pos g, eA n (by omega) le_rfl, if_neg (by omega), if_pos rfl]
      · refine Or.inr (Or.inr ⟨w - 1, by omega, by omega, ?_, ?_⟩)
        · rw [h.exchange_eq _ (by omega) (by omega), if_neg (by omega), if_neg (by omega)]
          rfl
        · rw [if_neg (by omega), eA w w0 w1.le, if_neg (by omega), if_neg (by omega),
            if_neg (by omega)]
    show exchange n a (n - 2) (n - 1) (r + -1) < exchange n a (n - 2) (n - 1) (r' + -1) ↔ _
    rcases kind r u v with ⟨x, y⟩ | ⟨x, y⟩ | ⟨t, t0, t1, x, y⟩ <;>
      rcases kind r' u' v' with ⟨x', y'⟩ | ⟨x', y'⟩ | ⟨t', t0', t1', x', y'⟩ <;>
      rw [x, x', y, y']
    · simp
    · constructor <;> intro <;> linarith
    · rcases h.place_far t0' t1' with ⟨e, e'⟩ | ⟨e, e'⟩ <;> constructor <;> intro <;> linarith
    · constructor <;> intro <;> linarith
    · simp
    · rcases h.place_far t0' t1' with ⟨e, e'⟩ | ⟨e, e'⟩ <;> constructor <;> intro <;> linarith
    · rcases h.place_far t0 t1 with ⟨e, e'⟩ | ⟨e, e'⟩ <;> constructor <;> intro <;> linarith
    · rcases h.place_far t0 t1 with ⟨e, e'⟩ | ⟨e, e'⟩ <;> constructor <;> intro <;> linarith
    · rcases h.place_far t0 t1 with ⟨e, e'⟩ | ⟨e, e'⟩ <;>
        rcases h.place_far t0' t1' with ⟨f, f'⟩ | ⟨f, f'⟩
      · rw [splitPlace, if_pos (by linarith), splitPlace, if_pos (by linarith)]
        constructor <;> intro <;> linarith
      · constructor <;> intro <;> linarith
      · constructor <;> intro <;> linarith
      · rw [splitPlace, if_neg (by linarith), splitPlace, if_neg (by linarith)]
        constructor <;> intro <;> linarith
  · -- the rows
    show b (r + -1) < b (r' + -1) ↔ splitRows n b (r + -1) < splitRows n b (r' + -1)
    have wb : b ((0 : ℤ) + -1) = b (n - 1) := by
      rw [← h.corners.periodic_snd]; congr 1
    obtain ⟨z, o⟩ := h.rows_near
    obtain ⟨o₁, o₂⟩ := abs_le.1 o.le
    have far : ∀ w : ℤ, 0 ≤ w → w + 1 < n →
        splitRows n b w = 10 * (b w - b (n - 1)) ∧ 10 ≤ |10 * (b w - b (n - 1))| := fun w g g' => by
      have e : splitRows n b w = 10 * (b w - b (n - 1)) := by
        rw [splitRows_eq g (by omega), if_neg (by omega)]
      exact ⟨e, e ▸ h.rows_far g g'⟩
    rw [eB r u v.le, eB r' u' v'.le]
    rcases eq_or_ne r 0 with rfl | hr <;> rcases eq_or_ne r' 0 with rfl | hr'
    · simp
    · rw [if_pos rfl, if_neg hr', wb]
      obtain ⟨e, f⟩ := far (r' - 1) (by omega) (by omega)
      rw [e, show r' + -1 = r' - 1 from rfl]
      rcases le_abs.1 f with f | f <;> constructor <;> intro <;> linarith
    · rw [if_neg hr, if_pos rfl, wb]
      obtain ⟨e, f⟩ := far (r - 1) (by omega) (by omega)
      rw [e, show r + -1 = r - 1 from rfl]
      rcases le_abs.1 f with f | f <;> constructor <;> intro <;> linarith
    · rw [if_neg hr, if_neg hr']
      exact order_rows (by omega) (by omega) (by omega) (by omega)
  · show splitLevels n lev (lev (2 * n - 4)) (m + 2 * -1) = lev (m + 2 * -1)
    rcases (by omega : m = 0 ∨ m = 1 ∨ 2 ≤ m) with g | g | g
    · subst g
      rw [← pL, show (0 : ℤ) + 2 * -1 + 2 * ((n + 1 : ℕ) : ℤ) = 2 * n by omega,
        h.splitLevels_last.2.1, ← hle.periodic (0 + 2 * -1)]
      congr 1
    · subst g
      rw [← pL, show (1 : ℤ) + 2 * -1 + 2 * ((n + 1 : ℕ) : ℤ) = 2 * n + 1 by omega,
        h.splitLevels_last.2.2, ← hle.periodic (1 + 2 * -1)]
      congr 1
    · rw [splitLevels_eq (by omega) (by omega), if_neg (by omega), if_pos (by omega)]
  · show splitLevels n lev (lev (2 * n - 4)) (2 * n + 2 * -1) = lev (2 * n - 2 + 2 * -1)
    rw [splitLevels_eq (by omega) (by omega), if_pos (by ring)]
    congr 1
    ring
  · show splitLevels n lev (lev (2 * n - 4)) (2 * n + 1 + 2 * -1) = lev (2 * n - 1 + 2 * -1)
    rw [splitLevels_eq (by omega) (by omega), if_neg (by omega), if_neg (by omega)]
    congr 1
    ring

end IsPairData

end LowDimensionalTopology.GridPicture
