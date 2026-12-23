import Canon.Other.Proofs.Lemmas.Knot.Cobordism.CollarIsotopy

/-!
# Associativity and units of stacking

Rounded piecewise linear changes of time carry the two bracketings of a triple stack onto one
another, and a stack with a product onto the other factor.
-/

noncomputable section

open Set
open scoped ContDiff

namespace Canon

namespace TimeChange

open Braiding (rampSlope)

/-- Between roundings a bend is affine: only the kinks passed count. -/
theorem bend_between {δ : ℝ} {b c : ℕ → ℝ} {n k : ℕ} (hδ : 0 < δ) (hk : k ≤ n) {t : ℝ}
    (hbelow : ∀ i < k, b i + δ ≤ t) (habove : ∀ i, k ≤ i → i < n → t + δ ≤ b i) :
    bend δ b c n t = t + ∑ i ∈ Finset.range k, c i * (t - b i) ∧
      deriv (bend δ b c n) t = 1 + ∑ i ∈ Finset.range k, c i := by
  constructor
  · rw [bend_eq hδ fun i hi => ?_]
    · refine congrArg (t + ·) ((Finset.sum_subset (Finset.range_mono hk) fun i hi hi' => ?_).symm
        |>.trans (Finset.sum_congr rfl fun i hi => ?_))
      · rw [Finset.mem_range] at hi hi'
        rw [max_eq_left (by linarith [habove i (not_lt.1 hi') hi]), mul_zero]
      · rw [max_eq_right (by linarith [hbelow i (Finset.mem_range.1 hi)])]
    · rcases lt_or_ge i k with h | h
      · exact le_abs.2 (Or.inl (by linarith [hbelow i h]))
      · exact le_abs.2 (Or.inr (by linarith [habove i h hi]))
  · rw [(hasDerivAt_bend hδ.ne' t).deriv, bendSlope]
    refine congrArg (1 + ·) ((Finset.sum_subset (Finset.range_mono hk) fun i hi hi' => ?_).symm
      |>.trans (Finset.sum_congr rfl fun i hi => ?_))
    · rw [Finset.mem_range] at hi hi'
      rw [Braiding.rampSlope_eq_zero (by
        rw [div_le_iff₀ hδ]; linarith [habove i (not_lt.1 hi') hi]), mul_zero]
    · rw [Braiding.rampSlope_eq_one (by
        rw [le_div_iff₀ hδ]; linarith [hbelow i (Finset.mem_range.1 hi)]), mul_one]

/-- A change of time that is `t ↦ 2 t - 1` away from `η`-neighbourhoods of `1/2` and `1`. -/
theorem exists_dropLower {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 32) :
    ∃ h : TimeChange, ∀ t ∈ Icc (1 / 2 + 2 * η) (1 - 2 * η),
      h.toFun t = 2 * t - 1 ∧ deriv h.toFun t = 2 := by
  set s := 3 * η / (1 + η) with hs
  have hs0 : 0 < s := by positivity
  have hs' : s * (1 + η) = 3 * η := by rw [hs, div_mul_cancel₀]; positivity
  let b : ℕ → ℝ := fun i => [η / 2, 1 / 2 + η, 1 - η, 1 - η / 2].getD i 0
  let c : ℕ → ℝ := fun i => [s - 1, 2 - s, 1, -2].getD i 0
  have hb : ∀ i < 4, η / 4 + η / 8 ≤ b i ∧ b i + η / 8 ≤ 1 - η / 4 := by
    intro i hi
    interval_cases i <;> simp [b] <;> constructor <;> linarith
  have hgap : ∀ i, i + 1 < 4 → b i + 2 * (η / 8) ≤ b (i + 1) := by
    intro i hi
    have : i < 3 := by omega
    interval_cases i <;> simp [b] <;> linarith
  have hsum : ∀ k ≤ 4, 0 < 1 + ∑ i ∈ Finset.range k, c i := by
    intro k hk
    interval_cases k <;> simp [c, Finset.sum_range_succ] <;> linarith
  refine ⟨ofBend (η / 8) b c 4 (η / 4) (by linarith) (by linarith) (by linarith) hb hgap hsum
    (by simp [c, Finset.sum_range_succ]) ?_, fun t ht => ?_⟩
  · simp [b, c, Finset.sum_range_succ]
    linear_combination (-1 / 2 : ℝ) * hs'
  · obtain ⟨e, e'⟩ := bend_between (δ := η / 8) (b := b) (c := c) (n := 4) (k := 2) (by linarith)
      (by norm_num) (t := t)
      (fun i hi => by interval_cases i <;> simp [b] <;> linarith [ht.1])
      (fun i hi hi' => by interval_cases i <;> simp [b] <;> linarith [ht.2])
    refine ⟨e.trans ?_, e'.trans ?_⟩ <;> simp [b, c, Finset.sum_range_succ]
    linear_combination (1 / 2 : ℝ) * hs'

/-- A change of time that is `t ↦ 2 t` away from `η`-neighbourhoods of `0` and `1/2`. -/
theorem exists_dropUpper {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 32) :
    ∃ h : TimeChange, ∀ t ∈ Icc (2 * η) (1 / 2 - 2 * η),
      h.toFun t = 2 * t ∧ deriv h.toFun t = 2 := by
  set s := 3 * η / (1 + η) with hs
  have hs0 : 0 < s := by positivity
  have hs' : s * (1 + η) = 3 * η := by rw [hs, div_mul_cancel₀]; positivity
  let b : ℕ → ℝ := fun i => [η / 2, η, 1 / 2 - η, 1 - η / 2].getD i 0
  let c : ℕ → ℝ := fun i => [2, -1, s - 2, 1 - s].getD i 0
  have hb : ∀ i < 4, η / 4 + η / 8 ≤ b i ∧ b i + η / 8 ≤ 1 - η / 4 := by
    intro i hi
    interval_cases i <;> simp [b] <;> constructor <;> linarith
  have hgap : ∀ i, i + 1 < 4 → b i + 2 * (η / 8) ≤ b (i + 1) := by
    intro i hi
    have : i < 3 := by omega
    interval_cases i <;> simp [b] <;> linarith
  have hsum : ∀ k ≤ 4, 0 < 1 + ∑ i ∈ Finset.range k, c i := by
    intro k hk
    interval_cases k <;> simp [c, Finset.sum_range_succ] <;> linarith
  refine ⟨ofBend (η / 8) b c 4 (η / 4) (by linarith) (by linarith) (by linarith) hb hgap hsum
    (by simp [c, Finset.sum_range_succ]; ring) ?_, fun t ht => ?_⟩
  · simp [b, c, Finset.sum_range_succ]
    linear_combination (-1 / 2 : ℝ) * hs'
  · obtain ⟨e, e'⟩ := bend_between (δ := η / 8) (b := b) (c := c) (n := 4) (k := 2) (by linarith)
      (by norm_num) (t := t)
      (fun i hi => by interval_cases i <;> simp [b] <;> linarith [ht.1])
      (fun i hi hi' => by interval_cases i <;> simp [b] <;> linarith [ht.2])
    refine ⟨e.trans ?_, e'.trans ?_⟩ <;> simp [b, c, Finset.sum_range_succ]
    ring

/-- A change of time that carries the pieces `[0, 1/4]`, `[1/4, 1/2]`, `[1/2, 1]` to the pieces
`[0, 1/2]`, `[1/2, 3/4]`, `[3/4, 1]`, affinely away from `η`-neighbourhoods of their ends. -/
theorem exists_regroup {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 32) :
    ∃ h : TimeChange,
      (∀ t ∈ Icc (2 * η) (1 / 4 - 2 * η), h.toFun t = 2 * t ∧ deriv h.toFun t = 2) ∧
      (∀ t ∈ Icc (1 / 4 + 2 * η) (1 / 2 - 2 * η),
        h.toFun t = t + 1 / 4 ∧ deriv h.toFun t = 1) ∧
      ∀ t ∈ Icc (1 / 2 + 2 * η) (1 - 2 * η),
        h.toFun t = (t + 1) / 2 ∧ deriv h.toFun t = 1 / 2 := by
  let b : ℕ → ℝ := fun i => [η / 2, η, 1 / 4, 1 / 2, 1 - η, 1 - η / 4].getD i 0
  let c : ℕ → ℝ := fun i => [2, -1, -1, -(1 / 2), -(1 / 6), 2 / 3].getD i 0
  have hb : ∀ i < 6, η / 8 + η / 8 ≤ b i ∧ b i + η / 8 ≤ 1 - η / 8 := by
    intro i hi
    interval_cases i <;> simp [b] <;> constructor <;> linarith
  have hgap : ∀ i, i + 1 < 6 → b i + 2 * (η / 8) ≤ b (i + 1) := by
    intro i hi
    have : i < 5 := by omega
    interval_cases i <;> simp [b] <;> linarith
  have hsum : ∀ k ≤ 6, 0 < 1 + ∑ i ∈ Finset.range k, c i := by
    intro k hk
    interval_cases k <;> norm_num [c, Finset.sum_range_succ]
  refine ⟨ofBend (η / 8) b c 6 (η / 8) (by linarith) (by linarith) (by linarith) hb hgap hsum
    (by norm_num [c, Finset.sum_range_succ]) ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · simp [b, c, Finset.sum_range_succ]
    ring
  · obtain ⟨e, e'⟩ := bend_between (δ := η / 8) (b := b) (c := c) (n := 6) (k := 2)
      (by linarith) (by norm_num) (t := t)
      (fun i hi => by interval_cases i <;> simp [b] <;> linarith [ht.1])
      (fun i hi hi' => by interval_cases i <;> simp [b] <;> linarith [ht.2])
    refine ⟨e.trans ?_, e'.trans ?_⟩
    · simp [b, c, Finset.sum_range_succ]
      ring
    · norm_num [c, Finset.sum_range_succ]
  · obtain ⟨e, e'⟩ := bend_between (δ := η / 8) (b := b) (c := c) (n := 6) (k := 3)
      (by linarith) (by norm_num) (t := t)
      (fun i hi => by interval_cases i <;> simp [b] <;> linarith [ht.1])
      (fun i hi hi' => by interval_cases i <;> simp [b] <;> linarith [ht.2])
    refine ⟨e.trans ?_, e'.trans ?_⟩
    · simp [b, c, Finset.sum_range_succ]
      ring
    · norm_num [c, Finset.sum_range_succ]
  · obtain ⟨e, e'⟩ := bend_between (δ := η / 8) (b := b) (c := c) (n := 6) (k := 4)
      (by linarith) (by norm_num) (t := t)
      (fun i hi => by interval_cases i <;> simp [b] <;> linarith [ht.1])
      (fun i hi hi' => by interval_cases i <;> simp [b] <;> linarith [ht.2])
    refine ⟨e.trans ?_, e'.trans ?_⟩
    · simp [b, c, Finset.sum_range_succ]
      ring
    · norm_num [c, Finset.sum_range_succ]

end TimeChange

namespace LinkCobordism

variable {L₀ L₁ L₂ L₃ : Link}

/-- A change of time carries a product stacked below onto the cobordism. -/
theorem exists_retime_stack_product_left {S : LinkCobordism L₀ L₁} (hS : S.IsCollared) :
    ∃ h : TimeChange, ∀ t ∈ Icc (0 : ℝ) 1,
      (∃ L, (stack (product L₀) S (isCollared_product L₀) hS).IsProductAt L t ∧
        S.IsProductAt L (h.toFun t)) ∨
      ((∀ x, (x, t) ∈ (stack (product L₀) S (isCollared_product L₀) hS).carrier ↔
          (x, h.toFun t) ∈ S.carrier) ∧
        ∀ x u v, (stack (product L₀) S (isCollared_product L₀) hS).IsPositiveFrame (x, t) u v →
          S.IsPositiveFrame (x, h.toFun t)
            (u.1, deriv h.toFun t * u.2) (v.1, deriv h.toFun t * v.2)) := by
  obtain ⟨a, ha, ha', hlo, hhi⟩ := hS.exists_isProductAt
  set η := min (a / 4) (1 / 32) with hη_def
  have hηa : η ≤ a / 4 := min_le_left _ _
  have hη' : η ≤ 1 / 32 := min_le_right _ _
  have hη : 0 < η := lt_min (by linarith) (by norm_num)
  obtain ⟨h, hmid⟩ := TimeChange.exists_dropLower hη hη'
  have hm := h.strictMono.monotone
  have e₁ := (hmid (1 / 2 + 2 * η) ⟨le_rfl, by linarith⟩).1
  have e₂ := (hmid (1 - 2 * η) ⟨by linarith, le_rfl⟩).1
  refine ⟨h, fun t ht => ?_⟩
  have hin := (h.mem_Icc_iff t).2 ht
  rcases le_or_gt t (1 / 2 + 2 * η) with h1 | h1
  · refine Or.inl ⟨L₀, ?_, hlo _ ⟨hin.1, by linarith [hm h1, e₁]⟩⟩
    rcases le_total t (1 / 2) with h2 | h2
    · exact IsProductAt.stack_lower _ _
        (isProductAt_product L₀ ⟨by linarith [ht.1], by linarith⟩) h2
    · exact IsProductAt.stack_upper _ _ (hlo _ ⟨by linarith, by linarith⟩) h2
  rcases le_or_gt (1 - 2 * η) t with h3 | h3
  · exact Or.inl ⟨L₁, IsProductAt.stack_upper _ _ (hhi _ ⟨by linarith, by linarith [ht.2]⟩)
      (by linarith), hhi _ ⟨by linarith [hm h3, e₂], hin.2⟩⟩
  · obtain ⟨e, e'⟩ := hmid t ⟨h1.le, h3.le⟩
    refine Or.inr ⟨fun x => ?_, fun x u v hp => ?_⟩
    · rw [mem_stack_upper _ _ (by linarith : 1 / 2 < t), e]
    · rw [pos_stack_upper _ _ (by linarith : 1 / 2 < t)] at hp
      rwa [e, e']

/-- A product below is a left unit up to isotopy. -/
theorem isIsotopic_stack_product_left {S : LinkCobordism L₀ L₁} (hS : S.IsCollared) :
    (stack (product L₀) S (isCollared_product L₀) hS).IsIsotopicRelCollars S :=
  let ⟨h, H⟩ := exists_retime_stack_product_left hS
  isIsotopicRelCollars_retime _ _ h H

/-- A change of time carries a product stacked above onto the cobordism. -/
theorem exists_retime_stack_product_right {S : LinkCobordism L₀ L₁} (hS : S.IsCollared) :
    ∃ h : TimeChange, ∀ t ∈ Icc (0 : ℝ) 1,
      (∃ L, (stack S (product L₁) hS (isCollared_product L₁)).IsProductAt L t ∧
        S.IsProductAt L (h.toFun t)) ∨
      ((∀ x, (x, t) ∈ (stack S (product L₁) hS (isCollared_product L₁)).carrier ↔
          (x, h.toFun t) ∈ S.carrier) ∧
        ∀ x u v, (stack S (product L₁) hS (isCollared_product L₁)).IsPositiveFrame (x, t) u v →
          S.IsPositiveFrame (x, h.toFun t)
            (u.1, deriv h.toFun t * u.2) (v.1, deriv h.toFun t * v.2)) := by
  obtain ⟨a, ha, ha', hlo, hhi⟩ := hS.exists_isProductAt
  set η := min (a / 4) (1 / 32) with hη_def
  have hηa : η ≤ a / 4 := min_le_left _ _
  have hη' : η ≤ 1 / 32 := min_le_right _ _
  have hη : 0 < η := lt_min (by linarith) (by norm_num)
  obtain ⟨h, hmid⟩ := TimeChange.exists_dropUpper hη hη'
  have hm := h.strictMono.monotone
  have e₁ := (hmid (2 * η) ⟨le_rfl, by linarith⟩).1
  have e₂ := (hmid (1 / 2 - 2 * η) ⟨by linarith, le_rfl⟩).1
  refine ⟨h, fun t ht => ?_⟩
  have hin := (h.mem_Icc_iff t).2 ht
  rcases le_or_gt t (2 * η) with h1 | h1
  · exact Or.inl ⟨L₀, IsProductAt.stack_lower _ _ (hlo _ ⟨by linarith [ht.1], by linarith⟩)
      (by linarith), hlo _ ⟨hin.1, by linarith [hm h1, e₁]⟩⟩
  rcases le_or_gt (1 / 2 - 2 * η) t with h3 | h3
  · refine Or.inl ⟨L₁, ?_, hhi _ ⟨by linarith [hm h3, e₂], hin.2⟩⟩
    rcases le_total t (1 / 2) with h2 | h2
    · exact IsProductAt.stack_lower _ _ (hhi _ ⟨by linarith, by linarith⟩) h2
    · exact IsProductAt.stack_upper _ _
        (isProductAt_product L₁ ⟨by linarith, by linarith [ht.2]⟩) h2
  · obtain ⟨e, e'⟩ := hmid t ⟨h1.le, h3.le⟩
    refine Or.inr ⟨fun x => ?_, fun x u v hp => ?_⟩
    · rw [mem_stack_lower _ _ (by linarith : t < 1 / 2), e]
    · rw [pos_stack_lower _ _ (by linarith : t < 1 / 2)] at hp
      rwa [e, e']

/-- A product above is a right unit up to isotopy. -/
theorem isIsotopic_stack_product_right {S : LinkCobordism L₀ L₁} (hS : S.IsCollared) :
    (stack S (product L₁) hS (isCollared_product L₁)).IsIsotopicRelCollars S :=
  let ⟨h, H⟩ := exists_retime_stack_product_right hS
  isIsotopicRelCollars_retime _ _ h H

/-- A change of time carries one bracketing of three cobordisms onto the other. -/
theorem exists_retime_stack_assoc {A : LinkCobordism L₀ L₁} {B : LinkCobordism L₁ L₂}
    {C : LinkCobordism L₂ L₃} (hA : A.IsCollared) (hB : B.IsCollared) (hC : C.IsCollared) :
    ∃ h : TimeChange, ∀ t ∈ Icc (0 : ℝ) 1,
      (∃ L, (stack (stack A B hA hB) C (isCollared_stack hA hB) hC).IsProductAt L t ∧
        (stack A (stack B C hB hC) hA (isCollared_stack hB hC)).IsProductAt L (h.toFun t)) ∨
      ((∀ x, (x, t) ∈ (stack (stack A B hA hB) C (isCollared_stack hA hB) hC).carrier ↔
          (x, h.toFun t) ∈ (stack A (stack B C hB hC) hA (isCollared_stack hB hC)).carrier) ∧
        ∀ x u v,
          (stack (stack A B hA hB) C (isCollared_stack hA hB) hC).IsPositiveFrame (x, t) u v →
          (stack A (stack B C hB hC) hA (isCollared_stack hB hC)).IsPositiveFrame (x, h.toFun t)
            (u.1, deriv h.toFun t * u.2) (v.1, deriv h.toFun t * v.2)) := by
  obtain ⟨a, ha, -, hA0, hA1⟩ := hA.exists_isProductAt
  obtain ⟨b, hb, -, hB0, hB1⟩ := hB.exists_isProductAt
  obtain ⟨c, hc, -, hC0, hC1⟩ := hC.exists_isProductAt
  set η := min (min a (min b c) / 16) (1 / 32) with hη_def
  have hη1 : η ≤ min a (min b c) / 16 := min_le_left _ _
  have hη' : η ≤ 1 / 32 := min_le_right _ _
  have hηa : 16 * η ≤ a := by linarith [min_le_left a (min b c)]
  have hηb : 16 * η ≤ b := by linarith [min_le_right a (min b c), min_le_left b c]
  have hηc : 16 * η ≤ c := by linarith [min_le_right a (min b c), min_le_right b c]
  have hη : 0 < η := lt_min (by linarith [lt_min ha (lt_min hb hc)]) (by norm_num)
  obtain ⟨h, hp1, hp2, hp3⟩ := TimeChange.exists_regroup hη hη'
  have hm := h.strictMono.monotone
  have a₁ := (hp1 (2 * η) ⟨le_rfl, by linarith⟩).1
  have a₂ := (hp1 (1 / 4 - 2 * η) ⟨by linarith, le_rfl⟩).1
  have a₃ := (hp2 (1 / 4 + 2 * η) ⟨le_rfl, by linarith⟩).1
  have a₄ := (hp2 (1 / 2 - 2 * η) ⟨by linarith, le_rfl⟩).1
  have a₅ := (hp3 (1 / 2 + 2 * η) ⟨le_rfl, by linarith⟩).1
  have a₆ := (hp3 (1 - 2 * η) ⟨by linarith, le_rfl⟩).1
  refine ⟨h, fun t ht => ?_⟩
  set τ := h.toFun t with hτ
  have hin := (h.mem_Icc_iff t).2 ht
  rcases le_or_gt t (2 * η) with h1 | h1
  · have : τ ≤ 4 * η := by linarith [hm h1, a₁]
    exact Or.inl ⟨L₀, IsProductAt.stack_lower _ _ (IsProductAt.stack_lower _ _
      (hA0 _ ⟨by linarith [ht.1], by linarith⟩) (by linarith)) (by linarith),
      IsProductAt.stack_lower _ _ (hA0 _ ⟨by linarith [hin.1], by linarith⟩) (by linarith)⟩
  rcases le_or_gt t (1 / 4 - 2 * η) with h2 | h2
  · obtain ⟨e, e'⟩ := hp1 t ⟨h1.le, h2⟩
    refine Or.inr ⟨fun x => ?_, fun x u v hp => ?_⟩
    · rw [mem_stack_lower _ _ (by linarith : t < 1 / 2),
        mem_stack_lower _ _ (by linarith : 2 * t < 1 / 2),
        mem_stack_lower _ _ (by linarith : τ < 1 / 2), show τ = 2 * t from e]
    · rw [pos_stack_lower _ _ (by linarith : t < 1 / 2),
        pos_stack_lower _ _ (by linarith : 2 * t < 1 / 2)] at hp
      rw [e', pos_stack_lower _ _ (by linarith : τ < 1 / 2), show τ = 2 * t from e]
      exact hp
  rcases le_or_gt t (1 / 4 + 2 * η) with h3 | h3
  · have k1 : 1 / 2 - 4 * η ≤ τ := by linarith [hm h2.le, a₂]
    have k2 : τ ≤ 1 / 2 + 2 * η := by linarith [hm h3, a₃]
    refine Or.inl ⟨L₁, IsProductAt.stack_lower _ _ ?_ (by linarith), ?_⟩
    · rcases le_total (2 * t) (1 / 2) with k | k
      · exact IsProductAt.stack_lower _ _ (hA1 _ ⟨by linarith, by linarith⟩) k
      · exact IsProductAt.stack_upper _ _ (hB0 _ ⟨by linarith, by linarith⟩) k
    · rcases le_total τ (1 / 2) with k | k
      · exact IsProductAt.stack_lower _ _ (hA1 _ ⟨by linarith, by linarith⟩) k
      · exact IsProductAt.stack_upper _ _ (IsProductAt.stack_lower _ _
          (hB0 _ ⟨by linarith, by linarith⟩) (by linarith)) k
  rcases le_or_gt t (1 / 2 - 2 * η) with h4 | h4
  · obtain ⟨e, e'⟩ := hp2 t ⟨h3.le, h4⟩
    refine Or.inr ⟨fun x => ?_, fun x u v hp => ?_⟩
    · rw [mem_stack_lower _ _ (by linarith : t < 1 / 2),
        mem_stack_upper _ _ (by linarith : 1 / 2 < 2 * t),
        mem_stack_upper _ _ (by linarith : 1 / 2 < τ),
        mem_stack_lower _ _ (by linarith : 2 * τ - 1 < 1 / 2), show τ = t + 1 / 4 from e]
      ring_nf
    · rw [pos_stack_lower _ _ (by linarith : t < 1 / 2),
        pos_stack_upper _ _ (by linarith : 1 / 2 < 2 * t)] at hp
      rw [e', pos_stack_upper _ _ (by linarith : 1 / 2 < τ),
        pos_stack_lower _ _ (by linarith : 2 * τ - 1 < 1 / 2), show τ = t + 1 / 4 from e]
      ring_nf at hp ⊢
      exact hp
  rcases le_or_gt t (1 / 2 + 2 * η) with h5 | h5
  · have k1 : 3 / 4 - 2 * η ≤ τ := by linarith [hm h4.le, a₄]
    have k2 : τ ≤ 3 / 4 + η := by linarith [hm h5, a₅]
    refine Or.inl ⟨L₂, ?_, IsProductAt.stack_upper _ _ ?_ (by linarith)⟩
    · rcases le_total t (1 / 2) with k | k
      · exact IsProductAt.stack_lower _ _ (IsProductAt.stack_upper _ _
          (hB1 _ ⟨by linarith, by linarith⟩) (by linarith)) k
      · exact IsProductAt.stack_upper _ _ (hC0 _ ⟨by linarith, by linarith⟩) k
    · rcases le_total (2 * τ - 1) (1 / 2) with k | k
      · exact IsProductAt.stack_lower _ _ (hB1 _ ⟨by linarith, by linarith⟩) k
      · exact IsProductAt.stack_upper _ _ (hC0 _ ⟨by linarith, by linarith⟩) k
  rcases le_or_gt (1 - 2 * η) t with h6 | h6
  · have k1 : 1 - η ≤ τ := by linarith [hm h6, a₆]
    exact Or.inl ⟨L₃, IsProductAt.stack_upper _ _ (hC1 _ ⟨by linarith, by linarith [ht.2]⟩)
      (by linarith), IsProductAt.stack_upper _ _ (IsProductAt.stack_upper _ _
      (hC1 _ ⟨by linarith, by linarith [hin.2]⟩) (by linarith)) (by linarith)⟩
  · obtain ⟨e, e'⟩ := hp3 t ⟨h5.le, h6.le⟩
    refine Or.inr ⟨fun x => ?_, fun x u v hp => ?_⟩
    · rw [mem_stack_upper _ _ (by linarith : 1 / 2 < t),
        mem_stack_upper _ _ (by linarith : 1 / 2 < τ),
        mem_stack_upper _ _ (by linarith : 1 / 2 < 2 * τ - 1), show τ = (t + 1) / 2 from e]
      ring_nf
    · rw [pos_stack_upper _ _ (by linarith : 1 / 2 < t)] at hp
      rw [e', pos_stack_upper _ _ (by linarith : 1 / 2 < τ),
        pos_stack_upper _ _ (by linarith : 1 / 2 < 2 * τ - 1), show τ = (t + 1) / 2 from e]
      ring_nf at hp ⊢
      exact hp

/-- Stacking is associative up to isotopy. -/
theorem isIsotopic_stack_assoc {A : LinkCobordism L₀ L₁} {B : LinkCobordism L₁ L₂}
    {C : LinkCobordism L₂ L₃} (hA : A.IsCollared) (hB : B.IsCollared) (hC : C.IsCollared) :
    (stack (stack A B hA hB) C (isCollared_stack hA hB) hC).IsIsotopicRelCollars
      (stack A (stack B C hB hC) hA (isCollared_stack hB hC)) :=
  let ⟨h, H⟩ := exists_retime_stack_assoc hA hB hC
  isIsotopicRelCollars_retime _ _ h H

end LinkCobordism

end Canon
