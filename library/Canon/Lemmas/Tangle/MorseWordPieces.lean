/-
The words of products and of tensor products with strands.
-/
import Canon.Lemmas.Tangle.MorseTransfer
import Canon.Lemmas.Tangle.MorseWordStatics
import Canon.Lemmas.Tangle.IdentityLaw

/-!
# The word of a product and of a tensor product with strands

The word of a tangle diagram (`TangleB.IsMorseWord`) is read from the words of its pieces.

* `TangleB.IsProduct.isMorseWord`: the word of a product `T₁ · T₂` is the word of the lower
  factor `T₂` followed by the word of the upper factor `T₁`.
* `TangleB.IsTensor.isMorseWord_of_left`, `TangleB.IsTensor.isMorseWord_of_right`: a tensor
  product with a tangle whose word is empty, a bundle of strands, reads the word of the other
  factor with the bottom word of the strands added to every slab, on the side of the strands.

Each factor is a window of the product, moved by a vector of the plane, so its word is carried
over by `TangleB.IsWordIn.of_orientedCarrier_window`.
-/

open Set Filter Autonomous.WordCat
open scoped Topology

namespace TangleB

variable {a c : ℕ}

/-! ### The factors as windows of a product -/

/-- The bottom level of a tangle with a word is regular and reads the bottom word. -/
theorem IsMorseWord.isLevelWord_botWord {T : TangleB a c} {w : List (Slab RibbonCat.sig)}
    (h : T.IsMorseWord w) : T.IsLevelWord 0 T.width 0 T.botWord := by
  obtain ⟨zs, ws, -, hmem, -, -, hreg⟩ := h
  obtain ⟨⟨l, hl⟩, -⟩ := hreg 0 (left_mem_Icc.2 T.height_pos.le)
    fun h0 => lt_irrefl 0 (hmem 0 h0).1
  exact hl.eq_botWord ▸ hl

/-- The top level of a tangle with a word is regular and reads the top word. -/
theorem IsMorseWord.isLevelWord_topWord {T : TangleB a c} {w : List (Slab RibbonCat.sig)}
    (h : T.IsMorseWord w) : T.IsLevelWord 0 T.width T.height T.topWord := by
  obtain ⟨zs, ws, -, hmem, -, -, hreg⟩ := h
  obtain ⟨⟨l, hl⟩, -⟩ := hreg T.height (right_mem_Icc.2 T.height_pos.le)
    fun h0 => lt_irrefl _ (hmem _ h0).2
  exact hl.eq_topWord ▸ hl

/-- The word of a diagram is a path from the word on the bottom line to the word on the top
line. -/
theorem IsMorseWord.isPath {T : TangleB a c} {w : List (Slab RibbonCat.sig)}
    (h : T.IsMorseWord w) : IsPath T.botWord w T.topWord :=
  IsWordIn.isPath T.height_pos.le le_rfl le_rfl h h.isLevelWord_botWord h.isLevelWord_topWord

section Factors

variable {a₁ c₁ a₂ c₂ : ℕ} {T₁ : TangleB a₁ c₁} {T₂ : TangleB a₂ c₂} {T : TangleB a c}

/-- Up to the height of its lower factor, the oriented image of a product is that of the lower
factor. -/
theorem IsProduct.mem_orientedCarrier_iff_of_le (h : IsProduct T₁ T₂ T) {p v : ℝ × ℝ × ℝ}
    (hp : p.2.2 ≤ T₂.height) : (p, v) ∈ T.orientedCarrier ↔ (p, v) ∈ T₂.orientedCarrier := by
  rw [h.mem_orientedCarrier_iff]
  refine or_iff_left_of_imp fun h' => ?_
  have h1 : 0 ≤ p.2.2 - T₂.height := (T₁.snd_snd_mem_Icc_of_mem_orientedCarrier h').1
  have hz : (p - (0, 0, T₂.height)).2.2 = 0 := le_antisymm (sub_nonpos.2 hp) h1
  have hy : p.2.1 - 0 = 0 := T₁.snd_fst_eq_zero_of_mem_orientedCarrier h' (Or.inl hz)
  have e : p - (0, 0, T₂.height) = (p.1, 0, 0) :=
    Prod.ext (sub_zero _) (Prod.ext hy hz)
  have e' : (p.1, (0 : ℝ), T₂.height) = p :=
    Prod.ext rfl (Prod.ext (by rw [sub_zero] at hy; exact hy.symm)
      (by have : p.2.2 - T₂.height = 0 := hz; linarith))
  rw [e] at h'
  exact e' ▸ (h.ends_iff p.1 v).1 h'

/-- From the height of its lower factor on, the oriented image of a product is that of the
upper factor, moved up. -/
theorem IsProduct.add_mem_orientedCarrier_iff (h : IsProduct T₁ T₂ T) {p v : ℝ × ℝ × ℝ}
    (hp : 0 ≤ p.2.2) :
    (p + (0, 0, T₂.height), v) ∈ T.orientedCarrier ↔ (p, v) ∈ T₁.orientedCarrier := by
  rw [h.mem_orientedCarrier_iff, add_sub_cancel_right]
  refine or_iff_right_of_imp fun h' => ?_
  have h1 : p.2.2 + T₂.height ≤ T₂.height := (T₂.snd_snd_mem_Icc_of_mem_orientedCarrier h').2
  have hz0 : p.2.2 = 0 := le_antisymm (by linarith) hp
  have hz : (p + (0, 0, T₂.height)).2.2 = T₂.height := by
    show p.2.2 + T₂.height = _
    rw [hz0, zero_add]
  have hy : p.2.1 + 0 = 0 := T₂.snd_fst_eq_zero_of_mem_orientedCarrier h' (Or.inr hz)
  have e : p + (0, 0, T₂.height) = (p.1, 0, T₂.height) :=
    Prod.ext (add_zero _) (Prod.ext hy hz)
  have e' : (p.1, (0 : ℝ), (0 : ℝ)) = p :=
    Prod.ext rfl (Prod.ext (by rw [add_zero] at hy; exact hy.symm) hz0.symm)
  rw [e] at h'
  exact e' ▸ (h.ends_iff p.1 v).2 h'

/-- Up to the width of its left factor, the oriented image of a tensor product is that of the
left factor. -/
theorem IsTensor.mem_orientedCarrier_iff_of_le (h : IsTensor T₁ T₂ T) {p v : ℝ × ℝ × ℝ}
    (hp : p.1 ≤ T₁.width) : (p, v) ∈ T.orientedCarrier ↔ (p, v) ∈ T₁.orientedCarrier := by
  rw [h.mem_orientedCarrier_iff]
  refine or_iff_left_of_imp fun h' => ?_
  have h1 : 0 < p.1 - T₁.width := (T₂.fst_mem_Ioo_of_mem_orientedCarrier h').1
  linarith

/-- From the width of its left factor on, the oriented image of a tensor product is that of the
right factor, moved to the right. -/
theorem IsTensor.add_mem_orientedCarrier_iff (h : IsTensor T₁ T₂ T) {p v : ℝ × ℝ × ℝ}
    (hp : 0 ≤ p.1) :
    (p + (T₁.width, 0, 0), v) ∈ T.orientedCarrier ↔ (p, v) ∈ T₂.orientedCarrier := by
  rw [h.mem_orientedCarrier_iff, add_sub_cancel_right]
  refine or_iff_right_of_imp fun h' => ?_
  have h1 : p.1 + T₁.width < T₁.width := (T₁.fst_mem_Ioo_of_mem_orientedCarrier h').2
  linarith

/-- The left factor of a tensor product reads its word in the left part of the box of the
product. -/
theorem IsTensor.isWordIn_left (h : IsTensor T₁ T₂ T) {w : List (Slab RibbonCat.sig)}
    (h₁ : T₁.IsMorseWord w) : T.IsWordIn 0 T₁.width 0 T.height [] w := by
  have h3 := IsWordIn.of_orientedCarrier_window (S := T) (dx := 0) (dz := 0) h₁
    T₁.width_pos.le le_rfl le_rfl fun p v _ hp _ _ => by
      rw [show p + ((0 : ℝ), (0 : ℝ), (0 : ℝ)) = p from add_zero p]
      exact (h.mem_orientedCarrier_iff_of_le hp).symm
  simp only [add_zero] at h3
  rw [← h.height_left] at h3
  exact h3

/-- The right factor of a tensor product reads its word in the right part of the box of the
product. -/
theorem IsTensor.isWordIn_right (h : IsTensor T₁ T₂ T) {w : List (Slab RibbonCat.sig)}
    (h₂ : T₂.IsMorseWord w) : T.IsWordIn T₁.width T.width 0 T.height [] w := by
  have h3 := IsWordIn.of_orientedCarrier_window (S := T) (dx := T₁.width) (dz := 0) h₂
    T₂.width_pos.le le_rfl le_rfl fun p v hp _ _ _ => (h.add_mem_orientedCarrier_iff hp).symm
  simp only [add_zero, zero_add] at h3
  rw [← h.height_right, add_comm, ← h.width_eq] at h3
  exact h3

end Factors

/-! ### The words -/

/-- The word of a product: first the lower factor, then the upper factor. -/
theorem IsProduct.isMorseWord {a₁ c₁ a₂ c₂ : ℕ} {T₁ : TangleB a₁ c₁} {T₂ : TangleB a₂ c₂}
    {T : TangleB a c} (h : IsProduct T₁ T₂ T) {w₁ w₂ : List (Slab RibbonCat.sig)}
    (h₁ : T₁.IsMorseWord w₁) (h₂ : T₂.IsMorseWord w₂) : T.IsMorseWord (w₂ ++ w₁) := by
  have hle : T₂.height ≤ T.height := by
    rw [h.height_eq]
    linarith [T₁.height_pos]
  have hbot : T.IsWordIn 0 T.width 0 T₂.height [] w₂ := by
    have h3 := IsWordIn.of_orientedCarrier_window (S := T) (dx := 0) (dz := 0) h₂
      T₂.width_pos.le le_rfl le_rfl fun p v _ _ _ hp => by
        rw [show p + ((0 : ℝ), (0 : ℝ), (0 : ℝ)) = p from add_zero p]
        exact (h.mem_orientedCarrier_iff_of_le hp).symm
    simp only [add_zero] at h3
    rw [← h.width_right] at h3
    exact h3
  have htop : T.IsWordIn 0 T.width T₂.height T.height [] w₁ := by
    have h3 := IsWordIn.of_orientedCarrier_window (S := T) (dx := 0) (dz := T₂.height) h₁
      T₁.width_pos.le le_rfl le_rfl fun p v _ _ hp _ => (h.add_mem_orientedCarrier_iff hp).symm
    simp only [add_zero, zero_add] at h3
    rw [← h.height_eq, ← h.width_left] at h3
    exact h3
  exact hbot.append T₂.height_pos.le hle htop

/-- Strands placed on the left add their word on the left of every slab. -/
theorem IsTensor.isMorseWord_of_left {a₁ c₁ a₂ c₂ : ℕ} {T₁ : TangleB a₁ c₁}
    {T₂ : TangleB a₂ c₂} {T : TangleB a c} (h : IsTensor T₁ T₂ T)
    (h₁ : T₁.IsMorseWord []) {w : List (Slab RibbonCat.sig)} (h₂ : T₂.IsMorseWord w) :
    T.IsMorseWord (w.map (Slab.addLeft T₁.botWord)) := by
  have hl : T.IsLevelWord 0 T₁.width 0 T₁.botWord := by
    have h3 := h₁.isLevelWord_botWord.of_orientedCarrier_window (S := T) (dx := 0) (dz := 0)
      T₁.width_pos.le fun p v _ hp _ => by
        rw [show p + ((0 : ℝ), (0 : ℝ), (0 : ℝ)) = p from add_zero p]
        exact (h.mem_orientedCarrier_iff_of_le hp).symm
    simp only [add_zero] at h3
    exact h3
  exact (h.isWordIn_right h₂).addLeft (h.isWordIn_left h₁) hl T₁.width_pos
    (by rw [h.width_eq]; linarith [T₂.width_pos]) T.height_pos.le le_rfl le_rfl

/-- Strands placed on the right add their word on the right of every slab. -/
theorem IsTensor.isMorseWord_of_right {a₁ c₁ a₂ c₂ : ℕ} {T₁ : TangleB a₁ c₁}
    {T₂ : TangleB a₂ c₂} {T : TangleB a c} (h : IsTensor T₁ T₂ T)
    {w : List (Slab RibbonCat.sig)} (h₁ : T₁.IsMorseWord w) (h₂ : T₂.IsMorseWord []) :
    T.IsMorseWord (w.map (Slab.addRight T₂.botWord)) := by
  have hl : T.IsLevelWord T₁.width T.width 0 T₂.botWord := by
    have h3 := h₂.isLevelWord_botWord.of_orientedCarrier_window (S := T) (dx := T₁.width)
      (dz := 0) T₂.width_pos.le fun p v hp _ _ => (h.add_mem_orientedCarrier_iff hp).symm
    simp only [add_zero, zero_add] at h3
    rw [add_comm, ← h.width_eq] at h3
    exact h3
  exact (h.isWordIn_left h₁).addRight (h.isWordIn_right h₂) hl T₁.width_pos
    (by rw [h.width_eq]; linarith [T₂.width_pos]) T.height_pos.le le_rfl le_rfl

end TangleB
