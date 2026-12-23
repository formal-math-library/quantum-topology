import Canon.Models.TangleStacking.StackingBand

open Set Topology Filter
open scoped unitInterval

noncomputable section

namespace TangleStacking

universe w

open RibbonTangle

variable {Lab : Type w} {T₁ T₂ : RibbonTangle Lab}

variable (T₁ T₂) in
/-- A piece on the square: the band of its factor, squeezed into its half. -/
def pieceVal : StackPiece T₁ T₂ → I → I → ℝ × ℝ × ℝ
  | .inl b => fun t s => lowerSqueeze (T₁.toFun (.inl (b, t, s)))
  | .inr b => fun t s => upperSqueeze (T₂.toFun (.inl (b, t, s)))

/-- On the square a piece is the squeezed band. -/
theorem pieceMap_coe (p : StackPiece T₁ T₂) (t s : I) :
    pieceMap T₁ T₂ p ((t : ℝ), (s : ℝ)) = pieceVal T₁ T₂ p t s := by
  rcases p with b | b
  · simp only [pieceMap, pieceVal, normalBand_coe]
  · simp only [pieceMap, pieceVal, normalBand_coe]

variable {h : T₁.target = T₂.source} {c : ℕ → StackPiece T₁ T₂} {L : ℕ}

/-- On the square, the glued band at `τ ∈ [j / L, (j + 1) / L]` is the `j`-th squeezed band at
the ramped parameter. -/
theorem chainMap_coe (hL : 0 < L)
    (hc : ∀ i, i + 1 < L → stackNext T₁ T₂ h (c i) = some (c (i + 1)))
    {w : ℝ} (hw : 0 < w) (hw' : w ≤ 1 / 8) (hε : ∀ p, w ≤ pieceEps T₁ T₂ p) {j : ℕ}
    (hj : j < L) {τ : ℝ} (hτ1 : (j : ℝ) ≤ L * τ) (hτ2 : L * τ ≤ j + 1) (s : I) :
    chainMap T₁ T₂ c L w (τ, s) = pieceVal T₁ T₂ (c j)
      ⟨ramp (slopeIn L j) (slopeOut L j) w (L * τ - j),
        ramp_mem_I (rampParams_chain hL j hw hw') ⟨by linarith, by linarith⟩⟩ s := by
  rw [chainMap_eq_segMap hL hc hw hw' hε hj (q := (τ, (s : ℝ))) (by simp only; linarith)
    (by simp only; linarith)]
  exact pieceMap_coe (c j) ⟨_, _⟩ s

/-- Near its start, the glued band is the ramped first piece, at twice the height. -/
theorem chainMap_start (hL : 0 < L)
    (hc : ∀ i, i + 1 < L → stackNext T₁ T₂ h (c i) = some (c (i + 1)))
    {w : ℝ} (hw : 0 < w) (hw' : w ≤ 1 / 8) (hε : ∀ p, w ≤ pieceEps T₁ T₂ p) {τ : ℝ}
    (hτ0 : -w < L * τ) (hτ : L * τ ≤ w) (s : ℝ) :
    chainMap T₁ T₂ c L w (τ, s) = pieceMap T₁ T₂ (c 0) (2 * τ, s) := by
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  rw [chainMap_eq_segMap hL hc hw hw' hε hL (q := (τ, s)) (by simp only; push_cast; linarith)
    (by simp only; push_cast; linarith)]
  unfold segMap
  rw [ramp_of_le (rampParams_chain hL 0 hw hw') (by simp only; push_cast; linarith)]
  simp only [slopeIn, if_true, Nat.cast_zero, sub_zero]
  congr 2
  field_simp

/-- Near its end, the glued band is the ramped last piece, at parameter `1 - 2 (1 - τ)`. -/
theorem chainMap_end (hL : 0 < L)
    (hc : ∀ i, i + 1 < L → stackNext T₁ T₂ h (c i) = some (c (i + 1)))
    {w : ℝ} (hw : 0 < w) (hw' : w ≤ 1 / 8) (hε : ∀ p, w ≤ pieceEps T₁ T₂ p) {τ : ℝ}
    (hτ : L - w ≤ L * τ) (hτ1 : L * τ < L + w) (s : ℝ) :
    chainMap T₁ T₂ c L w (τ, s) = pieceMap T₁ T₂ (c (L - 1)) (1 - 2 * (1 - τ), s) := by
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hcast : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    simp
  rw [chainMap_eq_segMap hL hc hw hw' hε (j := L - 1) (by omega) (q := (τ, s))
    (by simp only; rw [hcast]; linarith) (by simp only; rw [hcast]; linarith)]
  unfold segMap
  rw [ramp_of_ge (rampParams_chain hL (L - 1) hw hw') (by simp only; rw [hcast]; linarith)]
  have hout : slopeOut L (L - 1) = 2 / L := by
    simp only [slopeOut]
    rw [if_pos (by omega)]
  rw [hout, hcast]
  congr 2
  field_simp
  ring

/-- A chain that starts at a bottom slot `k` of `T₁` stands over that slot near its start, at
height `τ`. -/
theorem chainMap_start_inl (hL : 0 < L)
    (hc : ∀ i, i + 1 < L → stackNext T₁ T₂ h (c i) = some (c (i + 1)))
    {w : ℝ} (hw : 0 < w) (hw' : w ≤ 1 / 8) (hε : ∀ p, w ≤ pieceEps T₁ T₂ p) {b : Fin T₁.bands}
    (hb : c 0 = .inl b) {k : Fin T₁.source.length} (hk : T₁.slot (b, false) = .inl k) {τ : ℝ}
    (hτ0 : -w < L * τ) (hτ : L * τ ≤ w) (hτε : 2 * τ < normalEps T₁ b) (s : ℝ) :
    chainMap T₁ T₂ c L w (τ, s) = ribbonEndR k true τ s := by
  rw [chainMap_start hL hc hw hw' hε hτ0 hτ, hb]
  simp only [pieceMap]
  rw [normalBand_of_lt T₁ b s hτε]
  simp only [bandEnd, hk, Sum.elim_inl, endDist, Bool.false_eq_true, if_false, Bool.not_false,
    lowerSqueeze, ribbonEndR, if_true]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  simp only
  ring

/-- A chain that starts at a top slot `k` of `T₂` hangs under that slot near its start, at
height `1 - τ`. -/
theorem chainMap_start_inr (hL : 0 < L)
    (hc : ∀ i, i + 1 < L → stackNext T₁ T₂ h (c i) = some (c (i + 1)))
    {w : ℝ} (hw : 0 < w) (hw' : w ≤ 1 / 8) (hε : ∀ p, w ≤ pieceEps T₁ T₂ p) {b : Fin T₂.bands}
    (hb : c 0 = .inr b) {k : Fin T₂.target.length} (hk : T₂.slot (b, false) = .inr k) {τ : ℝ}
    (hτ0 : -w < L * τ) (hτ : L * τ ≤ w) (hτε : 2 * τ < normalEps T₂ b) (s : ℝ) :
    chainMap T₁ T₂ c L w (τ, s) = ribbonEndR k false (1 - τ) s := by
  rw [chainMap_start hL hc hw hw' hε hτ0 hτ, hb]
  simp only [pieceMap]
  rw [normalBand_of_lt T₂ b s hτε]
  simp only [bandEnd, hk, Sum.elim_inr, endDist, Bool.false_eq_true, if_false,
    upperSqueeze, ribbonEndR]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  simp only
  ring

/-- A chain that ends at a bottom slot `k` of `T₁` stands over that slot near its end, at height
`1 - τ`. -/
theorem chainMap_end_inl (hL : 0 < L)
    (hc : ∀ i, i + 1 < L → stackNext T₁ T₂ h (c i) = some (c (i + 1)))
    {w : ℝ} (hw : 0 < w) (hw' : w ≤ 1 / 8) (hε : ∀ p, w ≤ pieceEps T₁ T₂ p) {b : Fin T₁.bands}
    (hb : c (L - 1) = .inl b) {k : Fin T₁.source.length} (hk : T₁.slot (b, true) = .inl k)
    {τ : ℝ} (hτ : L - w ≤ L * τ) (hτ1 : L * τ < L + w)
    (hτε : 2 * (1 - τ) < normalEps T₁ b) (s : ℝ) :
    chainMap T₁ T₂ c L w (τ, s) = ribbonEndR k false (1 - τ) s := by
  rw [chainMap_end hL hc hw hw' hε hτ hτ1, hb]
  simp only [pieceMap]
  rw [normalBand_of_gt T₁ b s (by linarith)]
  simp only [bandEnd, hk, Sum.elim_inl, endDist, if_true, Bool.not_true, lowerSqueeze,
    ribbonEndR]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  simp only
  ring

/-- A chain that ends at a top slot `k` of `T₂` hangs under that slot near its end, at height
`τ`. -/
theorem chainMap_end_inr (hL : 0 < L)
    (hc : ∀ i, i + 1 < L → stackNext T₁ T₂ h (c i) = some (c (i + 1)))
    {w : ℝ} (hw : 0 < w) (hw' : w ≤ 1 / 8) (hε : ∀ p, w ≤ pieceEps T₁ T₂ p) {b : Fin T₂.bands}
    (hb : c (L - 1) = .inr b) {k : Fin T₂.target.length} (hk : T₂.slot (b, true) = .inr k)
    {τ : ℝ} (hτ : L - w ≤ L * τ) (hτ1 : L * τ < L + w)
    (hτε : 2 * (1 - τ) < normalEps T₂ b) (s : ℝ) :
    chainMap T₁ T₂ c L w (τ, s) = ribbonEndR k true τ s := by
  rw [chainMap_end hL hc hw hw' hε hτ hτ1, hb]
  simp only [pieceMap]
  rw [normalBand_of_gt T₂ b s (by linarith)]
  simp only [bandEnd, hk, Sum.elim_inr, endDist, if_true, upperSqueeze, ribbonEndR]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  simp only
  ring

end TangleStacking
