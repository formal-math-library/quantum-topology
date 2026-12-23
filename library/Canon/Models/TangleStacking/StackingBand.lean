import Canon.Models.TangleStacking.StackingPieces

open Set Topology Filter
open scoped unitInterval

noncomputable section

namespace TangleStacking

universe w

open RibbonTangle

variable {Lab : Type w} {T₁ T₂ : RibbonTangle Lab}

/-- The switch at the seam `i` is `1` at distance `≥ w / 2` past the seam. -/
theorem seamStep_of_ge {L : ℕ} {w : ℝ} (hw : 0 < w) {i : ℕ} {τ : ℝ} (h : w / 2 ≤ L * τ - i) :
    seamStep L w i τ = 1 :=
  Real.smoothTransition.one_of_one_le (by
    have : 1 / 2 ≤ (L * τ - i) / w := by rw [le_div_iff₀ hw]; linarith
    linarith)

/-- The switch at the seam `i` is `0` at distance `≥ w / 2` before the seam. -/
theorem seamStep_of_le {L : ℕ} {w : ℝ} (hw : 0 < w) {i : ℕ} {τ : ℝ} (h : L * τ - i ≤ -(w / 2)) :
    seamStep L w i τ = 0 :=
  Real.smoothTransition.zero_of_nonpos (by
    have : (L * τ - i) / w ≤ -(1 / 2) := by rw [div_le_iff₀ hw]; linarith
    linarith)

variable {h : T₁.target = T₂.source} {c : ℕ → StackPiece T₁ T₂} {L : ℕ}

/-- On the open strip `j - w < L τ < j + 1 + w` the glued map is the `j`-th piece. -/
theorem chainMap_eq_segMap (hL : 0 < L)
    (hc : ∀ i, i + 1 < L → stackNext T₁ T₂ h (c i) = some (c (i + 1)))
    {w : ℝ} (hw : 0 < w) (hw' : w ≤ 1 / 8) (hε : ∀ p, w ≤ pieceEps T₁ T₂ p) {j : ℕ}
    (hj : j < L) {q : ℝ × ℝ} (hq1 : (j : ℝ) - w < L * q.1) (hq2 : L * q.1 < j + 1 + w) :
    chainMap T₁ T₂ c L w q = segMap T₁ T₂ c L w j q := by
  set D : ℕ → ℝ × ℝ × ℝ := fun i => segMap T₁ T₂ c L w (i + 1) q - segMap T₁ T₂ c L w i q
  have hterm : ∀ i ∈ Finset.range (L - 1),
      seamStep L w (i + 1) q.1 • D i = if i < j then D i else 0 := by
    intro i hi
    have hi' : i + 1 < L := by have := Finset.mem_range.1 hi; omega
    have hD : |(L : ℝ) * q.1 - ((i + 1 : ℕ) : ℝ)| < w → D i = 0 := fun hy => by
      simp only [D, segMap_seam hL hc hw hw' hε hi' hy, sub_self]
    have hcast : ((i + 1 : ℕ) : ℝ) = (i : ℝ) + 1 := by push_cast; ring
    split_ifs with hij
    · have hij' : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
      by_cases hy : w / 2 ≤ (L : ℝ) * q.1 - ((i + 1 : ℕ) : ℝ)
      · rw [seamStep_of_ge hw hy, one_smul]
      · push Not at hy
        rw [hD (abs_lt.2 ⟨by rw [hcast]; linarith, by linarith⟩), smul_zero]
    · push Not at hij
      have hij' : (j : ℝ) ≤ i := by exact_mod_cast hij
      by_cases hy : (L : ℝ) * q.1 - ((i + 1 : ℕ) : ℝ) ≤ -(w / 2)
      · rw [seamStep_of_le hw hy, zero_smul]
      · push Not at hy
        rw [hD (abs_lt.2 ⟨by linarith, by rw [hcast]; linarith⟩), smul_zero]
  unfold chainMap
  rw [Finset.sum_congr rfl hterm]
  have hjL : j ≤ L - 1 := by omega
  rw [← Finset.sum_range_add_sum_Ico _ hjL]
  rw [Finset.sum_congr rfl (fun i hi => if_pos (Finset.mem_range.1 hi)),
    Finset.sum_eq_zero (fun i hi => if_neg (by have := (Finset.mem_Ico.1 hi).1; omega)),
    add_zero, Finset.sum_range_sub (fun i => segMap T₁ T₂ c L w i q)]
  abel

/-- The inverse of the lower squeeze. -/
def lowerUnsqueeze (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (p.1, p.2.1, 2 * p.2.2)

/-- The inverse of the upper squeeze. -/
def upperUnsqueeze (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (p.1, p.2.1, 2 * p.2.2 - 1)

/-- A piece has injective differential on the square. -/
theorem injective_fderiv_pieceMap (p : StackPiece T₁ T₂) (t s : I) :
    Function.Injective (fderiv ℝ (pieceMap T₁ T₂ p) ((t : ℝ), (s : ℝ))) := by
  rcases p with b | b
  · have hg := differentiable_of_top (contDiff_normalBand T₁ b)
    have hs : Differentiable ℝ lowerSqueeze := differentiable_of_top contDiff_lowerSqueeze
    have hu : Differentiable ℝ lowerUnsqueeze := differentiable_of_top
      (contDiff_fst.prodMk (contDiff_snd.fst.prodMk (contDiff_const.mul contDiff_snd.snd)))
    show Function.Injective (fderiv ℝ (lowerSqueeze ∘ normalBand T₁ b) _)
    rw [fderiv_comp _ (hs _) (hg _), ContinuousLinearMap.coe_comp]
    exact (injective_fderiv_of_leftInverse (hs _) (hu _)
      (fun y => by simp only [lowerUnsqueeze, lowerSqueeze]; ext <;> simp; ring)).comp
      (injective_fderiv_normalBand T₁ b t s)
  · have hg := differentiable_of_top (contDiff_normalBand T₂ b)
    have hs : Differentiable ℝ upperSqueeze := differentiable_of_top contDiff_upperSqueeze
    have hu : Differentiable ℝ upperUnsqueeze := differentiable_of_top
      (contDiff_fst.prodMk (contDiff_snd.fst.prodMk ((contDiff_const.mul
        contDiff_snd.snd).sub contDiff_const)))
    show Function.Injective (fderiv ℝ (upperSqueeze ∘ normalBand T₂ b) _)
    rw [fderiv_comp _ (hs _) (hg _), ContinuousLinearMap.coe_comp]
    exact (injective_fderiv_of_leftInverse (hs _) (hu _)
      (fun y => by simp only [upperUnsqueeze, upperSqueeze]; ext <;> simp; ring)).comp
      (injective_fderiv_normalBand T₂ b t s)

/-- The `j`-th piece of a chain has injective differential where its parameter lies in the
square. -/
theorem injective_fderiv_segMap (hL : 0 < L) {w : ℝ} (hw : 0 < w) (hw' : w ≤ 1 / 8) (j : ℕ)
    {τ s : ℝ} (hτ1 : (j : ℝ) ≤ L * τ) (hτ2 : L * τ ≤ j + 1) (hs : s ∈ Icc (0 : ℝ) 1) :
    Function.Injective (fderiv ℝ (segMap T₁ T₂ c L w j) (τ, s)) := by
  have hp := rampParams_chain hL j hw hw'
  obtain ⟨ψ, hψ, hψ1, -⟩ := exists_smooth_ramp_inverse hp
  have hL' : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  set φ : ℝ × ℝ → ℝ × ℝ := fun q => (ramp (slopeIn L j) (slopeOut L j) w (L * q.1 - j), q.2)
  have hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ :=
    ((contDiff_ramp _ _ w).comp ((contDiff_const.mul contDiff_fst).sub contDiff_const)).prodMk
      contDiff_snd
  have hψ' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun u : ℝ × ℝ => ((ψ u.1 + j) / L, u.2) :=
    (((hψ.comp contDiff_fst).add contDiff_const).div_const _).prodMk contDiff_snd
  have hleft : ∀ q, (fun u : ℝ × ℝ => ((ψ u.1 + j) / L, u.2)) (φ q) = q := fun q => by
    simp only [φ, hψ1]
    ext
    · field_simp
      ring
    · rfl
  have hmem : ramp (slopeIn L j) (slopeOut L j) w (L * τ - j) ∈ Icc (0 : ℝ) 1 :=
    ramp_mem_I hp ⟨by linarith, by linarith⟩
  have hseg : segMap T₁ T₂ c L w j = pieceMap T₁ T₂ (c j) ∘ φ := rfl
  rw [hseg, fderiv_comp _ ((differentiable_of_top (contDiff_pieceMap (c j))) _)
    ((differentiable_of_top hφ) _), ContinuousLinearMap.coe_comp]
  exact (injective_fderiv_pieceMap (c j) ⟨_, hmem⟩ ⟨s, hs⟩).comp
    (injective_fderiv_of_leftInverse ((differentiable_of_top hφ) _)
      ((differentiable_of_top hψ') _) hleft)

/-- The band of the composite along a chain has injective differential on the square. -/
theorem injective_fderiv_chainMap (hL : 0 < L)
    (hc : ∀ i, i + 1 < L → stackNext T₁ T₂ h (c i) = some (c (i + 1)))
    {w : ℝ} (hw : 0 < w) (hw' : w ≤ 1 / 8) (hε : ∀ p, w ≤ pieceEps T₁ T₂ p) {j : ℕ}
    (hj : j < L) {τ s : ℝ} (hτ1 : (j : ℝ) ≤ L * τ) (hτ2 : L * τ ≤ j + 1)
    (hs : s ∈ Icc (0 : ℝ) 1) :
    Function.Injective (fderiv ℝ (chainMap T₁ T₂ c L w) (τ, s)) := by
  have hopen : IsOpen {q : ℝ × ℝ | (j : ℝ) - w < L * q.1 ∧ L * q.1 < j + 1 + w} :=
    (isOpen_lt continuous_const (continuous_const.mul continuous_fst)).inter
      (isOpen_lt (continuous_const.mul continuous_fst) continuous_const)
  have hev : chainMap T₁ T₂ c L w =ᶠ[𝓝 (τ, s)] segMap T₁ T₂ c L w j :=
    Filter.eventually_of_mem (hopen.mem_nhds ⟨by simp only; linarith, by simp only; linarith⟩)
      fun q hq => chainMap_eq_segMap hL hc hw hw' hε hj hq.1 hq.2
  rw [hev.fderiv_eq]
  exact injective_fderiv_segMap hL hw hw' j hτ1 hτ2 hs

end TangleStacking
