import Canon.Models.TangleStacking.StackingEnds
import Canon.Models.TangleStacking.StackingChains
import Canon.Models.TangleStacking.SmoothRamp

open Set Topology
open scoped unitInterval

noncomputable section

namespace TangleStacking

universe w

open RibbonTangle

variable {Lab : Type w}

/-- The squeeze of `T₁` into the heights `[0, ½]`. -/
def lowerSqueeze (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (p.1, p.2.1, p.2.2 / 2)

/-- The squeeze of `T₂` into the heights `[½, 1]`. -/
def upperSqueeze (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (p.1, p.2.1, (1 + p.2.2) / 2)

/-- The lower squeeze is smooth. -/
theorem contDiff_lowerSqueeze : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) lowerSqueeze :=
  contDiff_fst.prodMk (contDiff_snd.fst.prodMk (contDiff_snd.snd.div_const _))

/-- The upper squeeze is smooth. -/
theorem contDiff_upperSqueeze : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) upperSqueeze :=
  contDiff_fst.prodMk (contDiff_snd.fst.prodMk ((contDiff_const.add contDiff_snd.snd).div_const _))

/-- The width of the strips on which the normalised extension of a band is affine. -/
def normalEps (T : RibbonTangle Lab) (b : Fin T.bands) : ℝ := (exists_normalBand T b).choose

/-- The normalised extension of a band. -/
def normalBand (T : RibbonTangle Lab) (b : Fin T.bands) : ℝ × ℝ → ℝ × ℝ × ℝ :=
  (exists_normalBand T b).choose_spec.2.2.choose

/-- The strips of the normalised extension have positive width. -/
theorem normalEps_pos (T : RibbonTangle Lab) (b : Fin T.bands) : 0 < normalEps T b :=
  (exists_normalBand T b).choose_spec.1

/-- The normalised extension is smooth. -/
theorem contDiff_normalBand (T : RibbonTangle Lab) (b : Fin T.bands) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (normalBand T b) :=
  (exists_normalBand T b).choose_spec.2.2.choose_spec.1

/-- The normalised extension is the band on the square. -/
theorem normalBand_coe (T : RibbonTangle Lab) (b : Fin T.bands) (t s : I) :
    normalBand T b ((t : ℝ), (s : ℝ)) = T.toFun (.inl (b, t, s)) :=
  (exists_normalBand T b).choose_spec.2.2.choose_spec.2.1 t s

/-- The normalised extension has injective differential on the square. -/
theorem injective_fderiv_normalBand (T : RibbonTangle Lab) (b : Fin T.bands) (t s : I) :
    Function.Injective (fderiv ℝ (normalBand T b) ((t : ℝ), (s : ℝ))) :=
  (exists_normalBand T b).choose_spec.2.2.choose_spec.2.2.1 t s

/-- Near the end `t = 0` the normalised extension is the affine end formula. -/
theorem normalBand_of_lt (T : RibbonTangle Lab) (b : Fin T.bands) {t : ℝ} (s : ℝ)
    (ht : t < normalEps T b) : normalBand T b (t, s) = bandEnd T b false t s :=
  (exists_normalBand T b).choose_spec.2.2.choose_spec.2.2.2.1 t s ht

/-- Near the end `t = 1` the normalised extension is the affine end formula. -/
theorem normalBand_of_gt (T : RibbonTangle Lab) (b : Fin T.bands) {t : ℝ} (s : ℝ)
    (ht : 1 - normalEps T b < t) : normalBand T b (t, s) = bandEnd T b true t s :=
  (exists_normalBand T b).choose_spec.2.2.choose_spec.2.2.2.2 t s ht

variable (T₁ T₂ : RibbonTangle Lab)

/-- The strip width of a piece. -/
def pieceEps : StackPiece T₁ T₂ → ℝ
  | .inl b => normalEps T₁ b
  | .inr b => normalEps T₂ b

/-- A piece, read through its normalised extension and squeezed into its half. -/
def pieceMap : StackPiece T₁ T₂ → ℝ × ℝ → ℝ × ℝ × ℝ
  | .inl b => fun q => lowerSqueeze (normalBand T₁ b q)
  | .inr b => fun q => upperSqueeze (normalBand T₂ b q)

variable {T₁ T₂}

/-- The strip width of a piece is positive. -/
theorem pieceEps_pos (p : StackPiece T₁ T₂) : 0 < pieceEps T₁ T₂ p := by
  rcases p with b | b
  · exact normalEps_pos T₁ b
  · exact normalEps_pos T₂ b

/-- A piece is smooth. -/
theorem contDiff_pieceMap (p : StackPiece T₁ T₂) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (pieceMap T₁ T₂ p) := by
  rcases p with b | b
  · exact contDiff_lowerSqueeze.comp (contDiff_normalBand T₁ b)
  · exact contDiff_upperSqueeze.comp (contDiff_normalBand T₂ b)

/-- Two pieces joined by `stackNext` agree on a strip around the seam: `p` at `1 + x` is `q` at
`x`. -/
theorem pieceMap_seam {h : T₁.target = T₂.source} {p q : StackPiece T₁ T₂}
    (hpq : stackNext T₁ T₂ h p = some q) {x : ℝ} (s : ℝ) (hx : -pieceEps T₁ T₂ p < x)
    (hx' : x < pieceEps T₁ T₂ q) : pieceMap T₁ T₂ p (1 + x, s) = pieceMap T₁ T₂ q (x, s) := by
  rcases p with b | b <;> rcases q with c | c
  · exact absurd hpq (stackNext_inl_ne_inl b c)
  · obtain ⟨k, hk, hc, -⟩ := slot_of_stackNext_inl hpq
    simp only [pieceMap]
    rw [normalBand_of_gt T₁ b s (by simp only [pieceEps] at hx; linarith),
      normalBand_of_lt T₂ c s hx']
    simp only [bandEnd, hk, hc, Sum.elim_inr, Sum.elim_inl, endDist, if_true,
      Bool.false_eq_true, if_false, Bool.not_false, lowerSqueeze, upperSqueeze, ribbonEndR,
      Fin.val_cast]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    simp only
    ring
  · obtain ⟨k, hk, hc, -⟩ := slot_of_stackNext_inr hpq
    simp only [pieceMap]
    rw [normalBand_of_gt T₂ b s (by simp only [pieceEps] at hx; linarith),
      normalBand_of_lt T₁ c s hx']
    simp only [bandEnd, hk, hc, Sum.elim_inr, Sum.elim_inl, endDist, if_true,
      Bool.false_eq_true, if_false, Bool.not_true, lowerSqueeze, upperSqueeze, ribbonEndR,
      Fin.val_cast]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    simp only
    ring
  · exact absurd hpq (stackNext_inr_ne_inr b c)

/-- The slope of the `i`-th ramp of a chain of `L` pieces at its start: `2 / L` at the outer end,
`1` at a seam. -/
def slopeIn (L i : ℕ) : ℝ := if i = 0 then 2 / L else 1

/-- The slope of the `i`-th ramp of a chain of `L` pieces at its end: `2 / L` at the outer end,
`1` at a seam. -/
def slopeOut (L i : ℕ) : ℝ := if i + 1 = L then 2 / L else 1

/-- The slopes of a chain lie in `(0, 2]`. -/
theorem slope_mem {L : ℕ} (hL : 0 < L) (c : Prop) [Decidable c] :
    0 < (if c then 2 / (L : ℝ) else 1) ∧ (if c then 2 / (L : ℝ) else 1) ≤ 2 := by
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  split_ifs
  · exact ⟨by positivity, by rw [div_le_iff₀ (by linarith)]; linarith⟩
  · norm_num

/-- The ramps of a chain are admissible for every width `w ≤ ⅛`. -/
theorem rampParams_chain {L : ℕ} (hL : 0 < L) (i : ℕ) {w : ℝ} (hw : 0 < w) (hw' : w ≤ 1 / 8) :
    RampParams (slopeIn L i) (slopeOut L i) w := by
  obtain ⟨h1, h2⟩ := slope_mem hL (i = 0)
  obtain ⟨h3, h4⟩ := slope_mem hL (i + 1 = L)
  refine ⟨h1, h3, hw, by linarith, ?_⟩
  unfold slopeIn slopeOut
  nlinarith

variable (T₁ T₂)

/-- The `i`-th piece of a chain `c` of `L` pieces, laid along `[i / L, (i + 1) / L]`. -/
def segMap (c : ℕ → StackPiece T₁ T₂) (L : ℕ) (w : ℝ) (i : ℕ) (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  pieceMap T₁ T₂ (c i) (ramp (slopeIn L i) (slopeOut L i) w (L * q.1 - i), q.2)

/-- The switch from the `(i - 1)`-th to the `i`-th piece, inside the strip of width `w` around
the seam `τ = i / L`. -/
def seamStep (L : ℕ) (w : ℝ) (i : ℕ) (τ : ℝ) : ℝ :=
  Real.smoothTransition ((L * τ - i) / w + 1 / 2)

/-- The band of the composite along the chain `c`: the pieces, switched at the seams. -/
def chainMap (c : ℕ → StackPiece T₁ T₂) (L : ℕ) (w : ℝ) (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  segMap T₁ T₂ c L w 0 q + ∑ i ∈ Finset.range (L - 1),
    seamStep L w (i + 1) q.1 • (segMap T₁ T₂ c L w (i + 1) q - segMap T₁ T₂ c L w i q)

variable {T₁ T₂}

/-- Each piece of a chain is smooth. -/
theorem contDiff_segMap (c : ℕ → StackPiece T₁ T₂) (L : ℕ) (w : ℝ) (i : ℕ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (segMap T₁ T₂ c L w i) :=
  (contDiff_pieceMap (c i)).comp (((contDiff_ramp _ _ w).comp
    ((contDiff_const.mul contDiff_fst).sub contDiff_const)).prodMk contDiff_snd)

/-- The switches are smooth. -/
theorem contDiff_seamStep (L : ℕ) (w : ℝ) (i : ℕ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (seamStep L w i) :=
  Real.smoothTransition.contDiff.comp ((((contDiff_const.mul contDiff_id).sub
    contDiff_const).div_const w).add contDiff_const)

/-- The band of the composite along a chain is smooth. -/
theorem contDiff_chainMap (c : ℕ → StackPiece T₁ T₂) (L : ℕ) (w : ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (chainMap T₁ T₂ c L w) := by
  unfold chainMap
  refine (contDiff_segMap c L w 0).add (ContDiff.sum fun i _ => ?_)
  exact ((contDiff_seamStep L w (i + 1)).comp contDiff_fst).smul
    ((contDiff_segMap c L w (i + 1)).sub (contDiff_segMap c L w i))

/-- Consecutive pieces of a chain agree on the strip of width `w` around their seam. -/
theorem segMap_seam {h : T₁.target = T₂.source} {c : ℕ → StackPiece T₁ T₂} {L : ℕ}
    (hL : 0 < L) (hc : ∀ i, i + 1 < L → stackNext T₁ T₂ h (c i) = some (c (i + 1)))
    {w : ℝ} (hw : 0 < w) (hw' : w ≤ 1 / 8) (hε : ∀ p, w ≤ pieceEps T₁ T₂ p) {i : ℕ}
    (hi : i + 1 < L) {q : ℝ × ℝ} (hq : |L * q.1 - (i + 1 : ℕ)| < w) :
    segMap T₁ T₂ c L w (i + 1) q = segMap T₁ T₂ c L w i q := by
  set x := (L : ℝ) * q.1 - ((i + 1 : ℕ) : ℝ) with hx
  have hx1 := (abs_lt.1 hq).1
  have hx2 := (abs_lt.1 hq).2
  have hin : slopeIn L (i + 1) = 1 := by simp [slopeIn]
  have hout : slopeOut L i = 1 := by
    simp only [slopeOut]
    rw [if_neg (by omega)]
  have r1 : ramp (slopeIn L (i + 1)) (slopeOut L (i + 1)) w x = x := by
    rw [ramp_of_le (rampParams_chain hL (i + 1) hw hw') hx2.le, hin, one_mul]
  have hxi : (L : ℝ) * q.1 - (i : ℝ) = 1 + x := by
    rw [hx]
    push_cast
    ring
  have r0 : ramp (slopeIn L i) (slopeOut L i) w (1 + x) = 1 + x := by
    rw [ramp_of_ge (rampParams_chain hL i hw hw') (by linarith), hout]
    ring
  unfold segMap
  rw [← hx, r1, hxi, r0]
  exact (pieceMap_seam (hc i hi) q.2 (by linarith [hε (c i)]) (by linarith [hε (c (i + 1))])).symm

end TangleStacking
