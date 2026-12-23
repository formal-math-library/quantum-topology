/-
The bands of a smoothing of a flat crossing of a relative framed link.
-/
import Canon.Lemmas.Skein.Kauffman.SmoothingBands
import Canon.Lemmas.Skein.Relative.BandSystem
import Canon.Lemmas.Skein.Relative.PieceGluing
import Canon.Lemmas.Skein.Relative.SmoothingPieces

/-!
# The bands of a smoothing of a relative framed link

Let the bands of a relative framed link of a manifold `W` with framed points on its boundary
cross, in the ball of a chart `φ`, in the standard crossing.  Replacing the crossing by one of
its two smoothings gives again a relative framed link with the same framed points
(`Skein.IsRelLinkParam.exists_isRelLinkParam_smoothing`), with bands which are, away from the
box of the chart, the old bands up to affine changes of the lengthwise parameter and signs of
the transverse one, and, in the box, the bands of the smoothing.

The new bands are glued from the pieces of the smoothing
(`Skein.RelSmoothing.isPieceSystem_pieceMap`, `Skein.RibbonSurgery.IsPieceGluing`).  The
hypothesis that two bands of the crossing on one band, or on two rectangles, have the same side
up makes the transversals of the two ends of every new rectangle fit the framed points.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace Skein

open KauffmanSphere KRel RibbonSurgery

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  {n m : ℕ} {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}

omit [TopologicalSpace W] in
/-- The points of the middle lines of a system of bands, by their parameters. -/
theorem exists_core_iff_exists_elim (b : Fin n → ℝ × ℝ → W) (a : Fin m → ℝ × ℝ → W) (z : W) :
    ((∃ i s, b i (s, 0) = z) ∨ ∃ j s, 0 ≤ s ∧ s ≤ 1 ∧ a j (s, 0) = z) ↔
      ∃ x, ∃ s ∈ coreDom (n := n) (m := m) x, Sum.elim b a x (s, 0) = z := by
  constructor
  · rintro (⟨i, s, rfl⟩ | ⟨j, s, h0, h1, rfl⟩)
    · exact ⟨Sum.inl i, s, mem_univ _, rfl⟩
    · exact ⟨Sum.inr j, s, ⟨h0, h1⟩, rfl⟩
  · rintro ⟨i | j, s, hs, rfl⟩
    · exact Or.inl ⟨i, s, rfl⟩
    · exact Or.inr ⟨j, s, hs.1, hs.2, rfl⟩

namespace RelSmoothing

open RibbonSurgery.SmoothingPieces (OldPiece oldBand oldStart oldDir oldBand_inl oldBand_inr
  oldStart_inl oldStart_inr oldDir_inl oldDir_inr)

variable {φ : E3 → W} {k : Fin 4 → Fin n ⊕ Fin m} {τ ε lam len e : Fin 4 → ℝ}
  {π : Fin 4 → Option (Fin 4)} {κ : Fin 2 × Bool ≃ Fin 4} {θ : Fin 2 → ℝ → ℝ} {O ρ : ℝ}

/-! ### The signs of the pieces -/

/-- The sign of a piece of a smoothing: the sign of its face for the strip of a face, and `1`
for the other pieces. -/
def pieceSign (k : Fin 4 → Fin n ⊕ Fin m) (κ : Fin 2 × Bool ≃ Fin 4) : OldPiece k ⊕ Fin 2 → ℝ :=
  Sum.elim (oldSign k (faceSign κ)) fun _ => 1

/-- The sign of a piece is a sign. -/
theorem abs_pieceSign (p : OldPiece k ⊕ Fin 2) : |pieceSign k κ p| = 1 := by
  rcases p with (y | d) | r
  · exact abs_one
  · exact abs_faceSign κ d
  · exact abs_one

/-- Two pieces mated at their first ends, or at their second ends, have opposite signs; two
pieces mated at a first and a second end have the same sign. -/
theorem pieceSign_of_mate (hret : ∀ d d', π d = some d' → (κ.symm d').2 = !(κ.symm d).2)
    (p : OldPiece k ⊕ Fin 2) (β : Bool) (q : OldPiece k ⊕ Fin 2) (γ : Bool)
    (hm : pieceMate k π κ (p, β) = some (q, γ)) :
    pieceSign k κ q = if β = γ then -pieceSign k κ p else pieceSign k κ p := by
  rcases p with (y | d) | r
  · simp only [pieceMate] at hm
    split_ifs at hm with hy
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hm)
    simp
  · cases β with
    | false =>
      simp only [pieceMate] at hm
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hm)
      change (1 : ℝ) = if false = (κ.symm d).2 then -faceSign κ d else faceSign κ d
      unfold faceSign
      cases (κ.symm d).2 <;> simp
    | true =>
      simp only [pieceMate] at hm
      obtain ⟨d', hπ, hd'⟩ := Option.map_eq_some_iff.1 hm
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hd'
      change faceSign κ d' = if true = true then -faceSign κ d else faceSign κ d
      rw [if_pos rfl]
      unfold faceSign
      rw [hret d d' hπ]
      cases (κ.symm d).2 <;> simp
  · simp only [pieceMate] at hm
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hm)
    change faceSign κ (κ (r, β)) = if β = false then -1 else 1
    rw [faceSign_apply]
    cases β <;> simp

/-! ### The ends without mates -/

omit [TopologicalSpace W] in
/-- A strip which does not come back runs to an end of a rectangle: backwards to its first
end, or forwards to its second end. -/
theorem IsPortStrips.exists_of_none (hcut : IsPortStrips b a φ k τ ε lam len e π) {d : Fin 4}
    (hπ : π d = none) :
    ∃ j, k d = Sum.inr j ∧ ((ε d = -1 ∧ τ d = len d) ∨ (ε d = 1 ∧ τ d = 1 - len d)) := by
  obtain ⟨j, hj, h01⟩ := hcut.terminal d hπ
  have hdom := hcut.mem_coreDom d 0 (by linarith [hcut.lam_pos d]) (hcut.len_pos d).le
  rw [hj, coreDom_inr, mul_zero, add_zero] at hdom
  have hlen := hcut.len_pos d
  refine ⟨j, hj, ?_⟩
  rcases (abs_eq zero_le_one).1 (hcut.abs_eps d) with h1 | h1
  · rw [h1] at h01 ⊢
    rcases h01 with h01 | h01
    · linarith [hdom.1]
    · exact Or.inr ⟨rfl, by linarith⟩
  · rw [h1] at h01 ⊢
    rcases h01 with h01 | h01
    · exact Or.inl ⟨rfl, by linarith⟩
    · linarith [hdom.2]

omit [TopologicalSpace W] in
/-- The flat strip along a half-axis starts in the box. -/
theorem flatEnd_mem_crossBox (d : Fin 4) : flatEnd (axis d) (5 / 2) 0 ∈ crossBox := by
  intro i
  fin_cases d <;> fin_cases i <;> simp [flatEnd, axis] <;> norm_num

omit [TopologicalSpace W] in
/-- **The ends without mates of the pieces.**  An end without a mate of a piece is an end of a
rectangle of the bands, which the piece follows from this end on a length greater than the size
`δ` of end zones which miss the ball; the transversals of the piece are those of the rectangle
up to the sign of the piece and the signs of the two ends. -/
theorem exists_old_end (hcut : IsPortStrips b a φ k τ ε lam len e π)
    (hOd : ∀ d, π d = none → ε d * e d = O) {δ : ℝ} (hδ1 : δ < 1)
    (hδ : ∀ j, ∀ σ ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1, (σ ≤ δ ∨ 1 - δ ≤ σ) →
      a j (σ, t) ∉ φ '' standardBall)
    (p : OldPiece k ⊕ Fin 2) (β : Bool) (hm : pieceMate k π κ (p, β) = none) :
    ∃ (j : Fin m) (ζ : Bool), δ < pieceLen k lam len κ p ∧ ∀ y t : ℝ,
      endChart (pieceMap b a φ k τ ε e κ θ O) (pieceLen k lam len κ) (p, β) (y, t) =
        a j (if ζ then 1 - y else y,
          pieceSign k κ p * (if β then -1 else 1) * (if ζ then -1 else 1) * t) := by
  rcases p with (x | d) | r
  · -- a rectangle which misses the ball
    simp only [pieceMate] at hm
    split_ifs at hm with hx
    obtain ⟨j, hj⟩ := Sum.isRight_iff.1 (Sum.not_isLeft.1 hx)
    cases β with
    | false =>
      refine ⟨j, false, hδ1, fun y t => ?_⟩
      change Sum.elim b a x.1 (0 + 1 * y, 1 * t) = _
      rw [hj]
      simp [pieceSign, oldSign]
    | true =>
      refine ⟨j, true, hδ1, fun y t => ?_⟩
      change Sum.elim b a x.1 (0 + 1 * (1 - y), 1 * t) = _
      rw [hj]
      simp [pieceSign, oldSign]
  · cases β with
    | false => simp [pieceMate] at hm
    | true =>
      have hπ : π d = none := by
        cases hπ : π d with
        | none => rfl
        | some d' => simp [pieceMate, hπ] at hm
      obtain ⟨j, hj, hcase⟩ := hcut.exists_of_none hπ
      have hdom := hcut.mem_coreDom d 0 (by linarith [hcut.lam_pos d]) (hcut.len_pos d).le
      rw [hj, coreDom_inr, mul_zero, add_zero] at hdom
      have heO : e d * O = ε d := by
        rw [← hOd d hπ, mul_comm (ε d), ← mul_assoc, hcut.e_mul_e, one_mul]
      -- the strip starts in the ball
      have hstart : a j (τ d, 0) ∈ φ '' standardBall := by
        have h1 := hcut.start d 0 0 (by rw [abs_zero]; linarith [hcut.lam_pos d]) (by simp)
        rw [hj, mul_zero, add_zero, zero_div, add_zero, mul_zero] at h1
        exact ⟨_, crossBox_subset_standardBall (flatEnd_mem_crossBox d), h1.symm⟩
      have hchart : ∀ y t, endChart (pieceMap b a φ k τ ε e κ θ O) (pieceLen k lam len κ)
          (Sum.inl (Sum.inr d), true) (y, t) =
            a j (τ d + ε d * (len d - y), ε d * faceSign κ d * t) := by
        intro y t
        change Sum.elim b a (k d) (τ d + ε d * (len d - y), stripSign κ e O d * t) = _
        rw [hj, stripSign, heO]
        rfl
      have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      rcases hcase with ⟨hε, hτ⟩ | ⟨hε, hτ⟩
      · refine ⟨j, false, ?_, fun y t => ?_⟩
        · change δ < len d
          by_contra hle
          exact hδ j (τ d) hdom 0 h0 (Or.inl (by rw [hτ]; exact not_lt.1 hle)) hstart
        · rw [hchart, hε, hτ]
          show a j _ = a j _
          congr 2
          · simp
          · simp [pieceSign, oldSign]
      · refine ⟨j, true, ?_, fun y t => ?_⟩
        · change δ < len d
          by_contra hle
          exact hδ j (τ d) hdom 0 h0 (Or.inr (by rw [hτ]; linarith [not_lt.1 hle])) hstart
        · rw [hchart, hε, hτ]
          show a j _ = a j _
          congr 2
          · simp
          · simp [pieceSign, oldSign]
  · simp [pieceMate] at hm

omit [TopologicalSpace W] in
/-- At an end without a mate of a piece of the bands, the parameters of the piece which are
parameters of its band lie on the side of the piece. -/
theorem old_le_of_mate_none (hcut : IsPortStrips b a φ k τ ε lam len e π) (o : OldPiece k)
    (β : Bool) (hm : pieceMate k π κ (Sum.inl o, β) = none) {y : ℝ}
    (hy : oldStart k τ o + oldDir k ε o * y ∈ coreDom (n := n) (m := m) (oldBand k o)) :
    if β then y ≤ oldLength k len o else 0 ≤ y := by
  rcases o with x | d
  · simp only [pieceMate] at hm
    split_ifs at hm with hx
    obtain ⟨j, hj⟩ := Sum.isRight_iff.1 (Sum.not_isLeft.1 hx)
    simp only [oldBand_inl, oldStart_inl, oldDir_inl, zero_add, one_mul, hj, coreDom_inr] at hy
    cases β
    · exact hy.1
    · exact hy.2
  · cases β with
    | false => simp [pieceMate] at hm
    | true =>
      have hπ : π d = none := by
        cases hπ : π d with
        | none => rfl
        | some d' => simp [pieceMate, hπ] at hm
      obtain ⟨j, hj, hcase⟩ := hcut.exists_of_none hπ
      simp only [oldBand_inr, oldStart_inr, oldDir_inr, hj, coreDom_inr] at hy
      change y ≤ len d
      rcases hcase with ⟨hε, hτ⟩ | ⟨hε, hτ⟩
      · rw [hε, hτ] at hy
        linarith [hy.1]
      · rw [hε, hτ] at hy
        linarith [hy.2]

omit [TopologicalSpace W] in
/-- Near a point of a piece of the bands, the parameters of the piece which are parameters of
its band are parameters of its window. -/
theorem eventually_old_window (hcut : IsPortStrips b a φ k τ ε lam len e π) (hρ0 : 0 < ρ)
    (o : OldPiece k) {y₀ : ℝ} (hy₀ : y₀ ∈ Icc 0 (oldLength k len o)) :
    ∀ᶠ y in 𝓝 y₀, oldStart k τ o + oldDir k ε o * y ∈ coreDom (n := n) (m := m) (oldBand k o) →
      (0 ≤ y ∨ (pieceMate k π κ (Sum.inl o, false) ≠ none ∧ -ρ < y)) ∧
        (y ≤ pieceLen k lam len κ (Sum.inl o) ∨
          (pieceMate k π κ (Sum.inl o, true) ≠ none ∧
            y < pieceLen k lam len κ (Sum.inl o) + ρ)) := by
  have e1 : ∀ᶠ y in 𝓝 y₀,
      oldStart k τ o + oldDir k ε o * y ∈ coreDom (n := n) (m := m) (oldBand k o) →
        (0 ≤ y ∨ (pieceMate k π κ (Sum.inl o, false) ≠ none ∧ -ρ < y)) := by
    by_cases h0 : y₀ = 0
    · by_cases hm : pieceMate k π κ (Sum.inl o, false) = none
      · exact Eventually.of_forall fun y hy => Or.inl (old_le_of_mate_none hcut o false hm hy)
      · filter_upwards [eventually_gt_nhds (show -ρ < y₀ by linarith)] with y hy _
        exact Or.inr ⟨hm, hy⟩
    · filter_upwards [eventually_gt_nhds (lt_of_le_of_ne hy₀.1 (Ne.symm h0))] with y hy _
      exact Or.inl hy.le
  have e2 : ∀ᶠ y in 𝓝 y₀,
      oldStart k τ o + oldDir k ε o * y ∈ coreDom (n := n) (m := m) (oldBand k o) →
        (y ≤ pieceLen k lam len κ (Sum.inl o) ∨
          (pieceMate k π κ (Sum.inl o, true) ≠ none ∧
            y < pieceLen k lam len κ (Sum.inl o) + ρ)) := by
    have hy₀' : y₀ ≤ pieceLen k lam len κ (Sum.inl o) := hy₀.2
    by_cases h1 : y₀ = pieceLen k lam len κ (Sum.inl o)
    · by_cases hm : pieceMate k π κ (Sum.inl o, true) = none
      · exact Eventually.of_forall fun y hy => Or.inl (old_le_of_mate_none hcut o true hm hy)
      · filter_upwards [eventually_lt_nhds
          (show y₀ < pieceLen k lam len κ (Sum.inl o) + ρ by linarith)] with y hy _
        exact Or.inr ⟨hm, hy⟩
    · filter_upwards [eventually_lt_nhds (lt_of_le_of_ne hy₀' h1)] with y hy _
      exact Or.inl hy.le
  filter_upwards [e1, e2] with y h1 h2 hy
  exact ⟨h1 hy, h2 hy⟩

omit [TopologicalSpace W] [ChartedSpace H W] in
/-- Every point outside the box of the middle lines of the bands is a point of a piece of the
bands, up to a period of a closed band. -/
theorem exists_old_piece (hper : ∀ i s t, b i (s + 1, t) = b i (s, t))
    (hcut : IsPortStrips b a φ k τ ε lam len e π) (x₀ : Fin n ⊕ Fin m) {σ : ℝ}
    (hσ : σ ∈ coreDom (n := n) (m := m) x₀) (hn : Sum.elim b a x₀ (σ, 0) ∉ φ '' crossBox) :
    ∃ (o : OldPiece k) (y₀ Z : ℝ), y₀ ∈ Icc 0 (oldLength k len o) ∧ oldBand k o = x₀ ∧
      oldStart k τ o + oldDir k ε o * y₀ = σ + Z ∧
      (∀ q : ℝ × ℝ, Sum.elim b a x₀ (q.1 + Z, q.2) = Sum.elim b a x₀ q) ∧
      ∀ σ' ∈ coreDom (n := n) (m := m) x₀, σ' + Z ∈ coreDom (n := n) (m := m) x₀ := by
  by_cases hx : ∃ d, k d = x₀
  · obtain ⟨d, ξ, hξ, hk, hcase⟩ := hcut.cover x₀ σ 0 hσ (by simp) hx hn
    rcases hcase with h1 | ⟨hl, z, hz⟩
    · exact ⟨Sum.inr d, ξ, 0, ⟨hξ.1.le, hξ.2⟩, hk.symm, by rw [add_zero]; exact h1.symm,
        fun q => by rw [add_zero], fun σ' h => by rwa [add_zero]⟩
    · obtain ⟨i, rfl⟩ := Sum.isLeft_iff.1 hl
      exact ⟨Sum.inr d, ξ, z, ⟨hξ.1.le, hξ.2⟩, hk.symm, hz,
        fun q => apply_add_int_of_periodic (hper i) z q.1 q.2,
        fun σ' _ => by rw [coreDom_inl]; exact mem_univ _⟩
  · push Not at hx
    rcases x₀ with i | j
    · refine ⟨Sum.inl ⟨Sum.inl i, hx⟩, Int.fract σ, ((-⌊σ⌋ : ℤ) : ℝ),
        ⟨Int.fract_nonneg σ, (Int.fract_lt_one σ).le⟩, rfl, ?_,
        fun q => apply_add_int_of_periodic (hper i) (-⌊σ⌋) q.1 q.2,
        fun σ' _ => by rw [coreDom_inl]; exact mem_univ _⟩
      change (0 : ℝ) + 1 * Int.fract σ = σ + ((-⌊σ⌋ : ℤ) : ℝ)
      rw [Int.fract]
      push_cast
      ring
    · exact ⟨Sum.inl ⟨Sum.inr j, hx⟩, σ, 0, hσ, rfl, by
        change (0 : ℝ) + 1 * σ = σ + 0
        ring, fun q => by rw [add_zero], fun σ' h => by rwa [add_zero]⟩

omit [TopologicalSpace W] in
/-- The parameters of the window of a piece of the bands are parameters of its band. -/
theorem old_mem_coreDom_of_window (hcut : IsPortStrips b a φ k τ ε lam len e π)
    (hρ : ∀ d, ρ ≤ lam d / 2) (hρlen : ∀ d, ρ < len d) (o : OldPiece k) {y : ℝ}
    (h0 : 0 ≤ y ∨ (pieceMate k π κ (Sum.inl o, false) ≠ none ∧ -ρ < y))
    (h1 : y ≤ pieceLen k lam len κ (Sum.inl o) ∨
      (pieceMate k π κ (Sum.inl o, true) ≠ none ∧ y < pieceLen k lam len κ (Sum.inl o) + ρ)) :
    oldStart k τ o + oldDir k ε o * y ∈ coreDom (n := n) (m := m) (oldBand k o) := by
  rcases o with x | d
  · simp only [oldBand_inl, oldStart_inl, oldDir_inl, zero_add, one_mul]
    rcases hx : x.1 with i | j
    · exact mem_univ _
    · have hm : ∀ β, pieceMate k π κ (Sum.inl (Sum.inl x), β) = none := fun β => by
        simp [pieceMate, hx]
      rw [coreDom_inr]
      refine ⟨h0.elim id fun h => absurd (hm false) h.1, h1.elim id fun h => absurd (hm true) h.1⟩
  · have hl := hcut.lam_pos d
    have hlow : -(lam d / 2) ≤ y := by
      rcases h0 with h | ⟨-, h⟩
      · linarith
      · linarith [hρ d]
    rcases h1 with h | ⟨hm, h⟩
    · exact hcut.mem_coreDom d y hlow h
    · obtain ⟨d', hπ⟩ : ∃ d', π d = some d' := by
        cases hπ : π d with
        | none => exact absurd (by simp [pieceMate, hπ]) hm
        | some d' => exact ⟨d', rfl⟩
      have h' : y < len d + ρ := h
      exact hcut.mem_coreDom_of_some hπ hlow (by linarith [hρlen d, hcut.lam_pos d'])

/-! ### The bands glued from the pieces -/

section Glued

variable {n' m' : ℕ} {b' : Fin n' → ℝ × ℝ → W} {a' : Fin m' → ℝ × ℝ → W}
  {κ' : OldPiece k ⊕ Fin 2 → Fin n' ⊕ Fin m'} {s₀ w g : OldPiece k ⊕ Fin 2 → ℝ}

/-- **Old bands in the new bands.**  Near a point outside the box of its middle line, a band is
a band glued from the pieces of a smoothing, up to an affine change of the lengthwise parameter
and a sign of the transverse one. -/
theorem exists_new_germ (hper : ∀ i s t, b i (s + 1, t) = b i (s, t))
    (hcut : IsPortStrips b a φ k τ ε lam len e π) (hO : |O| = 1) (hρ0 : 0 < ρ)
    (hg : IsPieceGluing I b' a' (pieceMap b a φ k τ ε e κ θ O) (pieceLen k lam len κ)
      (pieceMate k π κ) ρ (pieceSign k κ) κ' s₀ w g)
    (x₀ : Fin n ⊕ Fin m) {σ : ℝ} (hσ : σ ∈ coreDom (n := n) (m := m) x₀)
    (hn : Sum.elim b a x₀ (σ, 0) ∉ φ '' crossBox) :
    ∃ (x' : Fin n' ⊕ Fin m') (α v e' : ℝ), v ≠ 0 ∧ |e'| = 1 ∧
      ∀ᶠ q in 𝓝 ((σ, 0) : ℝ × ℝ), q.1 ∈ coreDom (n := n) (m := m) x₀ →
        α + v * q.1 ∈ coreDom (n := n') (m := m') x' ∧
          Sum.elim b a x₀ q = Sum.elim b' a' x' (α + v * q.1, e' * q.2) := by
  obtain ⟨o, y₀, Z, hy₀, hband, hpar, hZper, hZdom⟩ := exists_old_piece hper hcut x₀ hσ hn
  have hdir : oldDir k ε o * oldDir k ε o = 1 := by
    rw [← abs_mul_abs_self, abs_oldDir hcut, one_mul]
  have hsg := abs_oldSign (κ := κ) hcut hO o
  refine ⟨κ' (Sum.inl o), s₀ (Sum.inl o) + w (Sum.inl o) * (y₀ - oldDir k ε o * σ),
    w (Sum.inl o) * oldDir k ε o, g (Sum.inl o) * oldSign k (stripSign κ e O) o,
    mul_ne_zero (hg.w_ne _) (oldDir_ne_zero hcut o), by rw [abs_mul, hg.abs_g, hsg, one_mul], ?_⟩
  have hcont : Tendsto (fun q : ℝ × ℝ => y₀ + oldDir k ε o * (q.1 - σ)) (𝓝 ((σ, 0) : ℝ × ℝ))
      (𝓝 y₀) := by
    have h1 : ContinuousAt (fun q : ℝ × ℝ => y₀ + oldDir k ε o * (q.1 - σ))
        ((σ, 0) : ℝ × ℝ) := by fun_prop
    have h2 := h1.tendsto
    simp only [sub_self, mul_zero, add_zero] at h2
    exact h2
  have ht : ∀ᶠ q in 𝓝 ((σ, 0) : ℝ × ℝ), q.2 ∈ Icc (-1 : ℝ) 1 :=
    continuous_snd.continuousAt.eventually
      (Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) (show (0 : ℝ) < 1 by norm_num))
  filter_upwards [hcont.eventually (eventually_old_window (κ := κ) hcut hρ0 o hy₀), ht]
    with q hq hq2 hq1
  have hparam : oldStart k τ o + oldDir k ε o * (y₀ + oldDir k ε o * (q.1 - σ)) = q.1 + Z := by
    linear_combination hpar + (q.1 - σ) * hdir
  have hc := hq (by rw [hparam, hband]; exact hZdom q.1 hq1)
  obtain ⟨hd, -⟩ := hg.window (Sum.inl o) _ hc.1 hc.2
  have h1 : Sum.elim b a x₀ q = pieceMap b a φ k τ ε e κ θ O (Sum.inl o)
      (y₀ + oldDir k ε o * (q.1 - σ), oldSign k (stripSign κ e O) o * q.2) := by
    change _ = Sum.elim b a (oldBand k o)
      (oldStart k τ o + oldDir k ε o * (y₀ + oldDir k ε o * (q.1 - σ)),
        oldSign k (stripSign κ e O) o * (oldSign k (stripSign κ e O) o * q.2))
    rw [hparam, hband, ← mul_assoc, ← abs_mul_abs_self (oldSign k (stripSign κ e O) o), hsg,
      one_mul, one_mul]
    exact (hZper q).symm
  have e1 : s₀ (Sum.inl o) + w (Sum.inl o) * (y₀ - oldDir k ε o * σ) +
      w (Sum.inl o) * oldDir k ε o * q.1 =
        s₀ (Sum.inl o) + w (Sum.inl o) * (y₀ + oldDir k ε o * (q.1 - σ)) := by ring
  rw [e1, h1, hg.apply_eq hc.1 hc.2 (oldSign_mul_mem hcut hO o hq2), mul_assoc]
  exact ⟨hd, rfl⟩

/-- **New bands are old bands or bands of the smoothing.**  Near every point of its middle
line, a band glued from the pieces of a smoothing is an old band, up to an affine change of the
lengthwise parameter and a sign of the transverse one, or the point lies in the box and the band
is a band of the smoothing, up to a change of the lengthwise parameter and a sign. -/
theorem exists_old_germ_or_strip (hcut : IsPortStrips b a φ k τ ε lam len e π) (hO : |O| = 1)
    (hκ : ∀ r, κ (r, true) = κ (r, false) + 1 ∨ κ (r, true) = κ (r, false) + 3)
    (hθ : ∀ r, IsSpeedChange (θ r) (lam (κ (r, false))) (lam (κ (r, true))))
    (hρ : ∀ d, ρ ≤ lam d / 2) (hρlen : ∀ d, ρ < len d)
    (hP : IsPieceSystem I (pieceMap b a φ k τ ε e κ θ O) (pieceLen k lam len κ)
      (pieceMate k π κ) ρ)
    (hg : IsPieceGluing I b' a' (pieceMap b a φ k τ ε e κ θ O) (pieceLen k lam len κ)
      (pieceMate k π κ) ρ (pieceSign k κ) κ' s₀ w g)
    (x' : Fin n' ⊕ Fin m') {s : ℝ} (hs : s ∈ coreDom (n := n') (m := m') x') :
    (∃ (x₀ : Fin n ⊕ Fin m) (α v e' : ℝ), v ≠ 0 ∧ |e'| = 1 ∧
        ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ), q.1 ∈ coreDom (n := n') (m := m') x' →
          α + v * q.1 ∈ coreDom (n := n) (m := m) x₀ ∧
            Sum.elim b' a' x' q = Sum.elim b a x₀ (α + v * q.1, e' * q.2)) ∨
      (Sum.elim b' a' x' (s, 0) ∈ φ '' crossBox ∧
        ∃ (d d' : Fin 4) (ϑ : ℝ → ℝ) (e' : ℝ), (d' = d + 1 ∨ d' = d + 3) ∧ |e'| = 1 ∧
          ContDiffAt ℝ ∞ ϑ s ∧ deriv ϑ s ≠ 0 ∧
          smoothingStrip (axis d) (axis d') (ϑ s, 0) ∈ crossBox ∧
          ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ),
            Sum.elim b' a' x' q = φ (smoothingStrip (axis d) (axis d') (ϑ q.1, e' * q.2))) := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨p, x, hx, hpt, hev⟩ := hg.exists_eventually_eq hP x' hs
  rcases p with o | r
  · -- a piece of the bands
    refine Or.inl ⟨oldBand k o, oldStart k τ o + oldDir k ε o * (x - s / w (Sum.inl o)),
      oldDir k ε o / w (Sum.inl o), oldSign k (stripSign κ e O) o * g (Sum.inl o),
      div_ne_zero (oldDir_ne_zero hcut o) (hg.w_ne _),
      by rw [abs_mul, abs_oldSign hcut hO, hg.abs_g, one_mul], ?_⟩
    filter_upwards [hev] with q hq hdom
    obtain ⟨hc, heq⟩ := hq hdom
    have e1 : oldStart k τ o + oldDir k ε o * (x - s / w (Sum.inl o)) +
        oldDir k ε o / w (Sum.inl o) * q.1 =
          oldStart k τ o + oldDir k ε o * (x + (q.1 - s) / w (Sum.inl o)) := by ring
    rw [e1, heq, mul_assoc]
    exact ⟨old_mem_coreDom_of_window hcut hρ hρlen o hc.1 hc.2, rfl⟩
  · -- a band of the smoothing
    have hbox := fun r => isBoxStrip_smoothingStrip (hκ r)
    have hmem := turn_mem_crossBox hcut hO hbox hθ r hx h0
    rw [mul_zero] at hmem
    have hnb : Sum.elim b' a' x' (s, 0) ∉ I.boundary W := by
      rw [← hpt]
      intro hb
      obtain ⟨β, hm, -⟩ := (hP.mem_boundary_iff (Sum.inr r) x hx 0 h0).1 hb
      simp [pieceMate] at hm
    have hdom : ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ), q.1 ∈ coreDom (n := n') (m := m') x' :=
      continuous_fst.continuousAt.eventually
        (mem_interior_iff_mem_nhds.1 (mem_interior_coreDom hg.isBandSystem hs hnb))
    have hw := hg.w_ne (Sum.inr r)
    refine Or.inr ⟨?_, κ (r, false), κ (r, true), fun σ => θ r (x + (σ - s) / w (Sum.inr r)),
      O * g (Sum.inr r), hκ r, by rw [abs_mul, hO, hg.abs_g, one_mul], ?_, ?_, ?_, ?_⟩
    · rw [← hpt]
      refine ⟨_, hmem, ?_⟩
      change _ = φ (smoothingStrip (axis (κ (r, false))) (axis (κ (r, true))) (θ r x, O * 0))
      rw [mul_zero]
    · exact ((hθ r).contDiff.comp (by fun_prop)).contDiffAt
    · have hd : HasDerivAt (fun σ => θ r (x + (σ - s) / w (Sum.inr r)))
          (deriv (θ r) (x + (s - s) / w (Sum.inr r)) * (1 / w (Sum.inr r))) s :=
        HasDerivAt.comp s
          ((hθ r).contDiff.differentiable (by norm_num)).differentiableAt.hasDerivAt
          ((((hasDerivAt_id s).sub_const s).div_const _).const_add x)
      rw [hd.deriv]
      exact mul_ne_zero ((hθ r).deriv_pos _).ne' (one_div_ne_zero hw)
    · change smoothingStrip (axis (κ (r, false))) (axis (κ (r, true)))
        (θ r (x + (s - s) / w (Sum.inr r)), 0) ∈ crossBox
      rw [sub_self, zero_div, add_zero]
      exact hmem
    · filter_upwards [hev, hdom] with q hq hq1
      rw [(hq hq1).2, mul_assoc]
      rfl

/-- The two ends of a rectangle glued from the pieces of a smoothing are ends of rectangles of
the bands: on the end zones of size `δ` the new rectangle is an old rectangle, run through at
constant speed, forwards with its transversals or backwards with its transversals reversed. -/
theorem exists_ends (hcut : IsPortStrips b a φ k τ ε lam len e π)
    (hOd : ∀ d, π d = none → ε d * e d = O) {δ : ℝ} (hδ1 : δ < 1)
    (hδ : ∀ j, ∀ σ ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1, (σ ≤ δ ∨ 1 - δ ≤ σ) →
      a j (σ, t) ∉ φ '' standardBall)
    (hP : IsPieceSystem I (pieceMap b a φ k τ ε e κ θ O) (pieceLen k lam len κ)
      (pieceMate k π κ) ρ)
    (hg : IsPieceGluing I b' a' (pieceMap b a φ k τ ε e κ θ O) (pieceLen k lam len κ)
      (pieceMate k π κ) ρ (pieceSign k κ) κ' s₀ w g) (j' : Fin m') :
    ∃ (V : ℝ) (j₀ : Fin m) (ζ₀ : Bool) (j₁ : Fin m) (ζ₁ : Bool), 0 < V ∧
      (∀ y ∈ Icc 0 δ, ∀ t ∈ Icc (-1 : ℝ) 1, a' j' (V * y, t) =
        a j₀ (if ζ₀ then 1 - y else y, (if ζ₀ then -1 else 1) * t)) ∧
      ∀ y ∈ Icc 0 δ, ∀ t ∈ Icc (-1 : ℝ) 1, a' j' (1 - V * y, t) =
        a j₁ (if ζ₁ then 1 - y else y, -(if ζ₁ then -1 else 1) * t) := by
  obtain ⟨p₀, β₀, hm₀, hk₀, hs₀, hf₀⟩ := hg.exists_end hP (fun p => abs_pieceSign p) j' false
  obtain ⟨p₁, β₁, hm₁, hk₁, hs₁, hf₁⟩ := hg.exists_end hP (fun p => abs_pieceSign p) j' true
  obtain ⟨j₀, ζ₀, hl₀, hold₀⟩ := exists_old_end (θ := θ) hcut hOd hδ1 hδ p₀ β₀ hm₀
  obtain ⟨j₁, ζ₁, hl₁, hold₁⟩ := exists_old_end (θ := θ) hcut hOd hδ1 hδ p₁ β₁ hm₁
  have hw : |w p₀| = |w p₁| := hg.abs_w p₀ p₁ (hk₀.trans hk₁.symm) (by rw [hk₀]; rfl)
  refine ⟨|w p₀|, j₀, ζ₀, j₁, ζ₁, abs_pos.2 (hg.w_ne p₀), fun y hy t ht => ?_,
    fun y hy t ht => ?_⟩
  · have h1 := hf₀ y ⟨hy.1, by linarith [hy.2]⟩ t ht
    simp only [Bool.false_eq_true, if_false] at h1
    rw [h1, hold₀]
    have h2 : pieceSign k κ p₀ * (if β₀ then -1 else 1) * g p₀ = 1 := by
      cases β₀ <;> simp at hs₀ ⊢ <;> linarith
    congr 2
    linear_combination ((if ζ₀ then -1 else 1) * t) * h2
  · have h1 := hf₁ y ⟨hy.1, by linarith [hy.2]⟩ t ht
    simp only [if_true] at h1
    rw [hw, h1, hold₁]
    have h2 : pieceSign k κ p₁ * (if β₁ then -1 else 1) * g p₁ = -1 := by
      cases β₁ <;> simp at hs₁ ⊢ <;> linarith
    congr 2
    linear_combination ((if ζ₁ then -1 else 1) * t) * h2

end Glued

/-! ### The points of the pieces -/

/-- The pieces of a smoothing sweep out the bands outside the box and the smoothing in the
box. -/
theorem iUnion_image_pieceMap (hsys : IsBandSystem I b a)
    (hcut : IsPortStrips b a φ k τ ε lam len e π) (hO : |O| = 1)
    (hκ : ∀ r, κ (r, true) = κ (r, false) + 1 ∨ κ (r, true) = κ (r, false) + 3)
    (hθ : ∀ r, IsSpeedChange (θ r) (lam (κ (r, false))) (lam (κ (r, true)))) {T : Set E3}
    (hT : T = smoothingRegion (axis (κ (0, false))) (axis (κ (0, true))) ∪
      smoothingRegion (axis (κ (1, false))) (axis (κ (1, true)))) :
    ⋃ p, pieceMap b a φ k τ ε e κ θ O p '' (Icc 0 (pieceLen k lam len κ p) ×ˢ Icc (-1) 1) =
      (bandSystemSet b a \ φ '' crossBox) ∪ φ '' (T ∩ crossBox) := by
  ext z
  have h := exists_pieceMap_eq_iff hsys hcut hO (fun r => isBoxStrip_smoothingStrip (hκ r)) hθ
    (le_refl (1 : ℝ)) z
  have hreg : ∀ r, smoothingRegion (axis (κ (r, false))) (axis (κ (r, true))) ⊆ T := by
    intro r
    rw [hT]
    fin_cases r
    · exact subset_union_left
    · exact subset_union_right
  constructor
  · intro hz
    obtain ⟨p, ⟨x, t⟩, ⟨hx, ht⟩, rfl⟩ := mem_iUnion.1 hz
    rcases h.1 ⟨p, x, hx, t, ht, rfl⟩ with
      ⟨⟨x₀, s, hs, t', ht', heq⟩, hn⟩ | ⟨r, T', hT', u, hu, heq⟩
    · exact Or.inl ⟨heq ▸ elim_mem_bandSystemSet hs ht', hn⟩
    · have hmem : smoothingStrip (axis (κ (r, false))) (axis (κ (r, true))) (T', u) ∈
          smoothingRegion (axis (κ (r, false))) (axis (κ (r, true))) ∩ crossBox := by
        rw [← image_smoothingStrip (hκ r)]
        exact ⟨(T', u), ⟨hT', hu⟩, rfl⟩
      exact Or.inr ⟨_, ⟨hreg r hmem.1, hmem.2⟩, heq⟩
  · rintro (⟨hz, hn⟩ | ⟨q, ⟨hqT, hqB⟩, rfl⟩)
    · have hex : ∃ x, ∃ s ∈ coreDom (n := n) (m := m) x, ∃ t ∈ Icc (-1 : ℝ) 1,
          Sum.elim b a x (s, t) = z := by
        rcases hz with ⟨i, s, t, ht, rfl⟩ | hz
        · exact ⟨Sum.inl i, s, mem_univ _, t, abs_le.1 ht, rfl⟩
        · obtain ⟨j, ⟨s, t⟩, ⟨hs, ht⟩, rfl⟩ := mem_iUnion.1 hz
          exact ⟨Sum.inr j, s, hs, t, ht, rfl⟩
      obtain ⟨p, x, hx, t, ht, heq⟩ := h.2 (Or.inl ⟨hex, hn⟩)
      exact mem_iUnion.2 ⟨p, (x, t), ⟨hx, ht⟩, heq⟩
    · have hex : ∃ r, q ∈ smoothingRegion (axis (κ (r, false))) (axis (κ (r, true))) := by
        rw [hT] at hqT
        rcases hqT with hq | hq
        · exact ⟨0, hq⟩
        · exact ⟨1, hq⟩
      obtain ⟨r, hq⟩ := hex
      have hmem : q ∈ smoothingStrip (axis (κ (r, false))) (axis (κ (r, true))) ''
          (Icc (-(9 / 4)) (9 / 4) ×ˢ Icc (-1) 1) := by
        rw [image_smoothingStrip (hκ r)]
        exact ⟨hq, hqB⟩
      obtain ⟨⟨T', u⟩, ⟨hT', hu⟩, rfl⟩ := hmem
      obtain ⟨p, x, hx, t, ht, heq⟩ := h.2 (Or.inr ⟨r, T', hT', u, hu, rfl⟩)
      exact mem_iUnion.2 ⟨p, (x, t), ⟨hx, ht⟩, heq⟩

/-- The middle lines of the pieces of a smoothing are the middle lines of the bands outside the
box and the middle lines of the smoothing in the box. -/
theorem exists_pieceMap_core_eq_iff (hsys : IsBandSystem I b a)
    (hcut : IsPortStrips b a φ k τ ε lam len e π) (hO : |O| = 1)
    (hκ : ∀ r, κ (r, true) = κ (r, false) + 1 ∨ κ (r, true) = κ (r, false) + 3)
    (hθ : ∀ r, IsSpeedChange (θ r) (lam (κ (r, false))) (lam (κ (r, true)))) {C : Set E3}
    (hC : C = smoothingCore (axis (κ (0, false))) (axis (κ (0, true))) ∪
      smoothingCore (axis (κ (1, false))) (axis (κ (1, true)))) (z : W) :
    (∃ p, ∃ x ∈ Icc 0 (pieceLen k lam len κ p), pieceMap b a φ k τ ε e κ θ O p (x, 0) = z) ↔
      ((∃ x, ∃ s ∈ coreDom (n := n) (m := m) x, Sum.elim b a x (s, 0) = z) ∧
        z ∉ φ '' crossBox) ∨ z ∈ φ '' (C ∩ crossBox) := by
  have h := exists_pieceMap_eq_iff hsys hcut hO (fun r => isBoxStrip_smoothingStrip (hκ r)) hθ
    (zero_le_one (α := ℝ)) z
  have hz : ∀ t : ℝ, t ∈ Icc (-0 : ℝ) 0 ↔ t = 0 := by
    intro t
    rw [neg_zero, Icc_self, mem_singleton_iff]
  simp only [hz, exists_eq_left] at h
  rw [h]
  refine or_congr Iff.rfl ?_
  have hcore : ∀ r, smoothingCore (axis (κ (r, false))) (axis (κ (r, true))) ⊆ C := by
    intro r
    rw [hC]
    fin_cases r
    · exact subset_union_left
    · exact subset_union_right
  constructor
  · rintro ⟨r, T', hT', rfl⟩
    have hmem : smoothingStrip (axis (κ (r, false))) (axis (κ (r, true))) (T', 0) ∈
        smoothingCore (axis (κ (r, false))) (axis (κ (r, true))) ∩ crossBox := by
      rw [← image_smoothingStrip_core (hκ r)]
      exact ⟨T', hT', rfl⟩
    exact ⟨_, ⟨hcore r hmem.1, hmem.2⟩, rfl⟩
  · rintro ⟨q, ⟨hqC, hqB⟩, rfl⟩
    have hex : ∃ r, q ∈ smoothingCore (axis (κ (r, false))) (axis (κ (r, true))) := by
      rw [hC] at hqC
      rcases hqC with hq | hq
      · exact ⟨0, hq⟩
      · exact ⟨1, hq⟩
    obtain ⟨r, hq⟩ := hex
    have hmem : q ∈ (fun T : ℝ => smoothingStrip (axis (κ (r, false))) (axis (κ (r, true)))
        (T, 0)) '' Icc (-(9 / 4)) (9 / 4) := by
      rw [image_smoothingStrip_core (hκ r)]
      exact ⟨hq, hqB⟩
    obtain ⟨T', hT', rfl⟩ := hmem
    exact ⟨r, T', hT', rfl⟩

variable {x₁ x₂ : Fin n ⊕ Fin m} {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ}

/-- In the ball, outside the box, the middle lines of the bands of a flat crossing are the
middle lines of each of its smoothings: in the description of the middle lines of a smoothing
the box may be replaced by the ball. -/
theorem core_box_iff_core_ball (hsys : IsBandSystem I b a) (hinj : InjOn φ standardBall)
    (he₁ : |e₁| = 1) (he₂ : |e₂| = 1)
    (hover : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      t₁ + c₁ * x ∈ coreDom (n := n) (m := m) x₁ ∧
        Sum.elim b a x₁ (t₁ + c₁ * x, e₁ * s) = φ (overStrip (x, s)))
    (hunder : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      t₂ + c₂ * y ∈ coreDom (n := n) (m := m) x₂ ∧
        Sum.elim b a x₂ (t₂ + c₂ * y, e₂ * s) = φ (underStrip (y, s)))
    (hinter : bandSystemSet b a ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall))
    {C : Set E3} (hC : C = zeroArcs ∨ C = inftyArcs) (z : W) :
    (((∃ x, ∃ s ∈ coreDom (n := n) (m := m) x, Sum.elim b a x (s, 0) = z) ∧
        z ∉ φ '' crossBox) ∨ z ∈ φ '' (C ∩ crossBox)) ↔
      (((∃ x, ∃ s ∈ coreDom (n := n) (m := m) x, Sum.elim b a x (s, 0) = z) ∧
        z ∉ φ '' standardBall) ∨ z ∈ φ '' (C ∩ standardBall)) := by
  have hsub : φ '' crossBox ⊆ φ '' standardBall := image_mono crossBox_subset_standardBall
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hne : ∀ {e₀ : ℝ}, |e₀| = 1 → e₀ ≠ 0 := fun he h => by
    rw [h, abs_zero] at he
    exact zero_ne_one he
  have hmem : ∀ {e₀ u : ℝ}, |e₀| = 1 → u ∈ Icc (-1 : ℝ) 1 → e₀ * u ∈ Icc (-1 : ℝ) 1 := by
    intro e₀ u he hu
    rw [mem_Icc, ← abs_le, abs_mul, he, one_mul]
    exact abs_le.2 hu
  constructor
  · rintro (⟨⟨x, s, hs, rfl⟩, hn⟩ | ⟨q, ⟨hqC, hqB⟩, rfl⟩)
    · by_cases hB : Sum.elim b a x (s, 0) ∈ φ '' standardBall
      · have hmemB : Sum.elim b a x (s, 0) ∈ bandSystemSet b a ∩ φ '' standardBall :=
          ⟨elim_mem_bandSystemSet hs h0, hB⟩
        rw [hinter, crossingTangle_inter_standardBall, image_union] at hmemB
        rcases hmemB with ⟨_, ⟨⟨y, u⟩, ⟨hy, hu⟩, rfl⟩, hq⟩ | ⟨_, ⟨⟨y, u⟩, ⟨hy, hu⟩, rfl⟩, hq⟩
        · obtain ⟨hd, heq⟩ := hover y hy u hu
          have hu0 : u = 0 := by
            have h1 := ((hsys.elim_eq_iff hd hs (hmem he₁ hu) h0).1 (heq.trans hq)).2
            exact (mul_eq_zero.1 h1).resolve_left (hne he₁)
          subst hu0
          have hnbox : overStrip (y, 0) ∉ crossBox := fun hb => hn ⟨_, hb, hq⟩
          have harc : overStrip (y, 0) ∈ crossArcs := Or.inl ⟨by simp [overStrip], by
            simp [overStrip]⟩
          exact Or.inr ⟨_, ⟨(mem_arcs_iff_mem_crossArcs_of_notMem_crossBox hC hnbox).2 harc,
            overStrip_mem_standardBall ⟨hy, h0⟩⟩, hq⟩
        · obtain ⟨hd, heq⟩ := hunder y hy u hu
          have hu0 : u = 0 := by
            have h1 := ((hsys.elim_eq_iff hd hs (hmem he₂ hu) h0).1 (heq.trans hq)).2
            exact (mul_eq_zero.1 h1).resolve_left (hne he₂)
          subst hu0
          have hnbox : underStrip (y, 0) ∉ crossBox := fun hb => hn ⟨_, hb, hq⟩
          have harc : underStrip (y, 0) ∈ crossArcs := Or.inr ⟨by simp [underStrip], by
            simp [underStrip]⟩
          exact Or.inr ⟨_, ⟨(mem_arcs_iff_mem_crossArcs_of_notMem_crossBox hC hnbox).2 harc,
            underStrip_mem_standardBall ⟨hy, h0⟩⟩, hq⟩
      · exact Or.inl ⟨⟨x, s, hs, rfl⟩, hB⟩
    · exact Or.inr ⟨q, ⟨hqC, crossBox_subset_standardBall hqB⟩, rfl⟩
  · rintro (⟨hx, hn⟩ | ⟨q, ⟨hqC, hqB⟩, rfl⟩)
    · exact Or.inl ⟨hx, fun h => hn (hsub h)⟩
    · by_cases hbox : q ∈ crossBox
      · exact Or.inr ⟨q, ⟨hqC, hbox⟩, rfl⟩
      · have hA : q ∈ crossArcs := (mem_arcs_iff_mem_crossArcs_of_notMem_crossBox hC hbox).1 hqC
        refine Or.inl ⟨?_, ?_⟩
        · rcases hA with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have hq : q = overStrip (q 0, 0) :=
              ext3 (by simp [overStrip]) (by simpa [overStrip] using h1)
                (by simpa [overStrip] using h2)
            obtain ⟨hd, heq⟩ := hover (q 0) (abs_le.1 (hqB 0)) 0 h0
            refine ⟨x₁, t₁ + c₁ * q 0, hd, ?_⟩
            rw [mul_zero] at heq
            rw [heq, ← hq]
          · have hq : q = underStrip (q 1, 0) :=
              ext3 (by simpa [underStrip] using h1) (by simp [underStrip])
                (by simpa [underStrip] using h2)
            obtain ⟨hd, heq⟩ := hunder (q 1) (abs_le.1 (hqB 1)) 0 h0
            refine ⟨x₂, t₂ + c₂ * q 1, hd, ?_⟩
            rw [mul_zero] at heq
            rw [heq, ← hq]
        · rintro ⟨q', hq', heq⟩
          exact hbox (hinj (crossBox_subset_standardBall hq') hqB heq ▸ hq')

end RelSmoothing

open RelSmoothing

variable [FiniteDimensional ℝ E] [IsManifold I ∞ W] [T2Space W] {k : ℕ} {ξ : Fin k → ℝ → W}

/-- **The bands of a smoothing of a relative framed link.**  Let `b`, `a` parametrise a
relative framed link of the manifold `W` with the framed points `ξ`, and let `φ` be a chart of
the standard ball into the interior of `W` in which the link is the standard crossing, the two
bands of the crossing being lengthwise pieces of the bands `x₁` and `x₂`; if these are one
band, or two rectangles, let them pass the crossing with the same side up (`hside`).  Let `δ` be
a size of end zones of the rectangles which miss the ball.  Then each smoothing of the crossing
is again a relative framed link with the framed points `ξ`, with a parametrisation `b'`, `a'`
such that:

* the new link is the old one outside the ball and the smoothing `T` inside;
* the new middle lines are the old ones outside the ball and the middle lines `C` of the
  smoothing inside;
* near every point of its middle line, a new band is an old band, up to an affine change of the
  lengthwise parameter and a sign of the transverse one, or the point lies in the box and the
  band is there a band of the smoothing, seen through the chart;
* at the points of the new middle lines outside the box the first case holds, and near every
  point outside the box of its middle line an old band is a new band, up to an affine change of
  the lengthwise parameter and a sign of the transverse one;
* on its two end zones, of size `δ / w` for a speed `1 / w`, a new rectangle is an old rectangle
  on an end zone of size `δ`: with its transversals if first ends or second ends correspond,
  backwards with its transversals reversed otherwise. -/
theorem IsRelLinkParam.exists_isRelLinkParam_smoothing
    (h : IsRelLinkParam I univ ξ b a) {φ : E3 → W}
    (hφ : ContMDiff 𝓘(ℝ, E3) I ∞ φ) (hinj : InjOn φ standardBall)
    (hder : ∀ p ∈ standardBall, Injective (mfderiv 𝓘(ℝ, E3) I φ p))
    (hint : ∀ p ∈ standardBall, I.IsInteriorPoint (φ p))
    {x₁ x₂ : Fin n ⊕ Fin m} {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (he₁ : |e₁| = 1) (he₂ : |e₂| = 1)
    (hover : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      t₁ + c₁ * x ∈ coreDom (n := n) (m := m) x₁ ∧
        Sum.elim b a x₁ (t₁ + c₁ * x, e₁ * s) = φ (overStrip (x, s)))
    (hunder : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      t₂ + c₂ * y ∈ coreDom (n := n) (m := m) x₂ ∧
        Sum.elim b a x₂ (t₂ + c₂ * y, e₂ * s) = φ (underStrip (y, s)))
    (hinter : (bandSet b ∪ arcSet a) ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall))
    (hside : (x₁ = x₂ ∨ (x₁.isRight ∧ x₂.isRight)) → c₁ * e₁ * (c₂ * e₂) < 0)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hδ : ∀ j, ∀ σ ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1, (σ ≤ δ ∨ 1 - δ ≤ σ) →
      a j (σ, t) ∉ φ '' standardBall)
    {T C : Set E3}
    (hT : (T = zeroSmoothing ∧ C = zeroArcs) ∨ (T = inftySmoothing ∧ C = inftyArcs)) :
    ∃ (n' m' : ℕ) (b' : Fin n' → ℝ × ℝ → W) (a' : Fin m' → ℝ × ℝ → W),
      IsRelLinkParam I univ ξ b' a' ∧
      bandSet b' ∪ arcSet a' =
        ((bandSet b ∪ arcSet a) \ φ '' standardBall) ∪ φ '' (T ∩ standardBall) ∧
      (∀ x, ((∃ i s, b' i (s, 0) = x) ∨ ∃ j s, 0 ≤ s ∧ s ≤ 1 ∧ a' j (s, 0) = x) ↔
        (((∃ i s, b i (s, 0) = x) ∨ ∃ j s, 0 ≤ s ∧ s ≤ 1 ∧ a j (s, 0) = x) ∧
          x ∉ φ '' standardBall) ∨ x ∈ φ '' (C ∩ standardBall)) ∧
      (∀ (x' : Fin n' ⊕ Fin m'), ∀ s ∈ coreDom (n := n') (m := m') x',
        (∃ (x₀ : Fin n ⊕ Fin m) (α w e : ℝ), w ≠ 0 ∧ |e| = 1 ∧
          ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ), q.1 ∈ coreDom (n := n') (m := m') x' →
            α + w * q.1 ∈ coreDom (n := n) (m := m) x₀ ∧
              Sum.elim b' a' x' q = Sum.elim b a x₀ (α + w * q.1, e * q.2)) ∨
        ∃ (d d' : Fin 4) (θ : ℝ → ℝ) (e : ℝ), (d' = d + 1 ∨ d' = d + 3) ∧ |e| = 1 ∧
          ContDiffAt ℝ ∞ θ s ∧ deriv θ s ≠ 0 ∧
          smoothingStrip (axis d) (axis d') (θ s, 0) ∈ crossBox ∧
          ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ),
            Sum.elim b' a' x' q = φ (smoothingStrip (axis d) (axis d') (θ q.1, e * q.2))) ∧
      (∀ (x' : Fin n' ⊕ Fin m'), ∀ s ∈ coreDom (n := n') (m := m') x',
        Sum.elim b' a' x' (s, 0) ∉ φ '' crossBox →
        ∃ (x₀ : Fin n ⊕ Fin m) (α w e : ℝ), w ≠ 0 ∧ |e| = 1 ∧
          ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ), q.1 ∈ coreDom (n := n') (m := m') x' →
            α + w * q.1 ∈ coreDom (n := n) (m := m) x₀ ∧
              Sum.elim b' a' x' q = Sum.elim b a x₀ (α + w * q.1, e * q.2)) ∧
      (∀ (x₀ : Fin n ⊕ Fin m), ∀ σ ∈ coreDom (n := n) (m := m) x₀,
        Sum.elim b a x₀ (σ, 0) ∉ φ '' crossBox →
        ∃ (x' : Fin n' ⊕ Fin m') (α w e : ℝ), w ≠ 0 ∧ |e| = 1 ∧
          ∀ᶠ q in 𝓝 ((σ, 0) : ℝ × ℝ), q.1 ∈ coreDom (n := n) (m := m) x₀ →
            α + w * q.1 ∈ coreDom (n := n') (m := m') x' ∧
              Sum.elim b a x₀ q = Sum.elim b' a' x' (α + w * q.1, e * q.2)) ∧
      ∀ j' : Fin m', ∃ w : ℝ, 2 * δ < w ∧
        ((∃ j, ∀ σ ∈ Icc 0 δ, ∀ t ∈ Icc (-1 : ℝ) 1, a' j' (σ / w, t) = a j (σ, t)) ∨
          ∃ j, ∀ σ ∈ Icc 0 δ, ∀ t ∈ Icc (-1 : ℝ) 1, a' j' (σ / w, t) = a j (1 - σ, -t)) ∧
        ((∃ j, ∀ σ ∈ Icc 0 δ, ∀ t ∈ Icc (-1 : ℝ) 1, a' j' (1 - σ / w, t) = a j (1 - σ, t)) ∨
          ∃ j, ∀ σ ∈ Icc 0 δ, ∀ t ∈ Icc (-1 : ℝ) 1, a' j' (1 - σ / w, t) = a j (σ, -t)) := by
  have hsys := h.isBandSystem
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hinter' : bandSystemSet b a ∩ φ '' standardBall =
      φ '' (crossingTangle ∩ standardBall) := by
    rw [bandSystemSet_eq_bandSet_union_arcSet]
    exact hinter
  -- the strips which leave the box
  obtain ⟨kd, τ, ε, lam, len, e, π, hcut⟩ :=
    exists_isPortStrips hsys hinj hint hc₁ hc₂ he₁ he₂ hover hunder hinter' hside
  -- the two bands of the smoothing, ordered
  obtain ⟨μ, hμμ, hμ, hpair⟩ := exists_pairing_of_smoothing hT
  obtain ⟨κ, hκμ, hret⟩ := exists_turnEquiv hμμ hμ
    (fun d d' hπ => ⟨(hcut.returns d d' hπ).1, (hcut.returns d d' hπ).2.1⟩)
  have hκ : ∀ r, κ (r, true) = κ (r, false) + 1 ∨ κ (r, true) = κ (r, false) + 3 := fun r => by
    rw [hκμ]
    exact hμ _
  obtain ⟨hTeq, hCeq, hdisj⟩ := hpair (κ (0, false)) (κ (1, false)) (by simp)
    (by rw [← hκμ]; simp)
  rw [← hκμ 0, ← hκμ 1] at hTeq hCeq hdisj
  -- the changes of speed
  have hθex : ∀ r : Fin 2, ∃ θ : ℝ → ℝ,
      IsSpeedChange θ (lam (κ (r, false))) (lam (κ (r, true))) := fun r => by
    obtain ⟨θ, h1, h2, h3, h4⟩ :=
      exists_speedChange (hcut.lam_pos (κ (r, false))) (hcut.lam_pos (κ (r, true)))
    exact ⟨θ, ⟨h1, h2, h3, h4⟩⟩
  choose θ hθ using hθex
  -- the transverse sign of the bands of the smoothing
  obtain ⟨O, hO, hOd⟩ : ∃ O : ℝ, |O| = 1 ∧ ∀ d, π d = none → ε d * e d = O := by
    by_cases hex : ∃ d, π d = none
    · obtain ⟨d₀, hd₀⟩ := hex
      refine ⟨ε d₀ * e d₀, by rw [abs_mul, hcut.abs_eps, hcut.abs_e, one_mul], fun d hd => ?_⟩
      obtain ⟨j, hj, -⟩ := hcut.terminal d hd
      obtain ⟨j₀, hj₀, -⟩ := hcut.terminal d₀ hd₀
      exact hcut.side d d₀ (Or.inr ⟨by rw [hj]; rfl, by rw [hj₀]; rfl⟩)
    · exact ⟨1, abs_one, fun d hd => absurd ⟨d, hd⟩ hex⟩
  -- the margin
  obtain ⟨ρ, hρ0, hρ1, hρ, hρlen⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ (∀ d, ρ ≤ lam d / 2) ∧
      ∀ d, ρ < len d := by
    obtain ⟨f, hf⟩ : ∃ f : Fin 4 → ℝ, ∀ d, f d = min (lam d / 2) (len d / 2) := ⟨_, fun _ => rfl⟩
    have hpos : ∀ d : Fin 4, 0 < f d := fun d => by
      rw [hf]
      exact lt_min (by linarith [hcut.lam_pos d]) (by linarith [hcut.len_pos d])
    have hle : ∀ d, min (1 / 2) (min (min (f 0) (f 1)) (min (f 2) (f 3))) ≤ f d := by
      intro d
      refine (min_le_right _ _).trans ?_
      fin_cases d
      · exact (min_le_left _ _).trans (min_le_left _ _)
      · exact (min_le_left _ _).trans (min_le_right _ _)
      · exact (min_le_right _ _).trans (min_le_left _ _)
      · exact (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨min (1 / 2) (min (min (f 0) (f 1)) (min (f 2) (f 3))), ?_, ?_, fun d => ?_,
      fun d => ?_⟩
    · exact lt_min (by norm_num) (lt_min (lt_min (hpos 0) (hpos 1)) (lt_min (hpos 2) (hpos 3)))
    · exact (min_le_left _ _).trans_lt (by norm_num)
    · exact (hle d).trans (by rw [hf]; exact min_le_left _ _)
    · have h1 : f d ≤ len d / 2 := by
        rw [hf]
        exact min_le_right _ _
      linarith [hle d, hcut.len_pos d]
  -- the pieces and the new bands
  have hP := isPieceSystem_pieceMap hsys hφ hinj hder hint hcut hO hret hκ hdisj hθ hρ0 hρ1 hρ
    hρlen
  obtain ⟨n', m', b', a', κ', s₀, w, g, hg⟩ :=
    hP.exists_isPieceGluing (fun p => abs_pieceSign p) (pieceSign_of_mate hret)
  have hsys' := hg.isBandSystem
  have hC : C = zeroArcs ∨ C = inftyArcs := hT.imp And.right And.right
  have hTflat : ∀ p, p ∉ crossBox → (p ∈ T ↔ p ∈ flatCross) := by
    intro p hp
    rcases hT with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact mem_zeroSmoothing_iff_of_notMem_crossBox hp
    · exact mem_inftySmoothing_iff_of_notMem_crossBox hp
  -- the set swept out
  have hset : bandSet b' ∪ arcSet a' =
      ((bandSet b ∪ arcSet a) \ φ '' standardBall) ∪ φ '' (T ∩ standardBall) := by
    rw [← bandSystemSet_eq_bandSet_union_arcSet, ← bandSystemSet_eq_bandSet_union_arcSet,
      hg.bandSystemSet_eq, iUnion_image_pieceMap hsys hcut hO hκ hθ hTeq,
      ← sdiff_union_inter ((bandSystemSet b a \ φ '' crossBox) ∪ φ '' (T ∩ crossBox))
        (φ '' standardBall), refill_diff_image_standardBall,
      refill_inter_image_standardBall hinj hinter' hTflat]
  -- the middle lines
  have hcore : ∀ x, ((∃ i s, b' i (s, 0) = x) ∨ ∃ j s, 0 ≤ s ∧ s ≤ 1 ∧ a' j (s, 0) = x) ↔
      (((∃ i s, b i (s, 0) = x) ∨ ∃ j s, 0 ≤ s ∧ s ≤ 1 ∧ a j (s, 0) = x) ∧
        x ∉ φ '' standardBall) ∨ x ∈ φ '' (C ∩ standardBall) := by
    intro x
    rw [exists_core_iff_exists_elim, exists_core_iff_exists_elim, hg.exists_core_eq_iff,
      exists_pieceMap_core_eq_iff hsys hcut hO hκ hθ hCeq,
      core_box_iff_core_ball hsys hinj he₁ he₂ hover hunder hinter' hC]
  -- the ends of the new rectangles
  have hends := exists_ends hcut hOd (by linarith) hδ hP hg
  have hneg : ∀ t ∈ Icc (-1 : ℝ) 1, -t ∈ Icc (-1 : ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hrel : IsRelLinkParam I univ ξ b' a' := by
    refine hsys'.isRelLinkParam_univ (fun j' => ?_) (fun i => ?_)
    · obtain ⟨V, j₀, ζ₀, j₁, ζ₁, -, h0', h1'⟩ := hends j'
      obtain ⟨i₀, i₀', hold0⟩ := h.2.2.2.2.2.2.2.1 j₀
      obtain ⟨i₁, i₁', hold1⟩ := h.2.2.2.2.2.2.2.1 j₁
      have hz : (0 : ℝ) ∈ Icc 0 δ := ⟨le_rfl, hδ0.le⟩
      refine ⟨if ζ₀ then i₀' else i₀, if ζ₁ then i₁' else i₁, fun t ht => ⟨?_, ?_⟩⟩
      · have h1 := h0' 0 hz t ht
        rw [mul_zero] at h1
        rw [h1]
        cases ζ₀
        · simp only [Bool.false_eq_true, if_false, one_mul]
          exact (hold0 t ht).1
        · simp only [if_true, sub_zero, neg_one_mul]
          exact (hold0 (-t) (hneg t ht)).2
      · have h1 := h1' 0 hz t ht
        rw [mul_zero, sub_zero] at h1
        rw [h1]
        cases ζ₁
        · simp only [Bool.false_eq_true, if_false, neg_mul, one_mul]
          have h2 := (hold1 (-t) (hneg t ht)).1
          rwa [neg_neg] at h2
        · simp only [if_true, neg_neg, one_mul]
          exact (hold1 t ht).2
    · -- every framed point is an end of a new rectangle
      obtain ⟨j, hj⟩ := h.2.2.2.2.2.2.2.2 i
      have hz : ((∃ i' s, b i' (s, 0) = ξ i 0) ∨ ∃ j s, 0 ≤ s ∧ s ≤ 1 ∧ a j (s, 0) = ξ i 0) ∧
          ξ i 0 ∉ φ '' standardBall ∧ ξ i 0 ∈ I.boundary W := by
        rcases hj with hj | hj
        · refine ⟨Or.inr ⟨j, 0, le_rfl, zero_le_one, hj⟩, ?_, ?_⟩
          · rw [← hj]
            exact hδ j 0 ⟨le_rfl, zero_le_one⟩ 0 h0 (Or.inl hδ0.le)
          · rw [← hj]
            exact (hsys.2.2.2.2.1 j (0, 0) ⟨⟨le_rfl, zero_le_one⟩, h0⟩).2 (Or.inl rfl)
        · refine ⟨Or.inr ⟨j, 1, zero_le_one, le_rfl, hj⟩, ?_, ?_⟩
          · rw [← hj]
            exact hδ j 1 ⟨zero_le_one, le_rfl⟩ 0 h0 (Or.inr (by linarith))
          · rw [← hj]
            exact (hsys.2.2.2.2.1 j (1, 0) ⟨⟨zero_le_one, le_rfl⟩, h0⟩).2 (Or.inr rfl)
      obtain ⟨hzc, hzn, hzb⟩ := hz
      rcases (hcore (ξ i 0)).2 (Or.inl ⟨hzc, hzn⟩) with ⟨i', s, hs⟩ | ⟨j', s, hs0, hs1, hs⟩
      · rw [← hs] at hzb
        exact absurd hzb
          ((I.isInteriorPoint_iff_not_isBoundaryPoint _).1 (hsys'.1.2.2.2.2 i' s 0 (by simp)))
      · rw [← hs] at hzb
        refine ⟨j', ?_⟩
        rcases (hsys'.2.2.2.2.1 j' (s, 0) ⟨⟨hs0, hs1⟩, h0⟩).1 hzb with h01 | h01
        · have h01' : s = 0 := h01
          rw [h01'] at hs
          exact Or.inl hs
        · have h01' : s = 1 := h01
          rw [h01'] at hs
          exact Or.inr hs
  refine ⟨n', m', b', a', hrel, hset, hcore, fun x' s hs => ?_, fun x' s hs hn => ?_,
    fun x₀ σ hσ hn => exists_new_germ hsys.1.2.1 hcut hO hρ0 hg x₀ hσ hn, fun j' => ?_⟩
  · rcases exists_old_germ_or_strip hcut hO hκ hθ hρ hρlen hP hg x' hs with h1 | ⟨-, h2⟩
    · exact Or.inl h1
    · exact Or.inr h2
  · rcases exists_old_germ_or_strip hcut hO hκ hθ hρ hρlen hP hg x' hs with h1 | ⟨hbox, -⟩
    · exact h1
    · exact absurd hbox hn
  · obtain ⟨V, j₀, ζ₀, j₁, ζ₁, hV, h0', h1'⟩ := hends j'
    -- the two end zones do not meet
    have hVδ : 2 * δ * V < 1 := by
      by_contra hcon
      rw [not_lt] at hcon
      obtain ⟨y, hy⟩ : ∃ y : ℝ, y = 1 / (2 * V) := ⟨_, rfl⟩
      have hy0 : 0 < y := by
        rw [hy]
        positivity
      have hyδ : y ≤ δ := by
        rw [hy, div_le_iff₀ (by positivity)]
        linarith
      have hVy : V * y = 1 / 2 := by
        rw [hy]
        field_simp
      have hmem : y ∈ Icc 0 δ := ⟨hy0.le, hyδ⟩
      have h1t : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
      have e0 := h0' y hmem 1 h1t
      have e1 := h1' y hmem 1 h1t
      rw [hVy] at e0 e1
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at e1
      have hP01 : ∀ ζ : Bool, (if ζ then 1 - y else y) ∈ Icc (0 : ℝ) 1 := by
        intro ζ
        cases ζ
        · simp only [Bool.false_eq_true, if_false]
          exact ⟨hy0.le, by linarith⟩
        · simp only [if_true]
          exact ⟨by linarith, by linarith⟩
      have hS : ∀ ζ : Bool, (if ζ then (-1 : ℝ) else 1) * 1 ∈ Icc (-1 : ℝ) 1 := by
        intro ζ
        cases ζ <;> norm_num
      have hS' : ∀ ζ : Bool, -(if ζ then (-1 : ℝ) else 1) * 1 ∈ Icc (-1 : ℝ) 1 := by
        intro ζ
        cases ζ <;> norm_num
      obtain ⟨-, hpp⟩ := hsys.2.2.2.1 j₀ j₁ _ ⟨hP01 ζ₀, hS ζ₀⟩ _ ⟨hP01 ζ₁, hS' ζ₁⟩
        (e0.symm.trans e1)
      obtain ⟨hp1, hp2⟩ := Prod.mk.inj hpp
      cases ζ₀ <;> cases ζ₁ <;> simp only [Bool.false_eq_true, if_false, if_true] at hp1 hp2 <;>
        linarith
    have hdiv : ∀ σ : ℝ, σ / (1 / V) = V * σ := fun σ => by
      field_simp
    refine ⟨1 / V, by rw [lt_div_iff₀ hV]; exact hVδ, ?_, ?_⟩
    · cases ζ₀
      · refine Or.inl ⟨j₀, fun σ hσ t ht => ?_⟩
        have h1 := h0' σ hσ t ht
        simp only [Bool.false_eq_true, if_false, one_mul] at h1
        rw [hdiv, h1]
      · refine Or.inr ⟨j₀, fun σ hσ t ht => ?_⟩
        have h1 := h0' σ hσ t ht
        simp only [if_true, neg_one_mul] at h1
        rw [hdiv, h1]
    · cases ζ₁
      · refine Or.inr ⟨j₁, fun σ hσ t ht => ?_⟩
        have h1 := h1' σ hσ t ht
        simp only [Bool.false_eq_true, if_false, neg_mul, one_mul] at h1
        rw [hdiv, h1]
      · refine Or.inl ⟨j₁, fun σ hσ t ht => ?_⟩
        have h1 := h1' σ hσ t ht
        simp only [if_true, neg_neg, one_mul] at h1
        rw [hdiv, h1]

end Skein
