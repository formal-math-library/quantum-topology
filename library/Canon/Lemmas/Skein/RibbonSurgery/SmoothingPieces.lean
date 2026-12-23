/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Embedding
import Canon.Lemmas.Skein.RibbonSurgery.SurgeryTangle
import Canon.Lemmas.Skein.RibbonSurgery.PortPairing
import Canon.Lemmas.Skein.RibbonSurgery.Window
import Canon.Lemmas.Skein.Wall.WallNear

/-!
# The pieces of a smoothing of a crossing of standing ribbons

Let the bands of a tangle be cut at a crossing in the ball of a chart `φ`
(`Skein.RibbonSurgery.IsRibbonCut`), with the same transverse sign on the two ribbons.  Each of
the two smoothings of the crossing is swept out by a system of pieces
(`Skein.RibbonSurgery.IsSurgeryPieces`):

* the bands which miss the ball, each as one piece (a closed band is mated to itself);
* the four strips which leave the crossing at its ports; a strip which comes back to the
  crossing is cut, outside the ball, into the two strips of its two ports, mated at the cut;
* the two ribbons which join the ports in pairs (`Skein.RibbonSurgery.PortPairing`; for a
  smoothing its turning ribbons), run through at the speeds of the strips at their two ends
  (`Skein.KauffmanSphere.exists_speedChange`), so that a ribbon and the strip of a port continue
  each other with the same transversals.

## Main definitions

* `Skein.RibbonSurgery.SmoothingPieces.pieceMap`, `Skein.RibbonSurgery.SmoothingPieces.pieceLen`,
  `Skein.RibbonSurgery.SmoothingPieces.pieceMate`: the pieces, their lengths and the mating of
  their ends.

## Main results

* `Skein.RibbonSurgery.SmoothingPieces.isPieceSystem_pieceMap`: the pieces form a system of
  pieces.
* `Skein.RibbonSurgery.SmoothingPieces.iUnion_pieceMap`: the pieces sweep out the smoothed
  picture.
* `Skein.RibbonSurgery.IsRibbonCut.exists_isSurgeryPieces`: the pieces of a smoothing are the
  pieces of a surgery, and their transversals through the ball are the standing segments of the
  chart.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein

namespace RibbonSurgery

open KauffmanSphere (axis)
open KRel

namespace SmoothingPieces

/-! ### The old pieces -/

variable {S : Type*} {n m : ℕ}

/-- The index type of the pieces of a smoothing which are pieces of the bands of the tangle: the
bands which carry no port, and the four strips which leave the crossing at its ports. -/
abbrev OldPiece (k : Fin 4 → Fin n ⊕ Fin m) : Type :=
  {x : Fin n ⊕ Fin m // ∀ d, k d ≠ x} ⊕ Fin 4

/-- The band of an old piece. -/
def oldBand (k : Fin 4 → Fin n ⊕ Fin m) : OldPiece k → Fin n ⊕ Fin m :=
  Sum.elim (fun x => x.1) k

/-- The parameter of its band at which an old piece starts. -/
def oldStart (k : Fin 4 → Fin n ⊕ Fin m) (τ : Fin 4 → ℝ) : OldPiece k → ℝ :=
  Sum.elim (fun _ => 0) τ

/-- The direction in which an old piece runs through its band. -/
def oldDir (k : Fin 4 → Fin n ⊕ Fin m) (ε : Fin 4 → ℝ) : OldPiece k → ℝ :=
  Sum.elim (fun _ => 1) ε

/-- The length of the strip of a port: the whole strip if it ends at an end of an arc; if it
comes back to the crossing at the port `d'`, the strip is cut at the middle of its part outside
the ball. -/
def stripLen (lam L : Fin 4 → ℝ) (π : Fin 4 → Option (Fin 4)) (d : Fin 4) : ℝ :=
  match π d with
  | none => L d
  | some d' => (L d + 3 * lam d / 4 - 3 * lam d' / 4) / 2

/-- The length of an old piece. -/
def oldLen (k : Fin 4 → Fin n ⊕ Fin m) (lam L : Fin 4 → ℝ) (π : Fin 4 → Option (Fin 4)) :
    OldPiece k → ℝ :=
  Sum.elim (fun _ => 1) (stripLen lam L π)

/-- The pieces of the smoothing `G`: the old pieces, which are lengthwise windows of the bands
`c`, `a`, and the two turning ribbons, seen through `φ` and run through by the changes of
parameter `θ`, with the transverse sign `e₀`. -/
def pieceMap (c : Fin n → ℝ × ℝ → S) (a : Fin m → ℝ × ℝ → S)
    (φ : EuclideanSpace ℝ (Fin 3) → S) (e₀ : ℝ) (k : Fin 4 → Fin n ⊕ Fin m) (τ ε : Fin 4 → ℝ)
    (G : PortPairing) (θ : Fin 2 → ℝ → ℝ) : OldPiece k ⊕ Fin 2 → ℝ × ℝ → S :=
  Sum.elim
    (fun o q => Sum.elim c a (oldBand k o) (oldStart k τ o + oldDir k ε o * q.1, q.2))
    (fun r q => φ (G.ribbon r (θ r q.1, e₀ * q.2)))

/-- The lengths of the pieces of the smoothing `G`. -/
def pieceLen (k : Fin 4 → Fin n ⊕ Fin m) (lam L : Fin 4 → ℝ) (π : Fin 4 → Option (Fin 4))
    (G : PortPairing) : OldPiece k ⊕ Fin 2 → ℝ :=
  Sum.elim (oldLen k lam L π)
    (fun r => 9 * (lam (G.port r false) + lam (G.port r true)) / 4)

/-- The mating of the ends of the pieces of the smoothing `G`: the two ends of a closed band
without ports; the first end of the strip of a port and the end of the turning ribbon at that
port; the second ends of the two strips into which a strip coming back to the crossing is
cut. -/
def pieceMate (k : Fin 4 → Fin n ⊕ Fin m) (π : Fin 4 → Option (Fin 4)) (G : PortPairing) :
    (OldPiece k ⊕ Fin 2) × Bool → Option ((OldPiece k ⊕ Fin 2) × Bool)
  | (Sum.inl (Sum.inl x), β) => if x.1.isLeft then some (Sum.inl (Sum.inl x), !β) else none
  | (Sum.inl (Sum.inr d), false) => some (Sum.inr (G.side d).1, (G.side d).2)
  | (Sum.inl (Sum.inr d), true) => (π d).map fun d' => (Sum.inl (Sum.inr d'), true)
  | (Sum.inr r, β) => some (Sum.inl (Sum.inr (G.port r β)), false)

/-! ### The strips of a cut -/

section Cut

variable {n m : ℕ} {S : Type*} {c : Fin n → ℝ × ℝ → S} {a : Fin m → ℝ × ℝ → S}

omit S in
/-- The band of a band which misses the ball. -/
@[simp]
theorem oldBand_inl (k : Fin 4 → Fin n ⊕ Fin m) (x : {x : Fin n ⊕ Fin m // ∀ d, k d ≠ x}) :
    oldBand k (Sum.inl x) = x.1 :=
  rfl

omit S in
/-- The band of the strip of a port. -/
@[simp]
theorem oldBand_inr (k : Fin 4 → Fin n ⊕ Fin m) (d : Fin 4) : oldBand k (Sum.inr d) = k d :=
  rfl

omit S in
/-- A band which misses the ball is run through from the parameter `0`. -/
@[simp]
theorem oldStart_inl (k : Fin 4 → Fin n ⊕ Fin m) (τ : Fin 4 → ℝ)
    (x : {x : Fin n ⊕ Fin m // ∀ d, k d ≠ x}) : oldStart k τ (Sum.inl x) = 0 :=
  rfl

omit S in
/-- The strip of a port starts at the parameter of the port. -/
@[simp]
theorem oldStart_inr (k : Fin 4 → Fin n ⊕ Fin m) (τ : Fin 4 → ℝ) (d : Fin 4) :
    oldStart k τ (Sum.inr d) = τ d :=
  rfl

omit S in
/-- A band which misses the ball is run through forwards. -/
@[simp]
theorem oldDir_inl (k : Fin 4 → Fin n ⊕ Fin m) (ε : Fin 4 → ℝ)
    (x : {x : Fin n ⊕ Fin m // ∀ d, k d ≠ x}) : oldDir k ε (Sum.inl x) = 1 :=
  rfl

omit S in
/-- The strip of a port is run through in the direction of the strip of the cut. -/
@[simp]
theorem oldDir_inr (k : Fin 4 → Fin n ⊕ Fin m) (ε : Fin 4 → ℝ) (d : Fin 4) :
    oldDir k ε (Sum.inr d) = ε d :=
  rfl

omit S in
/-- A band which misses the ball is run through once. -/
@[simp]
theorem oldLen_inl (k : Fin 4 → Fin n ⊕ Fin m) (lam L : Fin 4 → ℝ) (π : Fin 4 → Option (Fin 4))
    (x : {x : Fin n ⊕ Fin m // ∀ d, k d ≠ x}) : oldLen k lam L π (Sum.inl x) = 1 :=
  rfl

omit S in
/-- The length of the strip of a port. -/
@[simp]
theorem oldLen_inr (k : Fin 4 → Fin n ⊕ Fin m) (lam L : Fin 4 → ℝ) (π : Fin 4 → Option (Fin 4))
    (d : Fin 4) : oldLen k lam L π (Sum.inr d) = stripLen lam L π d :=
  rfl

/-- The length of a strip which ends at an end of an arc. -/
theorem stripLen_of_none {lam L : Fin 4 → ℝ} {π : Fin 4 → Option (Fin 4)} {d : Fin 4}
    (h : π d = none) : stripLen lam L π d = L d := by
  simp [stripLen, h]

/-- The length of a strip which comes back to the crossing. -/
theorem stripLen_of_some {lam L : Fin 4 → ℝ} {π : Fin 4 → Option (Fin 4)} {d d' : Fin 4}
    (h : π d = some d') : stripLen lam L π d = (L d + 3 * lam d / 4 - 3 * lam d' / 4) / 2 := by
  simp [stripLen, h]

/-- Points of the bands at parameters which are the same point of the system, moved by the same
amount, coincide. -/
theorem elim_add_eq_of_sameParam (hper : ∀ i s t, c i (s + 1, t) = c i (s, t))
    {x x' : Fin n ⊕ Fin m} {s s' : ℝ} (h : SameParam x x' s s') (y t : ℝ) :
    Sum.elim c a x (s + y, t) = Sum.elim c a x' (s' + y, t) := by
  obtain ⟨rfl, rfl | ⟨hk, z, rfl⟩⟩ := h
  · rfl
  · obtain ⟨i, rfl⟩ := Sum.isLeft_iff.1 hk
    simp only [Sum.elim_inl]
    rw [← apply_add_int_of_periodic (hper i) z (s + y) t]
    congr 2
    ring

end Cut

section CutFacts

variable {n m : ℕ} {S : Type*} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
  {φ : EuclideanSpace ℝ (Fin 3) → S × ℝ} {e : Fin 4 → ℝ}
  {k : Fin 4 → Fin n ⊕ Fin m} {τ ε lam L : Fin 4 → ℝ} {π : Fin 4 → Option (Fin 4)}

/-- The strip of a port is longer than its part in the ball. -/
theorem stripLen_gt (hcut : IsRibbonCut c a φ e k τ ε lam L π) (d : Fin 4) :
    3 * lam d / 4 < stripLen lam L π d := by
  cases hπ : π d with
  | none =>
    rw [stripLen_of_none hπ]
    exact hcut.lt_len d
  | some d' =>
    rw [stripLen_of_some hπ]
    obtain ⟨-, -, -, -, -, h, -⟩ := hcut.returns d d' hπ
    linarith

/-- The strip of a port is a part of the strip of the cut. -/
theorem stripLen_le (hcut : IsRibbonCut c a φ e k τ ε lam L π) (d : Fin 4) :
    stripLen lam L π d ≤ L d := by
  cases hπ : π d with
  | none => rw [stripLen_of_none hπ]
  | some d' =>
    rw [stripLen_of_some hπ]
    linarith [hcut.lam_pos d', hcut.lt_len d]

/-- The strip of a port ends before the part in the ball of the strip of the port of return. -/
theorem stripLen_lt_sub (hcut : IsRibbonCut c a φ e k τ ε lam L π) {d d' : Fin 4}
    (hπ : π d = some d') : stripLen lam L π d < L d - 3 * lam d' / 4 := by
  rw [stripLen_of_some hπ]
  obtain ⟨-, -, -, -, -, h, -⟩ := hcut.returns d d' hπ
  linarith

/-- The two strips into which a strip coming back to the crossing is cut make up the strip. -/
theorem stripLen_add (hcut : IsRibbonCut c a φ e k τ ε lam L π) {d d' : Fin 4}
    (hπ : π d = some d') : stripLen lam L π d + stripLen lam L π d' = L d := by
  obtain ⟨-, hπ', -, -, hL, -, -⟩ := hcut.returns d d' hπ
  rw [stripLen_of_some hπ, stripLen_of_some hπ', hL]
  ring

/-- A strip which comes back to the crossing is the strip of the port of return run through
backwards. -/
theorem returns_elim (hcut : IsRibbonCut c a φ e k τ ε lam L π)
    (hper : ∀ i s t, c i (s + 1, t) = c i (s, t)) {d d' : Fin 4} (hπ : π d = some d')
    (x t : ℝ) :
    Sum.elim c a (k d') (τ d' + ε d' * x, t) = Sum.elim c a (k d) (τ d + ε d * (L d - x), t) := by
  obtain ⟨-, -, hk, hε, -, -, hS⟩ := hcut.returns d d' hπ
  have h := elim_add_eq_of_sameParam (a := a) hper hS (-(ε d) * x) t
  have h1 : τ d + ε d * L d + -(ε d) * x = τ d + ε d * (L d - x) := by ring
  rw [hk, hε, h, h1]

/-- The part in the ball of the strip of a port. -/
theorem strip_core_mem_ball_iff (hcut : IsRibbonCut c a φ e k τ ε lam L π) {d : Fin 4} {ξ : ℝ}
    (hξ : ξ ∈ Icc 0 (stripLen lam L π d)) :
    core c a (k d) (τ d + ε d * ξ) ∈ φ '' standardBall ↔ ξ ≤ 3 * lam d / 4 := by
  rw [hcut.mem_ball_iff d ξ ⟨hξ.1, hξ.2.trans (stripLen_le hcut d)⟩]
  constructor
  · rintro (h | ⟨d', hπ, h⟩)
    · exact h
    · exact absurd (h.trans hξ.2) (not_le.2 (stripLen_lt_sub hcut hπ))
  · exact Or.inl

/-- A strip of a cut reaches an end of an arc only at its end. -/
theorem eq_len_of_arc_end (hcut : IsRibbonCut c a φ e k τ ε lam L π) {d : Fin 4} {j : Fin m}
    (hk : k d = Sum.inr j) {ξ : ℝ} (hξ : ξ ∈ Icc 0 (L d))
    (h01 : τ d + ε d * ξ = 0 ∨ τ d + ε d * ξ = 1) : ξ = L d := by
  by_contra hne
  have hlt : ξ < L d := lt_of_le_of_ne hξ.2 hne
  have hlam := hcut.lam_pos d
  obtain ⟨δ, hδ, hδ1, hδ2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ L d - ξ ∧ δ ≤ 3 * lam d / 4 :=
    ⟨min (L d - ξ) (3 * lam d / 4), lt_min (by linarith) (by linarith), min_le_left _ _,
      min_le_right _ _⟩
  have h₁ := hcut.mem_coreDom d (ξ - δ) (by linarith [hξ.1]) (by linarith)
  have h₂ := hcut.mem_coreDom d (ξ + δ) (by linarith [hξ.1]) (by linarith)
  rw [hk, coreDom_inr] at h₁ h₂
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).1 (hcut.abs_eps d) with hε | hε
  · rw [hε] at h₁ h₂ h01
    rcases h01 with h | h
    · linarith [h₁.1]
    · linarith [h₂.2]
  · rw [hε] at h₁ h₂ h01
    rcases h01 with h | h
    · linarith [h₂.1]
    · linarith [h₁.2]

/-- A strip of a cut which reaches an end of an arc does not come back to the crossing. -/
theorem eq_none_of_arc_end (hcut : IsRibbonCut c a φ e k τ ε lam L π) {d : Fin 4} {j : Fin m}
    (hk : k d = Sum.inr j) (h01 : τ d + ε d * L d = 0 ∨ τ d + ε d * L d = 1) : π d = none := by
  by_contra hne
  obtain ⟨d', hπ⟩ := Option.ne_none_iff_exists'.1 hne
  obtain ⟨-, -, hk', -, -, -, hS⟩ := hcut.returns d d' hπ
  have hτ : τ d' = τ d + ε d * L d := by
    obtain ⟨-, h | ⟨hleft, -⟩⟩ := hS
    · exact h
    · rw [hk] at hleft
      exact absurd hleft (by simp)
  have hL : (0 : ℝ) < L d' := by linarith [hcut.lam_pos d', hcut.lt_len d']
  have h0 := eq_len_of_arc_end hcut (d := d') (hk'.trans hk) (ξ := 0) ⟨le_rfl, hL.le⟩
    (by rw [mul_zero, add_zero, hτ]; exact h01)
  linarith

/-- The parameters of an old piece are parameters of its band. -/
theorem old_mem_coreDom (hcut : IsRibbonCut c a φ e k τ ε lam L π) (o : OldPiece k) {x : ℝ}
    (hx : x ∈ Icc 0 (oldLen k lam L π o)) :
    oldStart k τ o + oldDir k ε o * x ∈ coreDom (n := n) (m := m) (oldBand k o) := by
  rcases o with y | d
  · simp only [oldStart_inl, oldDir_inl, oldBand_inl, oldLen_inl, zero_add, one_mul] at hx ⊢
    exact Icc_subset_coreDom _ hx
  · exact hcut.mem_coreDom d x (by linarith [hx.1, hcut.lam_pos d])
      (hx.2.trans (stripLen_le hcut d))

/-- An old piece runs through its band at unit speed. -/
theorem abs_oldDir (hcut : IsRibbonCut c a φ e k τ ε lam L π) (o : OldPiece k) :
    |oldDir k ε o| = 1 := by
  rcases o with y | d
  · simp
  · exact hcut.abs_eps d

/-- The old pieces have positive length. -/
theorem oldLen_pos (hcut : IsRibbonCut c a φ e k τ ε lam L π) (o : OldPiece k) :
    0 < oldLen k lam L π o := by
  rcases o with y | d
  · simp
  · exact lt_trans (by linarith [hcut.lam_pos d]) (stripLen_gt hcut d)

/-- The points in the ball of an old piece: those of the beginning of the strip of a port. -/
theorem old_mem_ball_iff (hcut : IsRibbonCut c a φ e k τ ε lam L π) (o : OldPiece k) {x t : ℝ}
    (hx : x ∈ Icc 0 (oldLen k lam L π o)) (ht : t ∈ Icc (-1 : ℝ) 1) :
    Sum.elim c a (oldBand k o) (oldStart k τ o + oldDir k ε o * x, t) ∈ φ '' standardBall ↔
      ∃ d, o = Sum.inr d ∧ x ≤ 3 * lam d / 4 := by
  rw [hcut.mem_ball_iff_core _ _ (old_mem_coreDom hcut o hx) t ht]
  rcases o with y | d
  · constructor
    · intro h
      exact absurd h (hcut.spectator y.1 y.2 _ (old_mem_coreDom hcut (Sum.inl y) hx))
    · rintro ⟨d, hd, -⟩
      exact absurd hd (by simp)
  · rw [oldBand_inr, oldStart_inr, oldDir_inr, strip_core_mem_ball_iff hcut hx]
    constructor
    · exact fun h => ⟨d, rfl, h⟩
    · rintro ⟨d', hd, h⟩
      obtain rfl : d = d' := Sum.inr.inj hd
      exact h

end CutFacts

/-! ### Changes of speed -/

/-- The function `θ` is a *change of speed* for the inverse speeds `l`, `l'`: it is smooth and
increasing, it is `x ↦ x / l - 9 / 4` up to the point `3 l / 4`, and on the last `3 l' / 4` of
the interval of length `9 (l + l') / 4` it is the function with the value `9 / 4` at the end of
the interval and the slope `1 / l'`. -/
structure IsSpeedChange (l l' : ℝ) (θ : ℝ → ℝ) : Prop where
  /-- The change of speed is smooth. -/
  contDiff : ContDiff ℝ ∞ θ
  /-- The change of speed is increasing. -/
  deriv_pos : ∀ x, 0 < deriv θ x
  /-- The beginning. -/
  left : ∀ x, x ≤ 3 * l / 4 → θ x = x / l - 9 / 4
  /-- The end. -/
  right : ∀ x, 9 * (l + l') / 4 - 3 * l' / 4 ≤ x → θ x = (x - 9 * (l + l') / 4) / l' + 9 / 4

namespace IsSpeedChange

variable {l l' : ℝ} {θ : ℝ → ℝ}

/-- A change of speed is strictly increasing. -/
theorem strictMono (h : IsSpeedChange l l' θ) : StrictMono θ :=
  strictMono_of_deriv_pos h.deriv_pos

/-- The value of a change of speed at the beginning. -/
theorem apply_zero (h : IsSpeedChange l l' θ) (hl : 0 < l) : θ 0 = -(9 / 4) := by
  rw [h.left 0 (by positivity), zero_div, zero_sub]

/-- The value of a change of speed at the end. -/
theorem apply_len (h : IsSpeedChange l l' θ) (hl' : 0 < l') : θ (9 * (l + l') / 4) = 9 / 4 := by
  rw [h.right _ (by linarith), sub_self, zero_div, zero_add]

/-- The values of a change of speed on its interval. -/
theorem mem_Icc (h : IsSpeedChange l l' θ) (hl : 0 < l) (hl' : 0 < l') {x : ℝ}
    (hx : x ∈ Icc 0 (9 * (l + l') / 4)) : θ x ∈ Icc (-(9 / 4) : ℝ) (9 / 4) :=
  ⟨(h.apply_zero hl).symm.le.trans (h.strictMono.monotone hx.1),
    (h.strictMono.monotone hx.2).trans (h.apply_len hl').le⟩

/-- A change of speed takes its least value at the beginning only. -/
theorem eq_zero_of_le (h : IsSpeedChange l l' θ) (hl : 0 < l) {x : ℝ} (hx : 0 ≤ x)
    (hθ : θ x ≤ -(9 / 4)) : x = 0 := by
  by_contra hne
  have h1 := h.strictMono (lt_of_le_of_ne hx (Ne.symm hne))
  rw [h.apply_zero hl] at h1
  linarith

/-- A change of speed takes its greatest value at the end only. -/
theorem eq_len_of_ge (h : IsSpeedChange l l' θ) (hl' : 0 < l') {x : ℝ}
    (hx : x ≤ 9 * (l + l') / 4) (hθ : 9 / 4 ≤ θ x) : x = 9 * (l + l') / 4 := by
  by_contra hne
  have h1 := h.strictMono (lt_of_le_of_ne hx hne)
  rw [h.apply_len hl'] at h1
  linarith

/-- A change of speed takes every value between its values at the two ends. -/
theorem exists_eq (h : IsSpeedChange l l' θ) (hl : 0 < l) (hl' : 0 < l') {y : ℝ}
    (hy : y ∈ Icc (-(9 / 4) : ℝ) (9 / 4)) : ∃ x ∈ Icc 0 (9 * (l + l') / 4), θ x = y := by
  have h1 := intermediate_value_Icc (show (0 : ℝ) ≤ 9 * (l + l') / 4 by positivity)
    h.contDiff.continuous.continuousOn
  rw [h.apply_zero hl, h.apply_len hl'] at h1
  exact h1 hy

end IsSpeedChange

/-! ### The turning ribbons and the strips of the ports -/

section Turning

variable {n m : ℕ} {S : Type*} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
  {φ : EuclideanSpace ℝ (Fin 3) → S × ℝ} {e₀ : ℝ}
  {k : Fin 4 → Fin n ⊕ Fin m} {τ ε lam L : Fin 4 → ℝ} {π : Fin 4 → Option (Fin 4)}
  {G : PortPairing} {θ : Fin 2 → ℝ → ℝ}

/-- The common transverse sign is a sign. -/
theorem abs_sign (hcut : IsRibbonCut c a φ (fun _ => e₀) k τ ε lam L π) : |e₀| = 1 :=
  hcut.abs_e 0

/-- The transversal variable multiplied by the transverse sign stays in `[-1, 1]`. -/
theorem sign_mul_mem (hcut : IsRibbonCut c a φ (fun _ => e₀) k τ ε lam L π) {t : ℝ}
    (ht : t ∈ Icc (-1 : ℝ) 1) : e₀ * t ∈ Icc (-1 : ℝ) 1 := by
  refine abs_le.1 ?_
  rw [abs_mul, abs_sign hcut, one_mul]
  exact abs_le.2 ht

/-- Multiplication by the transverse sign is injective. -/
theorem sign_mul_cancel (hcut : IsRibbonCut c a φ (fun _ => e₀) k τ ε lam L π) {t t' : ℝ}
    (h : e₀ * t = e₀ * t') : t = t' := by
  have h0 : e₀ ≠ 0 := fun h0 => by
    have := abs_sign hcut
    rw [h0, abs_zero] at this
    exact zero_ne_one this
  exact mul_left_cancel₀ h0 h

/-- Near its port the strip of a port is the standing ribbon along the half-axis. -/
theorem strip_start (hcut : IsRibbonCut c a φ (fun _ => e₀) k τ ε lam L π) (d : Fin 4) {ξ t : ℝ}
    (hξ : |ξ| ≤ 3 * lam d / 4) (ht : |t| ≤ 1) :
    pieceMap c a φ e₀ k τ ε G θ (Sum.inl (Sum.inr d)) (ξ, t) =
      φ (portRibbon d (9 / 4 + ξ / lam d, e₀ * t)) :=
  hcut.start d ξ t hξ ht

/-- A turning ribbon lies in the ball. -/
theorem turn_mem_ball (hcut : IsRibbonCut c a φ (fun _ => e₀) k τ ε lam L π)
    (hθ : ∀ r, IsSpeedChange (lam (G.port r false)) (lam (G.port r true)) (θ r))
    (r : Fin 2) {x t : ℝ} (hx : x ∈ Icc 0 (pieceLen k lam L π G (Sum.inr r)))
    (ht : t ∈ Icc (-1 : ℝ) 1) :
    G.ribbon r (θ r x, e₀ * t) ∈ standardBall := by
  refine (G.mem_standardBall_iff r _ _ (sign_mul_mem hcut ht)).2 ?_
  have h := (hθ r).mem_Icc (hcut.lam_pos _) (hcut.lam_pos _) hx
  rw [abs_le]
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- The beginning of a turning ribbon is the standing ribbon along the half-axis of its first
port. -/
theorem turn_left (hcut : IsRibbonCut c a φ (fun _ => e₀) k τ ε lam L π)
    (hθ : ∀ r, IsSpeedChange (lam (G.port r false)) (lam (G.port r true)) (θ r))
    (r : Fin 2) {x : ℝ} (hx : x ≤ 3 * lam (G.port r false) / 4) (σ : ℝ) :
    G.ribbon r (θ r x, σ) =
      portRibbon (G.port r false) (9 / 4 - x / lam (G.port r false), σ) := by
  have hl := hcut.lam_pos (G.port r false)
  have h1 : θ r x = x / lam (G.port r false) - 9 / 4 := (hθ r).left x hx
  have h2 : x / lam (G.port r false) ≤ 3 / 4 := by
    rw [div_le_iff₀ hl]
    linarith
  rw [G.of_le r _ σ (by rw [h1]; linarith), h1, neg_sub]

/-- The end of a turning ribbon is the standing ribbon along the half-axis of its second
port. -/
theorem turn_right (hcut : IsRibbonCut c a φ (fun _ => e₀) k τ ε lam L π)
    (hθ : ∀ r, IsSpeedChange (lam (G.port r false)) (lam (G.port r true)) (θ r))
    (r : Fin 2) {x : ℝ}
    (hx : pieceLen k lam L π G (Sum.inr r) - 3 * lam (G.port r true) / 4 ≤ x) (σ : ℝ) :
    G.ribbon r (θ r x, σ) =
      portRibbon (G.port r true)
        ((x - pieceLen k lam L π G (Sum.inr r)) / lam (G.port r true) + 9 / 4, σ) := by
  have hl := hcut.lam_pos (G.port r true)
  have h1 : θ r x = (x - pieceLen k lam L π G (Sum.inr r)) / lam (G.port r true) + 9 / 4 :=
    (hθ r).right x hx
  have h2 : -(3 / 4) ≤ (x - pieceLen k lam L π G (Sum.inr r)) / lam (G.port r true) := by
    rw [le_div_iff₀ hl]
    linarith
  rw [G.of_ge r _ σ (by rw [h1]; linarith), h1]

/-- **A turning ribbon and the strip of a port continue each other.**  Read from its end at a
port, a turning ribbon is the strip of the port run through backwards, with the same
transversals. -/
theorem endChart_turn (hcut : IsRibbonCut c a φ (fun _ => e₀) k τ ε lam L π)
    (hθ : ∀ r, IsSpeedChange (lam (G.port r false)) (lam (G.port r true)) (θ r))
    (r : Fin 2) (β : Bool) {x t : ℝ} (hx : |x| ≤ 3 * lam (G.port r β) / 4) (ht : |t| ≤ 1) :
    endChart (pieceMap c a φ e₀ k τ ε G θ) (pieceLen k lam L π G) (Sum.inr r, β) (x, t) =
      pieceMap c a φ e₀ k τ ε G θ (Sum.inl (Sum.inr (G.port r β))) (-x, t) := by
  rw [strip_start hcut _ (by rwa [abs_neg]) ht]
  cases β with
  | false =>
    change φ (G.ribbon r (θ r x, e₀ * t)) = _
    rw [turn_left hcut hθ r (le_of_abs_le hx), neg_div, sub_eq_add_neg]
  | true =>
    change φ (G.ribbon r
      (θ r (pieceLen k lam L π G (Sum.inr r) - x), e₀ * t)) = _
    rw [turn_right hcut hθ r (by linarith [le_of_abs_le hx])]
    congr 3
    ring

end Turning

/-! ### The mating -/

section Mate

variable {n m : ℕ} {S : Type*} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
  {φ : EuclideanSpace ℝ (Fin 3) → S × ℝ} {e : Fin 4 → ℝ}
  {k : Fin 4 → Fin n ⊕ Fin m} {τ ε lam L : Fin 4 → ℝ} {π : Fin 4 → Option (Fin 4)}

/-- No end of a piece is its own mate. -/
theorem pieceMate_ne (hcut : IsRibbonCut c a φ e k τ ε lam L π) (G : PortPairing)
    (e₁ e₂ : (OldPiece k ⊕ Fin 2) × Bool) (h : pieceMate k π G e₁ = some e₂) : e₂ ≠ e₁ := by
  rcases e₁ with ⟨(x | d) | r, β⟩
  · simp only [pieceMate] at h
    split_ifs at h
    obtain rfl := Option.some.inj h
    intro heq
    have h1 := congrArg Prod.snd heq
    simp at h1
  · cases β with
    | false =>
      simp only [pieceMate] at h
      obtain rfl := Option.some.inj h
      intro heq
      have h1 := congrArg Prod.fst heq
      simp at h1
    | true =>
      simp only [pieceMate] at h
      obtain ⟨d', hπ, rfl⟩ := Option.map_eq_some_iff.1 h
      intro heq
      have hd : d' = d := by simpa using heq
      exact (hcut.returns d d' hπ).1 hd
  · simp only [pieceMate] at h
    obtain rfl := Option.some.inj h
    intro heq
    have h1 := congrArg Prod.fst heq
    simp at h1

/-- The mating of the ends of the pieces is symmetric. -/
theorem pieceMate_symm (hcut : IsRibbonCut c a φ e k τ ε lam L π) (G : PortPairing)
    (e₁ e₂ : (OldPiece k ⊕ Fin 2) × Bool) (h : pieceMate k π G e₁ = some e₂) :
    pieceMate k π G e₂ = some e₁ := by
  rcases e₁ with ⟨(x | d) | r, β⟩
  · simp only [pieceMate] at h
    split_ifs at h with hx
    obtain rfl := Option.some.inj h
    simp [pieceMate, hx]
  · cases β with
    | false =>
      simp only [pieceMate] at h
      obtain rfl := Option.some.inj h
      simp [pieceMate, G.port_side]
    | true =>
      simp only [pieceMate] at h
      obtain ⟨d', hπ, rfl⟩ := Option.map_eq_some_iff.1 h
      simp [pieceMate, (hcut.returns d d' hπ).2.1]
  · simp only [pieceMate] at h
    obtain rfl := Option.some.inj h
    simp [pieceMate, G.side_port]

end Mate

/-! ### The system of pieces -/

section Pieces

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : Set S} {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
  {φ : EuclideanSpace ℝ (Fin 3) → S × ℝ} {e₀ : ℝ}
  {k : Fin 4 → Fin n ⊕ Fin m} {τ ε lam L : Fin 4 → ℝ} {π : Fin 4 → Option (Fin 4)}
  {G : PortPairing} {θ : Fin 2 → ℝ → ℝ} {ρ : ℝ}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] in
/-- The pieces are longer than the margin. -/
theorem lt_pieceLen (hcut : IsRibbonCut c a φ (fun _ => e₀) k τ ε lam L π) (hρ1 : ρ < 1)
    (hρ : ∀ d, ρ ≤ 3 * lam d / 4) (p : OldPiece k ⊕ Fin 2) : ρ < pieceLen k lam L π G p := by
  rcases p with (x | d) | r
  · exact hρ1
  · exact (hρ d).trans_lt (stripLen_gt hcut d)
  · have h1 := hρ (G.port r false)
    have h2 := hcut.lam_pos (G.port r false)
    have h3 := hcut.lam_pos (G.port r true)
    change ρ < 9 * (lam (G.port r false) + lam (G.port r true)) / 4
    linarith

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- The turning pieces are smooth maps of the plane. -/
theorem contMDiff_turn (hφ : IsImmersedBall (I.prod 𝓘(ℝ, ℝ)) φ)
    (hθ : ∀ r, IsSpeedChange (lam (G.port r false)) (lam (G.port r true)) (θ r))
    (r : Fin 2) : ContMDiff 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ fun q : ℝ × ℝ =>
      φ (G.ribbon r (θ r q.1, e₀ * q.2)) := by
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ =>
      G.ribbon r (θ r q.1, e₀ * q.2) :=
    (G.contDiff r).comp
      (((hθ r).contDiff.comp contDiff_fst).prodMk (contDiff_const.mul contDiff_snd))
  exact hφ.contMDiff.comp h1.contMDiff

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- The pieces are smooth. -/
theorem contMDiffOn_pieceMap (hp : IsTangleParam I X c a)
    (hφ : IsImmersedBall (I.prod 𝓘(ℝ, ℝ)) φ)
    (hcut : IsRibbonCut c a φ (fun _ => e₀) k τ ε lam L π)
    (hθ : ∀ r, IsSpeedChange (lam (G.port r false)) (lam (G.port r true)) (θ r))
    (p : OldPiece k ⊕ Fin 2) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (pieceMap c a φ e₀ k τ ε G θ p)
      (Icc 0 (pieceLen k lam L π G p) ×ˢ Icc (-1) 1) := by
  rcases p with o | r
  · exact hp.1.contMDiffOn_window (oldBand k o) (oldStart k τ o) (oldDir k ε o)
      fun x hx => old_mem_coreDom hcut o hx
  · exact (contMDiff_turn (e₀ := e₀) hφ hθ r).contMDiffOn

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] in
/-- An old piece read from one of its ends is a lengthwise window of its band. -/
theorem endChart_old (o : OldPiece k) (β : Bool) (q : ℝ × ℝ) :
    endChart (pieceMap c a φ e₀ k τ ε G θ) (pieceLen k lam L π G) (Sum.inl o, β) q =
      Sum.elim c a (oldBand k o)
      ((if β then oldStart k τ o + oldDir k ε o * oldLen k lam L π o else oldStart k τ o) +
        (if β then -oldDir k ε o else oldDir k ε o) * q.1, q.2) := by
  cases β with
  | false => rfl
  | true =>
    have h1 : oldStart k τ o + oldDir k ε o * (oldLen k lam L π o - q.1) =
        oldStart k τ o + oldDir k ε o * oldLen k lam L π o + -oldDir k ε o * q.1 := by ring
    change Sum.elim c a (oldBand k o)
      (oldStart k τ o + oldDir k ε o * (oldLen k lam L π o - q.1), q.2) = _
    rw [h1]
    rfl

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] in
/-- Read from a mated end, an old piece is a window of its band also a little beyond the
end. -/
theorem old_end_mem_coreDom (hcut : IsRibbonCut c a φ (fun _ => e₀) k τ ε lam L π)
    (hρ : ∀ d, ρ ≤ 3 * lam d / 4) (o : OldPiece k) (β : Bool)
    (hm : pieceMate k π G (Sum.inl o, β) ≠ none) {x : ℝ} (hx : x ∈ Icc (-ρ) ρ) :
    (if β then oldStart k τ o + oldDir k ε o * oldLen k lam L π o else oldStart k τ o) +
      (if β then -oldDir k ε o else oldDir k ε o) * x ∈
        coreDom (n := n) (m := m) (oldBand k o) := by
  rcases o with y | d
  · have hy : y.1.isLeft := by
      by_contra hy
      exact hm (by simp [pieceMate, hy])
    obtain ⟨i, hi⟩ := Sum.isLeft_iff.1 hy
    rw [oldBand_inl, hi, coreDom_inl]
    exact mem_univ _
  · have h1 := hρ d
    have h2 := hcut.lt_len d
    cases β with
    | false =>
      exact hcut.mem_coreDom d x (by linarith [hx.1]) (by linarith [hx.2])
    | true =>
      obtain ⟨d', hπ⟩ : ∃ d', π d = some d' := by
        by_contra hne
        have hnone : π d = none := by
          cases hπ : π d with
          | none => rfl
          | some d' => exact absurd ⟨d', hπ⟩ hne
        exact hm (by simp [pieceMate, hnone])
      have h3 := stripLen_lt_sub hcut hπ
      have h4 := stripLen_gt hcut d
      have h5 := hρ d'
      have h6 : τ d + ε d * stripLen lam L π d + -ε d * x =
          τ d + ε d * (stripLen lam L π d - x) := by ring
      change τ d + ε d * stripLen lam L π d + -ε d * x ∈ coreDom (n := n) (m := m) (k d)
      rw [h6]
      exact hcut.mem_coreDom d _ (by linarith [hx.2, hcut.lam_pos d]) (by linarith [hx.1])

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- At a mated end a piece is smooth on both sides of the end. -/
theorem contMDiffOn_endChart (hp : IsTangleParam I X c a)
    (hφ : IsImmersedBall (I.prod 𝓘(ℝ, ℝ)) φ)
    (hcut : IsRibbonCut c a φ (fun _ => e₀) k τ ε lam L π)
    (hθ : ∀ r, IsSpeedChange (lam (G.port r false)) (lam (G.port r true)) (θ r))
    (hρ : ∀ d, ρ ≤ 3 * lam d / 4) (e₁ : (OldPiece k ⊕ Fin 2) × Bool)
    (hm : pieceMate k π G e₁ ≠ none) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
      (endChart (pieceMap c a φ e₀ k τ ε G θ) (pieceLen k lam L π G) e₁)
      (Ioo (-ρ) ρ ×ˢ Icc (-1) 1) := by
  rcases e₁ with ⟨o | r, β⟩
  · have h1 := hp.1.contMDiffOn_window (oldBand k o)
      (if β then oldStart k τ o + oldDir k ε o * oldLen k lam L π o else oldStart k τ o)
      (if β then -oldDir k ε o else oldDir k ε o) (u := -ρ) (v := ρ)
      fun x hx => old_end_mem_coreDom hcut hρ o β hm hx
    exact (h1.mono (prod_mono Ioo_subset_Icc_self Subset.rfl)).congr
      fun q _ => endChart_old o β q
  · have h1 := contMDiff_turn (e₀ := e₀) hφ hθ r
    cases β with
    | false => exact h1.contMDiffOn
    | true =>
      have h2 : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞
          fun q : ℝ × ℝ => (pieceLen k lam L π G (Sum.inr r) - q.1, q.2) :=
        ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd).contMDiff
      exact (h1.comp h2).contMDiffOn

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- Mated ends continue each other, with the same transversals. -/
theorem pieceMap_join (hp : IsTangleParam I X c a)
    (hcut : IsRibbonCut c a φ (fun _ => e₀) k τ ε lam L π)
    (hθ : ∀ r, IsSpeedChange (lam (G.port r false)) (lam (G.port r true)) (θ r))
    (hρ : ∀ d, ρ ≤ 3 * lam d / 4) (e₁ e₂ : (OldPiece k ⊕ Fin 2) × Bool)
    (hm : pieceMate k π G e₁ = some e₂) (x t : ℝ) (hx : |x| < ρ) (ht : |t| ≤ 1) :
    endChart (pieceMap c a φ e₀ k τ ε G θ) (pieceLen k lam L π G) e₂ (x, t) =
      endChart (pieceMap c a φ e₀ k τ ε G θ) (pieceLen k lam L π G) e₁ (-x, t) := by
  have hper : ∀ i s t, c i (s + 1, t) = c i (s, t) := hp.1.1.2.1
  rcases e₁ with ⟨(y | d) | r, β⟩
  · simp only [pieceMate] at hm
    split_ifs at hm with hy
    obtain rfl := Option.some.inj hm
    obtain ⟨i, hi⟩ := Sum.isLeft_iff.1 hy
    cases β with
    | false =>
      have h1 : (0 : ℝ) + 1 * (1 - x) = -x + 1 := by ring
      have h2 : (0 : ℝ) + 1 * -x = -x := by ring
      change Sum.elim c a y.1 (0 + 1 * (1 - x), t) = Sum.elim c a y.1 (0 + 1 * -x, t)
      rw [hi, Sum.elim_inl, h1, h2]
      exact hper i (-x) t
    | true =>
      have h1 : (0 : ℝ) + 1 * (1 - -x) = x + 1 := by ring
      have h2 : (0 : ℝ) + 1 * x = x := by ring
      change Sum.elim c a y.1 (0 + 1 * x, t) = Sum.elim c a y.1 (0 + 1 * (1 - -x), t)
      rw [hi, Sum.elim_inl, h1, h2]
      exact (hper i x t).symm
  · cases β with
    | false =>
      simp only [pieceMate] at hm
      obtain rfl := Option.some.inj hm
      have h1 := endChart_turn (G := G) (L := L) (π := π) hcut hθ (G.side d).1
        (G.side d).2 (x := x) (t := t)
        (by rw [G.port_side]; exact hx.le.trans (hρ d)) ht
      rw [G.port_side] at h1
      exact h1
    | true =>
      simp only [pieceMate] at hm
      obtain ⟨d', hπ, rfl⟩ := Option.map_eq_some_iff.1 hm
      have h1 := returns_elim hcut hper hπ (stripLen lam L π d' - x) t
      have h2 : L d - (stripLen lam L π d' - x) = stripLen lam L π d - -x := by
        linarith [stripLen_add hcut hπ]
      rw [h2] at h1
      exact h1
  · simp only [pieceMate] at hm
    obtain rfl := Option.some.inj hm
    have h1 := endChart_turn (G := G) (L := L) (π := π) hcut hθ r β (x := -x) (t := t)
      (by rw [abs_neg]; exact hx.le.trans (hρ _)) ht
    rw [neg_neg] at h1
    exact h1.symm

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- The turning pieces are immersed. -/
theorem injective_mfderivWithin_turn (hφ : IsImmersedBall (I.prod 𝓘(ℝ, ℝ)) φ)
    (hcut : IsRibbonCut c a φ (fun _ => e₀) k τ ε lam L π)
    (hθ : ∀ r, IsSpeedChange (lam (G.port r false)) (lam (G.port r true)) (θ r))
    (r : Fin 2) {z : ℝ × ℝ} (hz : z ∈ Icc 0 (pieceLen k lam L π G (Sum.inr r)) ×ˢ Icc (-1 : ℝ) 1) :
    Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (pieceMap c a φ e₀ k τ ε G θ (Sum.inr r))
      (Icc 0 (pieceLen k lam L π G (Sum.inr r)) ×ˢ Icc (-1) 1) z) := by
  have hℓ : 0 < pieceLen k lam L π G (Sum.inr r) := by
    have h2 := hcut.lam_pos (G.port r false)
    have h3 := hcut.lam_pos (G.port r true)
    change 0 < 9 * (lam (G.port r false) + lam (G.port r true)) / 4
    linarith
  have hu := uniqueMDiffWithinAt_rect hℓ hz
  obtain ⟨g, hg_def⟩ : ∃ g : ℝ × ℝ → EuclideanSpace ℝ (Fin 3), g = fun q =>
      G.ribbon r (θ r q.1, e₀ * q.2) := ⟨_, rfl⟩
  have hh : HasFDerivAt (fun q : ℝ × ℝ => (θ r q.1, e₀ * q.2))
      ((deriv (θ r) z.1 • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (e₀ • ContinuousLinearMap.snd ℝ ℝ ℝ)) z := by
    have h1 : HasDerivAt (θ r) (deriv (θ r) z.1) z.1 :=
      ((hθ r).contDiff.differentiable (by simp)).differentiableAt.hasDerivAt
    have h2 : HasFDerivAt (fun q : ℝ × ℝ => θ r q.1)
        (deriv (θ r) z.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
      h1.comp_hasFDerivAt z hasFDerivAt_fst
    exact h2.prodMk (hasFDerivAt_snd.const_mul e₀)
  have hT : DifferentiableAt ℝ (G.ribbon r)
      (θ r z.1, e₀ * z.2) :=
    ((G.contDiff r).differentiable (by simp)).differentiableAt
  have hg : HasFDerivAt g
      ((fderiv ℝ (G.ribbon r)
        (θ r z.1, e₀ * z.2)).comp
        ((deriv (θ r) z.1 • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          (e₀ • ContinuousLinearMap.snd ℝ ℝ ℝ))) z := by
    rw [hg_def]
    exact hT.hasFDerivAt.comp z hh
  have hgm : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) g z :=
    hg.differentiableAt.mdifferentiableAt
  have hφm : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (I.prod 𝓘(ℝ, ℝ)) φ (g z) :=
    hφ.contMDiff.mdifferentiableAt (by simp)
  have hR : pieceMap c a φ e₀ k τ ε G θ (Sum.inr r) = φ ∘ g := by
    rw [hg_def]
    rfl
  rw [hR, mfderivWithin_eq_mfderiv hu (hφm.comp z hgm), mfderiv_comp z hφm hgm,
    mfderiv_eq_fderiv, hg.fderiv]
  refine (hφ.injective_mfderiv _).comp
    ((G.injective_fderiv r _).comp ?_)
  intro v w hvw
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 hvw
  have e1' : deriv (θ r) z.1 * v.1 = deriv (θ r) z.1 * w.1 := e1
  have e2' : e₀ * v.2 = e₀ * w.2 := e2
  exact Prod.ext (mul_left_cancel₀ ((hθ r).deriv_pos z.1).ne' e1') (sign_mul_cancel hcut e2')

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- The pieces are immersed. -/
theorem injective_mfderivWithin_pieceMap (hp : IsTangleParam I X c a)
    (hφ : IsImmersedBall (I.prod 𝓘(ℝ, ℝ)) φ)
    (hcut : IsRibbonCut c a φ (fun _ => e₀) k τ ε lam L π)
    (hθ : ∀ r, IsSpeedChange (lam (G.port r false)) (lam (G.port r true)) (θ r))
    (p : OldPiece k ⊕ Fin 2) (z : ℝ × ℝ)
    (hz : z ∈ Icc 0 (pieceLen k lam L π G p) ×ˢ Icc (-1 : ℝ) 1) :
    Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (pieceMap c a φ e₀ k τ ε G θ p)
      (Icc 0 (pieceLen k lam L π G p) ×ˢ Icc (-1) 1) z) := by
  rcases p with o | r
  · have h0 : oldDir k ε o ≠ 0 := fun h0 => by
      have := abs_oldDir hcut o
      rw [h0, abs_zero] at this
      exact zero_ne_one this
    exact hp.1.injective_mfderivWithin_window (oldBand k o) (oldStart k τ o) h0
      (oldLen_pos hcut o) (fun x hx => old_mem_coreDom hcut o hx) z hz
  · exact injective_mfderivWithin_turn hφ hcut hθ r hz

/-! ### Coincidences of points of the pieces -/

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- Two points of old pieces coincide only at mated ends. -/
theorem inj_old_old (hp : IsTangleParam I X c a)
    (hcut : IsRibbonCut c a φ (fun _ => e₀) k τ ε lam L π) (o₁ o₂ : OldPiece k) {x y t t' : ℝ}
    (hx : x ∈ Icc 0 (oldLen k lam L π o₁)) (hy : y ∈ Icc 0 (oldLen k lam L π o₂))
    (ht : t ∈ Icc (-1 : ℝ) 1) (ht' : t' ∈ Icc (-1 : ℝ) 1)
    (heq : pieceMap c a φ e₀ k τ ε G θ (Sum.inl o₁) (x, t) =
      pieceMap c a φ e₀ k τ ε G θ (Sum.inl o₂) (y, t')) :
    t = t' ∧ (((Sum.inl o₁ : OldPiece k ⊕ Fin 2) = Sum.inl o₂ ∧ x = y) ∨
      ∃ β γ, pieceMate k π G (Sum.inl o₁, β) = some (Sum.inl o₂, γ) ∧
        x = endPos (pieceLen k lam L π G) (Sum.inl o₁, β) ∧
          y = endPos (pieceLen k lam L π G) (Sum.inl o₂, γ)) := by
  obtain ⟨hS, htt⟩ := (hp.1.elim_eq_iff (old_mem_coreDom hcut o₁ hx)
    (old_mem_coreDom hcut o₂ hy) ht ht').1 heq
  refine ⟨htt, ?_⟩
  rcases o₁ with y₁ | d₁ <;> rcases o₂ with y₂ | d₂
  · -- two bands which miss the ball
    simp only [oldBand_inl, oldStart_inl, oldDir_inl, zero_add, one_mul] at hS
    simp only [oldLen_inl] at hx hy
    obtain ⟨hk, hs⟩ := hS
    obtain rfl : y₁ = y₂ := Subtype.ext hk
    rcases hs with rfl | ⟨hl, z, hz⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · have hz1 : (z : ℝ) ≤ 1 := by linarith [hx.1, hy.2]
      have hz2 : (-1 : ℝ) ≤ z := by linarith [hx.2, hy.1]
      have hz1' : z ≤ 1 := by exact_mod_cast hz1
      have hz2' : -1 ≤ z := by exact_mod_cast hz2
      obtain rfl | rfl | rfl : z = -1 ∨ z = 0 ∨ z = 1 := by omega
      · push_cast at hz
        refine Or.inr ⟨true, false, by simp [pieceMate, hl], ?_, ?_⟩
        · change x = 1
          linarith [hx.2, hy.1]
        · change y = 0
          linarith [hx.2, hy.1]
      · push_cast at hz
        exact Or.inl ⟨rfl, by linarith⟩
      · push_cast at hz
        refine Or.inr ⟨false, true, by simp [pieceMate, hl], ?_, ?_⟩
        · change x = 0
          linarith [hx.1, hy.2]
        · change y = 1
          linarith [hx.1, hy.2]
  · exact absurd hS.1.symm (y₁.2 d₂)
  · exact absurd hS.1 (y₂.2 d₁)
  · -- two strips
    simp only [oldBand_inr, oldStart_inr, oldDir_inr] at hS
    simp only [oldLen_inr] at hx hy
    rcases hcut.sameParam d₁ d₂ x y ⟨hx.1, hx.2.trans (stripLen_le hcut d₁)⟩
      ⟨hy.1, hy.2.trans (stripLen_le hcut d₂)⟩ hS with ⟨rfl, rfl⟩ | ⟨hπ, hy'⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · have hadd := stripLen_add hcut hπ
      have h1 : x = stripLen lam L π d₁ := by linarith [hx.2, hy.2]
      have h2 : y = stripLen lam L π d₂ := by linarith [hx.2, hy.2]
      exact Or.inr ⟨true, true, by simp [pieceMate, hπ], h1, h2⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- A point of an old piece and a point of a turning piece coincide only at mated ends. -/
theorem inj_old_turn (hφ : IsImmersedBall (I.prod 𝓘(ℝ, ℝ)) φ)
    (hcut : IsRibbonCut c a φ (fun _ => e₀) k τ ε lam L π)
    (hθ : ∀ r, IsSpeedChange (lam (G.port r false)) (lam (G.port r true)) (θ r))
    (o₁ : OldPiece k) (r : Fin 2) {x y t t' : ℝ}
    (hx : x ∈ Icc 0 (oldLen k lam L π o₁)) (hy : y ∈ Icc 0 (pieceLen k lam L π G (Sum.inr r)))
    (ht : t ∈ Icc (-1 : ℝ) 1) (ht' : t' ∈ Icc (-1 : ℝ) 1)
    (heq : pieceMap c a φ e₀ k τ ε G θ (Sum.inl o₁) (x, t) =
      pieceMap c a φ e₀ k τ ε G θ (Sum.inr r) (y, t')) :
    t = t' ∧ ∃ β γ, pieceMate k π G (Sum.inl o₁, β) = some (Sum.inr r, γ) ∧
      x = endPos (pieceLen k lam L π G) (Sum.inl o₁, β) ∧
        y = endPos (pieceLen k lam L π G) (Sum.inr r, γ) := by
  have hT := turn_mem_ball hcut hθ r hy ht'
  have hball : pieceMap c a φ e₀ k τ ε G θ (Sum.inl o₁) (x, t) ∈ φ '' standardBall := by
    rw [heq]
    exact mem_image_of_mem φ hT
  obtain ⟨d, rfl, hxd⟩ := (old_mem_ball_iff hcut o₁ hx ht).1 hball
  have hl := hcut.lam_pos d
  have hx0 : 0 ≤ x / lam d := div_nonneg hx.1 hl.le
  have hx1 : x / lam d ≤ 3 / 4 := by
    rw [div_le_iff₀ hl]
    linarith
  have hstart := strip_start (G := G) (θ := θ) hcut d (ξ := x) (t := t)
    (by rw [abs_of_nonneg hx.1]; exact hxd) (abs_le.2 ht)
  have hP : portRibbon d (9 / 4 + x / lam d, e₀ * t) ∈ standardBall :=
    (portRibbon_mem_standardBall_iff d (by linarith) (sign_mul_mem hcut ht)).2 (by linarith)
  have hpt : portRibbon d (9 / 4 + x / lam d, e₀ * t) =
      G.ribbon r (θ r y, e₀ * t') :=
    hφ.injOn hP hT (hstart.symm.trans heq)
  obtain ⟨hσ, h | h⟩ := G.eq_portRibbon r d _ _ _ _ (by linarith) hpt.symm
  · obtain ⟨rfl, hθy⟩ := h
    have hy0 : y = 0 :=
      (hθ r).eq_zero_of_le (hcut.lam_pos _) hy.1 (by rw [hθy]; linarith)
    have hx0' : x = 0 := by
      rw [hy0, (hθ r).apply_zero (hcut.lam_pos _)] at hθy
      have h0 : x / lam (G.port r false) = 0 := by linarith
      rcases div_eq_zero_iff.1 h0 with h | h
      · exact h
      · exact absurd h hl.ne'
    exact ⟨(sign_mul_cancel hcut hσ).symm, false, false, by simp [pieceMate, G.side_port],
      hx0', hy0⟩
  · obtain ⟨rfl, hθy⟩ := h
    have hy0 : y = pieceLen k lam L π G (Sum.inr r) :=
      (hθ r).eq_len_of_ge (hcut.lam_pos _) hy.2 (by rw [hθy]; linarith)
    have hx0' : x = 0 := by
      have h9 : θ r y = 9 / 4 := by
        rw [hy0]
        exact (hθ r).apply_len (hcut.lam_pos _)
      have h0 : x / lam (G.port r true) = 0 := by linarith
      rcases div_eq_zero_iff.1 h0 with h | h
      · exact h
      · exact absurd h hl.ne'
    exact ⟨(sign_mul_cancel hcut hσ).symm, false, true, by simp [pieceMate, G.side_port],
      hx0', hy0⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- Two points of turning pieces coincide only if they are equal. -/
theorem inj_turn_turn (hφ : IsImmersedBall (I.prod 𝓘(ℝ, ℝ)) φ)
    (hcut : IsRibbonCut c a φ (fun _ => e₀) k τ ε lam L π)
    (hθ : ∀ r, IsSpeedChange (lam (G.port r false)) (lam (G.port r true)) (θ r))
    (r r' : Fin 2) {x y t t' : ℝ} (hx : x ∈ Icc 0 (pieceLen k lam L π G (Sum.inr r)))
    (hy : y ∈ Icc 0 (pieceLen k lam L π G (Sum.inr r'))) (ht : t ∈ Icc (-1 : ℝ) 1)
    (ht' : t' ∈ Icc (-1 : ℝ) 1)
    (heq : pieceMap c a φ e₀ k τ ε G θ (Sum.inr r) (x, t) =
      pieceMap c a φ e₀ k τ ε G θ (Sum.inr r') (y, t')) : t = t' ∧ r = r' ∧ x = y := by
  have h1 := turn_mem_ball hcut hθ r hx ht
  have h2 := turn_mem_ball hcut hθ r' hy ht'
  have h3 := hφ.injOn h1 h2 heq
  by_cases hr : r = r'
  · subst hr
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (G.injective r h3)
    exact ⟨sign_mul_cancel hcut e2, rfl, (hθ r).strictMono.injective e1⟩
  · exfalso
    fin_cases r <;> fin_cases r'
    · exact hr rfl
    · exact G.ne _ _ _ _ (sign_mul_mem hcut ht) (sign_mul_mem hcut ht') h3
    · exact G.ne _ _ _ _ (sign_mul_mem hcut ht') (sign_mul_mem hcut ht) h3.symm
    · exact hr rfl

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- Two points of the pieces coincide only at mated ends. -/
theorem pieceMap_inj (hp : IsTangleParam I X c a)
    (hφ : IsImmersedBall (I.prod 𝓘(ℝ, ℝ)) φ)
    (hcut : IsRibbonCut c a φ (fun _ => e₀) k τ ε lam L π)
    (hθ : ∀ r, IsSpeedChange (lam (G.port r false)) (lam (G.port r true)) (θ r))
    (p q : OldPiece k ⊕ Fin 2) (x y t t' : ℝ) (hx : x ∈ Icc 0 (pieceLen k lam L π G p))
    (hy : y ∈ Icc 0 (pieceLen k lam L π G q)) (ht : t ∈ Icc (-1 : ℝ) 1)
    (ht' : t' ∈ Icc (-1 : ℝ) 1)
    (heq : pieceMap c a φ e₀ k τ ε G θ p (x, t) = pieceMap c a φ e₀ k τ ε G θ q (y, t')) :
    t = t' ∧ ((p = q ∧ x = y) ∨
      ∃ β γ, pieceMate k π G (p, β) = some (q, γ) ∧
        x = endPos (pieceLen k lam L π G) (p, β) ∧ y = endPos (pieceLen k lam L π G) (q, γ)) := by
  rcases p with o₁ | r <;> rcases q with o₂ | r'
  · exact inj_old_old hp hcut o₁ o₂ hx hy ht ht' heq
  · obtain ⟨h1, h2⟩ := inj_old_turn hφ hcut hθ o₁ r' hx hy ht ht' heq
    exact ⟨h1, Or.inr h2⟩
  · obtain ⟨h1, β, γ, hm, hyβ, hxγ⟩ := inj_old_turn hφ hcut hθ o₂ r hy hx ht' ht heq.symm
    exact ⟨h1.symm, Or.inr ⟨γ, β, pieceMate_symm hcut G _ _ hm, hxγ, hyβ⟩⟩
  · obtain ⟨h1, rfl, h2⟩ := inj_turn_turn hφ hcut hθ r r' hx hy ht ht' heq
    exact ⟨h1, Or.inl ⟨rfl, h2⟩⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- The boundary points of the pieces are the points of the ends without a mate. -/
theorem pieceMap_mem_boundary_iff (hp : IsTangleParam I X c a)
    (hφ : IsImmersedBall (I.prod 𝓘(ℝ, ℝ)) φ)
    (hcut : IsRibbonCut c a φ (fun _ => e₀) k τ ε lam L π) (p : OldPiece k ⊕ Fin 2) (x : ℝ)
    (hx : x ∈ Icc 0 (pieceLen k lam L π G p)) (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) :
    pieceMap c a φ e₀ k τ ε G θ p (x, t) ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) ↔
      ∃ β, pieceMate k π G (p, β) = none ∧ x = endPos (pieceLen k lam L π G) (p, β) := by
  rcases p with (y | d) | r
  · have h1 := hp.1.elim_mem_boundary_iff (s := 0 + 1 * x)
      (old_mem_coreDom hcut (Sum.inl y) hx) ht
    refine h1.trans ?_
    constructor
    · rintro ⟨j, hj, h01⟩
      have hj' : y.1 = Sum.inr j := hj
      rcases h01 with h | h
      · exact ⟨false, by simp [pieceMate, hj'], by change x = 0; linarith⟩
      · exact ⟨true, by simp [pieceMate, hj'], by change x = 1; linarith⟩
    · rintro ⟨β, hm, hxβ⟩
      have hnl : y.1.isRight := by
        by_contra hl
        have hl' : y.1.isLeft := by simpa using hl
        simp [pieceMate, hl'] at hm
      obtain ⟨j, hj⟩ := Sum.isRight_iff.1 hnl
      refine ⟨j, hj, ?_⟩
      cases β with
      | false =>
        left
        change x = 0 at hxβ
        linarith
      | true =>
        right
        change x = 1 at hxβ
        linarith
  · have hx' : x ∈ Icc 0 (stripLen lam L π d) := hx
    have hxL : x ∈ Icc 0 (L d) := ⟨hx'.1, hx'.2.trans (stripLen_le hcut d)⟩
    have h1 := hp.1.elim_mem_boundary_iff (s := τ d + ε d * x)
      (old_mem_coreDom hcut (Sum.inr d) hx) ht
    refine h1.trans ?_
    constructor
    · rintro ⟨j, hj, h01⟩
      have hxe : x = L d := eq_len_of_arc_end hcut hj hxL h01
      have hπ : π d = none := eq_none_of_arc_end hcut hj (by rw [← hxe]; exact h01)
      refine ⟨true, by simp [pieceMate, hπ], ?_⟩
      change x = stripLen lam L π d
      rw [stripLen_of_none hπ, hxe]
    · rintro ⟨β, hm, hxβ⟩
      cases β with
      | false => simp [pieceMate] at hm
      | true =>
        have hπ : π d = none := by simpa [pieceMate] using hm
        obtain ⟨j, hj, h01⟩ := hcut.terminal d hπ
        refine ⟨j, hj, ?_⟩
        have hxe : x = L d := by
          change x = stripLen lam L π d at hxβ
          rw [hxβ, stripLen_of_none hπ]
        rw [hxe]
        exact h01
  · constructor
    · intro hb
      exact absurd hb (hφ.notMem_boundary _)
    · rintro ⟨β, hm, -⟩
      simp [pieceMate] at hm

/-- Off the boundary the pieces extend smoothly beyond their long edges. -/
theorem pieceMap_exists_extension (hp : IsTangleParam I X c a)
    (hφ : IsImmersedBall (I.prod 𝓘(ℝ, ℝ)) φ)
    (hcut : IsRibbonCut c a φ (fun _ => e₀) k τ ε lam L π)
    (hθ : ∀ r, IsSpeedChange (lam (G.port r false)) (lam (G.port r true)) (θ r))
    (p : OldPiece k ⊕ Fin 2) (x : ℝ) (hx : x ∈ Icc 0 (pieceLen k lam L π G p)) (t : ℝ)
    (ht : t ∈ Icc (-1 : ℝ) 1)
    (hb : pieceMap c a φ e₀ k τ ε G θ p (x, t) ∉ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ)) :
    ∃ O ∈ 𝓝 ((x, t) : ℝ × ℝ), ∃ R' : ℝ × ℝ → S × ℝ,
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ R' O ∧
        ∀ q ∈ O, |q.2| ≤ 1 → pieceMap c a φ e₀ k τ ε G θ p q = R' q := by
  rcases p with o₁ | r
  · have hs := old_mem_coreDom hcut o₁ hx
    have h0 : oldDir k ε o₁ ≠ 0 := fun h0 => by
      have := abs_oldDir hcut o₁
      rw [h0, abs_zero] at this
      exact zero_ne_one this
    have hnb := mt (hp.1.elim_mem_boundary_iff hs ht).2 hb
    have hint : oldStart k τ o₁ + oldDir k ε o₁ * x ∈
        interior (coreDom (n := n) (m := m) (oldBand k o₁)) := by
      generalize oldStart k τ o₁ + oldDir k ε o₁ * x = s at hs hnb ⊢
      generalize oldBand k o₁ = kk at hs hnb ⊢
      rcases kk with i | j
      · simp
      · rw [coreDom_inr] at hs
        rw [coreDom_inr, interior_Icc]
        exact ⟨lt_of_le_of_ne hs.1 fun h => hnb ⟨j, rfl, Or.inl h.symm⟩,
          lt_of_le_of_ne hs.2 fun h => hnb ⟨j, rfl, Or.inr h⟩⟩
    exact hp.1.exists_extension_window (oldBand k o₁) (oldStart k τ o₁) h0 hint ht
  · exact ⟨univ, Filter.univ_mem, pieceMap c a φ e₀ k τ ε G θ (Sum.inr r),
      (contMDiff_turn (e₀ := e₀) hφ hθ r).contMDiffOn, fun q _ _ => rfl⟩

/-- **The pieces of a smoothing form a system of pieces.** -/
theorem isPieceSystem_pieceMap (hp : IsTangleParam I X c a)
    (hφ : IsImmersedBall (I.prod 𝓘(ℝ, ℝ)) φ)
    (hcut : IsRibbonCut c a φ (fun _ => e₀) k τ ε lam L π)
    (hθ : ∀ r, IsSpeedChange (lam (G.port r false)) (lam (G.port r true)) (θ r))
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hρ : ∀ d, ρ ≤ 3 * lam d / 4) :
    IsPieceSystem (I.prod 𝓘(ℝ, ℝ)) (pieceMap c a φ e₀ k τ ε G θ) (pieceLen k lam L π G)
      (pieceMate k π G) ρ where
  rho_pos := hρ0
  rho_lt := lt_pieceLen hcut hρ1 hρ
  mate_ne := pieceMate_ne hcut G
  mate_symm := pieceMate_symm hcut G
  contMDiffOn := contMDiffOn_pieceMap hp hφ hcut hθ
  contMDiffOn_endChart := fun e₁ e₂ hm =>
    contMDiffOn_endChart hp hφ hcut hθ hρ e₁ (by rw [hm]; exact Option.some_ne_none _)
  join := pieceMap_join hp hcut hθ hρ
  injective_mfderivWithin := injective_mfderivWithin_pieceMap hp hφ hcut hθ
  inj := pieceMap_inj hp hφ hcut hθ
  mem_boundary_iff := pieceMap_mem_boundary_iff hp hφ hcut
  exists_extension := pieceMap_exists_extension hp hφ hcut hθ

/-! ### The pieces sweep out the smoothed picture -/

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] in
/-- Every point outside the ball of the cores of the tangle is a point of the core of an old
piece. -/
theorem exists_old_sameParam {e : Fin 4 → ℝ} (hcut : IsRibbonCut c a φ e k τ ε lam L π)
    {x : Fin n ⊕ Fin m} {s : ℝ} (hs : s ∈ coreDom (n := n) (m := m) x)
    (hout : core c a x s ∉ φ '' standardBall) :
    ∃ (o₁ : OldPiece k) (ξ : ℝ), ξ ∈ Icc 0 (oldLen k lam L π o₁) ∧
      SameParam x (oldBand k o₁) s (oldStart k τ o₁ + oldDir k ε o₁ * ξ) := by
  by_cases h : ∃ d, k d = x
  · obtain ⟨d, ξ, hξ, hS⟩ := hcut.cover x s hs h hout
    by_cases hle : ξ ≤ stripLen lam L π d
    · exact ⟨Sum.inr d, ξ, ⟨hξ.1, hle⟩, hS⟩
    · have hlt : stripLen lam L π d < ξ := not_le.1 hle
      obtain ⟨d', hπ⟩ : ∃ d', π d = some d' := by
        cases hπ : π d with
        | none =>
          rw [stripLen_of_none hπ] at hlt
          exact absurd hξ.2 (not_le.2 hlt)
        | some d' => exact ⟨d', rfl⟩
      obtain ⟨-, -, hk, hε, -, -, hS'⟩ := hcut.returns d d' hπ
      have hadd := stripLen_add hcut hπ
      have hle' : L d - ξ ≤ stripLen lam L π d' := by linarith
      refine ⟨Sum.inr d', L d - ξ, ⟨by linarith [hξ.2], hle'⟩, ?_⟩
      have h2 := hS'.add_right (-(ε d) * (L d - ξ))
      have h3 : τ d + ε d * L d + -(ε d) * (L d - ξ) = τ d + ε d * ξ := by ring
      rw [h3] at h2
      simp only [oldBand_inr, oldStart_inr, oldDir_inr]
      rw [hk, hε]
      exact hS.trans h2.symm
  · obtain ⟨s₀, hs₀, hS⟩ := exists_mem_Icc_sameParam x hs
    exact ⟨Sum.inl ⟨x, fun d hd => h ⟨d, hd⟩⟩, s₀, hs₀, by simpa using hS⟩

/-- The points of the two turning ribbons of a smoothing. -/
theorem mem_ribbon_union_iff (G : PortPairing) (P : EuclideanSpace ℝ (Fin 3)) :
    P ∈ G.ribbon 0 '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) ∪
        G.ribbon 1 '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) ↔
      ∃ r : Fin 2, ∃ q ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1,
        G.ribbon r q = P := by
  constructor
  · rintro (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
    · exact ⟨0, q, hq, rfl⟩
    · exact ⟨1, q, hq, rfl⟩
  · rintro ⟨r, q, hq, rfl⟩
    fin_cases r
    · exact Or.inl ⟨q, hq, rfl⟩
    · exact Or.inr ⟨q, hq, rfl⟩

/-- The outer part of the standing ribbon along a half-axis lies on a turning ribbon of the
smoothing. -/
theorem exists_ribbon_eq_portRibbon (G : PortPairing) (d : Fin 4) {r' σ : ℝ}
    (hr : r' ∈ Icc (3 / 2 : ℝ) 3)
    (hσ : σ ∈ Icc (-1 : ℝ) 1) :
    ∃ r : Fin 2, ∃ q ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1,
      G.ribbon r q = portRibbon d (r', σ) := by
  obtain ⟨r, β, rfl⟩ : ∃ r β, G.port r β = d := ⟨_, _, G.port_side d⟩
  cases β with
  | false =>
    refine ⟨r, (-r', σ), ⟨⟨by linarith [hr.2], by linarith [hr.1]⟩, hσ⟩, ?_⟩
    rw [G.of_le r _ σ (by linarith [hr.1]), neg_neg]
  | true =>
    exact ⟨r, (r', σ), ⟨⟨by linarith [hr.1], hr.2⟩, hσ⟩, G.of_ge r _ σ hr.1⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] in
/-- The points of the pieces are points of the smoothed picture. -/
theorem pieceMap_mem (hcut : IsRibbonCut c a φ (fun _ => e₀) k τ ε lam L π)
    (hθ : ∀ r, IsSpeedChange (lam (G.port r false)) (lam (G.port r true)) (θ r))
    (p : OldPiece k ⊕ Fin 2) {x t : ℝ} (hx : x ∈ Icc 0 (pieceLen k lam L π G p))
    (ht : t ∈ Icc (-1 : ℝ) 1) :
    pieceMap c a φ e₀ k τ ε G θ p (x, t) ∈ bandSystemSet c a \ φ '' standardBall ∪
      φ '' (G.ribbon 0 '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) ∪
        G.ribbon 1 '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)) := by
  rcases p with o₁ | r
  · by_cases hb : pieceMap c a φ e₀ k τ ε G θ (Sum.inl o₁) (x, t) ∈ φ '' standardBall
    · right
      obtain ⟨d, rfl, hxd⟩ := (old_mem_ball_iff hcut o₁ hx ht).1 hb
      have hl := hcut.lam_pos d
      have hx0 : 0 ≤ x / lam d := div_nonneg hx.1 hl.le
      have hx1 : x / lam d ≤ 3 / 4 := by
        rw [div_le_iff₀ hl]
        linarith
      rw [strip_start hcut d (by rw [abs_of_nonneg hx.1]; exact hxd) (abs_le.2 ht)]
      obtain ⟨r, q, hq, hqe⟩ := exists_ribbon_eq_portRibbon G d
        (r' := 9 / 4 + x / lam d) ⟨by linarith, by linarith⟩ (sign_mul_mem hcut ht)
      rw [← hqe]
      exact mem_image_of_mem φ ((mem_ribbon_union_iff G _).2 ⟨r, q, hq, rfl⟩)
    · left
      exact ⟨elim_mem_bandSystemSet (old_mem_coreDom hcut o₁ hx) ht, hb⟩
  · right
    have h := (hθ r).mem_Icc (hcut.lam_pos _) (hcut.lam_pos _) hx
    exact mem_image_of_mem φ ((mem_ribbon_union_iff G _).2 ⟨r, (θ r x, e₀ * t),
      ⟨⟨by linarith [h.1], by linarith [h.2]⟩, sign_mul_mem hcut ht⟩, rfl⟩)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- The points of the bands of the tangle outside the ball are points of the old pieces. -/
theorem exists_pieceMap_eq_of_notMem (hp : IsTangleParam I X c a)
    (hcut : IsRibbonCut c a φ (fun _ => e₀) k τ ε lam L π) {P : S × ℝ}
    (hP : P ∈ bandSystemSet c a) (hb : P ∉ φ '' standardBall) :
    ∃ o₁ : OldPiece k, ∃ q ∈ Icc 0 (oldLen k lam L π o₁) ×ˢ Icc (-1 : ℝ) 1,
      pieceMap c a φ e₀ k τ ε G θ (Sum.inl o₁) q = P := by
  obtain ⟨x, s, t, hs, ht, rfl⟩ : ∃ (x : Fin n ⊕ Fin m) (s t : ℝ),
      s ∈ coreDom (n := n) (m := m) x ∧ t ∈ Icc (-1 : ℝ) 1 ∧ Sum.elim c a x (s, t) = P := by
    rcases hP with ⟨i, s, t, ht, rfl⟩ | hP
    · exact ⟨Sum.inl i, s, t, mem_univ _, abs_le.1 ht, rfl⟩
    · obtain ⟨j, ⟨s, t⟩, hq, rfl⟩ := mem_iUnion.1 hP
      exact ⟨Sum.inr j, s, t, hq.1, hq.2, rfl⟩
  have hcore : core c a x s ∉ φ '' standardBall := fun h =>
    hb ((hcut.mem_ball_iff_core x s hs t ht).2 h)
  obtain ⟨o₁, ξ, hξ, hS⟩ := exists_old_sameParam hcut hs hcore
  exact ⟨o₁, (ξ, t), ⟨hξ, ht⟩,
    ((hp.1.elim_eq_iff hs (old_mem_coreDom hcut o₁ hξ) ht ht).2 ⟨hS, rfl⟩).symm⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] in
/-- The points of the turning ribbons of the smoothing are points of the pieces. -/
theorem exists_pieceMap_eq_ribbon (hcut : IsRibbonCut c a φ (fun _ => e₀) k τ ε lam L π)
    (hθ : ∀ r, IsSpeedChange (lam (G.port r false)) (lam (G.port r true)) (θ r))
    (r : Fin 2) {θ' σ : ℝ} (hθ' : θ' ∈ Icc (-3 : ℝ) 3) (hσ : σ ∈ Icc (-1 : ℝ) 1) :
    ∃ p, ∃ q ∈ Icc 0 (pieceLen k lam L π G p) ×ˢ Icc (-1 : ℝ) 1,
      pieceMap c a φ e₀ k τ ε G θ p q =
        φ (G.ribbon r (θ', σ)) := by
  have he : e₀ * (e₀ * σ) = σ := by
    have h1 : e₀ * e₀ = 1 := by
      rw [← abs_mul_abs_self, abs_sign hcut, one_mul]
    rw [← mul_assoc, h1, one_mul]
  have ht : e₀ * σ ∈ Icc (-1 : ℝ) 1 := sign_mul_mem hcut hσ
  rcases le_or_gt θ' (-(9 / 4)) with h1 | h1
  · have hl := hcut.lam_pos (G.port r false)
    have hξ0 : 0 ≤ (-θ' - 9 / 4) * lam (G.port r false) := mul_nonneg (by linarith) hl.le
    have hξ1 : (-θ' - 9 / 4) * lam (G.port r false) ≤ 3 * lam (G.port r false) / 4 := by
      nlinarith [hθ'.1]
    refine ⟨Sum.inl (Sum.inr (G.port r false)),
      ((-θ' - 9 / 4) * lam (G.port r false), e₀ * σ),
      ⟨⟨hξ0, hξ1.trans (stripLen_gt hcut _).le⟩, ht⟩, ?_⟩
    rw [strip_start hcut _ (by rw [abs_of_nonneg hξ0]; exact hξ1) (abs_le.2 ht), he,
      G.of_le r _ σ (by linarith), mul_div_cancel_right₀ _ hl.ne']
    congr 3
    ring
  · rcases le_or_gt θ' (9 / 4) with h2 | h2
    · obtain ⟨x, hx, hxe⟩ := (hθ r).exists_eq (hcut.lam_pos _) (hcut.lam_pos _) (y := θ')
        ⟨h1.le, h2⟩
      refine ⟨Sum.inr r, (x, e₀ * σ), ⟨hx, ht⟩, ?_⟩
      change φ (G.ribbon r (θ r x, e₀ * (e₀ * σ))) = _
      rw [hxe, he]
    · have hl := hcut.lam_pos (G.port r true)
      have hξ0 : 0 ≤ (θ' - 9 / 4) * lam (G.port r true) := mul_nonneg (by linarith) hl.le
      have hξ1 : (θ' - 9 / 4) * lam (G.port r true) ≤ 3 * lam (G.port r true) / 4 := by
        nlinarith [hθ'.2]
      refine ⟨Sum.inl (Sum.inr (G.port r true)),
        ((θ' - 9 / 4) * lam (G.port r true), e₀ * σ),
        ⟨⟨hξ0, hξ1.trans (stripLen_gt hcut _).le⟩, ht⟩, ?_⟩
      rw [strip_start hcut _ (by rw [abs_of_nonneg hξ0]; exact hξ1) (abs_le.2 ht), he,
        G.of_ge r _ σ (by linarith), mul_div_cancel_right₀ _ hl.ne']
      congr 3
      ring

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- **The pieces of a smoothing sweep out the smoothed picture.** -/
theorem iUnion_pieceMap (hp : IsTangleParam I X c a)
    (hcut : IsRibbonCut c a φ (fun _ => e₀) k τ ε lam L π)
    (hθ : ∀ r, IsSpeedChange (lam (G.port r false)) (lam (G.port r true)) (θ r)) :
    ⋃ p, pieceMap c a φ e₀ k τ ε G θ p '' (Icc 0 (pieceLen k lam L π G p) ×ˢ Icc (-1) 1) =
      bandSystemSet c a \ φ '' standardBall ∪
        φ '' (G.ribbon 0 '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) ∪
          G.ribbon 1 '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)) := by
  apply Subset.antisymm
  · intro P hP
    obtain ⟨p, ⟨x, t⟩, hq, rfl⟩ := mem_iUnion.1 hP
    exact pieceMap_mem hcut hθ p hq.1 hq.2
  · rintro P (⟨hP, hb⟩ | ⟨P', hP', rfl⟩)
    · obtain ⟨o₁, q, hq, rfl⟩ := exists_pieceMap_eq_of_notMem (G := G) (θ := θ) hp hcut hP hb
      exact mem_iUnion.2 ⟨Sum.inl o₁, q, hq, rfl⟩
    · obtain ⟨r, ⟨θ', σ⟩, hq, rfl⟩ := (mem_ribbon_union_iff G P').1 hP'
      obtain ⟨p, q, hq', he⟩ := exists_pieceMap_eq_ribbon (L := L) (π := π) hcut hθ r
        hq.1 hq.2
      exact mem_iUnion.2 ⟨p, q, hq', he⟩

/-- **The pieces of a smoothing are the pieces of a surgery.** -/
theorem isSurgeryPieces_pieceMap (hp : IsTangleParam I X c a)
    (hφ : IsImmersedBall (I.prod 𝓘(ℝ, ℝ)) φ)
    (hcut : IsRibbonCut c a φ (fun _ => e₀) k τ ε lam L π)
    (hθ : ∀ r, IsSpeedChange (lam (G.port r false)) (lam (G.port r true)) (θ r))
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hρ : ∀ d, ρ ≤ 3 * lam d / 4) :
    IsSurgeryPieces I c a (φ '' standardBall)
      (bandSystemSet c a \ φ '' standardBall ∪
        φ '' (G.ribbon 0 '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) ∪
          G.ribbon 1 '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)))
      (pieceMap c a φ e₀ k τ ε G θ) (pieceLen k lam L π G) (pieceMate k π G) ρ where
  isPieceSystem := isPieceSystem_pieceMap hp hφ hcut hθ hρ0 hρ1 hρ
  iUnion_image := iUnion_pieceMap hp hcut hθ
  old_or_mem := by
    rintro (o₁ | r)
    · exact Or.inl ⟨oldBand k o₁, oldStart k τ o₁, oldDir k ε o₁, abs_oldDir hcut o₁,
        fun x hx => old_mem_coreDom hcut o₁ hx, fun x t => rfl⟩
    · exact Or.inr fun x hx t ht => mem_image_of_mem φ (turn_mem_ball hcut hθ r hx ht)
  cover := by
    intro x s hs hout
    obtain ⟨o₁, ξ, hξ, hS⟩ := exists_old_sameParam hcut hs hout
    have h1 : oldDir k ε o₁ * oldDir k ε o₁ = 1 := by
      rw [← abs_mul_abs_self, abs_oldDir hcut o₁, one_mul]
    have h0 : oldDir k ε o₁ ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at h1
      exact zero_ne_one h1
    refine ⟨Sum.inl o₁, ξ, hξ, oldDir k ε o₁, h0, Filter.Eventually.of_forall fun s₁ t _ => ?_⟩
    have h2 := elim_add_eq_of_sameParam (a := a) hp.1.1.2.1 hS (s₁ - s) t
    have h3 : s + (s₁ - s) = s₁ := by ring
    have h4 : oldStart k τ o₁ + oldDir k ε o₁ * (ξ + oldDir k ε o₁ * (s₁ - s)) =
        oldStart k τ o₁ + oldDir k ε o₁ * ξ + (s₁ - s) := by
      have h5 : oldDir k ε o₁ * (ξ + oldDir k ε o₁ * (s₁ - s)) =
          oldDir k ε o₁ * ξ + oldDir k ε o₁ * oldDir k ε o₁ * (s₁ - s) := by ring
      rw [h5, h1]
      ring
    rw [h3] at h2
    change Sum.elim c a (oldBand k o₁)
      (oldStart k τ o₁ + oldDir k ε o₁ * (ξ + oldDir k ε o₁ * (s₁ - s)), t) = _
    rw [h4, h2]
  free_end := by
    rintro ⟨(y | d) | r, β⟩ hm
    · have hnl : y.1.isRight := by
        by_contra hl
        have hl' : y.1.isLeft := by simpa using hl
        simp [pieceMate, hl'] at hm
      obtain ⟨j, hj⟩ := Sum.isRight_iff.1 hnl
      refine ⟨j, β, fun t _ => ?_⟩
      have h1 : endPos (pieceLen k lam L π G) (Sum.inl (Sum.inl y), β) = if β then 1 else 0 := rfl
      change Sum.elim c a y.1
        (0 + 1 * endPos (pieceLen k lam L π G) (Sum.inl (Sum.inl y), β), t) = _
      rw [h1, hj, zero_add, one_mul]
      rfl
    · cases β with
      | false => simp [pieceMate] at hm
      | true =>
        have hπ : π d = none := by simpa [pieceMate] using hm
        obtain ⟨j, hj, h01⟩ := hcut.terminal d hπ
        have hlen : endPos (pieceLen k lam L π G) (Sum.inl (Sum.inr d), true) = L d := by
          change stripLen lam L π d = L d
          exact stripLen_of_none hπ
        rcases h01 with h | h
        · refine ⟨j, false, fun t _ => ?_⟩
          change Sum.elim c a (k d)
            (τ d + ε d * endPos (pieceLen k lam L π G) (Sum.inl (Sum.inr d), true), t) = _
          rw [hlen, h, hj]
          rfl
        · refine ⟨j, true, fun t _ => ?_⟩
          change Sum.elim c a (k d)
            (τ d + ε d * endPos (pieceLen k lam L π G) (Sum.inl (Sum.inr d), true), t) = _
          rw [hlen, h, hj]
          rfl
    · simp [pieceMate] at hm
  end_free := by
    intro j η
    have hs : (if η then (1 : ℝ) else 0) ∈ coreDom (n := n) (m := m) (Sum.inr j) := by
      rw [coreDom_inr]
      cases η <;> simp
    have h01 : (if η then (1 : ℝ) else 0) = 0 ∨ (if η then (1 : ℝ) else 0) = 1 := by
      cases η <;> simp
    by_cases h : ∃ d, k d = Sum.inr j
    · have hout : core c a (Sum.inr j) (if η then 1 else 0) ∉ φ '' standardBall := by
        rintro ⟨q, -, hq⟩
        have hbd : Sum.elim c a (Sum.inr j) (if η then 1 else 0, 0) ∈
            (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) :=
          (hp.1.elim_mem_boundary_iff hs ⟨by norm_num, by norm_num⟩).2 ⟨j, rfl, h01⟩
        have hq' : φ q = Sum.elim c a (Sum.inr j) (if η then 1 else 0, 0) := hq
        rw [← hq'] at hbd
        exact hφ.notMem_boundary q hbd
      obtain ⟨d, ξ, hξ, hk, hs' | ⟨hl, -⟩⟩ := hcut.cover (Sum.inr j) _ hs h hout
      · have h01' : τ d + ε d * ξ = 0 ∨ τ d + ε d * ξ = 1 := by
          rw [← hs']
          exact h01
        have hξe : ξ = L d := eq_len_of_arc_end hcut hk.symm hξ h01'
        have hπ : π d = none := eq_none_of_arc_end hcut hk.symm (by rw [← hξe]; exact h01')
        refine ⟨(Sum.inl (Sum.inr d), true), by simp [pieceMate, hπ], fun t _ => ?_⟩
        have hlen : endPos (pieceLen k lam L π G) (Sum.inl (Sum.inr d), true) = L d := by
          change stripLen lam L π d = L d
          exact stripLen_of_none hπ
        change Sum.elim c a (k d)
          (τ d + ε d * endPos (pieceLen k lam L π G) (Sum.inl (Sum.inr d), true), t) = _
        rw [hlen, ← hξe, ← hs', ← hk]
        rfl
      · exact absurd hl (by simp)
    · refine ⟨(Sum.inl (Sum.inl ⟨Sum.inr j, fun d hd => h ⟨d, hd⟩⟩), η), by simp [pieceMate],
        fun t _ => ?_⟩
      change Sum.elim c a (Sum.inr j) (0 + 1 * (if η then 1 else 0), t) = _
      rw [zero_add, one_mul]
      rfl

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] in
/-- The transversals of the pieces through the ball are the standing segments of the chart, run
through with the transverse sign of the ribbons. -/
theorem pieceMap_transversal (hcut : IsRibbonCut c a φ (fun _ => e₀) k τ ε lam L π)
    {d₀ : Fin 4} (hG : G = PortPairing.turn d₀)
    (hθ : ∀ r, IsSpeedChange (lam (G.port r false)) (lam (G.port r true)) (θ r))
    (p : OldPiece k ⊕ Fin 2) {y : ℝ} (hy : y ∈ Icc 0 (pieceLen k lam L π G p))
    (hb : pieceMap c a φ e₀ k τ ε G θ p (y, 0) ∈ φ '' standardBall) :
    ∃ q ∈ standardBall, q 2 = 0 ∧
      ∀ t ∈ Icc (-1 : ℝ) 1, pieceMap c a φ e₀ k τ ε G θ p (y, t) = φ !₂[q 0, q 1, e₀ * t / 4] := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  rcases p with o₁ | r
  · obtain ⟨d, rfl, hyd⟩ := (old_mem_ball_iff hcut o₁ hy h0).1 hb
    have hl := hcut.lam_pos d
    have hy0 : 0 ≤ y / lam d := div_nonneg hy.1 hl.le
    have hy1 : y / lam d ≤ 3 / 4 := by
      rw [div_le_iff₀ hl]
      linarith
    refine ⟨portRibbon d (9 / 4 + y / lam d, 0),
      (portRibbon_mem_standardBall_iff d (by linarith) h0).2 (by linarith),
      by simp [portRibbon], fun t ht => ?_⟩
    rw [strip_start hcut d (by rw [abs_of_nonneg hy.1]; exact hyd) (abs_le.2 ht)]
    simp [portRibbon]
  · refine ⟨G.ribbon r (θ r y, 0), ?_,
      by simp [hG, turnRibbon], fun t ht => ?_⟩
    · have h1 := turn_mem_ball hcut hθ r hy h0
      rwa [mul_zero] at h1
    · change φ (G.ribbon r (θ r y, e₀ * t)) = _
      simp [hG, turnRibbon]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] in
/-- There are changes of speed for the two ribbons of a pairing. -/
theorem exists_isSpeedChange (hcut : IsRibbonCut c a φ (fun _ => e₀) k τ ε lam L π)
    (G : PortPairing) : ∃ θ : Fin 2 → ℝ → ℝ,
      ∀ r, IsSpeedChange (lam (G.port r false)) (lam (G.port r true)) (θ r) := by
  have h : ∀ r : Fin 2, ∃ θ : ℝ → ℝ,
      IsSpeedChange (lam (G.port r false)) (lam (G.port r true)) θ := fun r => by
    obtain ⟨θ, h1, h2, h3, h4⟩ := KauffmanSphere.exists_speedChange
      (hcut.lam_pos (G.port r false)) (hcut.lam_pos (G.port r true))
    exact ⟨θ, ⟨h1, h2, h3, h4⟩⟩
  exact ⟨fun r => (h r).choose, fun r => (h r).choose_spec⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] in
/-- A cut has a margin. -/
theorem exists_margin (hcut : IsRibbonCut c a φ (fun _ => e₀) k τ ε lam L π) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ d, ρ ≤ 3 * lam d / 4 := by
  have hpos : ∀ d : Fin 4, 0 < 3 * lam d / 4 := fun d => by linarith [hcut.lam_pos d]
  refine ⟨min (1 / 2) (Finset.univ.inf' Finset.univ_nonempty fun d => 3 * lam d / 4),
    lt_min (by norm_num) ((Finset.lt_inf'_iff _).2 fun d _ => hpos d),
    (min_le_left _ _).trans_lt (by norm_num),
    fun d => (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ d))⟩

end Pieces

end SmoothingPieces

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : Set S} {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
  {φ : EuclideanSpace ℝ (Fin 3) → S × ℝ}

open SmoothingPieces in
/-- **The pieces of a smoothing.**  Let the bands of a tangle be cut at a crossing, with the same
transverse sign on both ribbons.  For each of the two smoothings (`d₀ = 2`: the `A`-smoothing,
`d₀ = 3`: the `B`-smoothing) the bands which miss the ball, the strips of the cut (one of each
pair of mutually reverse strips) and the two turning ribbons of the smoothing, run through at
the speeds of the strips near their ends (`Skein.KauffmanSphere.exists_speedChange`), form the
pieces of a surgery which sweeps out the smoothed picture.  The transversals of the pieces
through the ball are the standing segments of the chart, run through with the transverse sign of
the ribbons. -/
theorem IsRibbonCut.exists_isSurgeryPieces
    (hp : IsTangleParam I X c a) (hφ : IsImmersedBall (I.prod 𝓘(ℝ, ℝ)) φ) {e₀ : ℝ}
    {k : Fin 4 → Fin n ⊕ Fin m} {τ ε lam L : Fin 4 → ℝ} {π : Fin 4 → Option (Fin 4)}
    (hcut : IsRibbonCut c a φ (fun _ => e₀) k τ ε lam L π)
    (d₀ : Fin 4) :
    ∃ (P : Type) (_ : Fintype P) (R : P → ℝ × ℝ → S × ℝ) (ℓ : P → ℝ)
      (mate : P × Bool → Option (P × Bool)) (ρ : ℝ),
      IsSurgeryPieces I c a (φ '' standardBall)
        (bandSystemSet c a \ φ '' standardBall ∪
          φ '' (turnRibbon d₀ (d₀ + 3) '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) ∪
            turnRibbon (d₀ + 1) (d₀ + 2) '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)))
        R ℓ mate ρ ∧
      ∀ p, ∀ y ∈ Icc 0 (ℓ p), R p (y, 0) ∈ φ '' standardBall →
        ∃ q ∈ standardBall, q 2 = 0 ∧
          ∀ t ∈ Icc (-1 : ℝ) 1, R p (y, t) = φ !₂[q 0, q 1, e₀ * t / 4] := by
  obtain ⟨θ, hθ⟩ := exists_isSpeedChange hcut (PortPairing.turn d₀)
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := exists_margin hcut
  exact ⟨OldPiece k ⊕ Fin 2, Fintype.ofFinite _,
    pieceMap c a φ e₀ k τ ε (PortPairing.turn d₀) θ,
    pieceLen k lam L π (PortPairing.turn d₀), pieceMate k π (PortPairing.turn d₀), ρ,
    isSurgeryPieces_pieceMap hp hφ hcut hθ hρ0 hρ1 hρ,
    fun p y hy hb => pieceMap_transversal hcut rfl hθ p hy hb⟩

end RibbonSurgery

end Skein
