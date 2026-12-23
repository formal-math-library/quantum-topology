/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Cut.CrossingFamily
import Canon.Lemmas.Skein.Cut.Segments
import Canon.Lemmas.Skein.TangleEnds

/-!
# Dividing a family of tangles at the wall

A tangle which crosses the wall `W × ℝ` vertically and transversally is divided by the wall into
pieces (`Skein.IsCutBandSystem`).  When the tangle moves in a smooth family, its crossings with
the wall move smoothly (`Skein.exists_crossingParams`), and near every time the pieces form a
smooth family with the same combinatorics: the same closed bands stay off the wall, every other
band is divided into the same number of pieces, and the ends of the pieces are glued to each
other in the same way at all times.

## Main definitions

* `Skein.arcDivision`, `Skein.loopDivision`: the division points of a band with two ends and of
  a closed band cut open at its first crossing, from the crossing parameters.
* `Skein.crossingPiece`: the pieces of the bands of a tangle with given crossing parameters.

## Main results

* `Skein.IsTangleParam.isCutBandSystem_crossingPiece`: the pieces form a system of bands cut
  along the wall, which sweeps out the tangle.
* `Skein.exists_crossingPiece_end_eq`: the ends of the pieces.
* `Skein.contMDiffOn_crossingPiece`: the pieces of a smooth family are smooth.
* `Skein.exists_isCutBandSystem_family`: a smooth family of transverse tangles, divided at the
  wall near one of its times.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Skein

/-! ### Division points -/

section Division

variable {r : ℕ}

/-- The division points of a band with two ends which crosses the wall at the parameters
`τ 0 < τ 1 < …`: the end `0`, the crossing parameters, and the end `1`. -/
def arcDivision (τ : Fin r → ℝ) : Fin (r + 1 + 1) → ℝ :=
  Fin.cons 0 (Fin.snoc τ 1)

/-- The division points of a closed band which crosses the wall at the parameters
`τ 0 < τ 1 < …` and is cut open at the first of them: the crossing parameters measured from the
first one, and `1`. -/
def loopDivision (τ : Fin r → ℝ) : Fin (r + 1) → ℝ :=
  Fin.snoc (fun k => τ k - τ ⟨0, k.pos⟩) 1

/-- A strictly increasing tuple of real numbers stays strictly increasing when a number above
all its entries is appended. -/
theorem strictMono_snoc {f : Fin r → ℝ} {x : ℝ} (hf : StrictMono f) (hx : ∀ i, f i < x) :
    StrictMono (Fin.snoc f x : Fin (r + 1) → ℝ) := by
  intro a b hab
  induction a using Fin.lastCases with
  | last => exact absurd hab (not_lt.2 (Fin.le_last b))
  | cast a =>
    induction b using Fin.lastCases with
    | last => simpa using hx a
    | cast b => simpa using hf (Fin.castSucc_lt_castSucc_iff.1 hab)

/-- The first division point of a band with two ends is its end `0`. -/
@[simp]
theorem arcDivision_zero (τ : Fin r → ℝ) : arcDivision τ 0 = 0 :=
  rfl

/-- The last division point of a band with two ends is its end `1`. -/
@[simp]
theorem arcDivision_last (τ : Fin r → ℝ) : arcDivision τ (Fin.last (r + 1)) = 1 := by
  rw [← Fin.succ_last, arcDivision, Fin.cons_succ, Fin.snoc_last]

/-- The division points of a band with two ends are increasing. -/
theorem strictMono_arcDivision {τ : Fin r → ℝ} (hτ : StrictMono τ)
    (h01 : ∀ i, τ i ∈ Ioo (0 : ℝ) 1) : StrictMono (arcDivision τ) := by
  refine Fin.strictMono_cons.2 ⟨fun k => ?_, strictMono_snoc hτ fun i => (h01 i).2⟩
  induction k using Fin.lastCases with
  | last => simp
  | cast k => simpa using (h01 k).1

/-- The division points of a band with two ends are its crossing parameters and its two
ends. -/
theorem mem_range_arcDivision {τ : Fin r → ℝ} {x : ℝ} :
    x ∈ range (arcDivision τ) ↔ (∃ k, x = τ k) ∨ x = 0 ∨ x = 1 := by
  constructor
  · rintro ⟨k, rfl⟩
    induction k using Fin.cases with
    | zero => exact Or.inr (Or.inl rfl)
    | succ k =>
      induction k using Fin.lastCases with
      | last => exact Or.inr (Or.inr (by simp [arcDivision]))
      | cast k => exact Or.inl ⟨k, by simp [arcDivision]⟩
  · rintro (⟨k, rfl⟩ | rfl | rfl)
    · exact ⟨k.castSucc.succ, by simp [arcDivision]⟩
    · exact ⟨0, rfl⟩
    · exact ⟨Fin.last _, arcDivision_last τ⟩

/-- The division points of a band with two ends depend smoothly on the time when the crossing
parameters do. -/
theorem contDiff_arcDivision {τ : Fin r → ℝ → ℝ} (hτ : ∀ i, ContDiff ℝ ∞ (τ i))
    (k : Fin (r + 1 + 1)) : ContDiff ℝ ∞ fun u => arcDivision (fun i => τ i u) k := by
  induction k using Fin.cases with
  | zero => exact contDiff_const
  | succ k =>
    induction k using Fin.lastCases with
    | last => simpa [arcDivision] using (contDiff_const : ContDiff ℝ ∞ fun _ : ℝ => (1 : ℝ))
    | cast k => simpa [arcDivision] using hτ k

/-- The last division point of a closed band cut open is `1`. -/
@[simp]
theorem loopDivision_last (τ : Fin r → ℝ) : loopDivision τ (Fin.last r) = 1 := by
  rw [loopDivision, Fin.snoc_last]

/-- The division points of a closed band cut open, before the last one, are the crossing
parameters measured from the first of them. -/
theorem loopDivision_castSucc (τ : Fin r → ℝ) (k : Fin r) :
    loopDivision τ k.castSucc = τ k - τ ⟨0, k.pos⟩ := by
  rw [loopDivision, Fin.snoc_castSucc]

/-- The first division point of a closed band cut open at a crossing is `0`. -/
theorem loopDivision_zero (τ : Fin r → ℝ) (h : 0 < r) : loopDivision τ 0 = 0 := by
  have h0 : (0 : Fin (r + 1)) = Fin.castSucc ⟨0, h⟩ := rfl
  rw [h0, loopDivision_castSucc, sub_self]

/-- The division points of a closed band cut open at its first crossing are increasing. -/
theorem strictMono_loopDivision {τ : Fin r → ℝ} (hτ : StrictMono τ)
    (h01 : ∀ i, τ i ∈ Ioo (0 : ℝ) 1) : StrictMono (loopDivision τ) := by
  refine strictMono_snoc (fun k k' hkk' => ?_) fun k => ?_
  · have := hτ hkk'
    change τ k - τ ⟨0, k.pos⟩ < τ k' - τ ⟨0, k'.pos⟩
    linarith
  · have h1 := (h01 k).2
    have h2 := (h01 ⟨0, k.pos⟩).1
    change τ k - τ ⟨0, k.pos⟩ < 1
    linarith

/-- The division points of a closed band cut open at its first crossing are the crossing
parameters measured from the first of them, and `1`. -/
theorem mem_range_loopDivision {τ : Fin r → ℝ} {x : ℝ} :
    x ∈ range (loopDivision τ) ↔ (∃ k : Fin r, x = τ k - τ ⟨0, k.pos⟩) ∨ x = 1 := by
  constructor
  · rintro ⟨k, rfl⟩
    induction k using Fin.lastCases with
    | last => exact Or.inr (loopDivision_last τ)
    | cast k => exact Or.inl ⟨k, loopDivision_castSucc τ k⟩
  · rintro (⟨k, rfl⟩ | rfl)
    · exact ⟨k.castSucc, loopDivision_castSucc τ k⟩
    · exact ⟨Fin.last _, loopDivision_last τ⟩

/-- The division points of a closed band cut open at its first crossing depend smoothly on the
time when the crossing parameters do. -/
theorem contDiff_loopDivision {τ : Fin r → ℝ → ℝ} (hτ : ∀ i, ContDiff ℝ ∞ (τ i))
    (k : Fin (r + 1)) : ContDiff ℝ ∞ fun u => loopDivision (fun i => τ i u) k := by
  induction k using Fin.lastCases with
  | last => simpa using (contDiff_const : ContDiff ℝ ∞ fun _ : ℝ => (1 : ℝ))
  | cast k =>
    simp only [loopDivision_castSucc]
    exact (hτ k).sub (hτ _)

end Division


/-! ### The pieces of a tangle with given crossing parameters -/

section Pieces

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {W : Set S}
  {n m : ℕ} {rc : Fin n → ℕ} {ra : Fin m → ℕ}

/-- The number of pieces into which the wall divides the bands of a tangle, when the `i`-th
closed band crosses the wall `rc i` times and the `j`-th band with two ends `ra j` times: the
closed bands which cross the wall are cut into `rc i` pieces, the bands with two ends into
`ra j + 1` pieces. -/
abbrev pieceCount (rc : Fin n → ℕ) (ra : Fin m → ℕ) : {i : Fin n // rc i ≠ 0} ⊕ Fin m → ℕ
  | Sum.inl i => rc i.1
  | Sum.inr j => ra j + 1

/-- The division points of the bands of a tangle with the crossing parameters `τc i` of the
closed bands and `τa j` of the bands with two ends. -/
def crossingDivision (τc : ∀ i, Fin (rc i) → ℝ) (τa : ∀ j, Fin (ra j) → ℝ) :
    ∀ β, Fin (pieceCount rc ra β + 1) → ℝ
  | Sum.inl i => loopDivision (τc i.1)
  | Sum.inr j => arcDivision (τa j)

/-- The pieces into which the wall divides the bands of a tangle: the `i`-th closed band is run
through from the parameter `s₀ i`, crosses the wall at the parameters `s₀ i + τc i k` and is cut
open at the first of them; the `j`-th band with two ends crosses the wall at the parameters
`τa j k`. -/
def crossingPiece (cl : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ) (s₀ : Fin n → ℝ)
    (τc : ∀ i, Fin (rc i) → ℝ) (τa : ∀ j, Fin (ra j) → ℝ) :
    (Σ β, Fin (pieceCount rc ra β)) → ℝ × ℝ → S × ℝ :=
  dividedPiece (cutOpenBand cl a Subtype.val fun i : {i : Fin n // rc i ≠ 0} =>
    s₀ i.1 + τc i.1 ⟨0, Nat.pos_of_ne_zero i.2⟩) (crossingDivision τc τa)

omit [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] in
/-- The end `t = 0` of a piece of a closed band. -/
theorem crossingPiece_inl_zero (cl : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ)
    (s₀ : Fin n → ℝ) (τc : ∀ i, Fin (rc i) → ℝ) (τa : ∀ j, Fin (ra j) → ℝ)
    (i : {i : Fin n // rc i ≠ 0}) (k : Fin (rc i.1)) (s : ℝ) :
    crossingPiece cl a s₀ τc τa ⟨Sum.inl i, k⟩ (0, s) =
      cl i.1 (s₀ i.1 + τc i.1 ⟨0, Nat.pos_of_ne_zero i.2⟩ + loopDivision (τc i.1) k.castSucc, s) :=
  bandPiece_zero _ _ _ _

omit [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] in
/-- The end `t = 1` of a piece of a closed band. -/
theorem crossingPiece_inl_one (cl : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ)
    (s₀ : Fin n → ℝ) (τc : ∀ i, Fin (rc i) → ℝ) (τa : ∀ j, Fin (ra j) → ℝ)
    (i : {i : Fin n // rc i ≠ 0}) (k : Fin (rc i.1)) (s : ℝ) :
    crossingPiece cl a s₀ τc τa ⟨Sum.inl i, k⟩ (1, s) =
      cl i.1 (s₀ i.1 + τc i.1 ⟨0, Nat.pos_of_ne_zero i.2⟩ + loopDivision (τc i.1) k.succ, s) :=
  bandPiece_one _ _ _ _

omit [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] in
/-- The end `t = 0` of a piece of a band with two ends. -/
theorem crossingPiece_inr_zero (cl : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ)
    (s₀ : Fin n → ℝ) (τc : ∀ i, Fin (rc i) → ℝ) (τa : ∀ j, Fin (ra j) → ℝ)
    (j : Fin m) (k : Fin (ra j + 1)) (s : ℝ) :
    crossingPiece cl a s₀ τc τa ⟨Sum.inr j, k⟩ (0, s) =
      a j (arcDivision (τa j) k.castSucc, s) :=
  bandPiece_zero _ _ _ _

omit [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] in
/-- The end `t = 1` of a piece of a band with two ends. -/
theorem crossingPiece_inr_one (cl : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ)
    (s₀ : Fin n → ℝ) (τc : ∀ i, Fin (rc i) → ℝ) (τa : ∀ j, Fin (ra j) → ℝ)
    (j : Fin m) (k : Fin (ra j + 1)) (s : ℝ) :
    crossingPiece cl a s₀ τc τa ⟨Sum.inr j, k⟩ (1, s) = a j (arcDivision (τa j) k.succ, s) :=
  bandPiece_one _ _ _ _

omit [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] in
/-- **The ends of the pieces.**  An end of a piece is an end of a band with two ends, the same
for all crossing parameters; or it is an end of another piece, or the other end of the same
piece: the same one for all crossing parameters, with the same parametrisation. -/
theorem exists_crossingPiece_end_eq (x : Σ β, Fin (pieceCount rc ra β)) (b : Bool) :
    (∃ e : Fin m × Bool, ∀ (cl : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ)
        (s₀ : Fin n → ℝ) (τc : ∀ i, Fin (rc i) → ℝ) (τa : ∀ j, Fin (ra j) → ℝ) (s : ℝ),
        crossingPiece cl a s₀ τc τa x (endParam b, s) = a e.1 (endParam e.2, s)) ∨
      ∃ (x' : Σ β, Fin (pieceCount rc ra β)) (b' : Bool), b' ≠ b ∧
        ∀ (cl : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ) (s₀ : Fin n → ℝ)
          (τc : ∀ i, Fin (rc i) → ℝ) (τa : ∀ j, Fin (ra j) → ℝ) (s : ℝ),
          (∀ i s t, cl i (s + 1, t) = cl i (s, t)) →
          crossingPiece cl a s₀ τc τa x (endParam b, s) =
            crossingPiece cl a s₀ τc τa x' (endParam b', s) := by
  obtain ⟨β, k⟩ := x
  cases b
  · -- the end `t = 0`
    by_cases hk : k.val = 0
    · rcases β with i | j
      · have hpos : 0 < rc i.1 := Nat.pos_of_ne_zero i.2
        refine Or.inr ⟨⟨Sum.inl i, ⟨rc i.1 - 1, Nat.sub_lt hpos one_pos⟩⟩, true, by simp, ?_⟩
        intro cl a s₀ τc τa s hper
        have h0 : k.castSucc = 0 := Fin.ext hk
        have h1 : (⟨rc i.1 - 1, Nat.sub_lt hpos one_pos⟩ : Fin (rc i.1)).succ = Fin.last _ :=
          Fin.ext (Nat.sub_add_cancel hpos)
        change crossingPiece cl a s₀ τc τa ⟨Sum.inl i, k⟩ (0, s) =
          crossingPiece cl a s₀ τc τa ⟨Sum.inl i, _⟩ (1, s)
        rw [crossingPiece_inl_zero, crossingPiece_inl_one, h0, h1, loopDivision_last,
          loopDivision_zero _ hpos, hper, add_zero]
      · refine Or.inl ⟨(j, false), fun cl a s₀ τc τa s => ?_⟩
        have h0 : k.castSucc = 0 := Fin.ext hk
        change crossingPiece cl a s₀ τc τa ⟨Sum.inr j, k⟩ (0, s) = a j (0, s)
        rw [crossingPiece_inr_zero, h0, arcDivision_zero]
    · have hlt : k.val - 1 < pieceCount rc ra β := lt_of_le_of_lt (Nat.sub_le _ _) k.2
      refine Or.inr ⟨⟨β, ⟨k.val - 1, hlt⟩⟩, true, by simp, ?_⟩
      intro cl a s₀ τc τa s _
      have h1 : (⟨k.val - 1, hlt⟩ : Fin (pieceCount rc ra β)).succ = k.castSucc :=
        Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero hk))
      change bandPiece _ _ _ (0, s) = bandPiece _ _ _ (1, s)
      rw [bandPiece_zero, bandPiece_one, h1]
  · -- the end `t = 1`
    by_cases hk : k.val + 1 = pieceCount rc ra β
    · rcases β with i | j
      · have hpos : 0 < rc i.1 := Nat.pos_of_ne_zero i.2
        refine Or.inr ⟨⟨Sum.inl i, ⟨0, hpos⟩⟩, false, by simp, ?_⟩
        intro cl a s₀ τc τa s hper
        have h1 : k.succ = Fin.last _ := Fin.ext hk
        have h0 : (⟨0, hpos⟩ : Fin (rc i.1)).castSucc = 0 := rfl
        change crossingPiece cl a s₀ τc τa ⟨Sum.inl i, k⟩ (1, s) =
          crossingPiece cl a s₀ τc τa ⟨Sum.inl i, _⟩ (0, s)
        rw [crossingPiece_inl_zero, crossingPiece_inl_one, h0, h1, loopDivision_last,
          loopDivision_zero _ hpos, hper, add_zero]
      · refine Or.inl ⟨(j, true), fun cl a s₀ τc τa s => ?_⟩
        have h1 : k.succ = Fin.last _ := Fin.ext hk
        change crossingPiece cl a s₀ τc τa ⟨Sum.inr j, k⟩ (1, s) = a j (1, s)
        rw [crossingPiece_inr_one, h1, arcDivision_last]
    · have hlt : k.val + 1 < pieceCount rc ra β := lt_of_le_of_ne k.2 hk
      refine Or.inr ⟨⟨β, ⟨k.val + 1, hlt⟩⟩, false, by simp, ?_⟩
      intro cl a s₀ τc τa s _
      have h1 : (⟨k.val + 1, hlt⟩ : Fin (pieceCount rc ra β)).castSucc = k.succ := rfl
      change bandPiece _ _ _ (1, s) = bandPiece _ _ _ (0, s)
      rw [bandPiece_zero, bandPiece_one, h1]

variable {cl : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ} {s₀ : Fin n → ℝ}
  {τc : ∀ i, Fin (rc i) → ℝ} {τa : ∀ j, Fin (ra j) → ℝ}

/-- **The bands of a transverse tangle, cut at given crossing parameters.**  Let a tangle cross
the set `W` of interior points vertically and transversally, the core of its `i`-th closed band,
run through from the parameter `s₀ i`, exactly at the parameters `τc i k`, and the core of its
`j`-th band with two ends exactly at the parameters `τa j k`, listed in increasing order.  Then
the closed bands without crossings and the pieces of the others form a system of bands cut
along `W`, which sweeps out the tangle. -/
theorem IsTangleParam.isCutBandSystem_crossingPiece (hWb : Disjoint W ((𝓡∂ 2).boundary S))
    (h : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) cl a)
    (hcl : ∀ i, ∀ p : ℝ × ℝ, p.2 ∈ Icc (-1 : ℝ) 1 → (cl i p).1 ∈ W →
      IsVerticalCrossing (𝓡∂ 2) W (cl i) p)
    (ha : ∀ j, ∀ p ∈ bandRect, (a j p).1 ∈ W → IsVerticalCrossing (𝓡∂ 2) W (a j) p)
    (hc₁ : ∀ i, StrictMono (τc i)) (hc₂ : ∀ i k, τc i k ∈ Ioo (0 : ℝ) 1)
    (hc₃ : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ((cl i (s₀ i + t, 0)).1 ∈ W ↔ ∃ k, t = τc i k))
    (ha₁ : ∀ j, StrictMono (τa j)) (ha₂ : ∀ j k, τa j k ∈ Ioo (0 : ℝ) 1)
    (ha₃ : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ((a j (t, 0)).1 ∈ W ↔ ∃ k, t = τa j k))
    {n' : ℕ} {κ : Fin n' → Fin n} (hκ : Function.Injective κ)
    (hκr : ∀ i, rc i = 0 ↔ ∃ i', κ i' = i) {m' : ℕ}
    (e : Fin m' ≃ Σ β, Fin (pieceCount rc ra β)) :
    IsCutBandSystem W (fun i' => cl (κ i')) (fun k => crossingPiece cl a s₀ τc τa (e k)) ∧
      bandSystemSet (fun i' => cl (κ i')) (fun k => crossingPiece cl a s₀ τc τa (e k)) =
        bandSystemSet cl a := by
  have hc : IsBandFamily ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) cl := h.1.1
  -- the closed bands without crossings do not meet the wall
  have hκW : ∀ i' s, (cl (κ i') (s, 0)).1 ∉ W := by
    intro i' s hs
    have hr : rc (κ i') = 0 := (hκr _).2 ⟨i', rfl⟩
    have h1 : s = s₀ (κ i') + Int.fract (s - s₀ (κ i')) + ((⌊s - s₀ (κ i')⌋ : ℤ) : ℝ) := by
      rw [Int.fract]
      ring
    rw [h1, hc.apply_add_int] at hs
    obtain ⟨k, -⟩ := (hc₃ (κ i') _ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩).1 hs
    exact (hr ▸ k).elim0
  have hκf : ∀ i, (∃ i', κ i' = i) ∨ ∃ i' : {i : Fin n // rc i ≠ 0}, i'.1 = i := by
    intro i
    by_cases hi : rc i = 0
    · exact Or.inl ((hκr i).1 hi)
    · exact Or.inr ⟨⟨i, hi⟩, rfl⟩
  have hτ₀ : ∀ i : {i : Fin n // rc i ≠ 0},
      (cl i.1 (s₀ i.1 + τc i.1 ⟨0, Nat.pos_of_ne_zero i.2⟩, 0)).1 ∈ W := fun i =>
    (hc₃ i.1 _ (Ioo_subset_Icc_self (hc₂ i.1 _))).2 ⟨_, rfl⟩
  have hd : ∀ β, StrictMono (crossingDivision τc τa β) := by
    rintro (i | j)
    · exact strictMono_loopDivision (hc₁ i.1) (hc₂ i.1)
    · exact strictMono_arcDivision (ha₁ j) (ha₂ j)
  have hd0 : ∀ β, crossingDivision τc τa β 0 = 0 := by
    rintro (i | j)
    · exact loopDivision_zero _ (Nat.pos_of_ne_zero i.2)
    · exact arcDivision_zero _
  have hd1 : ∀ β, crossingDivision τc τa β (Fin.last _) = 1 := by
    rintro (i | j)
    · exact loopDivision_last _
    · exact arcDivision_last _
  have hD : ∀ β x, x ∈ range (crossingDivision τc τa β) ↔
      (x ∈ Icc (0 : ℝ) 1 ∧ (cutOpenBand cl a Subtype.val (fun i : {i : Fin n // rc i ≠ 0} =>
        s₀ i.1 + τc i.1 ⟨0, Nat.pos_of_ne_zero i.2⟩) β (x, 0)).1 ∈ W) ∨ x = 0 ∨ x = 1 := by
    rintro (i | j) x
    · change x ∈ range (loopDivision (τc i.1)) ↔
        (x ∈ Icc (0 : ℝ) 1 ∧ (cl i.1 (s₀ i.1 + τc i.1 ⟨0, Nat.pos_of_ne_zero i.2⟩ + x, 0)).1 ∈ W) ∨
          x = 0 ∨ x = 1
      rw [mem_range_loopDivision]
      set τ₀ := τc i.1 ⟨0, Nat.pos_of_ne_zero i.2⟩ with hτ₀def
      have hτ₀01 : τ₀ ∈ Ioo (0 : ℝ) 1 := hc₂ i.1 _
      have hk0 : ∀ k : Fin (rc i.1), τc i.1 ⟨0, k.pos⟩ = τ₀ := fun k => rfl
      have hmono : ∀ k : Fin (rc i.1), τ₀ ≤ τc i.1 k := fun k =>
        (hc₁ i.1).monotone (Fin.mk_le_of_le_val (Nat.zero_le _))
      constructor
      · rintro (⟨k, rfl⟩ | rfl)
        · rw [hk0 k]
          have hk := hc₂ i.1 k
          refine Or.inl ⟨⟨by linarith [hmono k], by linarith [hk.2, hτ₀01.1]⟩, ?_⟩
          have h1 : s₀ i.1 + τ₀ + (τc i.1 k - τ₀) = s₀ i.1 + τc i.1 k := by ring
          rw [h1]
          exact (hc₃ i.1 _ (Ioo_subset_Icc_self hk)).2 ⟨k, rfl⟩
        · exact Or.inr (Or.inr rfl)
      · rintro (⟨hx, hxW⟩ | rfl | rfl)
        · by_cases hle : τ₀ + x ≤ 1
          · have h1 : s₀ i.1 + τ₀ + x = s₀ i.1 + (τ₀ + x) := by ring
            rw [h1] at hxW
            obtain ⟨k, hk⟩ := (hc₃ i.1 _ ⟨by linarith [hx.1, hτ₀01.1], hle⟩).1 hxW
            exact Or.inl ⟨k, by rw [hk0 k]; linarith⟩
          · have h1 : s₀ i.1 + τ₀ + x = s₀ i.1 + (τ₀ + x - 1) + ((1 : ℤ) : ℝ) := by
              push_cast
              ring
            rw [h1, hc.apply_add_int] at hxW
            obtain ⟨k, hk⟩ := (hc₃ i.1 _ ⟨by linarith, by linarith [hx.2, hτ₀01.2]⟩).1 hxW
            have := hmono k
            exact Or.inr (by linarith [hx.2])
        · exact Or.inl ⟨⟨0, Nat.pos_of_ne_zero i.2⟩, (sub_self _).symm⟩
        · exact Or.inr rfl
    · change x ∈ range (arcDivision (τa j)) ↔
        (x ∈ Icc (0 : ℝ) 1 ∧ (a j (x, 0)).1 ∈ W) ∨ x = 0 ∨ x = 1
      rw [mem_range_arcDivision]
      constructor
      · rintro (⟨k, rfl⟩ | h0 | h1)
        · exact Or.inl ⟨Ioo_subset_Icc_self (ha₂ j k),
            (ha₃ j _ (Ioo_subset_Icc_self (ha₂ j k))).2 ⟨k, rfl⟩⟩
        · exact Or.inr (Or.inl h0)
        · exact Or.inr (Or.inr h1)
      · rintro (⟨hx, hxW⟩ | h0 | h1)
        · exact Or.inl ((ha₃ j x hx).1 hxW)
        · exact Or.inr (Or.inl h0)
        · exact Or.inr (Or.inr h1)
  exact ⟨h.isCutBandSystem_dividedPiece hWb hcl ha hκ hκW Subtype.val_injective hτ₀ hd hd0 hd1
    hD e, h.bandSystemSet_dividedPiece hWb hcl ha hκf hτ₀ hd hd0 hd1 hD e⟩

end Pieces

/-! ### A family of tangles near one of its times -/

section Family

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {W : Set S}
  {n m : ℕ} {cl : ℝ → Fin n → ℝ × ℝ → S × ℝ} {a : ℝ → Fin m → ℝ × ℝ → S × ℝ}

/-- **The pieces of a smooth family are smooth.**  If the crossing parameters depend smoothly on
the time, then so do the pieces into which they divide the bands of a smooth family, at the
times at which the crossing parameters of the bands with two ends are increasing in the open
interval. -/
theorem contMDiffOn_crossingPiece
    (hsm : IsSmoothBandDeformation ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) cl a) {rc : Fin n → ℕ}
    {ra : Fin m → ℕ} (s₀ : Fin n → ℝ) {τc : ∀ i, Fin (rc i) → ℝ → ℝ}
    {τa : ∀ j, Fin (ra j) → ℝ → ℝ} (hτc : ∀ i k, ContDiff ℝ ∞ (τc i k))
    (hτa : ∀ j k, ContDiff ℝ ∞ (τa j k)) {D : Set ℝ}
    (hD : ∀ u ∈ D, ∀ j, StrictMono (fun k => τa j k u) ∧ ∀ k, τa j k u ∈ Ioo (0 : ℝ) 1)
    (x : Σ β, Fin (pieceCount rc ra β)) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
      (fun p : ℝ × ℝ × ℝ => crossingPiece (cl p.1) (a p.1) s₀ (fun i k => τc i k p.1)
        (fun j k => τa j k p.1) x p.2) (D ×ˢ bandRect) := by
  obtain ⟨β, k⟩ := x
  rcases β with i | j
  · -- a piece of a closed band
    have h1 : ∀ k' : Fin (rc i.1 + 1), ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ =>
        loopDivision (fun k => τc i.1 k p.1) k' := fun k' =>
      (contDiff_loopDivision (hτc i.1) k').comp contDiff_fst
    have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ =>
        (p.1, (s₀ i.1 + τc i.1 ⟨0, Nat.pos_of_ne_zero i.2⟩ p.1 +
          (loopDivision (fun k => τc i.1 k p.1) k.castSucc + p.2.1 *
            (loopDivision (fun k => τc i.1 k p.1) k.succ -
              loopDivision (fun k => τc i.1 k p.1) k.castSucc)), p.2.2)) :=
      contDiff_fst.prodMk (((contDiff_const.add ((hτc i.1 _).comp contDiff_fst)).add
        ((h1 _).add ((contDiff_fst.comp contDiff_snd).mul ((h1 _).sub (h1 _))))).prodMk
        (contDiff_snd.comp contDiff_snd))
    exact ((hsm.1 i.1).comp h2.contMDiff).contMDiffOn
  · -- a piece of a band with two ends
    have h1 : ∀ k' : Fin (ra j + 1 + 1), ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ =>
        arcDivision (fun k => τa j k p.1) k' := fun k' =>
      (contDiff_arcDivision (hτa j) k').comp contDiff_fst
    have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ =>
        (p.1, (arcDivision (fun k => τa j k p.1) k.castSucc + p.2.1 *
            (arcDivision (fun k => τa j k p.1) k.succ -
              arcDivision (fun k => τa j k p.1) k.castSucc), p.2.2)) :=
      contDiff_fst.prodMk (((h1 _).add ((contDiff_fst.comp contDiff_snd).mul
        ((h1 _).sub (h1 _)))).prodMk (contDiff_snd.comp contDiff_snd))
    refine (hsm.2 j).comp h2.contMDiff.contMDiffOn fun p hp => ⟨mem_univ _, ?_⟩
    obtain ⟨hmono, h01⟩ := hD p.1 hp.1 j
    have hd := strictMono_arcDivision hmono h01
    have hle0 : 0 ≤ arcDivision (fun k => τa j k p.1) k.castSucc := by
      have := hd.monotone (Fin.zero_le k.castSucc)
      rwa [arcDivision_zero] at this
    have hle1 : arcDivision (fun k => τa j k p.1) k.succ ≤ 1 := by
      have := hd.monotone (Fin.le_last k.succ)
      rwa [arcDivision_last] at this
    exact pieceMap_mem_bandRect hle0 (hd.monotone Fin.castSucc_lt_succ.le) hle1 hp.2

omit [ChartedSpace (EuclideanHalfSpace 2) S] in
/-- Transversality of a curve to a set at a time is kept when the time is shifted. -/
theorem IsTransverseAtB.comp_const_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [ChartedSpace H S] {c : Set S}
    {γ : ℝ → S} {s t : ℝ} (h : IsTransverseAtB I c γ (s + t)) :
    IsTransverseAtB I c (fun t => γ (s + t)) t := by
  obtain ⟨U, hU, φ, hφ, hcU, d, hd, hder⟩ := h
  exact ⟨U, hU, φ, hφ, hcU, d, hd, hder.comp_const_add s t⟩

/-- **The crossing parameters of a band with two ends.**  Near a time at which a smooth family
of bands with two ends is a tangle that crosses the wall vertically and transversally, the core
of each band meets the wall exactly at the values of finitely many smooth functions of the time,
which are increasing in their index and take values in the open interval. -/
theorem exists_crossingParams_arc (hW : IsClosed W) (hWb : Disjoint W ((𝓡∂ 2).boundary S))
    (ha : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
      (fun p : ℝ × ℝ × ℝ => a p.1 j p.2) (univ ×ˢ bandRect)) {u₀ : ℝ}
    {cl₀ : Fin n → ℝ × ℝ → S × ℝ}
    (h : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) cl₀ (a u₀))
    (hav : ∀ j, ∀ p ∈ bandRect, (a u₀ j p).1 ∈ W → IsVerticalCrossing (𝓡∂ 2) W (a u₀ j) p)
    (j : Fin m) :
    ∃ ε > 0, ∃ (r : ℕ) (τ : Fin r → ℝ → ℝ), (∀ k, ContDiff ℝ ∞ (τ k)) ∧
      ∀ u, |u - u₀| < ε → StrictMono (fun k => τ k u) ∧ (∀ k, τ k u ∈ Ioo (0 : ℝ) 1) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, ((a u j (t, 0)).1 ∈ W ↔ ∃ k, t = τ k u) := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, zero_le_one⟩
  have hin : ContDiff ℝ ∞ fun q : ℝ × ℝ => (q.1, (q.2, (0 : ℝ))) :=
    contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)
  have hγ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (fun q : ℝ × ℝ => (a q.1 j (q.2, 0)).1)
      (univ ×ˢ Icc (0 : ℝ) 1) :=
    contMDiff_fst.comp_contMDiffOn ((ha j).comp hin.contMDiff.contMDiffOn
      fun q hq => ⟨mem_univ _, hq.2, h0⟩)
  have hend : ∀ t ∈ ({0, 1} : Set ℝ), (a u₀ j (t, 0)).1 ∉ W := fun t ht hw =>
    Set.disjoint_left.1 hWb hw (h.2.1 j t ht 0 h0).1
  exact exists_crossingParams (I := 𝓡∂ 2) (γ := fun u t => (a u j (t, 0)).1) hW hγ
    (hend 0 (Or.inl rfl)) (hend 1 (Or.inr rfl))
    fun t ht hw => (hav j (t, 0) ⟨ht, h0⟩ hw).2.2

/-- **The crossing parameters of a closed band.**  Near a time at which a closed band of a
smooth family crosses the wall vertically and transversally, its core, run through from a
suitable parameter `s₀`, meets the wall exactly at the values of finitely many smooth functions
of the time, which are increasing in their index and take values in the open interval. -/
theorem exists_crossingParams_loop (hW : IsClosed W)
    (hcl : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
      fun p : ℝ × ℝ × ℝ => cl p.1 i p.2) {u₀ : ℝ}
    (hper : ∀ i s t, cl u₀ i (s + 1, t) = cl u₀ i (s, t))
    (hclv : ∀ i, ∀ p : ℝ × ℝ, p.2 ∈ Icc (-1 : ℝ) 1 → (cl u₀ i p).1 ∈ W →
      IsVerticalCrossing (𝓡∂ 2) W (cl u₀ i) p) (i : Fin n) :
    ∃ s₀ : ℝ, ∃ ε > 0, ∃ (r : ℕ) (τ : Fin r → ℝ → ℝ), (∀ k, ContDiff ℝ ∞ (τ k)) ∧
      ∀ u, |u - u₀| < ε → StrictMono (fun k => τ k u) ∧ (∀ k, τ k u ∈ Ioo (0 : ℝ) 1) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, ((cl u i (s₀ + t, 0)).1 ∈ W ↔ ∃ k, t = τ k u) := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, zero_le_one⟩
  have hcore : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ fun q : ℝ × ℝ => (cl q.1 i (q.2, 0)).1 :=
    contMDiff_fst.comp ((hcl i).comp (contDiff_fst.prodMk
      (contDiff_snd.prodMk contDiff_const)).contMDiff)
  -- a parameter off the wall
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℝ, (cl u₀ i (s₀, 0)).1 ∉ W := by
    by_cases hw : (cl u₀ i (0, 0)).1 ∈ W
    · have hc : ContinuousAt (fun t : ℝ => (cl u₀ i (t, 0)).1) 0 :=
        (hcore.continuous.comp (Continuous.prodMk_right u₀)).continuousAt
      exact ((hclv i (0, 0) h0 hw).2.2.eventually_notMem_nhdsNE hc).exists
    · exact ⟨0, hw⟩
  have hγ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (fun q : ℝ × ℝ => (cl q.1 i (s₀ + q.2, 0)).1)
      (univ ×ˢ Icc (0 : ℝ) 1) :=
    (hcore.comp (contDiff_fst.prodMk (contDiff_const.add contDiff_snd)).contMDiff).contMDiffOn
  refine ⟨s₀, exists_crossingParams (I := 𝓡∂ 2) (γ := fun u t => (cl u i (s₀ + t, 0)).1) hW hγ
    (by simpa using hs₀) (by rw [hper]; exact hs₀) fun t _ hw => ?_⟩
  exact (hclv i (s₀ + t, 0) h0 hw).2.2.comp_const_add

/-- **A smooth family of tangles, divided at the wall near one of its times.**  Let `cl u`,
`a u` be a smooth family of parametrisations which, for the times `u ∈ [0, 1]`, are tangles
crossing the closed set `W` of interior points vertically and transversally.  Near every time
`u₀ ∈ [0, 1]` the closed bands that do not meet the wall are the same at all times, and the
other bands are divided into pieces at their crossings with the wall, which move smoothly:

* the pieces depend smoothly on the time;
* at every time of `[0, 1]` near `u₀` the closed bands off the wall and the pieces form a system
  of bands cut along the wall, which sweeps out the tangle;
* every end of a piece is, at all times, one and the same end of a band with two ends, or is, at
  all times of `[0, 1]`, one and the same end of another piece (or the other end of the same
  piece), with the same parametrisation. -/
theorem exists_isCutBandSystem_family (hW : IsClosed W)
    (hWb : Disjoint W ((𝓡∂ 2).boundary S))
    (hsm : IsSmoothBandDeformation ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) cl a)
    (hu : ∀ u ∈ Icc (0 : ℝ) 1, IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) (cl u) (a u) ∧
      (∀ i, ∀ p : ℝ × ℝ, p.2 ∈ Icc (-1 : ℝ) 1 → (cl u i p).1 ∈ W →
        IsVerticalCrossing (𝓡∂ 2) W (cl u i) p) ∧
      ∀ j, ∀ p ∈ bandRect, (a u j p).1 ∈ W → IsVerticalCrossing (𝓡∂ 2) W (a u j) p)
    {u₀ : ℝ} (hu₀ : u₀ ∈ Icc (0 : ℝ) 1) :
    ∃ ε > 0, ∃ (n' m' : ℕ) (κ : Fin n' → Fin n) (A : ℝ → Fin m' → ℝ × ℝ → S × ℝ),
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
        (fun p : ℝ × ℝ × ℝ => A p.1 k p.2) ({u | |u - u₀| < ε} ×ˢ bandRect)) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, |u - u₀| < ε →
        IsCutBandSystem W (fun i => cl u (κ i)) (A u) ∧
          bandSystemSet (fun i => cl u (κ i)) (A u) = bandSystemSet (cl u) (a u)) ∧
      ∀ e₁ : Fin m' × Bool,
        (∃ e : Fin m × Bool, ∀ u s, A u e₁.1 (endParam e₁.2, s) = a u e.1 (endParam e.2, s)) ∨
          ∃ e₁' : Fin m' × Bool, e₁' ≠ e₁ ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ s,
            A u e₁.1 (endParam e₁.2, s) = A u e₁'.1 (endParam e₁'.2, s) := by
  classical
  obtain ⟨h₀, hclv₀, hav₀⟩ := hu u₀ hu₀
  -- the crossing parameters near the time `u₀`
  choose εa hεa ra τa hτa_sm hτa using fun j => exists_crossingParams_arc hW hWb hsm.2 h₀ hav₀ j
  choose s₀ εc hεc rc τc hτc_sm hτc using
    fun i => exists_crossingParams_loop hW hsm.1 h₀.1.1.2.1 hclv₀ i
  obtain ⟨ε₁, hε₁, hε₁le⟩ := Finite.exists_pos_forall_le hεa
  obtain ⟨ε₂, hε₂, hε₂le⟩ := Finite.exists_pos_forall_le hεc
  have hεa' : ∀ {u : ℝ}, |u - u₀| < min ε₁ ε₂ → ∀ j, |u - u₀| < εa j := fun hu j =>
    lt_of_lt_of_le hu ((min_le_left _ _).trans (hε₁le j))
  have hεc' : ∀ {u : ℝ}, |u - u₀| < min ε₁ ε₂ → ∀ i, |u - u₀| < εc i := fun hu i =>
    lt_of_lt_of_le hu ((min_le_right _ _).trans (hε₂le i))
  -- the closed bands without crossings and the pieces of the others
  let eK := Fintype.equivFin {i : Fin n // rc i = 0}
  let e := (Fintype.equivFin (Σ β, Fin (pieceCount rc ra β))).symm
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, _, _, fun i' => (eK.symm i').1,
    fun u k => crossingPiece (cl u) (a u) s₀ (fun i k => τc i k u) (fun j k => τa j k u) (e k),
    fun k => ?_, fun u hu01 huε => ?_, fun e₁ => ?_⟩
  · exact contMDiffOn_crossingPiece hsm s₀ hτc_sm hτa_sm
      (fun u hu j => ⟨(hτa j u (hεa' hu j)).1, (hτa j u (hεa' hu j)).2.1⟩) (e k)
  · obtain ⟨h, hclv, hav⟩ := hu u hu01
    exact h.isCutBandSystem_crossingPiece hWb hclv hav
      (fun i => (hτc i u (hεc' huε i)).1) (fun i => (hτc i u (hεc' huε i)).2.1)
      (fun i => (hτc i u (hεc' huε i)).2.2)
      (fun j => (hτa j u (hεa' huε j)).1) (fun j => (hτa j u (hεa' huε j)).2.1)
      (fun j => (hτa j u (hεa' huε j)).2.2)
      (Subtype.val_injective.comp eK.symm.injective)
      (fun i => ⟨fun hi => ⟨eK ⟨i, hi⟩, by simp⟩, by rintro ⟨i', rfl⟩; exact (eK.symm i').2⟩) e
  · rcases exists_crossingPiece_end_eq (S := S) (e e₁.1) e₁.2 with ⟨e', he'⟩ | ⟨x', b', hb', hx'⟩
    · exact Or.inl ⟨e', fun u s => he' _ _ _ _ _ s⟩
    · refine Or.inr ⟨(e.symm x', b'), fun h => hb' (congrArg Prod.snd h), fun u hu01 s => ?_⟩
      have := hx' (cl u) (a u) s₀ (fun i k => τc i k u) (fun j k => τa j k u) s
        (hu u hu01).1.1.1.2.1
      simpa using this

end Family

end Skein
