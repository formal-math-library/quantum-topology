/-
The part of a framed tangle between two levels, as a relation between framed tangles.
-/
import Canon.Lemmas.Tangle.LevelCut
import Canon.Lemmas.Tangle.MorseTransfer

/-!
# The parts of a framed tangle between two levels

`X.IsSlabOf T z₀ z₁` says that the framed tangle `X` is the part of the framed tangle `T`
between the heights `z₀` and `z₁`, moved down by `z₀`. Such parts exist between any two levels
at which `T` is vertical and carries the framing `(0, -1, 0)`
(`FramedTangleB.exists_isSlabOf`), with the pieces of `T` between the levels as their arcs
(`FramedTangleB.exists_isSlabOf_pieces`).

A framed tangle is its own part between the bottom and the top of its box
(`FramedTangleB.isSlabOf_self`), and a part is the product of its parts above and below a level
(`FramedTangleB.IsSlabOf.isProduct`). A part between heights at which the framing of `T` is
`(0, -1, 0)` has the blackboard framing (`FramedTangleB.IsSlabOf.isBlackboard`), and a part reads
the word of its window (`FramedTangleB.IsSlabOf.isMorseWord`). A part between two heights between
which `T` runs in the plane `y = 0` with vertical directions consists of vertical strands
(`FramedTangleB.IsSlabOf.forall_mem_orientedCarrier`), and the levels of a part have the sign
words of the levels of `T` (`FramedTangleB.IsSlabOf.isStrandWord`).
-/

open Set Autonomous.WordCat

namespace FramedTangleB

variable {a c a' c' a₁ c₁ a₂ c₂ : ℕ}

/-- `X.IsSlabOf T z₀ z₁`: the framed tangle `X` is the part of the framed tangle `T` between
the heights `z₀` and `z₁`, moved down by `z₀`: it lies in the box of the same width and of
height `z₁ - z₀`, and its oriented image and its framing are those of `T` at the heights from
`z₀` to `z₁`. -/
def IsSlabOf (X : FramedTangleB a' c') (T : FramedTangleB a c) (z₀ z₁ : ℝ) : Prop :=
  X.width = T.width ∧ X.height = z₁ - z₀ ∧
    (∀ p v, (p, v) ∈ X.toTangleB.orientedCarrier ↔
      (p + (0, 0, z₀), v) ∈ T.toTangleB.orientedCarrier ∧ p.2.2 ∈ Icc 0 (z₁ - z₀)) ∧
    ∀ p ν, (p, ν) ∈ X.framing ↔ (p + (0, 0, z₀), ν) ∈ T.framing ∧ p.2.2 ∈ Icc 0 (z₁ - z₀)

/-- A framed tangle that is vertical and flat near the heights `z₀ < z₁` has a part between
these heights whose arcs are the curves of the pieces of the tangle between the two levels, with
the framings along them. -/
theorem exists_isSlabOf_pieces {T : FramedTangleB a c} {z₀ z₁ : ℝ} (h0 : 0 ≤ z₀) (h01 : z₀ < z₁)
    (h1 : z₁ ≤ T.height) (hv₀ : T.toTangleB.IsVerticalAt z₀) (hv₁ : T.toTangleB.IsVerticalAt z₁)
    (hf₀ : T.IsFlatAt z₀) (hf₁ : T.IsFlatAt z₁) :
    ∃ (a' c' : ℕ) (X : FramedTangleB a' c') (e : Fin a' ≃ {p // T.toTangleB.IsPiece z₀ z₁ p}),
      X.IsSlabOf T z₀ z₁ ∧ (∀ n, X.arc n = T.toTangleB.pieceCurve z₀ (e n)) ∧
      ∀ n, X.arcFrame n = T.pieceFrame (e n) := by
  obtain ⟨a', c', X, e, -, harc, hframe, -, -, h⟩ :=
    exists_slab_pieces h0 h01 h1 hv₀ hv₁ hf₀ hf₁
  exact ⟨a', c', X, e, h, harc, hframe⟩

/-- A framed tangle that is vertical and flat near the heights `z₀ < z₁` has a part between
these heights. -/
theorem exists_isSlabOf {T : FramedTangleB a c} {z₀ z₁ : ℝ} (h0 : 0 ≤ z₀) (h01 : z₀ < z₁)
    (h1 : z₁ ≤ T.height) (hv₀ : T.toTangleB.IsVerticalAt z₀) (hv₁ : T.toTangleB.IsVerticalAt z₁)
    (hf₀ : T.IsFlatAt z₀) (hf₁ : T.IsFlatAt z₁) :
    ∃ (a' c' : ℕ) (X : FramedTangleB a' c'), X.IsSlabOf T z₀ z₁ :=
  exists_slab h0 h01 h1 hv₀ hv₁ hf₀ hf₁

/-- A framed tangle is its own part between the bottom and the top of its box. -/
theorem isSlabOf_self (T : FramedTangleB a c) : T.IsSlabOf T 0 T.height := by
  have hz : ∀ p : ℝ × ℝ × ℝ, p + (0, 0, 0) = p := fun p => by simp
  refine ⟨rfl, (sub_zero _).symm, fun p v => ?_, fun p ν => ?_⟩
  · rw [hz, sub_zero]
    exact ⟨fun h => ⟨h, T.toTangleB.snd_snd_mem_Icc_of_mem_orientedCarrier h⟩, fun h => h.1⟩
  · rw [hz, sub_zero]
    exact ⟨fun h => ⟨h, T.snd_snd_mem_Icc_of_mem_framing h⟩, fun h => h.1⟩

/-- A set of points with vectors between the heights `z₀` and `z₁`, moved down by `z₀`, is the
union of its part below the height `ζ` and of its part above `ζ`. -/
theorem eq_union_image_of_isSlabOf {B A A₁ A₂ : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))}
    {z₀ ζ z₁ : ℝ} (h₀ : z₀ ≤ ζ) (hζ : ζ ≤ z₁)
    (hA : ∀ p v, (p, v) ∈ A ↔ (p + (0, 0, z₀), v) ∈ B ∧ p.2.2 ∈ Icc 0 (z₁ - z₀))
    (hA₁ : ∀ p v, (p, v) ∈ A₁ ↔ (p + (0, 0, z₀), v) ∈ B ∧ p.2.2 ∈ Icc 0 (ζ - z₀))
    (hA₂ : ∀ p v, (p, v) ∈ A₂ ↔ (p + (0, 0, ζ), v) ∈ B ∧ p.2.2 ∈ Icc 0 (z₁ - ζ)) :
    A = A₁ ∪ (fun q => (q.1 + (0, 0, ζ - z₀), q.2)) '' A₂ := by
  have hz : ∀ p : ℝ × ℝ × ℝ, p + (0, 0, 0) = p := fun p => by simp
  have hup : ∀ p : ℝ × ℝ × ℝ, p + (0, 0, ζ - z₀) + (0, 0, z₀) = p + (0, 0, ζ) := fun p => by
    rw [add_assoc]
    simp
  refine eq_union_image_of_slabs (H := z₁ - z₀) (fun q hq => ((hA q.1 q.2).1 hq).2)
    (fun p v => ?_) (fun p v => ?_)
  · rw [hz, sub_zero, hA₁, hA]
    exact ⟨fun h => ⟨⟨h.1, h.2.1, h.2.2.trans (sub_le_sub_right hζ _)⟩, h.2⟩,
      fun h => ⟨h.1.1, h.2⟩⟩
  · rw [hA₂, hA, hup]
    have e : z₁ - z₀ - (ζ - z₀) = z₁ - ζ := by ring
    rw [e]
    refine ⟨fun h => ⟨⟨h.1, ?_, ?_⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
    · show 0 ≤ p.2.2 + (ζ - z₀)
      linarith [h.2.1]
    · show p.2.2 + (ζ - z₀) ≤ z₁ - z₀
      linarith [h.2.2]

/-- The part between `z₀` and `z₁` is the product of the part between `ζ` and `z₁` and the
part between `z₀` and `ζ`. -/
theorem IsSlabOf.isProduct {T : FramedTangleB a c} {X₁ : FramedTangleB a₁ c₁}
    {X₂ : FramedTangleB a₂ c₂} {X : FramedTangleB a' c'} {z₀ ζ z₁ : ℝ}
    (h₁ : X₁.IsSlabOf T z₀ ζ) (h₂ : X₂.IsSlabOf T ζ z₁) (h : X.IsSlabOf T z₀ z₁)
    (h₀ : z₀ ≤ ζ) (hζ : ζ ≤ z₁) : X₂.IsProduct X₁ X := by
  obtain ⟨hw₁, hh₁, hoc₁, hfr₁⟩ := h₁
  obtain ⟨hw₂, hh₂, hoc₂, hfr₂⟩ := h₂
  obtain ⟨hw, hh, hoc, hfr⟩ := h
  refine ⟨⟨hw₂.trans hw₁.symm, hw.trans hw₁.symm, ?_, fun x v => ?_, ?_⟩, ?_⟩
  · rw [hh, hh₁, hh₂]
    ring
  · rw [hoc₁, hoc₂, hh₁]
    have e₁ : ((x, 0, 0) : ℝ × ℝ × ℝ) + (0, 0, ζ) = (x, 0, ζ) := by simp
    have e₂ : ((x, 0, ζ - z₀) : ℝ × ℝ × ℝ) + (0, 0, z₀) = (x, 0, ζ) := by simp
    rw [e₁, e₂]
    exact ⟨fun hq => ⟨hq.1, sub_nonneg.2 h₀, le_rfl⟩, fun hq => ⟨hq.1, le_rfl, sub_nonneg.2 hζ⟩⟩
  · rw [hh₁]
    exact eq_union_image_of_isSlabOf h₀ hζ hoc hoc₁ hoc₂
  · rw [hh₁]
    exact eq_union_image_of_isSlabOf h₀ hζ hfr hfr₁ hfr₂

/-- A part between two heights at which no framing vector of the tangle differs from
`(0, -1, 0)` has the blackboard framing. -/
theorem IsSlabOf.isBlackboard {T : FramedTangleB a c} {X : FramedTangleB a' c'} {z₀ z₁ : ℝ}
    (h : X.IsSlabOf T z₀ z₁)
    (hT : ∀ q ∈ T.framing, q.1.2.2 ∈ Icc z₀ z₁ → q.2 = (0, -1, 0)) : X.IsBlackboard := by
  have key : ∀ q ∈ X.framing, q.2 = (0, -1, 0) := by
    rintro ⟨p, ν⟩ hq
    obtain ⟨hq', hz⟩ := (h.2.2.2 p ν).1 hq
    exact hT (p + (0, 0, z₀), ν) hq'
      ⟨by simpa using hz.1, by simpa using le_sub_iff_add_le.1 hz.2⟩
  exact ⟨fun i t ht => key _ (Or.inl ⟨i, t, ht, rfl⟩), fun j t => key _ (Or.inr ⟨j, t, rfl⟩)⟩

/-- A part reads the word of its window, without marks. -/
theorem IsSlabOf.isMorseWord {T : FramedTangleB a c} {X : FramedTangleB a' c'} {z₀ z₁ : ℝ}
    (h : X.IsSlabOf T z₀ z₁) (h0 : 0 ≤ z₀) (h1 : z₁ ≤ T.height)
    {w : List (Slab TangleB.RibbonCat.sig)} (hw : T.toTangleB.IsWordIn 0 T.width z₀ z₁ [] w) :
    X.toTangleB.IsMorseWord w :=
  hw.isMorseWord_of_slab h0 h1 h.1 h.2.1 h.2.2.1

/-- A part between two heights between which the tangle runs in the plane `y = 0` with vertical
directions consists of vertical strands. -/
theorem IsSlabOf.forall_mem_orientedCarrier {T : FramedTangleB a c} {X : FramedTangleB a' c'}
    {z₀ z₁ : ℝ} (h : X.IsSlabOf T z₀ z₁)
    (hT : ∀ q ∈ T.toTangleB.orientedCarrier, q.1.2.2 ∈ Icc z₀ z₁ →
      q.1.2.1 = 0 ∧ q.2.1 = 0 ∧ q.2.2.1 = 0) :
    ∀ q ∈ X.toTangleB.orientedCarrier, q.1.2.1 = 0 ∧ q.2.1 = 0 ∧ q.2.2.1 = 0 := by
  rintro ⟨p, v⟩ hq
  obtain ⟨hq', hz⟩ := (h.2.2.1 p v).1 hq
  have e := hT _ hq' ⟨by simpa using hz.1, by simpa using (le_sub_iff_add_le.1 hz.2)⟩
  simpa using e

/-- The sign words of the levels of a part are those of the tangle. -/
theorem IsSlabOf.isStrandWord {T : FramedTangleB a c} {X : FramedTangleB a' c'} {z₀ z₁ : ℝ}
    (h : X.IsSlabOf T z₀ z₁) {x₀ x₁ z : ℝ} (hz : z ∈ Icc z₀ z₁) {l : List Bool}
    (hl : T.toTangleB.IsStrandWord x₀ x₁ z l) : X.toTangleB.IsStrandWord x₀ x₁ (z - z₀) l := by
  have key := hl.of_orientedCarrier_window (S := X.toTangleB) (dx := 0) (dz := -z₀)
    (fun p v _ _ hpz => by
      rw [h.2.2.1]
      have e : p + ((0 : ℝ), (0 : ℝ), -z₀) + (0, 0, z₀) = p := by
        ext <;> simp
      rw [e]
      refine ⟨fun hpv => ⟨hpv, ?_⟩, fun hpv => hpv.1⟩
      show p.2.2 + -z₀ ∈ Icc 0 (z₁ - z₀)
      rw [hpz]
      exact ⟨by linarith [hz.1], by linarith [hz.2]⟩)
  simpa [sub_eq_add_neg] using key

end FramedTangleB
