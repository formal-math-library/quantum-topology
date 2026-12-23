import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.PushRegion

/-!
# Regions between a part of each of two crossing sets

In a crossing of `S` and `T` a region is bounded by a compact connected part of each of the two
sets, on the positive sides of both bands, the parts meeting in a rim of common points at which the
region is the positive quadrant of the tube.

## Main definitions

* `Canon.Crossing.leftLine`, `Canon.Crossing.Pinch.lens`
* `Canon.Crossing.PieceRegion`
-/

noncomputable section

open Set Function Topology Filter

namespace Canon

namespace Crossing

variable {X : Type*} [TopologicalSpace X] {S T O : Set X}

/-- An open connected set with compact closure in `O` whose frontier is a compact connected part of
`S` and one of `T`, with the rim in common, and which lies on the positive sides of the bands and
is the positive quadrant in the tube at the rim. -/
structure PieceRegion (C : Crossing S T O) extends C.Rim where
  /-- The part of `S`. -/
  leftPart : Set (S ∩ O : Set X)
  /-- The part of `T`. -/
  rightPart : Set (T ∩ O : Set X)
  /-- The open region. -/
  inner : Set X
  rim_nonempty : rim.Nonempty
  isCompact_leftPart : IsCompact leftPart
  isCompact_rightPart : IsCompact rightPart
  isConnected_leftPart : IsConnected leftPart
  isConnected_rightPart : IsConnected rightPart
  isOpen_inner : IsOpen inner
  isConnected_inner : IsConnected inner
  isCompact_closure : IsCompact (closure inner)
  closure_subset : closure inner ⊆ O
  frontier_inner : frontier inner = Subtype.val '' leftPart ∪ Subtype.val '' rightPart
  inter_parts : Subtype.val '' leftPart ∩ Subtype.val '' rightPart = Subtype.val '' rim
  crossLeft_mem_iff : ∀ p ∈ rim, ∀ b : Ioo (-1 : ℝ) 1, |(b : ℝ)| < width →
    (C.crossLeft (p, b) ∈ leftPart ↔ 0 ≤ (b : ℝ))
  crossRight_mem_iff : ∀ p ∈ rim, ∀ a : Ioo (-1 : ℝ) 1, |(a : ℝ)| < width →
    (C.crossRight (p, a) ∈ rightPart ↔ 0 ≤ (a : ℝ))
  tube_mem_iff : ∀ p ∈ rim, ∀ a b : Ioo (-1 : ℝ) 1, |(a : ℝ)| < width → |(b : ℝ)| < width →
    (C.tube (p, a, b) ∈ inner ↔ 0 < (a : ℝ) ∧ 0 < (b : ℝ))
  left_mem_iff : ∀ y ∈ leftPart, (y : X) ∉ Subtype.val '' rim →
    ∀ᶠ q in 𝓝 (y, (⟨0, by simp⟩ : Ioo (-1 : ℝ) 1)), C.left q ∈ inner ↔ 0 < (q.2 : ℝ)
  right_mem_iff : ∀ y ∈ rightPart, (y : X) ∉ Subtype.val '' rim →
    ∀ᶠ q in 𝓝 (y, (⟨0, by simp⟩ : Ioo (-1 : ℝ) 1)), C.right q ∈ inner ↔ 0 < (q.2 : ℝ)

/-- A point of the first band at a height, clamped to the middle half. -/
def leftLine (C : Crossing S T O) (q : (S ∩ O : Set X) × ℝ) : X := C.left (q.1, halfClamp q.2)

/-- The open lens of a pinched product: the points of the first band strictly between the middle
and the depth. -/
def Pinch.lens {C : Crossing S T O} (P : C.Pinch) : Set X :=
  C.leftLine '' {q | 0 < q.2 ∧ q.2 < P.depth q.1}

namespace PieceRegion

variable {C : Crossing S T O} (R : C.PieceRegion)

theorem leftPart_subset : Subtype.val '' R.leftPart ⊆ closure R.inner :=
  (subset_union_left.trans R.frontier_inner.symm.subset).trans frontier_subset_closure

theorem rightPart_subset : Subtype.val '' R.rightPart ⊆ closure R.inner :=
  (subset_union_right.trans R.frontier_inner.symm.subset).trans frontier_subset_closure

/-- The part of `S` in the closed region. -/
def leftIncl : C(R.leftPart, closure R.inner) :=
  ⟨fun y => ⟨y.1.1, R.leftPart_subset (mem_image_of_mem _ y.2)⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩

/-- The part of `T` in the closed region. -/
def rightIncl : C(R.rightPart, closure R.inner) :=
  ⟨fun y => ⟨y.1.1, R.rightPart_subset (mem_image_of_mem _ y.2)⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩

end PieceRegion

end Crossing

end Canon

end
