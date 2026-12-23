/-
A straight return as a path of passages.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.StraightTurn
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.TwoLevels

/-!
# The passages of a straight return

Where a part of a return of a circle is straight, with stretches before and after it or none, the
circle crosses each strip on the way by one passage, between the ends through gaps, and these
crossings are pieces of the parts with the windings of their rises.

## Main results

* `Manifold3.SeifertIsotopy.IsStraightReturn.mem_crossingEnds`
* `Manifold3.SeifertIsotopy.IsStraightReturn.isPiece`
-/

open Set Function Filter Topology
open scoped Real

noncomputable section

namespace Manifold3.SeifertIsotopy

namespace IsStraightReturn

variable {M : Type*} [TopologicalSpace M] {L A A' D D' : Set M} {α β : Fin 3 → ℤ}
  {F : LevelFrame L A A' D D' α β} {γ : C(ℝ, L)} {a a₁ b₁ b : ℝ} {c : ℝ → ℂ} {k P : ℤ} {s : ℤ → ℝ}

/-- A time between the ends is strictly between. -/
theorem mem_Ioo (hs : IsStraightReturn c a₁ b₁ k P s) (ha : a ≤ a₁) (hb : b₁ ≤ b) {j : ℤ}
    (h0 : 0 < j) (h1 : j < 2 * P) : s j ∈ Ioo a b :=
  ⟨ha.trans_lt (hs.first ▸ hs.lt_of_lt le_rfl h0 h1.le),
    (hs.last ▸ hs.lt_of_lt h0.le h1 le_rfl : s j < b₁).trans_le hb⟩

variable (h : F.IsReturn (fun t => (γ t : M)) a b c) (hs : IsStraightReturn c a₁ b₁ k P s)
  (ha : a ≤ a₁) (hb : b₁ ≤ b)
include h hs ha hb

/-- Each crossing of a strip is a passage. -/
theorem isPassage {j : ℤ} (h0 : 0 ≤ j) (h1 : j < 2 * P) :
    F.IsPassage γ (k + j) (s j) (s (j + 1)) c := by
  have hle : Icc (s j) (s (j + 1)) ⊆ Icc a b := Icc_subset_Icc
    (ha.trans (hs.first ▸ hs.le_of_le le_rfl h0 h1.le))
    ((hs.le_of_le (by omega) (show j + 1 ≤ 2 * P by omega) le_rfl).trans (hs.last.le.trans hb))
  refine ⟨hs.lt_succ j h0 h1, h.continuousOn.mono hle, fun t ht => ?_, fun t ht => ?_,
    .inl (hs.re_eq j h0 h1.le), .inr ?_⟩
  · simpa using hs.re_mem j h0 h1 t ht
  · exact (h.lift t ⟨(hle (left_mem_Icc.2 (hs.lt_succ j h0 h1).le)).1.trans_lt ht.1,
      ht.2.trans_le (hle (right_mem_Icc.2 (hs.lt_succ j h0 h1).le)).2⟩).2
  · rw [hs.re_eq (j + 1) (by omega) (by omega)]
    push_cast
    ring

/-- Between the ends the heights are in gaps. -/
theorem isGap {j : ℤ} (h0 : 0 < j) (h1 : j < 2 * P) : IsGap (c (s j)).im :=
  isGap_of_notMem_spots (hs.re_eq j h0.le h1.le) (h.lift _ (hs.mem_Ioo ha hb h0 h1)).1

/-- The heights of a chord of the path. -/
theorem mem_crossingEnds {j : ℤ} (h0 : 0 ≤ j) (h1 : j < 2 * P) :
    ((c (s j)).im, (c (s (j + 1))).im) ∈ F.crossingEnds γ (k + j) := by
  refine ⟨_, _, c, hs.isPassage h ha hb h0 h1, .inl ⟨Complex.ext ?_ rfl, Complex.ext ?_ rfl⟩⟩
  · exact hs.re_eq j h0 h1.le
  · rw [hs.re_eq (j + 1) (by omega) (by omega)]
    push_cast
    ring

/-- **A crossing between the ends is a piece** with the winding of its rise. -/
theorem isPiece {i : Fin 3} {W : M → Circle} (hW : F.IsPartTurn i W) {j : ℤ} (h0 : 0 < j)
    (h1 : j + 1 < 2 * P) (hk : stripPart (k + j) = i) :
    F.IsPiece (fun t => (γ t : M)) i (s j) (s (j + 1)) ∧
      HasWinding W (fun t => (γ t : M)) (s j) (s (j + 1))
        (α i + β i * (⌊(c (s (j + 1))).im⌋ - ⌊(c (s j)).im⌋)) := by
  simpa using h.isPiece_passage hW hk (t₁ := s j) (t₂ := s (j + 1))
    (hs.mem_Ioo ha hb h0 (by omega)).1 (hs.lt_succ j h0.le (by omega))
    (hs.mem_Ioo ha hb (j := j + 1) (by omega) h1).2
    (fun t ht => by simpa using hs.re_mem j h0.le (by omega) t ht) (x₁ := 0) (x₂ := 1) (.inl rfl)
    (.inr rfl) (by rw [hs.re_eq j h0.le (by omega)]; push_cast; ring)
    (by rw [hs.re_eq (j + 1) (by omega) (by omega)]; push_cast; ring)

end IsStraightReturn

end Manifold3.SeifertIsotopy
