/-
Framed tangles of a box and the column of a picture chart: elementary facts for the assembly.
-/
import Canon.Lemmas.Skein.BigonPictureTranslate

/-!
# Moves, equality off a set and empty columns

Elementary facts used when the pictures of a relation are carried along the box: framed tangles
which are the same framed set off a set are the same off every larger set
(`Skein.Bigon.EqOff.mono`), a move does not change the box (`Skein.Bigon.IsMoveOf.width_eq`,
`Skein.Bigon.IsMoveOf.height_eq`), and a framed tangle which does not meet the column of a chart
has a regular column (`Skein.Bigon.isRegularColumn_of_forall_notMem`).
-/

open Set

noncomputable section

namespace Skein.Bigon

variable {a c a' c' : ℕ} {f : ℝ → ℝ} {Z κ : ℝ}

/-- Framed tangles which are the same framed set off a set are the same framed set off every
larger set. -/
theorem EqOff.mono {B : FramedTangleB a c} {B' : FramedTangleB a' c'} {K K' : Set (ℝ × ℝ × ℝ)}
    (h : EqOff B B' K) (hK : K ⊆ K') : EqOff B B' K' :=
  ⟨h.1, h.2.1, fun x hx => h.2.2 x fun hx' => hx (hK hx')⟩

/-- A move does not change the width of the box. -/
theorem IsMoveOf.width_eq {J : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)}
    {B B' : FramedTangleB a c} (h : IsMoveOf J B B') : B'.width = B.width :=
  h.1.toTangleB.width_eq.symm

/-- A move does not change the height of the box. -/
theorem IsMoveOf.height_eq {J : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)}
    {B B' : FramedTangleB a c} (h : IsMoveOf J B B') : B'.height = B.height :=
  h.1.toTangleB.height_eq.symm

/-- A framed tangle which does not meet the column over the square of half side `5/2` of a chart
has a regular column. -/
theorem isRegularColumn_of_forall_notMem {B : FramedTangleB a c}
    (h : ∀ x ∈ B.framing, x.1 ∉ pictureColumn f Z κ (5 / 2)) : IsRegularColumn f Z κ B := by
  have hj : ∀ j ∈ B.toTangleB.jets, j.1 ∉ pictureColumn f Z κ (5 / 2) := by
    intro j hjm
    obtain ⟨q, hq, e⟩ := B.exists_mem_framing_of_mem_jets hjm
    rw [← e]
    exact h q hq
  have hc : ∀ p ∈ B.toTangleB.carrier, p ∉ pictureColumn f Z κ (5 / 2) := by
    intro p hp
    rcases hp with hp | hp
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hp
      obtain ⟨t, ht, rfl⟩ := hi
      exact h (B.arc i t, B.arcFrame i t) (Or.inl ⟨i, t, ht, rfl⟩)
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hp
      obtain ⟨t, rfl⟩ := hj
      exact h (B.circle j t, B.circleFrame j t) (Or.inr ⟨j, t, rfl⟩)
  exact ⟨fun j hjm hjc => absurd hjc (hj j hjm), fun p hp q _ hpc => absurd hpc (hc p hp),
    fun p hp hpc => absurd hpc (hc p hp), fun p hp hpc => absurd hpc (hc p hp)⟩

end Skein.Bigon
