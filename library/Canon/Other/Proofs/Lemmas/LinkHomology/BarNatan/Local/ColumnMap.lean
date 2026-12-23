import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.ColumnCut
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.KhSimple.Moves
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.SlotMaps

/-!
# The map of a column

A map of the brackets of the two pieces over the disc of a column, put into the cuts of the
diagrams drawn at its two ends with the identities at the crossings outside, gives a map of their
formal complexes up to homotopy and sign. It sees the map over the disc up to homotopy and sign
only, so generators of one degree give one map. The gradings of the brackets are shifted by the
signs of the crossings, so a map over the disc of a piece of surface of degree `d` has degree
`d` plus the difference of the sums of these signs.

## Main definitions

* `LinkCobordism.ColumnCut.map`: the map;
* `LinkCobordism.ColumnCut.signShift`: the difference of the sums of signs over the disc.

## Main results

* `LinkCobordism.ColumnCut.map_congr`, `LinkCobordism.ColumnCut.map_eq_of_isDegreeGenerator`.
-/

noncomputable section

namespace Canon

open CategoryTheory BarNatan

namespace LinkCobordism.ColumnCut

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {centre : ℝ × ℝ} {radius a b : ℝ}
  {X Y : DrawnDiagram} (K : T.ColumnCut centre radius a b X.drawing Y.drawing)

/-- The number of the hole at the disc. -/
abbrev discHole : Fin (1 + K.numOutside) :=
  Fin.castAdd K.numOutside 0

/-- The complex of the piece over the disc at the first time. -/
abbrev discBracket : CochainComplex (Mat_ (UndottedCob ℤ (K.numEnds K.discHole))) ℤ :=
  (K.tangle K.discHole).bracket ℤ (K.isPlanar _)

/-- The complex of the piece over the disc at the last time. -/
abbrev discBracket' : CochainComplex (Mat_ (UndottedCob ℤ (K.numEnds K.discHole))) ℤ :=
  (K.tangle' K.discHole).bracket ℤ (K.isPlanar' _)

/-- The sum of the signs of the crossings over the disc at the first time less that at the last
time: by this much the degree of a map over the disc exceeds that of its piece of surface. -/
abbrev signShift : ℤ :=
  (K.tangle K.discHole).signSum - (K.tangle' K.discHole).signSum

/-- The map of the formal complexes of the diagrams at the two ends given by a map over the
disc. -/
def map (g : K.discBracket ⟶ K.discBracket') : X.undottedBracket ℤ ⟶ Y.undottedBracket ℤ :=
  (toKobUpToSign ℤ).map (K.cut.map K.cut' X.drawing.isPlanar_ofLinkDiagram
    Y.drawing.isPlanar_ofLinkDiagram
    (slotFamily (hT := K.isPlanar) (hT' := K.isPlanar') K.discHole g))

/-- Maps over the disc homotopic up to sign give one map. -/
theorem map_congr {f g : K.discBracket ⟶ K.discBracket'}
    (h : Nonempty (Homotopy f g) ∨ Nonempty (Homotopy f (-g))) : K.map f = K.map g := by
  refine K.cut.toKobUpToSign_map_congr K.cut' _ _ fun i => ?_
  rcases eq_or_ne i K.discHole with rfl | hi
  · rw [slotFamily_self, slotFamily_self]
    exact h
  · rw [slotFamily_of_ne hi, slotFamily_of_ne hi]
    exact .inl ⟨Homotopy.refl _⟩

/-- Generators of one degree give one map. -/
theorem map_eq_of_isDegreeGenerator {d : ℤ} {f g : K.discBracket ⟶ K.discBracket'}
    (hf : IsDegreeGenerator d f) (hg : IsDegreeGenerator d g) : K.map f = K.map g :=
  K.map_congr (hf.homotopic_or_homotopic_neg hg)

end LinkCobordism.ColumnCut

end Canon
