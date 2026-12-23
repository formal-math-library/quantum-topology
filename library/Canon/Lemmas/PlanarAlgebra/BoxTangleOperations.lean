import Canon.Lemmas.PlanarAlgebra.BoxTangles
import Canon.PlanarAlgebra.Annular
import Canon.Skein.Planar.AnnularNetwork

/-!
# Operations on labelled planar tangles in the standard box

Jones multiplies planar tangles by putting one above the other, he adds a string on the right, and
he surrounds tangles with annular tangles.

## Main definitions

* `PlanarAlgebra.LabelledBoxTangle.IsProduct`: the product of two tangles.
* `PlanarAlgebra.LabelledBoxTangle.IsExtension`: a tangle with one more string on the right.
* `PlanarAlgebra.LabelledBoxTangle.IsInsertion`: a tangle is put into a box of another one.
* `PlanarAlgebra.LabelledAnnulusTangle`: labelled annular tangles.
* `PlanarAlgebra.LabelledAnnulusTangle.IsSurrounded`: a tangle is surrounded with an annular tangle.
* `PlanarAlgebra.LabelledAnnulusTangle.IsHoled`: the hole of an annular tangle is made a box.

## See more

* V. F. R. Jones, *Planar algebras, I*, Definitions 1.8 to 1.11.
-/

open Set

noncomputable section

namespace PlanarAlgebra

universe u

variable {L L' : ℕ → Type u} {j k k' : ℕ}

/-! ### Tangles -/

namespace LabelledBoxTangle

/-- The box `i'` of `T'` is the image of the box `i` of `T` under the map `a`, with its marked
points. -/
def IsImageBox (a : ℂ → ℂ) (T : LabelledBoxTangle L k) (i : T.Boxes) (T' : LabelledBoxTangle L' k')
    (i' : T'.Boxes) : Prop :=
  T'.box i' = a '' T.box i ∧
    ∀ (m : Fin (2 * T.size i.1)) (m' : Fin (2 * T'.size i'.1)), (m : ℕ) = m' →
      T'.mark i' m' = a (T.mark i m)

/-- The map that makes the standard box half as high and puts it into its upper half. -/
def toUpper (z : ℂ) : ℂ := ⟨z.re, (z.im + 1) / 2⟩

/-- The map that makes the standard box half as high and puts it into its lower half. -/
def toLower (z : ℂ) : ℂ := ⟨z.re, z.im / 2⟩

/-- The tangle `T` is the product of `T₁` and `T₂`: these are put into the upper and the lower half
of the standard box.

See more: jones-planar-algebras-i p.15 -/
structure IsProduct (T₁ T₂ T : LabelledBoxTangle L k) : Prop where
  strings : T.strings = toUpper '' T₁.strings ∪ toLower '' T₂.strings
  boxes : ∃ σ : T₁.Boxes ⊕ T₂.Boxes ≃ T.Boxes,
    (∀ i, T.boxLabel (σ (.inl i)) = T₁.boxLabel i ∧ T₁.IsImageBox toUpper i T (σ (.inl i))) ∧
      ∀ i, T.boxLabel (σ (.inr i)) = T₂.boxLabel i ∧ T₂.IsImageBox toLower i T (σ (.inr i))

/-- The tangle `T'` is the tangle `T` with the line from `(k + 1, 0)` to `(k + 1, 1)`.

See more: jones-planar-algebras-i p.16 -/
structure IsExtension (T : LabelledBoxTangle L k) (T' : LabelledBoxTangle L (k + 1)) : Prop where
  strings : T'.strings = T.strings ∪ {z | z.re = k + 1 ∧ z.im ∈ Icc 0 1}
  boxes : ∃ σ : T.Boxes ≃ T'.Boxes, ∀ i, T'.boxLabel (σ i) = T.boxLabel i ∧
    T.IsImageBox id i T' (σ i)

/-- A label, as the label of a box that is not a hole. -/
def someLabel (x : Sigma L) : Sigma (PlanarAlgebraB.Holed L) := ⟨x.1, some x.2⟩

/-- The tangle `T'` arises from `G` when the tangle `T` is put into the box `h`, which has the label
`none`, by the map `c`. All other boxes of `G` have labels in `L`. -/
structure IsInsertion (G : LabelledBoxTangle (PlanarAlgebraB.Holed L) k) (h : G.Boxes) (c : ℂ ≃ₜ ℂ)
    (T : LabelledBoxTangle L j) (T' : LabelledBoxTangle L k) : Prop where
  diffeo : IsOrientedDiffeo c
  boxLabel : G.boxLabel h = ⟨j, none⟩
  box : G.box h = c '' standardBox j
  mark : ∀ (m : Fin (2 * j)) (m' : Fin (2 * G.size h.1)), (m : ℕ) = m' →
    G.mark h m' = c (standardBoxMark j m)
  strings : T'.strings = G.strings ∪ c '' T.strings
  boxes : ∃ σ : {i // i ≠ h} ⊕ T.Boxes ≃ T'.Boxes,
    (∀ i, G.boxLabel i.1 = someLabel (T'.boxLabel (σ (.inl i))) ∧
      G.IsImageBox id i.1 T' (σ (.inl i))) ∧
      ∀ i, T'.boxLabel (σ (.inr i)) = T.boxLabel i ∧ T.IsImageBox c i T' (σ (.inr i))

end LabelledBoxTangle

/-! ### Annular tangles -/

/-- A labelled annular `j`–`k` tangle: a labelled planar network whose intersection with the annulus
`A_{j,k}` is an annular tangle with a label on each of its boxes.

See more: jones-planar-algebras-i p.16 -/
structure LabelledAnnulusTangle (L : ℕ → Type u) (j k : ℕ) extends LabelledPlanarNetwork L where
  /-- The part of the network in the annulus is an annular tangle. -/
  isAnnularTangle : toPlanarNetwork.IsAnnularTangle j k (toPlanarNetwork.carrier ∩ annulus j k)
  /-- There are labels for the boxes of the annular tangle. -/
  nonempty : ∀ i, chart i '' standardBox (size i) ⊆ annulus j k → Nonempty (L (size i))

namespace LabelledAnnulusTangle

/-- The map that makes the outer boundary of the annulus `A_{j,k}` the boundary of the standard
`k`-box. -/
def rescale (j : ℕ) (z : ℂ) : ℂ := ((j : ℝ) + 2)⁻¹ • (z + ⟨1 / 2, 1 / 2⟩)

variable (A : LabelledAnnulusTangle L j k)

/-- The union of the strings of an annular tangle. -/
def strings : Set ℂ :=
  A.curves.support ∩ annulus j k

/-- The boxes of an annular tangle: those boxes of the network that lie in the annulus. -/
def Boxes : Type :=
  {i : Fin A.b // A.chart i '' standardBox (A.size i) ⊆ annulus j k}

/-- The label of a box of an annular tangle, together with the size of the box. -/
def boxLabel (i : A.Boxes) : LabelSet L :=
  ⟨A.size i.1, A.label i.1 (A.nonempty i.1 i.2)⟩

/-- The box `i'` of a tangle is the box `i` of an annular tangle, rescaled, with its marked
points. -/
def IsRescaledBox (i : A.Boxes) (T : LabelledBoxTangle L' k) (i' : T.Boxes) : Prop :=
  T.box i' = rescale j '' (A.chart i.1 '' standardBox (A.size i.1)) ∧
    ∀ (m : Fin (2 * A.size i.1)) (m' : Fin (2 * T.size i'.1)), (m : ℕ) = m' →
      T.mark i' m' = rescale j (A.chart i.1 (standardBoxMark _ m))

/-- The tangle `T'` is the tangle `T` surrounded with the annular tangle `A`, and rescaled.

See more: jones-planar-algebras-i p.17 -/
structure IsSurrounded (T : LabelledBoxTangle L j) (T' : LabelledBoxTangle L k) : Prop where
  strings : T'.strings = rescale j '' (A.strings ∪ T.strings)
  boxes : ∃ σ : A.Boxes ⊕ T.Boxes ≃ T'.Boxes,
    (∀ i, T'.boxLabel (σ (.inl i)) = A.boxLabel i ∧ A.IsRescaledBox i T' (σ (.inl i))) ∧
      ∀ i, T'.boxLabel (σ (.inr i)) = T.boxLabel i ∧ T.IsImageBox (rescale j) i T' (σ (.inr i))

/-- The tangle `G` is the annular tangle `A`, rescaled, and the standard `j`-box in its hole is made
a box `h` with the label `none`. -/
structure IsHoled (G : LabelledBoxTangle (PlanarAlgebraB.Holed L) k) (h : G.Boxes) : Prop where
  boxLabel : G.boxLabel h = ⟨j, none⟩
  box : G.box h = rescale j '' standardBox j
  mark : ∀ (m : Fin (2 * j)) (m' : Fin (2 * G.size h.1)), (m : ℕ) = m' →
    G.mark h m' = rescale j (standardBoxMark j m)
  strings : G.strings = rescale j '' A.strings
  boxes : ∃ σ : A.Boxes ≃ {i // i ≠ h}, ∀ i,
    G.boxLabel (σ i).1 = LabelledBoxTangle.someLabel (A.boxLabel i) ∧ A.IsRescaledBox i G (σ i).1

end LabelledAnnulusTangle

end PlanarAlgebra

end
