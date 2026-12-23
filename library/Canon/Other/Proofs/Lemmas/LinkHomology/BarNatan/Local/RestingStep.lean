import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Values.RestingStep
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.Lawful

/-!
# A step over one disc has a stable value

Where the slices rest outside the disc of a column that stays elementary under small shifts, the
map of a pair of cuts by a generator of the degree of the column is a stable value: a nearby
surface with the same slices at the two times has that pair of cuts with another motion.

## Main results

* `LinkCobordism.ColumnCut.isStableValue_map`;
* `LinkCobordism.ColumnCut.isStableValue_map_of_isotopy`: for isotopy windows.
-/

noncomputable section

open Set

namespace Canon.LinkCobordism.ColumnCut

open CategoryTheory BarNatan LinkHomology

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r a b : ℝ} {X Y : DrawnDiagram}
  (K : T.ColumnCut c r a b X.drawing Y.drawing)

/-- The map of a resting column that stays elementary, by a generator, is a stable value. -/
theorem isStableValue_map (hcol : T.IsColumn c r a b) (hL : T.IsSliceAt a X.link)
    (hL' : T.IsSliceAt b Y.link)
    (hrest : ∀ t ∈ Icc a b, ∀ x, (x 0, x 1) ∉ openRoundDisc c r →
      ((x, t) ∈ T.carrier ↔ x ∈ X.link.image)) {d : ℤ}
    (hstable : ∃ ε > 0, ∀ w, IsSmallShift ε w → ∀ S : LinkCobordism L₀ L₁,
      S.carrier = (fun q => q + w q) '' T.carrier → S.IsElementaryColumn c r a b d)
    {g : K.discBracket ⟶ K.discBracket'} (hg : IsDegreeGenerator (d + K.signShift) g) :
    T.IsStableValue a X b Y (K.map g) :=
  isLawful_formalKhTheory.isStableValue_of_resting hcol hL hL' hrest hstable ⟨g, hg, rfl⟩

/-- The map of a resting isotopy window by a generator of the degree of the shift of signs is a
stable value. -/
theorem isStableValue_map_of_isotopy (hcol : T.IsColumn c r a b)
    (h : T.IsIsotopyWindow c r a b) (hL : T.IsSliceAt a X.link) (hL' : T.IsSliceAt b Y.link)
    (hrest : ∀ t ∈ Icc a b, ∀ x, (x 0, x 1) ∉ openRoundDisc c r →
      ((x, t) ∈ T.carrier ↔ x ∈ X.link.image))
    {g : K.discBracket ⟶ K.discBracket'} (hg : IsDegreeGenerator K.signShift g) :
    T.IsStableValue a X b Y (K.map g) :=
  isLawful_formalKhTheory.isStableValue_of_isotopyWindow hcol hL hL' hrest h
    ⟨g, (zero_add K.signShift).symm ▸ hg, rfl⟩

end Canon.LinkCobordism.ColumnCut
