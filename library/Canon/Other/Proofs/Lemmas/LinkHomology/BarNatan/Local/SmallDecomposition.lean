import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.EventColumn
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Values.SmallValues
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.Lawful
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.MorseEventGenerator
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.MoveEventGenerator
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.PlanarStep

/-!
# Fine surfaces have values by small columns

About every event of a fine surface there is a small elementary column with generators over its
disc: at a non-degenerate critical point by discs between crossingless tangles, at a move by the
simple complexes of trivial tangles. So the formal theory gives values by arbitrarily small
columns.

## Main results

* `LinkCobordism.IsFine.exists_generatorColumn`: about every event there are small elementary
  columns with generators over their discs;
* `LinkCobordism.IsFine.hasSmallValues`.
-/

noncomputable section

open Set

namespace Canon.LinkCobordism

open CategoryTheory BarNatan LinkHomology

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {t δ : ℝ}

/-- About every event of a fine surface there are elementary columns with discs and intervals as
small as desired and generators over their discs. -/
theorem IsFine.exists_generatorColumn (hT : T.IsFine) (ht : t ∈ Icc (0 : ℝ) 1)
    (h : ¬ T.IsGenericOver t univ) (hδ : 0 < δ) :
    ∃ (x : ℝ × ℝ) (r a b : ℝ) (d : ℤ), r < δ ∧ t - δ < a ∧ a < t ∧ t < b ∧ b < t + δ ∧
      ¬ T.IsGenericOver t {x} ∧ T.IsElementaryColumn x r a b d ∧
        ∀ {X Y : DrawnDiagram}, T.IsSliceAt a X.link → T.IsSliceAt b Y.link →
          ∀ K : T.ColumnCut x r a b X.drawing Y.drawing,
            ∃ g : K.discBracket ⟶ K.discBracket', IsDegreeGenerator (d + K.signShift) g := by
  rcases hT.event t ht h with ⟨p, rfl, hp, hv, halone, hgen⟩ | ⟨a, b, F, s, hF, hs, he, hev⟩
  · obtain ⟨r, a, b, d, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ :=
      hT.exists_morseEventColumn hp hv halone hgen hδ
    exact ⟨_, r, a, b, d, h₁, h₂, h₃, h₄, h₅, fun hx => h (union_compl_self {shadowPoint p} ▸
      hx.union hgen), h₆, h₇⟩
  · obtain ⟨x, r, a, b, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ :=
      hT.exists_moveColumn ht h hF hs he hev hδ
    exact ⟨x, r, a, b, 0, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩

/-- A fine surface has values by arbitrarily small columns. -/
theorem IsFine.hasSmallValues (hT : T.IsFine) : T.HasSmallValues :=
  ColumnTheory.hasSmallValues_of_isFine isLawful_formalKhTheory hT fun _ ht h _ hδ =>
    let ⟨x, r, a, b, d, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := hT.exists_generatorColumn ht h hδ
    ⟨x, r, a, b, d, h₁, h₂, h₃, h₄, h₅, h₆, h₇, fun hX hY K =>
      let ⟨g, hg⟩ := h₈ hX hY K
      ⟨_, g, hg, rfl⟩⟩

end Canon.LinkCobordism
