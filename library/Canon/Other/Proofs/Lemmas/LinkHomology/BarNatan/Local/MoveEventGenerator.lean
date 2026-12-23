import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.MoveTangles
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.ColumnMap
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.DescendingColumn

/-!
# Generators over the discs of moves

During a small column about a cusp, tangency or triple point of the moving slices of a fine
surface the codes over the disc are equivalent by moves and descending at the start, so the
brackets at its two ends have a generator.

## Main results

* `LinkCobordism.IsFine.exists_moveColumn`.
-/

noncomputable section

open Set

namespace Canon

open BarNatan

namespace LinkCobordism

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {t : ℝ}

/-- About a cusp, tangency or triple point of the moving slices of a fine surface there are
elementary columns of degree zero with discs and intervals as small as desired and generators
over their discs. -/
theorem IsFine.exists_moveColumn (hT : T.IsFine) (ht : t ∈ Icc (0 : ℝ) 1)
    (hn : ¬ T.IsGenericOver t univ) {a₀ b₀ s : ℝ} {F : CurveFamily}
    (hF : T.IsSliceFamily a₀ b₀ F) (hs : s ∈ Ioo (0 : ℝ) 1) (he : a₀ + s * (b₀ - a₀) = t)
    (hev : (∃ x, F.IsCuspAt s x) ∨ (∃ x y, F.IsTangencyAt s x y) ∨ ∃ x y z, F.IsTripleAt s x y z)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (x : ℝ × ℝ) (r a b : ℝ), r < δ ∧ t - δ < a ∧ a < t ∧ t < b ∧ b < t + δ ∧
      ¬ T.IsGenericOver t {x} ∧ T.IsElementaryColumn x r a b 0 ∧
        ∀ {X Y : DrawnDiagram}, T.IsSliceAt a X.link → T.IsSliceAt b Y.link →
          ∀ K : T.ColumnCut x r a b X.drawing Y.drawing,
            ∃ g : K.discBracket ⟶ K.discBracket', IsDegreeGenerator (0 + K.signShift) g := by
  obtain ⟨x, r, a, b, hr, hta, hat, htb, hbt, hover, hel, hw, hmoves⟩ :=
    hT.exists_moveTangleColumn ht hn hF hs he hev hδ
  refine ⟨x, r, a, b, hr, hta, hat, htb, hbt, hover, hel, fun {X Y} hX hY K => ?_⟩
  have hbase : (K.tangle K.discHole).HasGenerator (K.tangle K.discHole) 0 :=
    ⟨K.isPlanar _, K.isPlanar _, _, by simpa using K.isDegreeGenerator_id hw hX⟩
  obtain ⟨_, _, g, hg⟩ := hbase.moveEquiv (.refl _) (hmoves hX hY K)
  exact ⟨g, hg⟩

end LinkCobordism

end Canon

end
