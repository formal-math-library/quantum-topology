/-
The value of a cutting of a diagram with a mark, through the bridge of the mark.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.CutMarkVal
import Canon.Lemmas.RibbonGraph.EvalLaws.MarkRetract

/-!
# The value of a cutting through the bridge of a mark

Let `c` be a mark of a ribbon diagram `W` without annular ribbons, whose two legs are bases of
different ribbons, and let `X` be a cutting of `W` whose bands meet no square below their
attaching edges. The value of `X` is the value of a diagram `Y` without coupons, after the plugs
of the other coupons: the ribbons of `Y` are those of the diagram cut along the tails of `X`,
without the continuations of the two legs of the mark, and the bridge of the mark between the
two splices.

The cup that joins the two feet of the mark gives the value
(`RibbonGraphB.Diagram.IsMark.exists_isCupJoin_val`), and the finger that the two continuations
form with the cup is retracted into the square of the mark
(`RibbonGraphB.Diagram.IsMark.exists_retract`).

* `RibbonGraphB.Diagram.IsMark.exists_joined_of_order`: the statement.
-/

open CategoryTheory MonoidalCategory Set Autonomous Autonomous.WordCat

universe v u

noncomputable section

namespace RibbonGraphB

variable {V : Type u} [Category.{v} V] [Preadditive V] [MonoidalCategory V]
  [MonoidalPreadditive V] [BraidedCategory V] [RightRigidCategory V]

namespace Diagram

variable {A B : Boundary V} {θ : 𝟭 V ≅ 𝟭 V} (hθ : TensorCat.IsRibbon θ)

/-- **The value of a cutting through the bridge of a mark.** Let `c` be a mark of a diagram `W`
without annular ribbons whose two legs are bases of different ribbons, and `X` a cutting of `W`,
off the squares, in whose order the coupons `σ₁` come before `c` and the coupons `σ₂` after it.
For every small splicing width `δ`, every diagram `G` that is `W` cut along the tails of `X`
with the width `δ`, and every boundary `A''` that is the bottom of `G` without the two feet of
the mark, there is a diagram `Y` without coupons and without annular ribbons, over `A''`, such
that the value of `X` is the value of `Y` after the plugs of the coupons `σ₁ ++ σ₂`, and such
that every jet of a ribbon of `Y` is a jet of `G` away from the continuations of the two legs of
the mark after the splices, or a jet of the bridge of the mark between the splices. -/
theorem IsMark.exists_joined_of_order {W : Diagram A B} {c : Fin W.graph.coupons} {x₀ x₁ : ℝ}
    (hm : W.IsMark c x₀ x₁) (hann : ∀ ρ, W.graph.annular ρ = false)
    (hne : ∀ b t : Fin W.graph.ribbons × Bool, W.graph.legs c false = [b] →
      W.graph.legs c true = [t] → b.1 ≠ t.1)
    (X : W.Cutting)
    (hoff : ∀ c₁ c₂ (q : ℝ × ℝ), q ∈ (X.tails c₁).band → q.2 < 0 →
      (X.tails c₁).chart q ∉ W.plaque c₂ '' unitSquare)
    {σ₁ σ₂ : List (Fin W.graph.coupons)} (hσ : X.order = σ₁ ++ c :: σ₂)
    (i : Fin (W.graph.legs c false).length) (j : Fin (W.graph.legs c true).length)
    (hA : A.IsCentred) (hB : B.IsCentred) :
    ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Ioo 0 δ₀, ∀ G : Diagram X.bottom B,
      G.HasStrands W.graph.cut (X.tails.cutStrand δ) (X.tails.cutFraming δ) →
      ∀ {A'' : Boundary V} (hA'' : A''.IsCentred)
        (_ : ∀ a, a ∈ A''.pts ↔ a ∈ X.bottom.pts ∧ a.1 ≠ (X.tails.foot ⟨c, false, i⟩).1 ∧
          a.1 ≠ (X.tails.foot ⟨c, true, j⟩).1)
        (hw : A''.colWord = A.colWord ++ W.footWords (σ₁ ++ σ₂)),
      ∃ (Y : Diagram A'' B) (h0 : Y.graph.coupons = 0),
        X.val hθ (W.plug θ) hA hB =
          W.plugInsert (W.plug θ) (σ₁ ++ σ₂) hw ≫ Y.freeVal hθ h0 hA'' hB ∧
        (∀ ρ, Y.graph.annular ρ = false) ∧
        ∀ z ∈ Y.figure.1,
          (z ∈ G.figure.1 ∧
            z.1 ∉ X.tails.cont ⟨c, false, i⟩ '' Ioc (2 * δ) (X.tails.lead ⟨c, false, i⟩) ∧
            z.1 ∉ X.tails.cont ⟨c, true, j⟩ '' Ioc (2 * δ) (X.tails.lead ⟨c, true, j⟩)) ∨
          ∃ η ∈ Icc (2 * δ * X.tails.legSpeed ⟨c, false, i⟩)
              (1 - 2 * δ * X.tails.legSpeed ⟨c, true, j⟩),
            z ∈ X.tails.bridgeJets δ ⟨c, false, i⟩ ⟨c, true, j⟩ η := by
  obtain ⟨δ₁, hδ₁, hval⟩ := hm.exists_isCupJoin_val hθ hann hne X hσ i j hA hB
  obtain ⟨δ₂, hδ₂, hret⟩ := hm.exists_retract hann X.tails X.isClear hoff i j hB
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun δ hδ G hG A'' hA'' hpts hw => ?_⟩
  obtain ⟨z₀, z₁, d, E, hz₁, hsite, hE, hv⟩ :=
    hval δ ⟨hδ.1, hδ.2.trans_le (min_le_left _ _)⟩ G hG hA'' hpts hw
  obtain ⟨Y, h0, hcls, hannY, hjets⟩ :=
    hret δ ⟨hδ.1, hδ.2.trans_le (min_le_right _ _)⟩ G hG X.isCut.pts_eq z₀ z₁ d hz₁ hsite hA'' E
      hE
  refine ⟨Y, h0, ?_, hannY, hjets⟩
  rw [hv, freeVal, freeVal, hcls]

end Diagram

end RibbonGraphB

end
