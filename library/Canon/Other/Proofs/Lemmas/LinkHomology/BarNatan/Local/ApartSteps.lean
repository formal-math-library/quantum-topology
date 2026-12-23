import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.RimMotion
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Values.Window
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.ColumnMap
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.HeldMap
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.RenumberingMap
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.SimpleColumns

/-!
# The maps of columns apart from a disc are common to two surfaces

Two surfaces agree outside a disc, over whose time a simple elementary column takes place apart from
it.
Their maps of this column are common when generators over its disc give, on every outer picture
common to drawings of both, one map of held objects that carries the held maps of both, up to
renumberings over the first disc.

## Main definitions

* `LinkCobordism.HasApartSteps`.
-/

noncomputable section

open Set Filter

namespace Canon.LinkCobordism

open CategoryTheory BarNatan

variable {L₀ L₁ : Link}

/-- Over a simple elementary column during the time of a window of both surfaces and apart from its
disc, the two maps of generators carry, for every pair of sections of one outer picture, the held
maps to those of one outer picture by one map, the numbering of the rim following the surface. -/
def HasApartSteps (G G' : LinkCobordism L₀ L₁) : Prop :=
  ∀ (c : ℝ × ℝ) (r : ℝ) (s t : ℝ) (x : ℝ × ℝ) (r' : ℝ) (d : ℤ),
    AgreeOff G G' c r (Icc s t) → Disjoint (roundDisc x r') (roundDisc c r) →
    G.IsElementaryColumn x r' s t d → G'.IsElementaryColumn x r' s t d →
    G.IsSimpleColumn x r' s t → G'.IsSimpleColumn x r' s t →
    (∀ τ ∈ Icc s t, G.IsGenericOver τ (roundDisc c r) ∧ G'.IsGenericOver τ (roundDisc c r)) →
    (∃ a b, a ≤ s ∧ t ≤ b ∧ G.IsWindow c r a b ∧ G'.IsWindow c r a b) →
    ∀ {X X' : DrawnDiagram}, G.IsSliceAt s X.link → G'.IsSliceAt s X'.link →
      ∃ (Y Y' : DrawnDiagram) (K : G.ColumnCut x r' s t X.drawing Y.drawing)
        (K' : G'.ColumnCut x r' s t X'.drawing Y'.drawing) (g : K.discBracket ⟶ K.discBracket')
        (g' : K'.discBracket ⟶ K'.discBracket'), G.IsSliceAt t Y.link ∧ G'.IsSliceAt t Y'.link ∧
        IsDegreeGenerator (d + K.signShift) g ∧ IsDegreeGenerator (d + K'.signShift) g' ∧
        ∀ᶠ ρ in atTop, ∀ {n : ℕ} {P : OuterPicture n} (S : P.Section c r ρ X)
          (S' : P.Section c r ρ X'), (∀ i, ∃ Q, P.place i = .crossing Q) →
          ∃ P₂ : OuterPicture n, (∀ i, ∃ Q, P₂.place i = .crossing Q) ∧
            G.IsRimMotion c r s t P.rim P₂.rim ∧
            ∃ (S₂ : P₂.Section c r ρ Y) (S₂' : P₂.Section c r ρ Y')
              (σ : S.filling.code.bracket ℤ S.filling.isPlanar ⟶
                S₂.filling.code.bracket ℤ S₂.filling.isPlanar)
              (σ' : S'.filling.code.bracket ℤ S'.filling.isPlanar ⟶
                S₂'.filling.code.bracket ℤ S₂'.filling.isPlanar),
              VirtualTangleDiagram.IsRenumberingMap σ ∧ VirtualTangleDiagram.IsRenumberingMap σ' ∧
              ∀ {W : VirtualTangleDiagram n} (hW : W.IsPlanar),
                ∃ μ : P.heldObj hW ⟶ P₂.heldObj hW,
                  (∀ u, S.held hW u ≫ K.map g = μ ≫ S₂.held hW (u ≫ σ)) ∧
                  ∀ u, S'.held hW u ≫ K'.map g' = μ ≫ S₂'.held hW (u ≫ σ')

end Canon.LinkCobordism

end
