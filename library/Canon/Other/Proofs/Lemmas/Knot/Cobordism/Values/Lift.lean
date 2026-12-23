import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Values.Independence

/-!
# Values in a theory over another

Let morphisms of one column theory be related to morphisms of another, so that each is related
to one at most, composites to composites, and each morphism of a column or a change of drawing in
the second is related to one in the first. Then each value in the second is related to a value in
the first, so where small columns absorb in the first they do in the second.

## Main results

* `LinkCobordism.ColumnTheory.HasValueWithin.exists_related`;
* `LinkCobordism.ColumnTheory.ColumnsAbsorb.of_related`.
-/

noncomputable section

open Set

namespace Canon.LinkCobordism.ColumnTheory

open CategoryTheory LinkHomology

variable {C C' : Type*} [Category C] [Category C'] {Θ : ColumnTheory C} {Θ' : ColumnTheory C'}
  {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁}

/-- A value is related to a value, if the morphisms of its columns and changes of drawing are. -/
theorem HasValueWithin.exists_related
    (Rel : ∀ {X Y : DrawnDiagram}, (Θ.obj X ⟶ Θ.obj Y) → (Θ'.obj X ⟶ Θ'.obj Y) → Prop)
    (hid : ∀ X, Rel (𝟙 (Θ.obj X)) (𝟙 (Θ'.obj X)))
    (hcomp : ∀ {X Y Z} {f : Θ.obj X ⟶ Θ.obj Y} {g : Θ.obj Y ⟶ Θ.obj Z}
      {f' : Θ'.obj X ⟶ Θ'.obj Y} {g' : Θ'.obj Y ⟶ Θ'.obj Z},
      Rel f f' → Rel g g' → Rel (f ≫ g) (f' ≫ g'))
    (hredraw : ∀ {X Y} {M : X.diagram.Relabelling Y.diagram}, IsRedrawing X Y M →
      ∀ {g' : Θ'.obj X ⟶ Θ'.obj Y}, Θ'.IsRelabelMap M g' → ∃ g, Θ.IsRelabelMap M g ∧ Rel g g')
    {P : ℝ × ℝ → ℝ → ℝ → ℝ → Prop} {a b : ℝ} {X Y : DrawnDiagram}
    (hcol : ∀ {c : ℝ × ℝ} {r s t : ℝ} {d : ℤ}, T.IsElementaryColumn c r s t d → P c r s t →
      Icc s t ⊆ Icc a b → ∀ {Y Z : DrawnDiagram}, T.IsSliceAt s Y.link → T.IsSliceAt t Z.link →
        ∀ (K : T.ColumnCut c r s t Y.drawing Z.drawing) {g' : Θ'.obj Y ⟶ Θ'.obj Z},
          Θ'.IsColumnMap K d g' → ∃ g, Θ.IsColumnMap K d g ∧ Rel g g')
    {φ' : Θ'.obj X ⟶ Θ'.obj Y} (h : Θ'.HasValueWithin T P a X b Y φ') :
    ∃ φ, Θ.HasValueWithin T P a X b Y φ ∧ Rel φ φ' := by
  induction h with
  | refl h => exact ⟨_, .refl h, hid _⟩
  | step init column hP hs K hg ih =>
    obtain ⟨φ, hφ, hrel⟩ := ih fun hel hP' hsub =>
      hcol hel hP' (hsub.trans (Icc_subset_Icc_right column.lt.le))
    obtain ⟨g, hg', hgrel⟩ := hcol column hP (Icc_subset_Icc_left init.le)
      init.isSliceAt_right hs K hg
    exact ⟨_, hφ.step column hP hs K hg', hcomp hrel hgrel⟩
  | redraw _ M hM hs hg ih =>
    obtain ⟨φ, hφ, hrel⟩ := ih hcol
    obtain ⟨g, hg', hgrel⟩ := hredraw hM hg
    exact ⟨_, hφ.redraw M hM hs hg', hcomp hrel hgrel⟩

/-- **Absorption passes to a related theory**, where over each elementary column some relation
takes each morphism to one at most and is kept by composition. -/
theorem ColumnsAbsorb.of_related (h : Θ.ColumnsAbsorb T)
    (hrel : ∀ {c : ℝ × ℝ} {r a b : ℝ} {d : ℤ}, T.IsElementaryColumn c r a b d →
      ∃ Rel : ∀ {X Y : DrawnDiagram}, (Θ.obj X ⟶ Θ.obj Y) → (Θ'.obj X ⟶ Θ'.obj Y) → Prop,
        (∀ {X Y} {f : Θ.obj X ⟶ Θ.obj Y} {f₁ f₂ : Θ'.obj X ⟶ Θ'.obj Y},
          Rel f f₁ → Rel f f₂ → f₁ = f₂) ∧
        (∀ X, Rel (𝟙 (Θ.obj X)) (𝟙 (Θ'.obj X))) ∧
        (∀ {X Y Z} {f : Θ.obj X ⟶ Θ.obj Y} {g : Θ.obj Y ⟶ Θ.obj Z}
          {f' : Θ'.obj X ⟶ Θ'.obj Y} {g' : Θ'.obj Y ⟶ Θ'.obj Z},
          Rel f f' → Rel g g' → Rel (f ≫ g) (f' ≫ g')) ∧
        (∀ {X Y} {M : X.diagram.Relabelling Y.diagram}, IsRedrawing X Y M →
          ∀ {g' : Θ'.obj X ⟶ Θ'.obj Y}, Θ'.IsRelabelMap M g' →
            ∃ g, Θ.IsRelabelMap M g ∧ Rel g g') ∧
        ∀ {c' : ℝ × ℝ} {r' s t : ℝ} {d' : ℤ}, T.IsElementaryColumn c' r' s t d' →
          Icc s t ⊆ Icc a b → ∀ {X Y : DrawnDiagram}, T.IsSliceAt s X.link →
            T.IsSliceAt t Y.link →
            ∀ (K : T.ColumnCut c' r' s t X.drawing Y.drawing) {g' : Θ'.obj X ⟶ Θ'.obj Y},
              Θ'.IsColumnMap K d' g' → ∃ g, Θ.IsColumnMap K d' g ∧ Rel g g') :
    Θ'.ColumnsAbsorb T := by
  intro c r a b d hel X Y hX hY K g' hg'
  obtain ⟨Rel, huniq, hid, hcomp, hredraw, hcol⟩ := hrel hel
  obtain ⟨g, hg, hgrel⟩ := hcol hel subset_rfl hX hY K hg'
  obtain ⟨δ, hδ, R, habs⟩ := h hel hX hY K hg
  refine ⟨δ, hδ, R, fun φ' hφ' => ?_⟩
  obtain ⟨φ, hφ, hφrel⟩ := hφ'.exists_related Rel hid hcomp hredraw
    fun hel' _ hsub _ _ hs ht K' _ hg'' => hcol hel' hsub hs ht K' hg''
  exact huniq (habs φ hφ ▸ hφrel) hgrel

end Canon.LinkCobordism.ColumnTheory

end
