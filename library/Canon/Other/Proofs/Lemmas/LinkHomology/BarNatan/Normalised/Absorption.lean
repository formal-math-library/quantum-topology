import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Values.Lift
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Values.SweptColumn
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.CircleFreeEnds
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Normalised.Theory

/-!
# Columns absorb small columns with normalised maps

Let the value multiply on the right by a map of a column whose piece at the first time is arcs
alone, and on the left by one whose piece at the last time is. During an elementary column all
elementary columns are of the one sort or all of the other, so values there are normalised classes
of the values up to sign: absorption and the stable values of steps pass to the normalised theory.

## Main definitions

* `LinkCobordism.IsRightFactor`, `LinkCobordism.IsLeftFactor`, `LinkCobordism.MultipliesAtColumns`.

## Main results

* `LinkCobordism.IsElementaryColumn.exists_isNormalisedOf`: values during a column;
* `LinkCobordism.columnsAbsorb_normalisedTheory`;
* `LinkCobordism.isStableValue_normalisedTheory`.
-/

noncomputable section

open Set

namespace Canon.LinkCobordism

open CategoryTheory BarNatan LinkHomology VirtualTangleDiagram

variable (col : DrawnColouring)

/-- Values multiply when `g` follows. -/
def IsRightFactor (X Y : DrawnDiagram) (g : drawnBracket X ⟶ drawnBracket Y) : Prop :=
  ∀ W (f : drawnBracket W ⟶ drawnBracket X), colourPairing (col W) (col Y) (f ≫ g) =
    colourPairing (col W) (col X) f * colourPairing (col X) (col Y) g

/-- Values multiply when `f` comes first. -/
def IsLeftFactor (X Y : DrawnDiagram) (f : drawnBracket X ⟶ drawnBracket Y) : Prop :=
  ∀ Z (g : drawnBracket Y ⟶ drawnBracket Z), colourPairing (col X) (col Z) (f ≫ g) =
    colourPairing (col X) (col Y) f * colourPairing (col Y) (col Z) g

/-- Values multiply on the right by maps of columns that begin with arcs alone over the disc, on
the left by those of columns that end so, and on both sides by maps of changes of drawing. -/
structure MultipliesAtColumns : Prop where
  /-- A column that begins with arcs alone. -/
  right : ∀ {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r a b : ℝ} {X Y : DrawnDiagram}
    (K : T.ColumnCut c r a b X.drawing Y.drawing), T.IsColumn c r a b → T.IsSliceAt a X.link →
      T.IsSliceAt b Y.link → IsEmpty (Fin (K.tangle K.discHole).numFreeCircles) →
      (∀ x, ∃ o, generatedSetoid (K.tangle K.discHole).edge (K.tangle K.discHole).opposite x
        (Sum.inr o)) → ∀ g : K.discBracket ⟶ K.discBracket',
        IsRightFactor col X Y (K.cut.map K.cut' X.drawing.isPlanar_ofLinkDiagram
          Y.drawing.isPlanar_ofLinkDiagram
          (slotFamily (hT := K.isPlanar) (hT' := K.isPlanar') K.discHole g))
  /-- A column that ends with arcs alone. -/
  left : ∀ {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r a b : ℝ} {X Y : DrawnDiagram}
    (K : T.ColumnCut c r a b X.drawing Y.drawing), T.IsColumn c r a b → T.IsSliceAt a X.link →
      T.IsSliceAt b Y.link → IsEmpty (Fin (K.tangle' K.discHole).numFreeCircles) →
      (∀ x, ∃ o, generatedSetoid (K.tangle' K.discHole).edge (K.tangle' K.discHole).opposite x
        (Sum.inr o)) → ∀ g : K.discBracket ⟶ K.discBracket',
        IsLeftFactor col X Y (K.cut.map K.cut' X.drawing.isPlanar_ofLinkDiagram
          Y.drawing.isPlanar_ofLinkDiagram
          (slotFamily (hT := K.isPlanar) (hT' := K.isPlanar') K.discHole g))
  /-- A change of drawing. -/
  redraw : ∀ {X Y : DrawnDiagram} {M : X.diagram.Relabelling Y.diagram}, IsRedrawing X Y M →
    ∀ {ψ}, (MovieStep.relabel M).IsFormalStepMap ℤ X.drawing.isPlanar_ofLinkDiagram
      Y.drawing.isPlanar_ofLinkDiagram ψ → IsRightFactor col X Y ψ ∧ IsLeftFactor col X Y ψ

variable {col}

theorem IsRightFactor.comp {X Y Z : DrawnDiagram} {f : drawnBracket X ⟶ drawnBracket Y}
    {g : drawnBracket Y ⟶ drawnBracket Z} (hf : IsRightFactor col X Y f)
    (hg : IsRightFactor col Y Z g) :
    IsRightFactor col X Z (f ≫ g) := fun W e => by
  rw [← Category.assoc, hg W, hf W, hg X f, mul_assoc]

theorem IsLeftFactor.comp {X Y Z : DrawnDiagram} {f : drawnBracket X ⟶ drawnBracket Y}
    {g : drawnBracket Y ⟶ drawnBracket Z} (hf : IsLeftFactor col X Y f)
    (hg : IsLeftFactor col Y Z g) :
    IsLeftFactor col X Z (f ≫ g) := fun W e => by
  rw [Category.assoc, hf W, hg W, hf Z g, mul_assoc]

theorem isRightFactor_id (X : DrawnDiagram) : IsRightFactor col X X (𝟙 _) := fun W f => by
  rw [Category.comp_id, colourPairing_id, mul_one]

theorem isLeftFactor_id (X : DrawnDiagram) : IsLeftFactor col X X (𝟙 _) := fun W f => by
  rw [Category.id_comp, colourPairing_id, one_mul]

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r a b : ℝ} {d : ℤ}

/-- For a property closed under composition whose maps multiply, normalised classes are composed
with the classes up to sign. -/
private theorem exists_relation (P : ∀ X Y : DrawnDiagram, (drawnBracket X ⟶ drawnBracket Y) → Prop)
    (hid : ∀ X, P X X (𝟙 _)) (hcomp : ∀ {X Y Z f g}, P X Y f → P Y Z g → P X Z (f ≫ g) ∧
      colourPairing (col X) (col Z) (f ≫ g) =
        colourPairing (col X) (col Y) f * colourPairing (col Y) (col Z) g) :
    (∀ X, IsNormalisedOf col P (𝟙 (formalKhTheory.obj X)) (𝟙 ((normalisedTheory col).obj X))) ∧
      ∀ {X Y Z} {f : formalKhTheory.obj X ⟶ formalKhTheory.obj Y}
        {g : formalKhTheory.obj Y ⟶ formalKhTheory.obj Z}
        {f' : (normalisedTheory col).obj X ⟶ (normalisedTheory col).obj Y}
        {g' : (normalisedTheory col).obj Y ⟶ (normalisedTheory col).obj Z},
        IsNormalisedOf col P f f' → IsNormalisedOf col P g g' →
          IsNormalisedOf col P (f ≫ g) (f' ≫ g') := by
  refine ⟨fun X => ⟨𝟙 _, hid X, ((toKobUpToSign ℤ).map_id _).symm, ?_⟩, ?_⟩
  · rw [normalised, colourPairing_id, Ring.inverse_one, one_smul, gaussianClass, changeRingHom_id]
    exact ((HomotopyCategory.quotient _ _).map_id _).symm
  · rintro X Y Z _ _ _ _ ⟨f, hf, rfl, rfl⟩ ⟨g, hg, rfl, rfl⟩
    exact ⟨f ≫ g, (hcomp hf hg).1, (Functor.map_comp _ _ _).symm,
      (normalised_comp f g (hcomp hf hg).2).symm⟩

/-- **Values during an elementary column are normalised values.** -/
theorem IsElementaryColumn.exists_isNormalisedOf (hcol : MultipliesAtColumns col)
    (h : T.IsElementaryColumn c r a b d) :
    ∃ P, (∀ X, IsNormalisedOf col P (𝟙 (formalKhTheory.obj X)) (𝟙 ((normalisedTheory col).obj X))) ∧
      (∀ {X Y Z} {f : formalKhTheory.obj X ⟶ formalKhTheory.obj Y}
        {g : formalKhTheory.obj Y ⟶ formalKhTheory.obj Z}
        {f' : (normalisedTheory col).obj X ⟶ (normalisedTheory col).obj Y}
        {g' : (normalisedTheory col).obj Y ⟶ (normalisedTheory col).obj Z},
        IsNormalisedOf col P f f' → IsNormalisedOf col P g g' →
          IsNormalisedOf col P (f ≫ g) (f' ≫ g')) ∧
      (∀ {X Y} {M : X.diagram.Relabelling Y.diagram}, IsRedrawing X Y M →
        ∀ {g' : (normalisedTheory col).obj X ⟶ (normalisedTheory col).obj Y},
          (normalisedTheory col).IsRelabelMap M g' →
            ∃ g, formalKhTheory.IsRelabelMap M g ∧ IsNormalisedOf col P g g') ∧
      ∀ {c' : ℝ × ℝ} {r' s t : ℝ} {d' : ℤ}, T.IsElementaryColumn c' r' s t d' →
        Icc s t ⊆ Icc a b → ∀ {X Y : DrawnDiagram}, T.IsSliceAt s X.link →
          T.IsSliceAt t Y.link → ∀ (K : T.ColumnCut c' r' s t X.drawing Y.drawing)
            {g' : (normalisedTheory col).obj X ⟶ (normalisedTheory col).obj Y},
            (normalisedTheory col).IsColumnMap K d' g' →
              ∃ g, formalKhTheory.IsColumnMap K d' g ∧ IsNormalisedOf col P g g' := by
  rcases h.descending_start_or_end with hstart | hend
  · obtain ⟨hid, hcomp⟩ := exists_relation (col := col) (IsRightFactor col) isRightFactor_id
      fun {X Y Z f g} hf hg => ⟨hf.comp hg, hg X f⟩
    refine ⟨IsRightFactor col, hid, hcomp, ?_, ?_⟩
    · rintro X Y M hM _ ⟨ψ, hψ, rfl⟩
      exact ⟨_, ⟨ψ, hψ, rfl⟩, ψ, (hcol.redraw hM hψ).1, rfl, rfl⟩
    · rintro c' r' s t d' hel hsub X Y hs ht K _ ⟨g, hg, rfl⟩
      obtain ⟨hfree, hrim⟩ := K.exists_rim_of_descending_start hel.toIsColumn hs
        (hstart c' r' s t d' hel hsub)
      exact ⟨_, ⟨g, hg, rfl⟩, _, hcol.right K hel.toIsColumn hs ht hfree hrim g, rfl, rfl⟩
  · obtain ⟨hid, hcomp⟩ := exists_relation (col := col) (IsLeftFactor col) isLeftFactor_id
      fun {X Y Z f g} hf hg => ⟨hf.comp hg, hf Z g⟩
    refine ⟨IsLeftFactor col, hid, hcomp, ?_, ?_⟩
    · rintro X Y M hM _ ⟨ψ, hψ, rfl⟩
      exact ⟨_, ⟨ψ, hψ, rfl⟩, ψ, (hcol.redraw hM hψ).2, rfl, rfl⟩
    · rintro c' r' s t d' hel hsub X Y hs ht K _ ⟨g, hg, rfl⟩
      obtain ⟨hfree, hrim⟩ := K.exists_rim_of_descending_end hel.toIsColumn ht
        (hend c' r' s t d' hel hsub)
      exact ⟨_, ⟨g, hg, rfl⟩, _, hcol.left K hel.toIsColumn hs ht hfree hrim g, rfl, rfl⟩

/-- **Normalised columns absorb small columns** where columns up to sign do. -/
theorem columnsAbsorb_normalisedTheory (hcol : MultipliesAtColumns col)
    (h : formalKhTheory.ColumnsAbsorb T) : (normalisedTheory col).ColumnsAbsorb T :=
  h.of_related fun hel => by
    obtain ⟨P, hid, hcomp, hredraw, hcolumn⟩ := hel.exists_isNormalisedOf hcol
    exact ⟨fun {X Y} => IsNormalisedOf col P, fun {_ _ _ _ _} => IsNormalisedOf.unique col,
      hid, hcomp, hredraw, hcolumn⟩

/-- **The normalised classes of steps are stable values** where the classes up to sign are. -/
theorem isStableValue_normalisedTheory (hcol : MultipliesAtColumns col)
    (hlawful : formalKhTheory.IsLawful) {X Y : DrawnDiagram} {step : MovieStep X.diagram Y.diagram}
    (hswept : step.IsSweptOut T a b X.drawing Y.drawing) (hab : a < b)
    (hsub : Icc a b ⊆ Icc 0 1) (hY : T.IsSliceAt b Y.link) {χ : drawnBracket X ⟶ drawnBracket Y}
    (hsmall : ∀ G : LinkCobordism L₀ L₁, G.IsFine → (normalisedTheory col).HasSmallValues G ∧
      formalKhTheory.HasSmallValues G ∧ formalKhTheory.ColumnsAbsorb G)
    (hχ : formalKhTheory.IsStableValue T a X b Y ((toKobUpToSign ℤ).map χ)) :
    (normalisedTheory col).IsStableValue T a X b Y (normalised (col X) (col Y) χ) := by
  obtain ⟨F, ε, hε, hF, hval⟩ := hχ
  obtain ⟨ε', hε', hcolumn⟩ := hswept.exists_stable_elementaryColumn hab hsub hY
  refine ⟨F, min ε ε', lt_min hε hε', hF, fun w G hw hG hfix hfine => ?_⟩
  have hv := hval w G (hw.mono (min_le_left _ _)) hG hfix hfine
  obtain ⟨c, r, d, hel⟩ := hcolumn w (hw.mono (min_le_right _ _)) G hG.carrier_eq
  obtain ⟨hsmallN, hsmall₀, habsorb⟩ := hsmall G hfine
  obtain ⟨φ', hφ'⟩ := hsmallN 1 0 one_pos a b X Y hab.le (fun _ => hsub) hv.isSliceAt_left
    hv.isSliceAt_right
  obtain ⟨P, hid, hcomp, hredraw, hcols⟩ := hel.exists_isNormalisedOf hcol
  obtain ⟨φ, hφ, f, hf, rfl, rfl⟩ := hφ'.exists_related (fun {X Y} => IsNormalisedOf col P) hid
    hcomp hredraw fun hel' _ hsub' _ _ hs ht K _ hg => hcols hel' hsub' hs ht K hg
  have hχf := hφ.unique hlawful hsmall₀ habsorb hv
  have key := IsNormalisedOf.unique col (P := fun _ _ _ => True) (Q := fun _ _ _ => True)
    (φ := (toKobUpToSign ℤ).map χ) (φ₁ := normalised (col X) (col Y) f)
    (φ₂ := normalised (col X) (col Y) χ) ⟨f, trivial, hχf.symm, rfl⟩ ⟨χ, trivial, rfl, rfl⟩
  exact key ▸ hφ'.mono fun _ _ _ _ _ => trivial

end Canon.LinkCobordism

end
