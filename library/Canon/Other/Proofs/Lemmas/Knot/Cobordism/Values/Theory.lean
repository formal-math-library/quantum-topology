import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.Agreement
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Values.Elementary
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.NearbyColumnCut
import Canon.Other.Proofs.Lemmas.LinkHomology.Movie

/-!
# Values of stretches of a surface

A column theory gives every drawn diagram an object of a category and prescribes morphisms for
the pairs of cuts of a column in each degree and for relabellings. A stretch of time cut into
elementary columns, with drawings at the dividing times and such a morphism of the degree of each
column, has as value the composite, the morphism of a relabelling intervening where the drawing
of a slice is changed.

## Main definitions

* `LinkCobordism.ColumnTheory`, `LinkCobordism.ColumnTheory.IsLawful`;
* `LinkCobordism.ColumnTheory.HasValueWithin`, `LinkCobordism.ColumnTheory.HasValue`.

## Main results

* `LinkCobordism.ColumnTheory.HasValueWithin.congr`: the value depends on the surface during the
  stretch only.
-/

noncomputable section

open Set

namespace Canon.LinkCobordism

open CategoryTheory LinkHomology

/-- Objects of `C` for the drawn diagrams, with morphisms prescribed for cuts of columns and for
relabellings. -/
structure ColumnTheory (C : Type*) [Category C] where
  /-- The object of a drawn diagram. -/
  obj : DrawnDiagram → C
  /-- The morphisms of a pair of cuts of a column of degree `d`. -/
  IsColumnMap {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {centre : ℝ × ℝ} {radius a b : ℝ}
    {X Y : DrawnDiagram} (K : T.ColumnCut centre radius a b X.drawing Y.drawing) (d : ℤ) :
    (obj X ⟶ obj Y) → Prop
  /-- The morphisms of a relabelling. -/
  IsRelabelMap {X Y : DrawnDiagram} (M : X.diagram.Relabelling Y.diagram) :
    (obj X ⟶ obj Y) → Prop

namespace ColumnTheory

variable {C : Type*} [Category C] (Θ : ColumnTheory C)

/-- Each relabelling has one morphism, functorially; the morphisms of cuts do not see the motion
beyond what it does to the cuts; over a disc that the surface misses there is one of degree
zero. -/
structure IsLawful : Prop where
  /-- A relabelling has a morphism. -/
  exists_relabel : ∀ {X Y : DrawnDiagram} (M : X.diagram.Relabelling Y.diagram),
    ∃ φ, Θ.IsRelabelMap M φ
  /-- It has only one. -/
  relabel_unique : ∀ {X Y : DrawnDiagram} {M : X.diagram.Relabelling Y.diagram}
    {φ ψ : Θ.obj X ⟶ Θ.obj Y}, Θ.IsRelabelMap M φ → Θ.IsRelabelMap M ψ → φ = ψ
  /-- The relabelling that changes no name has the identity. -/
  relabel_refl : ∀ {X : DrawnDiagram} {M : X.diagram.Relabelling X.diagram}
    {φ : Θ.obj X ⟶ Θ.obj X}, M.crossing = Equiv.refl _ → M.circle = Equiv.refl _ →
      Θ.IsRelabelMap M φ → φ = 𝟙 _
  /-- Changes of drawing one after the other have the composite. -/
  relabel_comp : ∀ {X Y Z : DrawnDiagram} {M : X.diagram.Relabelling Y.diagram}
    {N : Y.diagram.Relabelling Z.diagram} {P : X.diagram.Relabelling Z.diagram}
    {φ : Θ.obj X ⟶ Θ.obj Y} {ψ : Θ.obj Y ⟶ Θ.obj Z},
      IsRedrawing X Y M → IsRedrawing Y Z N → (∀ c, P.crossing c = N.crossing (M.crossing c)) →
      (∀ z, P.circle z = N.circle (M.circle z)) →
      Θ.IsRelabelMap M φ → Θ.IsRelabelMap N ψ → Θ.IsRelabelMap P (φ ≫ ψ)
  /-- A motion of the same or another surface that moves a pair of cuts alike keeps its
  morphisms. -/
  withMotion : ∀ {L₀ L₁ K₀ K₁ : Link} {T : LinkCobordism L₀ L₁} {S : LinkCobordism K₀ K₁}
    {centre : ℝ × ℝ} {radius a b : ℝ} {X Y : DrawnDiagram}
    {K : T.ColumnCut centre radius a b X.drawing Y.drawing} {d : ℤ} {φ : Θ.obj X ⟶ Θ.obj Y}
    (N : S.ColumnMotion centre radius (0, 0) K.largeRadius a b)
    (hplane : ∀ x, N.planeMap (K.outside x) = K.motion.planeMap (K.outside x))
    (hspace : ∀ i j, N.spaceMap (K.hole i j).1 = K.motion.spaceMap (K.hole i j).1)
    (hcircle : ∀ j, N.spaceMap '' K.circle j = K.motion.spaceMap '' K.circle j),
      Θ.IsColumnMap K d φ → Θ.IsColumnMap (K.withMotion N hplane hspace hcircle) d φ
  /-- Cuts over a disc that the surface misses while nothing happens have a morphism of degree
  zero. -/
  exists_missed : ∀ {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {centre : ℝ × ℝ} {radius a b : ℝ}
    {X Y : DrawnDiagram}, T.IsColumn centre radius a b → T.IsSliceAt a X.link →
      T.IsSliceAt b Y.link →
      (∀ p ∈ T.carrier, p.2 ∈ Icc a b → shadowPoint p ∉ roundDisc centre radius) →
      (∀ τ ∈ Icc a b, T.IsGenericOver τ univ) →
      ∀ K : T.ColumnCut centre radius a b X.drawing Y.drawing, ∃ φ, Θ.IsColumnMap K 0 φ

variable {L₀ L₁ : Link} (T : LinkCobordism L₀ L₁)

/-- The stretch of `T` from the drawing `X` at time `a` to the drawing `Y` at time `b` has the
value `φ` by columns allowed by `P`: it is cut into such elementary columns with morphisms of
their degrees that compose with those of changes of drawing to `φ`. -/
inductive HasValueWithin (P : ℝ × ℝ → ℝ → ℝ → ℝ → Prop) : ℝ → ∀ X : DrawnDiagram, ℝ →
    ∀ Y : DrawnDiagram, (Θ.obj X ⟶ Θ.obj Y) → Prop
  /-- The stretch of no length. -/
  | refl {t : ℝ} {X : DrawnDiagram} (h : T.IsSliceAt t X.link) : HasValueWithin P t X t X (𝟙 _)
  /-- One more column. -/
  | step {a b c : ℝ} {X Y Z : DrawnDiagram} {φ : Θ.obj X ⟶ Θ.obj Y}
      (init : HasValueWithin P a X b Y φ) {centre : ℝ × ℝ} {radius : ℝ} {d : ℤ}
      (column : T.IsElementaryColumn centre radius b c d) (allowed : P centre radius b c)
      (isSliceAt : T.IsSliceAt c Z.link) (K : T.ColumnCut centre radius b c Y.drawing Z.drawing)
      {g : Θ.obj Y ⟶ Θ.obj Z} (isColumnMap : Θ.IsColumnMap K d g) :
      HasValueWithin P a X c Z (φ ≫ g)
  /-- A change of drawing. -/
  | redraw {a b : ℝ} {X Y Z : DrawnDiagram} {φ : Θ.obj X ⟶ Θ.obj Y}
      (init : HasValueWithin P a X b Y φ) (M : Y.diagram.Relabelling Z.diagram)
      (isRedrawing : IsRedrawing Y Z M) (isSliceAt : T.IsSliceAt b Z.link)
      {g : Θ.obj Y ⟶ Θ.obj Z} (isRelabelMap : Θ.IsRelabelMap M g) :
      HasValueWithin P a X b Z (φ ≫ g)

/-- The value by columns of any sort. -/
abbrev HasValue : ℝ → ∀ X : DrawnDiagram, ℝ → ∀ Y : DrawnDiagram,
    (Θ.obj X ⟶ Θ.obj Y) → Prop :=
  Θ.HasValueWithin T fun _ _ _ _ => True

namespace HasValueWithin

variable {Θ T} {P Q : ℝ × ℝ → ℝ → ℝ → ℝ → Prop} {a b c : ℝ} {X Y Z : DrawnDiagram}
  {φ : Θ.obj X ⟶ Θ.obj Y} {ψ : Θ.obj Y ⟶ Θ.obj Z}

/-- A stretch with a value runs forwards. -/
theorem le (h : Θ.HasValueWithin T P a X b Y φ) : a ≤ b := by
  induction h with
  | refl => exact le_rfl
  | step _ column _ _ _ _ ih => exact ih.trans column.lt.le
  | redraw _ _ _ _ _ ih => exact ih

/-- It ends at a slice. -/
theorem isSliceAt_right (h : Θ.HasValueWithin T P a X b Y φ) : T.IsSliceAt b Y.link := by
  cases h with
  | refl h => exact h
  | step _ _ _ h _ _ => exact h
  | redraw _ _ _ h _ => exact h

/-- It begins at a slice. -/
theorem isSliceAt_left (h : Θ.HasValueWithin T P a X b Y φ) : T.IsSliceAt a X.link := by
  induction h with
  | refl h => exact h
  | step _ _ _ _ _ _ ih => exact ih
  | redraw _ _ _ _ _ ih => exact ih

/-- Stretches that follow one another have the composite value. -/
theorem trans (h : Θ.HasValueWithin T P a X b Y φ) (h' : Θ.HasValueWithin T P b Y c Z ψ) :
    Θ.HasValueWithin T P a X c Z (φ ≫ ψ) := by
  induction h' with
  | refl => simpa using h
  | step _ column hP hs K hg ih =>
    rw [← Category.assoc]
    exact (ih h).step column hP hs K hg
  | redraw _ M hM hs hg ih =>
    rw [← Category.assoc]
    exact (ih h).redraw M hM hs hg

/-- Columns of a wider sort give the same values. -/
theorem mono (hPQ : ∀ centre radius s t, P centre radius s t → Q centre radius s t)
    (h : Θ.HasValueWithin T P a X b Y φ) : Θ.HasValueWithin T Q a X b Y φ := by
  induction h with
  | refl h => exact .refl h
  | step _ column hP hs K hg ih => exact ih.step column (hPQ _ _ _ _ hP) hs K hg
  | redraw _ M hM hs hg ih => exact ih.redraw M hM hs hg

/-- Surfaces with the same positive frames during an open interval have the same values over the
stretches inside it. -/
theorem congr (hΘ : Θ.IsLawful) {K₀ K₁ : Link} {T' : LinkCobordism K₀ K₁} {l l' : ℝ}
    (h : ∀ p u v, p.2 ∈ Ioo l l' → (T.IsPositiveFrame p u v ↔ T'.IsPositiveFrame p u v))
    (hv : Θ.HasValueWithin T P a X b Y φ) (hI : Icc a b ⊆ Ioo l l') :
    Θ.HasValueWithin T' P a X b Y φ := by
  have hs : ∀ {t : ℝ} {L : Link}, t ∈ Ioo l l' → T.IsSliceAt t L → T'.IsSliceAt t L :=
    fun {t _} ht => (isSliceAt_congr (a := t) (b := t)
      (fun p u v hp => h p u v (le_antisymm hp.2 hp.1 ▸ ht)) ⟨le_rfl, le_rfl⟩).1
  induction hv with
  | refl hX => exact .refl (hs (hI ⟨le_rfl, le_rfl⟩) hX)
  | @step m n _ _ _ _ init _ _ _ column hP hY K _ hg ih =>
    have hcI : Icc m n ⊆ Ioo l l' := fun t ht => hI ⟨init.le.trans ht.1, ht.2⟩
    exact (ih fun t ht => hI ⟨ht.1, ht.2.trans column.lt.le⟩).step (column.congr h hcI) hP
      (hs (hcI ⟨column.lt.le, le_rfl⟩) hY) _
      (hΘ.withMotion (K.motion.congr h hcI) (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl) hg)
  | redraw init M hM hY hg ih =>
    exact (ih hI).redraw M hM (hs (hI ⟨init.le, le_rfl⟩) hY) hg

end HasValueWithin

end ColumnTheory

end Canon.LinkCobordism
