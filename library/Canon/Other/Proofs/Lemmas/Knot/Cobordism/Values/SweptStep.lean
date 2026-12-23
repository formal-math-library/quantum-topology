import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.MoveStepColumn
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.MorseColumns
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Values.RestingStep

/-!
# The steps of a movie have stable values in a column theory

Every step swept out other than an isotopy of the plane has a column outside which the slices
rest, over whose disc just the step happens, and which stays elementary of the degree of the step
under small shifts. So if the morphisms of the steps are those of such columns and those of
isotopies of the plane those of missed columns, steps have their morphisms as stable values.

## Main definitions

* `LinkHomology.MovieStep.LiesInColumn`: just the step happens over the disc of a column.

## Main results

* `LinkCobordism.ColumnTheory.IsLawful.isStableValue_of_isSweptOut`.
-/

noncomputable section

open Set

namespace Canon

open LinkHomology

variable {L₀ L₁ L L' : Link} {D D' : LinkDiagram}

namespace LinkCobordism

variable (T : LinkCobordism L₀ L₁) (c : ℝ × ℝ) (r₀ r a b : ℝ)

/-- What the column of radius `r` of a local isotopy over the disc of radius `r₀` has over its
disc: an isotopy of descending tangles with no further crossing, no further edge that stays
inside and no whole component; its slices run through it between the same points and differ in
the smaller disc only. -/
structure IsMoveColumn (V : D.Drawing L) (V' : D'.Drawing L') : Prop where
  /-- Over the disc is an isotopy of descending tangles. -/
  window : T.IsIsotopyWindow c r a b
  /-- The smaller disc is in the larger. -/
  subset : openRoundDisc c r₀ ⊆ openRoundDisc c r
  /-- A crossing of the first drawing over the disc is over the smaller. -/
  crossing : ∀ x, V.crossingPoint x ∈ openRoundDisc c r → V.crossingPoint x ∈ openRoundDisc c r₀
  /-- A crossing of the last drawing over the disc is over the smaller. -/
  crossing' : ∀ x, V'.crossingPoint x ∈ openRoundDisc c r →
    V'.crossingPoint x ∈ openRoundDisc c r₀
  /-- Every component of the first link leaves the disc. -/
  leaves : ∀ i, ∃ u, L.shadow i u ∉ roundDisc c r
  /-- Every component of the last link leaves the disc. -/
  leaves' : ∀ i, ∃ u, L'.shadow i u ∉ roundDisc c r
  /-- An edge of the first drawing inside the disc is inside the smaller. -/
  edgeInside : ∀ x, V.EdgeInside x (openRoundDisc c r) →
    V.EdgeInside x (closure (openRoundDisc c r₀))
  /-- An edge of the last drawing inside the disc is inside the smaller. -/
  edgeInside' : ∀ x, V'.EdgeInside x (openRoundDisc c r) →
    V'.EdgeInside x (closure (openRoundDisc c r₀))
  /-- The slices run through the disc between the same points. -/
  runsThrough : ∀ x y, x ≠ y →
    (L'.RunsThrough (openRoundDisc c r) x y ↔ L.RunsThrough (openRoundDisc c r) x y)
  /-- A sweep carries each component to one with the same points off the smaller disc. -/
  exists_sweep : ∃ γ : T.Sweep a b L L', ∀ i z, (z 0, z 1) ∉ openRoundDisc c r₀ →
    (z ∈ range (L'.curve (γ.final i)) ↔ z ∈ range (L.curve i))

/-- What the column of a birth, read from `V` to `V'`, or of a death, read backwards, has over its
disc: nothing of the smaller diagram and the last circle of the larger. -/
structure IsCircleColumn (V : D.Drawing L) (V' : D.addCircle.Drawing L') : Prop where
  /-- The piece of the surface lies simply over the disc. -/
  injOn : InjOn (fun p : SpaceTime => (shadowPoint p, p.2)) (T.columnPiece c r a b)
  /-- The smaller link misses the disc. -/
  missed : ∀ i s, L.shadow i s ∉ roundDisc c r
  /-- The new circle lies over it. -/
  circle : ∀ s,
    L'.shadow (V'.freeCircle (Fin.last D.numFreeCircles)).1 s ∈ openRoundDisc c r
  /-- The crossings keep their places. -/
  crossing : ∀ x, V'.crossingPoint x = V.crossingPoint x
  /-- The other circles keep theirs. -/
  kept : ∀ k : Fin D.numFreeCircles, ∃ s u,
    L.curve (V.freeCircle k).1 s = L'.curve (V'.freeCircle k.castSucc).1 u
  /-- After a birth the circle is descending over the disc. -/
  descending_birth : T.IsSliceAt a L → T.IsDescendingOver b c r 1
  /-- Before a death the circle is descending over the disc. -/
  descending_death : T.IsSliceAt b L → T.IsDescendingOver a c r 1

/-- What the column of radius `r` of a saddle over the disc of radius `r₀` has over its disc: two
arcs at each time, at the ends and at the sides of the band. -/
structure IsSaddleColumn (band : D.SaddleBand) (V : D.Drawing L)
    (V' : (D.saddle band).Drawing L') : Prop where
  /-- The piece of the surface lies simply over the disc. -/
  injOn : InjOn (fun p : SpaceTime => (shadowPoint p, p.2)) (T.columnPiece c r a b)
  /-- The smaller radius is positive. -/
  pos : 0 < r₀
  /-- It is the smaller. -/
  lt : r₀ < r
  /-- The drawings agree off the smaller disc. -/
  agrees : V.AgreesOutside V' (openRoundDisc c r₀) ∅ ∅ (fun x => x)
    (fun k => band.point (.inr k))
  /-- The first has two arcs over it. -/
  arcs : V.HasTwoArcsOver c r₀ band.ends.1 band.ends.2
  /-- The last has two arcs over it. -/
  arcs' : V'.HasTwoArcsOver c r₀ band.newEnds.1 band.newEnds.2
  /-- The first slice is descending over the disc, without circles. -/
  descending : T.IsDescendingOver a c r 0
  /-- The last slice is descending over the disc, without circles. -/
  descending' : T.IsDescendingOver b c r 0

end LinkCobordism

/-- Just the step happens over the disc of the column. An isotopy of the plane has no such
column. -/
def LinkHomology.MovieStep.LiesInColumn (step : MovieStep D D') (T : LinkCobordism L₀ L₁)
    (c : ℝ × ℝ) (r a b : ℝ) (V : D.Drawing L) (V' : D'.Drawing L') : Prop :=
  match step, V, V' with
  | .relabel _, _, _ => False
  | .move m, V, V' => ∃ r₀, m.IsDrawnOver V V' (openRoundDisc c r₀) ∧
      T.IsLocalIsotopyPiece a b L L' (openRoundDisc c r₀) ∧ T.IsMoveColumn c r₀ r a b V V'
  | .unmove m, V, V' => ∃ r₀, m.IsDrawnOver V' V (openRoundDisc c r₀) ∧
      T.IsLocalIsotopyPiece a b L L' (openRoundDisc c r₀) ∧ T.IsMoveColumn c r₀ r a b V V'
  | .birth _, V, V' => T.IsCircleColumn c r a b V V'
  | .death _, V, V' => T.IsCircleColumn c r a b V' V
  | .saddle _ band, V, V' => ∃ r₀, T.IsSaddleColumn c r₀ r a b band V V'

namespace LinkCobordism

variable {T : LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r₀ a b : ℝ}

/-- The radius of a disc over which a move is drawn is not zero. -/
private theorem radius_ne_zero {V : D.Drawing L} {V' : D'.Drawing L'} {m : ReidemeisterMove D D'}
    (hm : m.IsDrawnOver V V' (openRoundDisc c r₀)) : r₀ ≠ 0 := by
  rintro rfl
  obtain ⟨x, hx⟩ := hm.nonempty
  have : (x.1 - c.1) ^ 2 + (x.2 - c.2) ^ 2 < (0 : ℝ) ^ 2 := hx
  nlinarith [sq_nonneg (x.1 - c.1), sq_nonneg (x.2 - c.2)]

namespace ColumnTheory.IsLawful

open CategoryTheory

variable {C : Type*} [Category C] {Θ : ColumnTheory C}

/-- A swept out step has a morphism as stable value, if that is a morphism of the degree of the
step of every pair of cuts of a resting column over whose disc just the step happens and, for an
isotopy of the plane, of those of missed columns that move crossings and circles alike. -/
theorem isStableValue_of_isSweptOut (hΘ : Θ.IsLawful) {V : D.Drawing L} {V' : D'.Drawing L'}
    {step : MovieStep D D'} (h : step.IsSweptOut T a b V V') (hab : a < b)
    (hsub : Icc a b ⊆ Icc 0 1) (hL : T.IsSliceAt a L) (hL' : T.IsSliceAt b L')
    {φ : Θ.obj ⟨L, D, V⟩ ⟶ Θ.obj ⟨L', D', V'⟩}
    (hplanar : ∀ M : D.Relabelling D', step = .relabel M →
      ∀ (G : LinkCobordism L₀ L₁) {c : ℝ × ℝ} {r : ℝ} (K : G.ColumnCut c r a b V V'),
        G.IsColumn c r a b → G.IsSliceAt a L → G.IsSliceAt b L' →
        (∀ τ ∈ Icc a b, G.IsGenericOver τ univ) →
        (∀ p ∈ G.carrier, p.2 ∈ Icc a b → shadowPoint p ∉ roundDisc c r) →
        (∀ x, V'.crossingPoint (M.crossing x) = K.motion.planeMap (V.crossingPoint x)) →
        (∀ z, V'.circleSet (M.circle z) = K.motion.spaceMap '' V.circleSet z) →
          Θ.IsColumnMap (X := ⟨L, D, V⟩) (Y := ⟨L', D', V'⟩) K 0 φ)
    (hcolumn : ∀ {c : ℝ × ℝ} {r : ℝ} (K : T.ColumnCut c r a b V V'), T.IsColumn c r a b →
      (∀ t ∈ Icc a b, ∀ x, (x 0, x 1) ∉ openRoundDisc c r →
        ((x, t) ∈ T.carrier ↔ x ∈ L.image)) →
      step.LiesInColumn T c r a b V V' →
        Θ.IsColumnMap (X := ⟨L, D, V⟩) (Y := ⟨L', D', V'⟩) K step.degree φ) :
    Θ.IsStableValue T a ⟨L, D, V⟩ b ⟨L', D', V'⟩ φ := by
  cases step with
  | relabel M => exact isStableValue_of_planar h hab hsub hL hL' (hplanar M rfl)
  | move m =>
    obtain ⟨c, r₀, hloc, hm⟩ := h
    obtain ⟨r, γ, hU, hcol, hwin, hrest, ⟨hB, hB'⟩, ⟨hesc, hesc'⟩, ⟨hE, hE'⟩, hruns, hstat⟩ :=
      hloc.exists_stepColumn (radius_ne_zero hm) hL' V V' fun ρ hρ =>
        hloc.exists_isotopyWindow_of_move hab hsub hL' hm hρ
    obtain ⟨K⟩ := hcol.exists_columnCut hL hL' V V'
    exact hΘ.isStableValue_of_isotopyWindow hcol hL hL' hrest hwin
      (hcolumn K hcol hrest
        ⟨r₀, hm, hloc, hwin, hU, hB, hB', hesc, hesc', hE, hE', hruns, γ, hstat⟩)
  | unmove m =>
    obtain ⟨c, r₀, hloc, hm⟩ := h
    obtain ⟨r, γ, hU, hcol, hwin, hrest, ⟨hB, hB'⟩, ⟨hesc, hesc'⟩, ⟨hE, hE'⟩, hruns, hstat⟩ :=
      hloc.exists_stepColumn (radius_ne_zero hm) hL' V V' fun ρ hρ =>
        hloc.exists_isotopyWindow_of_unmove hab hsub hL' hm hρ
    obtain ⟨K⟩ := hcol.exists_columnCut hL hL' V V'
    exact hΘ.isStableValue_of_isotopyWindow hcol hL hL' hrest hwin
      (hcolumn K hcol hrest
        ⟨r₀, hm, hloc, hwin, hU, hB, hB', hesc, hesc', hE, hE', hruns, γ, hstat⟩)
  | birth =>
    obtain ⟨c, r, hcol, hinj, hwin, hext, hrest, hmiss, hlast, hcp, hkeep, hone, hone'⟩ :=
      h.2.exists_morseColumn hab hsub
    obtain ⟨K⟩ := hcol.exists_columnCut hL hL' V V'
    exact hΘ.isStableValue_of_morseWindow hcol hL hL' hrest hwin
      (fun p hp hpc => .inl ⟨rfl, hext p hp hpc⟩)
      (hcolumn K hcol hrest ⟨hinj, hmiss, hlast, hcp, hkeep, hone, hone'⟩)
  | death =>
    obtain ⟨c, r, hcol, hinj, hwin, hext, hrest', hmiss, hlast, hcp, hkeep, hone, hone'⟩ :=
      h.2.exists_morseColumn hab hsub
    have hsame : ∀ x : EuclideanSpace ℝ (Fin 3), (x 0, x 1) ∉ openRoundDisc c r →
        (x ∈ L.image ↔ x ∈ L'.image) := fun x hx =>
      ⟨fun h => (hrest' a (left_mem_Icc.2 hab.le) x hx).1 (hL.1.superset h),
        fun h => hL.1.subset ((hrest' a (left_mem_Icc.2 hab.le) x hx).2 h)⟩
    have hrest : ∀ t ∈ Icc a b, ∀ z : EuclideanSpace ℝ (Fin 3), (z 0, z 1) ∉ openRoundDisc c r →
        ((z, t) ∈ T.carrier ↔ z ∈ L.image) := fun t ht z hz =>
      (hrest' t ht z hz).trans (hsame z hz).symm
    obtain ⟨K⟩ := hcol.exists_columnCut hL hL' V V'
    exact hΘ.isStableValue_of_morseWindow hcol hL hL' hrest hwin
      (fun p hp hpc => .inl ⟨rfl, hext p hp hpc⟩)
      (hcolumn K hcol hrest ⟨hinj, hmiss, hlast, hcp, hkeep, hone, hone'⟩)
  | saddle _ band =>
    obtain ⟨c, r₀, r, hr, hcol, hinj, hwin, hext, hrest, hr₀, hA, h2, h2', hla, hlb⟩ :=
      IsSaddlePiece.exists_morseColumn hab hsub h
    obtain ⟨K⟩ := hcol.exists_columnCut hL hL' V V'
    exact hΘ.isStableValue_of_morseWindow hcol hL hL' hrest hwin
      (fun p hp hpc => .inr ⟨rfl, hext p hp hpc⟩)
      (hcolumn K hcol hrest ⟨r₀, hinj, hr₀, hr, hA, h2, h2', hla, hlb⟩)

end ColumnTheory.IsLawful

end LinkCobordism

end Canon

end
