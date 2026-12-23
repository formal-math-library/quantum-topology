/-
Over the open square of the plane, motions of space for diagrams of the set are isotopies of
diagrams over the open square.
-/
import Canon.Lemmas.RibbonGraph.Surface.Bordered
import Canon.Lemmas.RibbonGraph.Surface.SquareCutOff
import Canon.Lemmas.Checks.SkeinCategory.Laws
import Canon.Lemmas.RibbonGraph.Surface.FigureEq
import Canon.Lemmas.RibbonGraph.Surface.PlaneStacks
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Diagrams of the open square

The open square of the plane is at once an open subset and a set in the plane, so its diagrams have
two notions of a motion of space. A motion for the diagrams of the set may move points outside the
square; cut off there, it still does the same to the diagram.

## Main results

* `RibbonGraphB.SurfaceDiagram.isomorphic_of_toIn_openSquare`: diagrams over the open square
  that are joined by motions of space as diagrams of that set are isomorphic over the square.
* `RibbonGraphB.isomorphic_of_motionHom_toIn_eq_openSquare`: diagrams over the square that give one
  morphism in the category of the set up to motions of space are isomorphic.
-/

open CategoryTheory MonoidalCategory Set Bundle TopologicalSpace Filter
open scoped ContDiff Topology Manifold

universe w v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- Two diagrams of the set `openSquare` are joined by finitely many motions of space. -/
abbrev DiagramIn.JoinedByMotions {X Y : BoundaryIn (openSquareOpens : Set (ℝ × ℝ)) C}
    (T T' : DiagramIn X Y) : Prop :=
  Relation.EqvGen (fun E E' : DiagramIn X Y =>
    ∃ H : ℝ → (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ, DiagramIn.IsIsotopy H E E') T T'

namespace SurfaceDiagram

variable {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) openSquareOpens C}
  {X Y : BoundaryIn (openSquareOpens : Set (ℝ × ℝ)) C}

/-- A diagram of the open square, read as a set, has the figure of a diagram over the open
square. -/
theorem exists_of_diagramIn_openSquare (hA : A.pts = X.1.pts) (hB : B.pts = Y.1.pts)
    (E : DiagramIn X Y) : ∃ E' : SurfaceDiagram openSquareOpens A B, E'.figure = E.1.figure :=
  exists_figure_eq_of_pts E.1 A B hA hB fun _ hp => (E.2 hp).1

/-- An isotopy of diagrams of the set `openSquare` gives an isotopy of the diagrams over the square
with the same figures. -/
theorem isotopicB_of_isIsotopy_openSquare (hA : A.pts = X.1.pts) (hB : B.pts = Y.1.pts)
    {H : ℝ → (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ} {T T' : DiagramIn X Y}
    (hH : DiagramIn.IsIsotopy H T T')
    {F F' : SurfaceDiagram openSquareOpens A B} (hF : F.figure = T.1.figure)
    (hF' : F'.figure = T'.1.figure) : F.IsotopicB F' := by
  obtain ⟨hs, h0, ⟨W, ⟨-, hWh, -⟩, hfix⟩, hst, hend⟩ := hH
  have hP : F.support = T.1.support := by
    rw [F.support_eq_figure, T.1.support_eq_figure, hF]
  refine isotopicB_of_motion_openSquare hs h0 (fun t q hq => hfix t q fun h => hq (hWh h).2)
    (fun t ht => ⟨hP ▸ (hst t ht).1, ?_⟩) (by rw [hF', hend, hF])
  obtain ⟨E, hE⟩ := (hst t ht).2
  obtain ⟨E', hE'⟩ := exists_of_diagramIn_openSquare hA hB E
  exact ⟨E', hE'.trans (hE.trans (by rw [hF]))⟩

/-- Diagrams of the set `openSquare` that are joined by motions of space are, read over the square,
isomorphic. -/
theorem isomorphic_of_isomorphic_openSquare (hA : A.pts = X.1.pts) (hB : B.pts = Y.1.pts)
    {T T' : DiagramIn X Y} (r : DiagramIn.JoinedByMotions T T')
    {G G' : SurfaceDiagram openSquareOpens A B}
    (hG : G.figure = T.1.figure) (hG' : G'.figure = T'.1.figure) : G.Isomorphic G' := by
  suffices ∀ G G' : SurfaceDiagram openSquareOpens A B, G.figure = T.1.figure →
      G'.figure = T'.1.figure → G.Isomorphic G' from this G G' hG hG'
  clear hG hG' G G'
  induction r with
  | rel a b r =>
    obtain ⟨H, hH⟩ := r
    exact fun G G' hG hG' =>
      Relation.EqvGen.rel _ _ (Or.inl (isotopicB_of_isIsotopy_openSquare hA hB hH hG hG'))
  | refl a =>
    exact fun G G' hG hG' => Relation.EqvGen.rel _ _
      (Or.inl
        (isotopicB_of_figure_eq (hG'.trans hG.symm) (p := (1 / 2, 1 / 2)) half_mem_openSquare))
  | symm a b _ ih => exact fun G G' hG hG' => (ih G' G hG' hG).symm
  | trans a b d _ _ ih ih' =>
    intro G G' hG hG'
    obtain ⟨E, hE⟩ := exists_of_diagramIn_openSquare hA hB b
    exact (ih G E hG hE).trans _ _ _ (ih' E G' hE hG')

/-- Diagrams over the open square that are joined by motions of space as diagrams of that set are
isomorphic over the square. -/
theorem isomorphic_of_toIn_openSquare {F F' : SurfaceDiagram openSquareOpens A B}
    (h : DiagramIn.JoinedByMotions (F.toIn (S := (openSquareOpens : Set (ℝ × ℝ))) Subset.rfl)
      (F'.toIn (S := (openSquareOpens : Set (ℝ × ℝ))) Subset.rfl)) : F.Isomorphic F' := by
  refine isomorphic_of_isomorphic_openSquare ?_ ?_ h ?_ ?_ <;> exact rfl

/-- Diagrams with the figures of isomorphic diagrams over the same points are isomorphic. -/
theorem isomorphic_of_figures {A' B' : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) openSquareOpens C}
    (hA : A' = A) (hB : B' = B) {S S' : SurfaceDiagram openSquareOpens A' B'}
    (h : S.Isomorphic S') {F F' : SurfaceDiagram openSquareOpens A B} (e : F.figure = S.figure)
    (e' : F'.figure = S'.figure) : F.Isomorphic F' := by
  subst hA hB
  have hp : ((1 / 2, 1 / 2) : ℝ × ℝ) ∈ openSquareOpens := half_mem_openSquare
  have h₁ : F.Isomorphic S :=
    Relation.EqvGen.rel _ _ (Or.inl (isotopicB_of_figure_eq e.symm hp))
  have h₂ : S'.Isomorphic F' :=
    Relation.EqvGen.rel _ _ (Or.inl (isotopicB_of_figure_eq e' hp))
  exact h₁.trans _ _ _ (h.trans _ _ _ h₂)

end SurfaceDiagram

/-! ### The categories -/

section Category

/-- The stack system of the diagrams of the set `openSquare`, taken up to motions of space. -/
abbrev openSquareMotionSystem (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] : StackSystem where
  Obj := BoundaryIn (openSquareOpens : Set (ℝ × ℝ)) C
  Dia := fun X Y => DiagramIn X Y
  Iso := DiagramIn.JoinedByMotions
  IsStack := fun F G H => SurfaceDiagram.IsStack F.1 G.1 H.1
  IsUnit := fun E => SurfaceDiagram.IsVertical E.1

variable (k : Type w) [CommRing k]

/-- The morphism that a diagram of the set `openSquare` gives in the linear category of diagrams up
to motions of space. -/
abbrev DiagramIn.motionHom {X Y : BoundaryIn (openSquareOpens : Set (ℝ × ℝ)) C}
    (T : DiagramIn X Y) :=
  (CategoryTheory.Free.embedding k (openSquareMotionSystem C).Presented).map
    (StackSystem.homMk (S := openSquareMotionSystem C) T)

/-- The category of the set `openSquare` up to motions of space maps to the category of diagrams over
the open square: a diagram goes to a diagram with the same figure. -/
theorem exists_functor_openSquare :
    ∃ (o : BoundaryIn (openSquareOpens : Set (ℝ × ℝ)) C →
        SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) openSquareOpens C)
      (G : CategoryTheory.Free k (openSquareMotionSystem C).Presented ⥤
        SurfaceRibbonCat k openSquareOpens C),
      (∀ X, (o X).pts = X.1.pts) ∧
      ∀ {X Y : BoundaryIn (openSquareOpens : Set (ℝ × ℝ)) C} (T : DiagramIn X Y),
        ∃ E : SurfaceDiagram openSquareOpens (o X) (o Y), E.figure = T.1.figure ∧
          Arrow.mk (G.map (DiagramIn.motionHom k T)) = Arrow.mk (E.toHom k) := by
  let o : BoundaryIn (openSquareOpens : Set (ℝ × ℝ)) C →
      SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) openSquareOpens C := fun X => X.1.restrict _ X.2
  have ho : ∀ X, (o X).pts = X.1.pts := fun _ => rfl
  choose d hd using fun (X Y : BoundaryIn (openSquareOpens : Set (ℝ × ℝ)) C) (T : DiagramIn X Y) =>
    SurfaceDiagram.exists_of_diagramIn_openSquare (ho X) (ho Y) T
  refine ⟨o, freeLift k (StackSystem.lift (S := openSquareMotionSystem C)
    (fun X => SurfaceRibbonCat.of k (o X)) (fun {X Y} T => (d X Y T).toHom k) ?_ ?_ ?_),
    ho, fun {X Y} T => ⟨d X Y T, hd X Y T, ?_⟩⟩
  · exact fun {X Y T T'} r => SurfaceRibbonCat.toHom_eq_of_isomorphic k
      (SurfaceDiagram.isomorphic_of_isomorphic_openSquare (ho X) (ho Y) r (hd _ _ _) (hd _ _ _))
  · intro X B Y F G H r
    refine SurfaceRibbonCat.toHom_comp_toHom k ?_
    show _ ∧ _
    rw [hd X B F, hd B Y G, hd X Y H]
    exact r
  · intro X E r
    refine SurfaceRibbonCat.toHom_eq_id k ?_
    show (d X X E).figure = _
    rw [hd X X E]
    exact r
  · exact congrArg (Arrow.mk (X := SurfaceRibbonCat.of k (o X)) (Y := SurfaceRibbonCat.of k (o Y)))
      ((freeLift_map_embedding k _ _).trans
        (StackSystem.lift_map_homMk (S := openSquareMotionSystem C) _ _ _ _ _ T))

/-- In the category of the set `openSquare` up to motions of space, with a non-zero ring of
coefficients, two diagrams over the square that give one morphism are isomorphic. -/
theorem isomorphic_of_motionHom_toIn_eq_openSquare [Nontrivial k]
    {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) openSquareOpens C}
    (F F' : SurfaceDiagram openSquareOpens A B)
    (h : DiagramIn.motionHom k (F.toIn (S := (openSquareOpens : Set (ℝ × ℝ))) Subset.rfl) =
      DiagramIn.motionHom k (F'.toIn (S := (openSquareOpens : Set (ℝ × ℝ))) Subset.rfl)) :
    F.Isomorphic F' := by
  obtain ⟨o, G, ho, hG⟩ := exists_functor_openSquare (C := C) k
  obtain ⟨E, hE, e⟩ := hG (F.toIn (S := (openSquareOpens : Set (ℝ × ℝ))) Subset.rfl)
  obtain ⟨E', hE', e'⟩ := hG (F'.toIn (S := (openSquareOpens : Set (ℝ × ℝ))) Subset.rfl)
  have hEE : E.toHom k = E'.toHom k :=
    Arrow.mk_injective _ _ (e.symm.trans ((congrArg (fun f => Arrow.mk (G.map f)) h).trans e'))
  have hiso : E.Isomorphic E' := (Checks.SkeinCategory.toHom_eq_toHom_iff k).1 hEE
  refine SurfaceDiagram.isomorphic_of_figures ?_ ?_ hiso hE.symm hE'.symm
  · exact SurfaceBoundary.ext_pts (ho _)
  · exact SurfaceBoundary.ext_pts (ho _)

end Category

end RibbonGraphB

end
