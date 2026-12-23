/-
The ribbon structure of the category of ribbon diagrams over the cylinder over the open unit
interval, carried over from the square.
-/
import Canon.Lemmas.CategoryTheory.IsoTransport
import Canon.Lemmas.RibbonGraph.Cylinder.Translate
import Canon.Lemmas.RibbonGraph.RibbonLaw
import Canon.Lemmas.TensorCat.Equivalence.Ribbon

/-!
# The ribbon structure over the cylinder over the open unit interval

The category of ribbon diagrams over the square is isomorphic to the category of ribbon diagrams
over the open square of the plane, which is the cylinder over the open unit interval. The
monoidal structure of juxtaposition, the braiding of crossings, the duals of caps and cups and
the twist of the square are carried over along this isomorphism, and the result is the
structure of the cylinder in the sense of `RibbonGraphB.SurfaceRibbonCat.IsCylinderRibbon`.
-/

open CategoryTheory MonoidalCategory Set Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe w v u

noncomputable section

namespace RibbonGraphB

/-- Adding the smooth families of diagrams to the isomorphisms over a surface changes nothing. -/
theorem SurfaceDiagram.eqvGen_isotopySystem_iff {M : Type*} [TopologicalSpace M]
    [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] {U : Opens M}
    {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
    {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} {S S' : SurfaceDiagram U A B} :
    Relation.EqvGen (isotopySystem U C).Iso S S' ↔ S.Isomorphic S' := by
  refine ⟨fun h => ?_, fun h => .rel _ _ (.inl h)⟩
  induction h with
  | rel S S' r => exact r.elim id fun r => .rel _ _ (.inr r)
  | refl S => exact .refl _
  | symm S S' _ ih => exact ih.symm
  | trans S S' S'' _ _ ih ih' => exact ih.trans _ _ _ ih'

variable (k : Type w) [CommRing k] (C : Type u) [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C]

/-- The ribbon diagrams over the square are those over the open square of the plane, with the same
isomorphisms, stacks and diagrams of vertical ribbons. -/
def cylinderSystemEquiv : (squareSystem C).Equiv (surfaceSystem openSquareOpens C) where
  obj := Boundary.toSurface
  dia := Diagram.toSurface
  obj_bijective := Boundary.surfaceEquiv.bijective
  dia_bijective := fun _ _ => Diagram.surfaceEquiv.bijective
  eqvGen_iso_iff F F' := (Equivalence.eqvGen_iff (Relation.EqvGen.is_equivalence _)).trans
    (SurfaceDiagram.eqvGen_isotopySystem_iff.symm.trans ((F.isomorphic_toSurface_iff F').trans
      (Equivalence.eqvGen_iff (Relation.EqvGen.is_equivalence _)).symm))
  isStack_iff := Diagram.isStack_toSurface_iff
  isUnit_iff := Diagram.isVertical_toSurface_iff

/-- The functor from the category of ribbon diagrams over the square to that of the cylinder over the
open unit interval, which sends a diagram to the same diagram. -/
def cylinderFunctor : RibbonCat k C ⥤ SurfaceRibbonCat k (cylinderOpens unitIntervalOpens) C :=
  RibbonCat.toPresented (cylinderSystemEquiv C) k

/-- The functor to the cylinder is bijective on objects. -/
theorem cylinderFunctor_obj_bijective : Function.Bijective (cylinderFunctor k C).obj :=
  RibbonCat.toPresented_obj_bijective (cylinderSystemEquiv C) k

instance : (cylinderFunctor k C).Faithful where
  map_injective {A B} := (RibbonCat.toPresented_map_bijective (cylinderSystemEquiv C) k A B).1

instance : (cylinderFunctor k C).Full where
  map_surjective {A B} := (RibbonCat.toPresented_map_bijective (cylinderSystemEquiv C) k A B).2

/-- The isomorphism from the category of ribbon diagrams over the square to the category of
ribbon diagrams over the cylinder over the open unit interval, as a strict equivalence. -/
def cylinderEquivalence :
    RibbonCat k C ≌ SurfaceRibbonCat k (cylinderOpens unitIntervalOpens) C :=
  (cylinderFunctor k C).isoEquivalence (cylinderFunctor_obj_bijective k C)

/-- The equivalence from the square to the cylinder over the open unit interval is strict. -/
theorem isStrict_cylinderEquivalence : (cylinderEquivalence k C).IsStrict :=
  Functor.isStrict_isoEquivalence (cylinderFunctor k C) (cylinderFunctor_obj_bijective k C)

variable {C}

/-- The equivalence sends the morphism of a diagram over the square to the morphism of that
diagram, read over the cylinder. -/
theorem cylinderEquivalence_map_hom {A B : Boundary C} (F : Diagram A B) :
    (cylinderEquivalence k C).functor.map (F.hom k) = F.toSurface.toHom k :=
  RibbonCat.toPresented_map_toHom (cylinderSystemEquiv C) k F

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- Every boundary over the open square of the plane is a boundary over the square. -/
theorem Boundary.exists_toSurface_eq (A : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) openSquareOpens C) :
    ∃ A₀ : Boundary C, A₀.toSurface = A :=
  ⟨A.toSquare, Boundary.surfaceEquiv.right_inv A⟩

/-- Every diagram over the open square of the plane is a diagram over the square. -/
theorem Diagram.exists_toSurface_eq {A B : Boundary C}
    (F : SurfaceDiagram openSquareOpens A.toSurface B.toSurface) :
    ∃ F₀ : Diagram A B, F₀.toSurface = F :=
  ⟨_, Diagram.surfaceEquiv.right_inv F⟩

/-- A diagram over the square whose bottom and top, read over the cylinder, are given
boundaries is a diagram over the cylinder between them, with the same figure, and its morphism
is the image of the morphism of the diagram over the square, as an arrow. -/
theorem Diagram.exists_surfaceDiagram {X₀ Y₀ : Boundary C} (E₀ : Diagram X₀ Y₀)
    {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (cylinderOpens unitIntervalOpens) C}
    (hX : X₀.toSurface = X) (hY : Y₀.toSurface = Y) :
    ∃ E : SurfaceDiagram (cylinderOpens unitIntervalOpens) X Y,
      E.figure = E₀.figure.toSurface ∧
        Arrow.mk (E.toHom k) = Arrow.mk ((cylinderEquivalence k C).functor.map (E₀.hom k)) := by
  subst hX
  subst hY
  exact ⟨E₀.toSurface, E₀.figure_toSurface, by rw [cylinderEquivalence_map_hom]; rfl⟩

variable (C)

/-- The monoidal structure of juxtaposition on the category of ribbon diagrams over the cylinder
over the open unit interval, carried over from the square. -/
@[reducible] def cylinderMonoidal :
    MonoidalCategory (SurfaceRibbonCat k (cylinderOpens unitIntervalOpens) C) :=
  letI := RibbonCat.monoidalCategory k C
  Monoidal.transport (cylinderEquivalence k C)

/-- The braiding of crossings on the category of ribbon diagrams over the cylinder over the
open unit interval, carried over from the square. -/
@[reducible] def cylinderBraided :
    @BraidedCategory (SurfaceRibbonCat k (cylinderOpens unitIntervalOpens) C) _
      (cylinderMonoidal k C) :=
  letI := RibbonCat.monoidalCategory k C
  letI := RibbonCat.braidedCategory k C
  Equivalence.transportBraided (cylinderEquivalence k C)

/-- The duals of caps and cups on the category of ribbon diagrams over the cylinder over the
open unit interval, carried over from the square. -/
@[reducible] def cylinderRightRigid :
    @RightRigidCategory (SurfaceRibbonCat k (cylinderOpens unitIntervalOpens) C) _
      (cylinderMonoidal k C) :=
  letI := RibbonCat.monoidalCategory k C
  letI := RibbonCat.rightRigidCategory k C
  Equivalence.transportRightRigid (cylinderEquivalence k C)

/-- The twist of full turns on the category of ribbon diagrams over the cylinder over the open
unit interval, carried over from the square. -/
def cylinderTwist : 𝟭 (SurfaceRibbonCat k (cylinderOpens unitIntervalOpens) C) ≅
    𝟭 (SurfaceRibbonCat k (cylinderOpens unitIntervalOpens) C) :=
  Equivalence.transportTwist (cylinderEquivalence k C) (RibbonCat.twistIso k C)

variable {C}

/-- Over the cylinder over the open unit interval, the tensor product of two objects is their
juxtaposition. -/
theorem cylinder_tensorObj
    (A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (cylinderOpens unitIntervalOpens) C) :
    letI := cylinderMonoidal k C
    SurfaceRibbonCat.of k A ⊗ SurfaceRibbonCat.of k B = SurfaceRibbonCat.of k (A.tensor B) := by
  obtain ⟨A₀, rfl⟩ := Boundary.exists_toSurface_eq A
  obtain ⟨B₀, rfl⟩ := Boundary.exists_toSurface_eq B
  let _ := RibbonCat.monoidalCategory k C
  have h := (isStrict_cylinderEquivalence k C).transport_tensorObj_obj A₀ B₀
  have h2 : (cylinderEquivalence k C).functor.obj (A₀ ⊗ B₀) =
      SurfaceRibbonCat.of k (SurfaceBoundary.tensor (J := unitIntervalOpens) A₀.toSurface
        B₀.toSurface) := by
    rw [← Boundary.toSurface_tensor]
    rfl
  exact h.trans h2

/-- Over the cylinder over the open unit interval, the unit object is the empty set of
points. -/
theorem cylinder_tensorUnit :
    letI := cylinderMonoidal k C
    𝟙_ (SurfaceRibbonCat k (cylinderOpens unitIntervalOpens) C) =
      SurfaceRibbonCat.of k (SurfaceBoundary.empty (cylinderOpens unitIntervalOpens) C) := by
  show SurfaceRibbonCat.of k (Boundary.empty : Boundary C).toSurface = _
  rw [Boundary.toSurface_empty]
  rfl

/-- Over the cylinder over the open unit interval, the tensor product of the morphisms of two
diagrams is the morphism of each of their juxtapositions. -/
theorem cylinder_tensorHom {A B A' B' : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ)
    (cylinderOpens unitIntervalOpens) C} (F : SurfaceDiagram (cylinderOpens unitIntervalOpens) A B)
    (G : SurfaceDiagram (cylinderOpens unitIntervalOpens) A' B') :
    letI := cylinderMonoidal k C
    ∃ H : SurfaceDiagram (cylinderOpens unitIntervalOpens) (A.tensor A') (B.tensor B'),
      F.IsTensor G H ∧ Arrow.mk (F.toHom k ⊗ₘ G.toHom k) = Arrow.mk (H.toHom k) := by
  obtain ⟨A₀, rfl⟩ := Boundary.exists_toSurface_eq A
  obtain ⟨B₀, rfl⟩ := Boundary.exists_toSurface_eq B
  obtain ⟨A₀', rfl⟩ := Boundary.exists_toSurface_eq A'
  obtain ⟨B₀', rfl⟩ := Boundary.exists_toSurface_eq B'
  obtain ⟨F₀, rfl⟩ := Diagram.exists_toSurface_eq F
  obtain ⟨G₀, rfl⟩ := Diagram.exists_toSurface_eq G
  let _ := RibbonCat.monoidalCategory k C
  obtain ⟨H₀, hH₀, harr⟩ := (RibbonCat.isJuxtaposition_monoidalCategory k C).2.2.2.2.2.2.1 F₀ G₀
  obtain ⟨H, hH, hHarr⟩ := Diagram.exists_surfaceDiagram k H₀
    (Boundary.toSurface_tensor A₀ A₀') (Boundary.toSurface_tensor B₀ B₀')
  refine ⟨H, ?_, ?_⟩
  · exact hH.trans (H₀.figure_toSurface.symm.trans hH₀.figure_toSurface)
  · have h1 := (isStrict_cylinderEquivalence k C).arrow_transport_tensorHom_map (F₀.hom k)
      (G₀.hom k)
    rw [cylinderEquivalence_map_hom, cylinderEquivalence_map_hom] at h1
    exact h1.trans ((congrArg (cylinderEquivalence k C).functor.mapArrow.obj harr).trans
      hHarr.symm)

/-- Over the cylinder over the open unit interval, the associator is the morphism of a diagram
whose figure is the figure of the associator. -/
theorem cylinder_associator
    (A B D : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (cylinderOpens unitIntervalOpens) C) :
    letI := cylinderMonoidal k C
    ∃ E : SurfaceDiagram (cylinderOpens unitIntervalOpens) ((A.tensor B).tensor D)
        (A.tensor (B.tensor D)),
      E.figure = SurfaceBoundary.assocFigure A B D ∧
        Arrow.mk (α_ (SurfaceRibbonCat.of k A) (SurfaceRibbonCat.of k B)
          (SurfaceRibbonCat.of k D)).hom = Arrow.mk (E.toHom k) := by
  obtain ⟨A₀, rfl⟩ := Boundary.exists_toSurface_eq A
  obtain ⟨B₀, rfl⟩ := Boundary.exists_toSurface_eq B
  obtain ⟨D₀, rfl⟩ := Boundary.exists_toSurface_eq D
  let _ := RibbonCat.monoidalCategory k C
  obtain ⟨E₀, hE₀, harr⟩ :=
    (RibbonCat.isJuxtaposition_monoidalCategory k C).2.2.2.2.2.2.2.1 A₀ B₀ D₀
  obtain ⟨E, hE, hEarr⟩ := Diagram.exists_surfaceDiagram k E₀
    (X := (SurfaceBoundary.tensor (J := unitIntervalOpens) A₀.toSurface B₀.toSurface).tensor
      D₀.toSurface)
    (Y := SurfaceBoundary.tensor (J := unitIntervalOpens) A₀.toSurface
      (SurfaceBoundary.tensor (J := unitIntervalOpens) B₀.toSurface D₀.toSurface))
    (by rw [← Boundary.toSurface_tensor, ← Boundary.toSurface_tensor])
    (by rw [← Boundary.toSurface_tensor, ← Boundary.toSurface_tensor])
  refine ⟨E, ?_, ?_⟩
  · rw [hE, hE₀, Boundary.toSurface_assocFigure]
  · exact ((isStrict_cylinderEquivalence k C).arrow_transport_associator_obj A₀ B₀ D₀).trans
      ((congrArg (cylinderEquivalence k C).functor.mapArrow.obj harr).trans hEarr.symm)

/-- Over the cylinder over the open unit interval, the left unitor is the morphism of a diagram
of vertical ribbons sliding from the upper half to the whole cylinder. -/
theorem cylinder_leftUnitor
    (A : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (cylinderOpens unitIntervalOpens) C) :
    letI := cylinderMonoidal k C
    ∃ E : SurfaceDiagram (cylinderOpens unitIntervalOpens)
        ((SurfaceBoundary.empty (cylinderOpens unitIntervalOpens) C).tensor A) A,
      E.figure = A.leftUnitorFigure ∧
        Arrow.mk (λ_ (SurfaceRibbonCat.of k A)).hom = Arrow.mk (E.toHom k) := by
  obtain ⟨A₀, rfl⟩ := Boundary.exists_toSurface_eq A
  let _ := RibbonCat.monoidalCategory k C
  obtain ⟨E₀, hE₀, harr⟩ :=
    (RibbonCat.isJuxtaposition_monoidalCategory k C).2.2.2.2.2.2.2.2.1 A₀
  obtain ⟨E, hE, hEarr⟩ := Diagram.exists_surfaceDiagram k E₀
    (X := SurfaceBoundary.tensor (J := unitIntervalOpens)
      (SurfaceBoundary.empty (cylinderOpens unitIntervalOpens) C) A₀.toSurface)
    (Y := A₀.toSurface)
    (by rw [Boundary.toSurface_tensor, Boundary.toSurface_empty]; rfl) rfl
  refine ⟨E, ?_, ?_⟩
  · rw [hE, hE₀, Boundary.toSurface_tubeFigure_slide_rHalf]
    rfl
  · exact ((isStrict_cylinderEquivalence k C).arrow_transport_leftUnitor_obj A₀).trans
      ((congrArg (cylinderEquivalence k C).functor.mapArrow.obj harr).trans hEarr.symm)

/-- Over the cylinder over the open unit interval, the right unitor is the morphism of a
diagram of vertical ribbons sliding from the lower half to the whole cylinder. -/
theorem cylinder_rightUnitor
    (A : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (cylinderOpens unitIntervalOpens) C) :
    letI := cylinderMonoidal k C
    ∃ E : SurfaceDiagram (cylinderOpens unitIntervalOpens)
        (A.tensor (SurfaceBoundary.empty (cylinderOpens unitIntervalOpens) C)) A,
      E.figure = A.rightUnitorFigure ∧
        Arrow.mk (ρ_ (SurfaceRibbonCat.of k A)).hom = Arrow.mk (E.toHom k) := by
  obtain ⟨A₀, rfl⟩ := Boundary.exists_toSurface_eq A
  let _ := RibbonCat.monoidalCategory k C
  obtain ⟨E₀, hE₀, harr⟩ :=
    (RibbonCat.isJuxtaposition_monoidalCategory k C).2.2.2.2.2.2.2.2.2 A₀
  obtain ⟨E, hE, hEarr⟩ := Diagram.exists_surfaceDiagram k E₀
    (X := SurfaceBoundary.tensor (J := unitIntervalOpens) A₀.toSurface
      (SurfaceBoundary.empty (cylinderOpens unitIntervalOpens) C))
    (Y := A₀.toSurface)
    (by rw [Boundary.toSurface_tensor, Boundary.toSurface_empty]; rfl) rfl
  refine ⟨E, ?_, ?_⟩
  · rw [hE, hE₀, Boundary.toSurface_tubeFigure_slide_lHalf]
    rfl
  · exact ((isStrict_cylinderEquivalence k C).arrow_transport_rightUnitor_obj A₀).trans
      ((congrArg (cylinderEquivalence k C).functor.mapArrow.obj harr).trans hEarr.symm)

/-- Over the cylinder over the open unit interval, the dual of an object has the opposite
directions. -/
theorem cylinder_rightDual
    (A : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (cylinderOpens unitIntervalOpens) C) :
    letI := cylinderMonoidal k C
    letI := cylinderRightRigid k C
    (SurfaceRibbonCat.of k A)ᘁ = SurfaceRibbonCat.of k A.dual := by
  obtain ⟨A₀, rfl⟩ := Boundary.exists_toSurface_eq A
  let _ := RibbonCat.monoidalCategory k C
  let _ := RibbonCat.rightRigidCategory k C
  have h := (isStrict_cylinderEquivalence k C).transport_rightDual_obj A₀
  have h2 : (cylinderEquivalence k C).functor.obj (Boundary.dual A₀) =
      SurfaceRibbonCat.of k A₀.toSurface.dual := by
    rw [← Boundary.toSurface_dual]
    rfl
  exact h.trans h2

/-- Over the cylinder over the open unit interval, the unit of the duality is the morphism of a
diagram of arcs on the top face, pushed by any admissible number. -/
theorem cylinder_coevaluation
    (P : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (cylinderOpens unitIntervalOpens) C) (c : ℝ)
    (hc : P.IsPush c) :
    letI := cylinderMonoidal k C
    letI := cylinderRightRigid k C
    ∃ E : SurfaceDiagram (cylinderOpens unitIntervalOpens)
        (SurfaceBoundary.empty (cylinderOpens unitIntervalOpens) C) (P.tensor P.dual),
      E.figure = P.arcsFigure true c ∧
        Arrow.mk (η_ (SurfaceRibbonCat.of k P) (SurfaceRibbonCat.of k P)ᘁ) =
          Arrow.mk (E.toHom k) := by
  obtain ⟨P₀, rfl⟩ := Boundary.exists_toSurface_eq P
  let _ := RibbonCat.monoidalCategory k C
  let _ := RibbonCat.rightRigidCategory k C
  obtain ⟨E₀, hE₀, harr⟩ :=
    (RibbonCat.isCrossingTwist k C).2.2.2.2.1 P₀ c (Boundary.isPush_of_toSurface hc)
  obtain ⟨E, hE, hEarr⟩ := Diagram.exists_surfaceDiagram k E₀
    (X := SurfaceBoundary.empty (cylinderOpens unitIntervalOpens) C)
    (Y := SurfaceBoundary.tensor (J := unitIntervalOpens) P₀.toSurface P₀.toSurface.dual)
    Boundary.toSurface_empty (by rw [Boundary.toSurface_tensor, Boundary.toSurface_dual])
  refine ⟨E, ?_, ?_⟩
  · exact hE.trans ((congrArg Figure.toSurface hE₀).trans
      (Boundary.toSurface_arcsFigure _ c P₀))
  · exact ((isStrict_cylinderEquivalence k C).arrow_transport_coevaluation_obj P₀).trans
      ((congrArg (cylinderEquivalence k C).functor.mapArrow.obj harr).trans hEarr.symm)

/-- Over the cylinder over the open unit interval, the counit of the duality is the morphism of
a diagram of arcs on the bottom face, pushed by any admissible number. -/
theorem cylinder_evaluation
    (P : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (cylinderOpens unitIntervalOpens) C) (c : ℝ)
    (hc : P.IsPush c) :
    letI := cylinderMonoidal k C
    letI := cylinderRightRigid k C
    ∃ E : SurfaceDiagram (cylinderOpens unitIntervalOpens) (P.dual.tensor P)
        (SurfaceBoundary.empty (cylinderOpens unitIntervalOpens) C),
      E.figure = P.arcsFigure false c ∧
        Arrow.mk (ε_ (SurfaceRibbonCat.of k P) (SurfaceRibbonCat.of k P)ᘁ) =
          Arrow.mk (E.toHom k) := by
  obtain ⟨P₀, rfl⟩ := Boundary.exists_toSurface_eq P
  let _ := RibbonCat.monoidalCategory k C
  let _ := RibbonCat.rightRigidCategory k C
  obtain ⟨E₀, hE₀, harr⟩ :=
    (RibbonCat.isCrossingTwist k C).2.2.2.2.2 P₀ c (Boundary.isPush_of_toSurface hc)
  obtain ⟨E, hE, hEarr⟩ := Diagram.exists_surfaceDiagram k E₀
    (X := SurfaceBoundary.tensor (J := unitIntervalOpens) P₀.toSurface.dual P₀.toSurface)
    (Y := SurfaceBoundary.empty (cylinderOpens unitIntervalOpens) C)
    (by rw [Boundary.toSurface_tensor, Boundary.toSurface_dual]) Boundary.toSurface_empty
  refine ⟨E, ?_, ?_⟩
  · exact hE.trans ((congrArg Figure.toSurface hE₀).trans
      (Boundary.toSurface_arcsFigure _ c P₀))
  · exact ((isStrict_cylinderEquivalence k C).arrow_transport_evaluation_obj P₀).trans
      ((congrArg (cylinderEquivalence k C).functor.mapArrow.obj harr).trans hEarr.symm)

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- Objects given, component by component, through the strips over pairwise disjoint components
of the open unit interval are objects of the square, and a figure drawn in each strip is the
figure of the square, read over the plane. Here `Φ` assigns a figure to two objects of the
square, the empty figure to the two objects with no point. -/
theorem IsIntervalComponent.exists_toSurface_eq (Φ : Boundary C → Boundary C → Figure C)
    (hΦ : Φ Boundary.empty Boundary.empty = ⊥) {m : ℕ}
    {σ : Fin m → ℝ × ℝ × ℝ} {A' B' : Fin m → Boundary C}
    {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (cylinderOpens unitIntervalOpens) C}
    (hc : ∀ i, IsIntervalComponent unitIntervalOpens (chartLine (σ i)))
    (hσ : Pairwise fun i j =>
      Disjoint (stripBase (chartLine (σ i))) (stripBase (chartLine (σ j))))
    (hA : A.pts = ⋃ i, stripPts (chartLine (σ i)) (A' i))
    (hB : B.pts = ⋃ i, stripPts (chartLine (σ i)) (B' i)) :
    ∃ A₀ B₀ : Boundary C, A₀.toSurface = A ∧ B₀.toSurface = B ∧
      (⨆ i, (Φ (A' i) (B' i)).push (stripSpace (chartLine (σ i)))) =
        (Φ A₀ B₀).toSurface := by
  have hm := IsIntervalComponent.le_one_of_pairwise_disjoint hc hσ
  obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
  · refine ⟨Boundary.empty, Boundary.empty, ?_, ?_, ?_⟩
    · rw [Boundary.toSurface_empty]
      exact SurfaceBoundary.ext_pts (by rw [hA, iUnion_of_empty]; rfl)
    · rw [Boundary.toSurface_empty]
      exact SurfaceBoundary.ext_pts (by rw [hB, iUnion_of_empty]; rfl)
    · rw [iSup_of_empty, hΦ]
      exact Prod.ext (image_empty _).symm (image_empty _).symm
  · have h1 : ∀ f : Fin 1 → Set (TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) × C × Bool),
        (⋃ i, f i) = f 0 := by
      intro f
      ext x
      simp [Fin.exists_fin_one]
    refine ⟨A' 0, B' 0, ?_, ?_, ?_⟩
    · exact SurfaceBoundary.ext_pts (by rw [hA, h1, (hc 0).stripPts_eq])
    · exact SurfaceBoundary.ext_pts (by rw [hB, h1, (hc 0).stripPts_eq])
    · rw [iSup_unique, (hc default).stripSpace_eq_surfacePt, Figure.push_surfacePt]
      rfl

/-- Over the cylinder over the open unit interval, the braiding of two objects is the morphism
of the diagram of the crossing drawn in the strip over the interval. -/
theorem cylinder_braiding (m : ℕ) (σ : Fin m → ℝ × ℝ × ℝ)
    (A' B' : Fin m → Boundary C)
    (A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (cylinderOpens unitIntervalOpens) C)
    (hc : ∀ i, IsIntervalComponent unitIntervalOpens (chartLine (σ i)))
    (hσ : Pairwise fun i j =>
      Disjoint (stripBase (chartLine (σ i))) (stripBase (chartLine (σ j))))
    (hA : A.pts = ⋃ i, stripPts (chartLine (σ i)) (A' i))
    (hB : B.pts = ⋃ i, stripPts (chartLine (σ i)) (B' i)) :
    letI := cylinderMonoidal k C
    letI := cylinderBraided k C
    ∃ E : SurfaceDiagram (cylinderOpens unitIntervalOpens) (A.tensor B) (B.tensor A),
      E.figure = ⨆ i, (Boundary.braidFigure (A' i) (B' i)).push
          (stripSpace (chartLine (σ i))) ∧
        Arrow.mk (β_ (SurfaceRibbonCat.of k A) (SurfaceRibbonCat.of k B)).hom =
          Arrow.mk (E.toHom k) := by
  obtain ⟨A₀, B₀, rfl, rfl, hfig⟩ := IsIntervalComponent.exists_toSurface_eq
    (fun X Y : Boundary C => Boundary.braidFigure X Y)
    (by simp [Boundary.braidFigure, Boundary.tubeFigure_empty]) hc hσ hA hB
  let _ := RibbonCat.monoidalCategory k C
  let _ := RibbonCat.braidedCategory k C
  obtain ⟨E₀, hE₀, harr⟩ := (RibbonCat.isCrossingTwist k C).2.1 A₀ B₀
  obtain ⟨E, hE, hEarr⟩ := Diagram.exists_surfaceDiagram k E₀
    (Boundary.toSurface_tensor A₀ B₀) (Boundary.toSurface_tensor B₀ A₀)
  refine ⟨E, ?_, ?_⟩
  · exact hE.trans ((congrArg Figure.toSurface hE₀).trans hfig.symm)
  · exact ((isStrict_cylinderEquivalence k C).arrow_transport_braiding_obj A₀ B₀).trans
      ((congrArg (cylinderEquivalence k C).functor.mapArrow.obj harr).trans hEarr.symm)

/-- Over the cylinder over the open unit interval, the twist of an object is the morphism of
the diagram of the full turn drawn in the strip over the interval. -/
theorem cylinder_twist (m : ℕ) (σ : Fin m → ℝ × ℝ × ℝ)
    (A' : Fin m → Boundary C)
    (A : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (cylinderOpens unitIntervalOpens) C)
    (hc : ∀ i, IsIntervalComponent unitIntervalOpens (chartLine (σ i)))
    (hσ : Pairwise fun i j =>
      Disjoint (stripBase (chartLine (σ i))) (stripBase (chartLine (σ j))))
    (hA : A.pts = ⋃ i, stripPts (chartLine (σ i)) (A' i)) :
    ∃ E : SurfaceDiagram (cylinderOpens unitIntervalOpens) A A,
      E.figure = ⨆ i, ((A' i).tubeFigure Block.fullTurn).push
          (stripSpace (chartLine (σ i))) ∧
        Arrow.mk ((cylinderTwist k C).hom.app (SurfaceRibbonCat.of k A)) =
          Arrow.mk (E.toHom k) := by
  obtain ⟨A₀, -, rfl, -, hfig⟩ := IsIntervalComponent.exists_toSurface_eq
    (fun X _ : Boundary C => X.tubeFigure Block.fullTurn)
    (Boundary.tubeFigure_empty _) hc hσ hA hA
  obtain ⟨E₀, hE₀, harr⟩ := (RibbonCat.isCrossingTwist k C).2.2.1 A₀
  obtain ⟨E, hE, hEarr⟩ := Diagram.exists_surfaceDiagram k E₀ (X := A₀.toSurface)
    (Y := A₀.toSurface) rfl rfl
  refine ⟨E, ?_, ?_⟩
  · exact hE.trans ((congrArg Figure.toSurface hE₀).trans hfig.symm)
  · exact ((isStrict_cylinderEquivalence k C).arrow_transportTwist_obj (RibbonCat.twistIso k C)
      A₀).trans ((congrArg (cylinderEquivalence k C).functor.mapArrow.obj harr).trans hEarr.symm)

/-- Over the cylinder over the open unit interval every two objects are given through one strip
whose parametrisation is affine in the chart of the line; so, for a braiding and a twist that
are the crossing and the full turn in all such strips, any two objects are given in some strips
in which the braiding is the crossing and the twist is the full turn. -/
theorem exists_strips_unitInterval
    {M : MonoidalCategory (SurfaceRibbonCat k (cylinderOpens unitIntervalOpens) C)}
    {Br : @BraidedCategory (SurfaceRibbonCat k (cylinderOpens unitIntervalOpens) C) _ M}
    {ϑ : 𝟭 (SurfaceRibbonCat k (cylinderOpens unitIntervalOpens) C) ≅
      𝟭 (SurfaceRibbonCat k (cylinderOpens unitIntervalOpens) C)}
    (hb : ∀ (m : ℕ) (σ : Fin m → ℝ × ℝ × ℝ) (A' B' : Fin m → Boundary C)
      (A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (cylinderOpens unitIntervalOpens) C),
      (∀ i, IsIntervalComponent unitIntervalOpens (chartLine (σ i))) →
      Pairwise (fun i j => Disjoint (stripBase (chartLine (σ i))) (stripBase (chartLine (σ j)))) →
      A.pts = ⋃ i, stripPts (chartLine (σ i)) (A' i) →
      B.pts = ⋃ i, stripPts (chartLine (σ i)) (B' i) →
      ∃ E : SurfaceDiagram (cylinderOpens unitIntervalOpens) (A.tensor B) (B.tensor A),
        E.figure = ⨆ i, (Boundary.braidFigure (A' i) (B' i)).push
            (stripSpace (chartLine (σ i))) ∧
          Arrow.mk (@BraidedCategory.braiding _ _ M Br (SurfaceRibbonCat.of k A)
            (SurfaceRibbonCat.of k B)).hom = Arrow.mk (E.toHom k))
    (ht : ∀ (m : ℕ) (σ : Fin m → ℝ × ℝ × ℝ) (A' : Fin m → Boundary C)
      (A : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (cylinderOpens unitIntervalOpens) C),
      (∀ i, IsIntervalComponent unitIntervalOpens (chartLine (σ i))) →
      Pairwise (fun i j => Disjoint (stripBase (chartLine (σ i))) (stripBase (chartLine (σ j)))) →
      A.pts = ⋃ i, stripPts (chartLine (σ i)) (A' i) →
      ∃ E : SurfaceDiagram (cylinderOpens unitIntervalOpens) A A,
        E.figure = ⨆ i, ((A' i).tubeFigure Block.fullTurn).push
            (stripSpace (chartLine (σ i))) ∧
          Arrow.mk (ϑ.hom.app (SurfaceRibbonCat.of k A)) = Arrow.mk (E.toHom k))
    (A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (cylinderOpens unitIntervalOpens) C) :
    ∃ (m : ℕ) (γ : Fin m → ℝ → ℝ) (A' B' : Fin m → Boundary C),
      (∀ i, IsIntervalComponent unitIntervalOpens (γ i)) ∧
      Pairwise (fun i j => Disjoint (stripBase (γ i)) (stripBase (γ j))) ∧
      A.pts = ⋃ i, stripPts (γ i) (A' i) ∧ B.pts = ⋃ i, stripPts (γ i) (B' i) ∧
      (∃ E : SurfaceDiagram (cylinderOpens unitIntervalOpens) (A.tensor B) (B.tensor A),
        E.figure = ⨆ i, (Boundary.braidFigure (A' i) (B' i)).push (stripSpace (γ i)) ∧
          Arrow.mk (@BraidedCategory.braiding _ _ M Br (SurfaceRibbonCat.of k A)
            (SurfaceRibbonCat.of k B)).hom = Arrow.mk (E.toHom k)) ∧
      ∃ E : SurfaceDiagram (cylinderOpens unitIntervalOpens) A A,
        E.figure = ⨆ i, ((A' i).tubeFigure Block.fullTurn).push (stripSpace (γ i)) ∧
          Arrow.mk (ϑ.hom.app (SurfaceRibbonCat.of k A)) = Arrow.mk (E.toHom k) := by
  obtain ⟨A₀, rfl⟩ := Boundary.exists_toSurface_eq A
  obtain ⟨B₀, rfl⟩ := Boundary.exists_toSurface_eq B
  have hσ : ∀ _ : Fin 1, IsIntervalComponent unitIntervalOpens
      (chartLine ((0 : ℝ), (0 : ℝ), (1 : ℝ))) := fun _ => isIntervalComponent_unitIntervalOpens
  have hd : Pairwise fun i j : Fin 1 =>
      Disjoint (stripBase (chartLine ((0 : ℝ), (0 : ℝ), (1 : ℝ))))
        (stripBase (chartLine ((0 : ℝ), (0 : ℝ), (1 : ℝ)))) :=
    fun i j hij => absurd (Subsingleton.elim i j) hij
  have hp : ∀ X : Boundary C, X.toSurface.pts =
      ⋃ _ : Fin 1, stripPts (chartLine ((0 : ℝ), (0 : ℝ), (1 : ℝ))) X := fun X => by
    rw [iUnion_const, (hσ 0).stripPts_eq]
  exact ⟨1, fun _ => chartLine ((0 : ℝ), (0 : ℝ), (1 : ℝ)), fun _ => A₀, fun _ => B₀, hσ, hd,
    hp A₀, hp B₀, hb 1 _ _ _ _ _ hσ hd (hp A₀) (hp B₀), ht 1 _ _ _ hσ hd (hp A₀)⟩

variable (C) in
/-- The twist of the category of ribbon diagrams over the cylinder over the open unit interval
is a ribbon structure. -/
theorem cylinder_isRibbon :
    @TensorCat.IsRibbon _ _ (cylinderMonoidal k C) (cylinderBraided k C) (cylinderRightRigid k C)
      (cylinderTwist k C) := by
  let _ := RibbonCat.monoidalCategory k C
  let _ := RibbonCat.braidedCategory k C
  let _ := RibbonCat.rightRigidCategory k C
  let _ := cylinderMonoidal k C
  let _ := cylinderBraided k C
  let _ := cylinderRightRigid k C
  let _ : (cylinderEquivalence k C).inverse.Braided :=
    Equivalence.transportInverseBraided (cylinderEquivalence k C)
  exact TensorCat.IsRibbon.of_preservesTwist (cylinderEquivalence k C).inverse
    (fun X => (isStrict_cylinderEquivalence k C).inverse_map_transportTwist
      (RibbonCat.twistIso k C) X) (RibbonCat.isRibbon_twistIso k C)

variable (C) in
/-- **The monoidal structure of the cylinder over the open unit interval.** The monoidal
structure carried over from the square is the one of the juxtaposition of two copies of the
cylinder in the coordinate of `[0, 1]`. -/
theorem isCylinderJuxtaposition_unitInterval :
    SurfaceRibbonCat.IsCylinderJuxtaposition (k := k) (C := C) unitIntervalOpens
      (cylinderMonoidal k C) := by
  let _ := RibbonCat.monoidalCategory k C
  have hJ := RibbonCat.isJuxtaposition_monoidalCategory k C
  have _ : (cylinderEquivalence k C).functor.Additive :=
    inferInstanceAs (RibbonCat.toPresented (cylinderSystemEquiv C) k).Additive
  have _ : (cylinderEquivalence k C).functor.Linear k :=
    inferInstanceAs ((RibbonCat.toPresented (cylinderSystemEquiv C) k).Linear k)
  exact ⟨chartAt_plane_eq_prod, cylinder_tensorObj k, cylinder_tensorUnit k,
    fun f f' g => Equivalence.transport_add_tensorHom (cylinderEquivalence k C) hJ.2.2.1 f f' g,
    fun f g g' => Equivalence.transport_tensorHom_add (cylinderEquivalence k C) hJ.2.2.2.1 f g g',
    fun r f g => Equivalence.transport_smul_tensorHom (cylinderEquivalence k C) hJ.2.2.2.2.1 r f g,
    fun r f g => Equivalence.transport_tensorHom_smul (cylinderEquivalence k C) hJ.2.2.2.2.2.1
      r f g,
    cylinder_tensorHom k, cylinder_associator k, cylinder_leftUnitor k, cylinder_rightUnitor k⟩

variable (C) in
/-- **The ribbon structure of the cylinder over the open unit interval.** The monoidal
structure, the duals, the braiding and the twist carried over from the square are the ones of
the cylinder: juxtaposition in the coordinate of `[0, 1]`, duals by reversing directions with
caps and cups, crossings in the strip over the interval and full turns, and the twist is a
ribbon structure. -/
theorem isCylinderRibbon_unitInterval :
    SurfaceRibbonCat.IsCylinderRibbon (k := k) (C := C) unitIntervalOpens (cylinderMonoidal k C)
      (cylinderRightRigid k C) (fun _ => cylinderBraided k C) (fun _ => cylinderTwist k C) :=
  ⟨isCylinderJuxtaposition_unitInterval k C, cylinder_rightDual k, cylinder_coevaluation k,
    cylinder_evaluation k,
    fun _ => ⟨cylinder_braiding k, cylinder_twist k,
      exists_strips_unitInterval k (cylinder_braiding k) (cylinder_twist k),
      cylinder_isRibbon k C⟩⟩

end RibbonGraphB

end
