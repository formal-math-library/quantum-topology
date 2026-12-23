import Canon.Lemmas.StandardForms.AnySize.StrictPaths
import Canon.StandardForms.AnySize.Noncompact

/-!
# Calabi–Yau objects given by natural transformations, in any universe

When the theory and the family of a pair are natural transformations all the paths that
`StandardForms.AnySize.IsCounitOnDiscs` composes are constant, so the clause says that the images of
the discs are counits.

## Main results

* `StandardForms.AnySize.isCounitOnDiscs_ofNatTrans_iff`,
  `StandardForms.AnySize.natTrans_isCounitOnDiscs_iff`: pairs of natural transformations.
* `StandardForms.AnySize.mem_calabiYauSpace_iff_vertices`,
  `StandardForms.AnySize.mem_calabiYauSpace_vertex_iff`: the simplices and the vertices of the space
  of Calabi–Yau objects.
-/

universe w

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherBord Bundle CobordismProgram
open CobordismLurie (liftGamma liftSSet)
open HigherCat.NUpleSimplicialSpace (truncation)

noncomputable section

namespace StandardForms.AnySize

variable {X : Type} [TopologicalSpace X] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  {C : SegalGamma ⥤ NUpleSimplicialSpace.{w} (1 + 1)} {hC : IsSymmetricMonoidalComplete C}

/-- The counit clause in terms of the values on a composable pair and on a disc. -/
theorem isCounitOnDiscs_iff
    {Z₀ : (symmMonoidalFun (liftGamma.{w} (oneDimensional E)) (C ⋙ truncation 1 1)).core _⦋0⦌}
    {η : (cellFamilies C (liftSSet.{w} (roundDiscs E : SSet.{0}))) _⦋0⦌} :
    IsCounitOnDiscs hC Z₀ η ↔
      ∀ k T, IsCircleCut E k T → ∃ u v q e : HoArrow (pairLevels (C.obj (1 : ℕ)) _⦋1⦌),
        HoArrow.IsComposite u (sourceArrow E C k η) (cutArrow E C T Z₀) ∧
        HoArrow.IsComposite u (discCell E C k η) v ∧ q.IsIso ∧ HoArrow.IsComposite v q e ∧
        IsCounitArrow (C.obj (1 : ℕ)) (hC.2 (1 : ℕ)) (cutTriangle E C T Z₀) e :=
  Iff.rfl

/-- For a pair of natural transformations the clause says that the image of each disc with a cut
circle, up to an invertible 2-morphism at its target, is the counit of an adjunction of the images
of the two halves of the circle. -/
theorem isCounitOnDiscs_ofNatTrans_iff (x : (fillingPairs E C) _⦋0⦌)
    {β : liftGamma.{w} (oneDimensional E) ⟶ C ⋙ truncation 1 1}
    {ψ : (Functor.const (Ends × UnitalArrowShape)).obj (liftSSet.{w} (roundDiscs E : SSet.{0})) ⟶
      unitalCellIndex ⋙ Functor.uncurry.obj C}
    (hβ : x.1.1 = symmMonoidalFun.ofNatTrans β) (hψ : x.1.2 = coherentNat.ofNatTrans ψ) :
    IsCounitOnDiscs hC x.1.1 x.1.2 ↔
      ∀ (k : (roundDiscs E : SSet.{0}) _⦋0⦌)
        (T : (((oneDimensional E).obj (1 : ℕ)).obj (op fun _ => ⦋2⦌)) _⦋0⦌), IsCircleCut E k T →
        ∃ q e : HoArrow (pairLevels (C.obj (1 : ℕ)) _⦋1⦌), q.IsIso ∧
          HoArrow.IsComposite (HoArrow.ofEdge (((C.obj (1 : ℕ)).map (relabelHigh ⦋1⦌).op).app _
            ((ψ.app discTop).app _ (ULift.up k)))) q e ∧
          IsCounitArrow (C.obj (1 : ℕ)) (hC.2 (1 : ℕ))
            (((C.obj (1 : ℕ)).map (relabelLow ⦋2⦌).op).app _
              (((β.app (1 : ℕ)).app (op fun _ => ⦋2⦌)).app _ (ULift.up T))) e := by
  have hcut : ∀ T, cutTriangle E C T x.1.1 = ((C.obj (1 : ℕ)).map (relabelLow ⦋2⦌).op).app _
      (((β.app (1 : ℕ)).app (op fun _ => ⦋2⦌)).app _ (ULift.up T)) := fun T => by
    rw [cutTriangle, hβ]
    exact congrArg _ (coherentNat.evalAt_ofNatTrans _ _ _)
  refine isCounitOnDiscs_iff.trans (forall₃_congr fun k T hT => ?_)
  rw [hcut]
  obtain ⟨u, hu, hv⟩ := exists_isComposite_ofNatTrans hC x (hβ.trans rfl) hψ hT.1
  constructor
  · rintro ⟨u', v, q, e, hu', hv', h⟩
    rw [eq_of_isComposite_paths hC hu' hv' hu hv] at h
    exact ⟨q, e, h⟩
  · rintro ⟨q, e, h⟩
    exact ⟨u, _, q, e, hu, hv, h⟩

/-- The counit clause for the pair of a natural transformation on the noncompact part. -/
theorem natTrans_isCounitOnDiscs_iff (α : liftGamma.{w} (ncPart E) ⟶ C) :
    IsCounitOnDiscs hC (((theoryRestrict E C).app _ (symmMonoidalFun.ofNatTrans α)))
        ((discValues E C).app _ (symmMonoidalFun.ofNatTrans α)) ↔
      ∀ (k : (roundDiscs E : SSet.{0}) _⦋0⦌)
        (T : (((oneDimensional E).obj (1 : ℕ)).obj (op fun _ => ⦋2⦌)) _⦋0⦌), IsCircleCut E k T →
        ∃ q e : HoArrow (pairLevels (C.obj (1 : ℕ)) _⦋1⦌), q.IsIso ∧
          HoArrow.IsComposite (HoArrow.ofEdge (((C.obj (1 : ℕ)).map (relabelHigh ⦋1⦌).op).app _
            (((α.app (1 : ℕ)).app cellTop.2).app _ (ULift.up k.1)))) q e ∧
          IsCounitArrow (C.obj (1 : ℕ)) (hC.2 (1 : ℕ))
            (((C.obj (1 : ℕ)).map (relabelLow ⦋2⦌).op).app _
              (((α.app (1 : ℕ)).app (op ((appendZeroFunctor 1 1).obj fun _ => ⦋2⦌))).app _
                (ULift.up T))) e := by
  refine (isCounitOnDiscs_ofNatTrans_iff ((evalFillings E C).app _
    (symmMonoidalFun.ofNatTrans α)) (theoryRestrict_ofNatTrans α)
    (discValues_ofNatTrans α)).trans (forall₃_congr fun k T hT => ?_)
  have e : ((liftedDiscFaces E ≫ Functor.whiskerLeft unitalCellIndex (Functor.uncurry.map α)).app
      discTop).app _ (ULift.up k) = ((α.app (1 : ℕ)).app cellTop.2).app _ (ULift.up k.1) :=
    congrArg (((α.app (1 : ℕ)).app cellTop.2).app (op ⦋0⦌)) (liftedDiscFaces_top k)
  rw [e]
  rfl

section Vertex

variable [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E] (hE : IsOrientationBundle 2 E)

/-- A simplex is one of Calabi–Yau objects exactly when its family goes from the values of its
theory on the circles to those on the empty 1-manifolds and all its vertices are Calabi–Yau objects.
-/
theorem mem_calabiYauSpace_iff_vertices {Δ : SimplexCategoryᵒᵖ}
    (s : (calabiYauData E C).obj Δ) :
    s ∈ (calabiYauSpace hE hC).obj Δ ↔
      (∀ j, (boundaryValues E C j).app Δ s.1 = (cellEnds C _ j).app Δ s.2) ∧
        ∀ i : ⦋0⦌ ⟶ Δ.unop,
          (calabiYauData E C).map i.op s ∈ (calabiYauSpace hE hC).obj (op ⦋0⦌) := by
  refine ⟨fun h => ⟨h.1, fun i => (calabiYauSpace hE hC).map i.op h⟩, fun h => ⟨h.1, fun i => ?_⟩⟩
  have h' := (h.2 i).2 (𝟙 _)
  rw [op_id, CategoryTheory.Functor.map_id] at h'
  exact h'

/-- The vertices of the space of Calabi–Yau objects. -/
theorem mem_calabiYauSpace_vertex_iff (x : (fillingPairs E C) _⦋0⦌) :
    x.1 ∈ (calabiYauSpace hE hC).obj (op ⦋0⦌) ↔
      (∀ (p : X) (b : OrthonormalBasis (Fin 2) ℝ (E p)),
        CobordismLow.IsDualizable (isSymmetricMonoidalComplete_truncationOne hC).1
          ((liftedEvalOrientedPoint E C p b).app _ x.1.1)) ∧ IsCounitOnDiscs hC x.1.1 x.1.2 := by
  have hx : (calabiYauData E C).map (𝟙 ⦋0⦌ : ⦋0⦌ ⟶ ⦋0⦌).op x.1 = x.1 := by
    rw [op_id, CategoryTheory.Functor.map_id]
    rfl
  constructor
  · intro h
    have h' := h.2 (𝟙 _)
    rw [hx] at h'
    exact h'
  · refine fun h => ⟨x.2, fun i => ?_⟩
    obtain rfl : i = 𝟙 _ := Subsingleton.elim _ _
    rw [hx]
    exact h

end Vertex

end StandardForms.AnySize
