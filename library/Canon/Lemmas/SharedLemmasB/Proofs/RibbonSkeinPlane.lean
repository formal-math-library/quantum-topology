/-
The skein module of space and the skein algebra of the plane, with colours in a ribbon category.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Evaluation.RingCut
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Evaluation.SpaceRelation
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loose.Ambient
import Canon.Lemmas.RibbonGraph.Surface.SkeinAlgebraPlane
import Canon.Lemmas.Skein.RibbonSkein.Space

/-!
# Skeins over the plane and in space

A closed ribbon diagram of the cube is a closed diagram over the plane and a ribbon graph of space.
The skein algebra of the plane and the skein module of space are isomorphic, and the two classes of
every closed diagram correspond: a linear combination of diagrams vanishes in the one exactly when
it vanishes in the other.

## Main results

* `SharedLemmasB.exists_isotopic_spaceGraph`: every ribbon graph of space is isotopic to a closed
  diagram.
* `SharedLemmasB.exists_skeinAlgebra_linearEquiv_skeinModule`: the isomorphism.
-/

open CategoryTheory MonoidalCategory Set Function TopologicalSpace RibbonGraphB RibbonGraphB.Exists
open LatticeConjectures.Skein RibbonSkein RibbonSkein.EmbeddedRibbonGraph
open scoped ContDiff Manifold Topology

universe w v u

noncomputable section

namespace SharedLemmasB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- Every ribbon graph of space is isotopic to a closed diagram of the cube. -/
theorem exists_isotopic_spaceGraph (T : InManifold C spaceManifoldOrientation) :
    ∃ D : Diagram (Boundary.empty : Boundary C) Boundary.empty, Isotopic T (spaceGraph D) := by
  obtain ⟨S, hS, hT⟩ := exists_shape_space T
  obtain ⟨Θ, hΘ, hup, hcube⟩ := exists_motion hS
  set D : Diagram (Boundary.empty : Boundary C) Boundary.empty :=
    (hS.move (hΘ.contDiff_slice 1) (hΘ.injective 1) (hΘ.det_pos 1)).toDiagram hup
      (fun r s _ => hcube (mem_range_self _)) fun c q _ => hcube (mem_range_self _) with hD
  have hd : Differentiable ℝ (endMap Θ) := (hΘ.contDiff_slice 1).differentiable (by simp)
  have h1 : (spaceGraph D).figure =
      Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) (endMap Θ ∘ id) (shapeFigure S) :=
    image_shapeFigure_move_eq hS (fun p _ => mdifferentiableAt_id) (fun p _ => hd p)
      fun p _ => .rfl
  have h2 := h1.trans (Figure.image_comp (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) id (endMap Θ) (shapeFigure S)
    (fun z _ => mdifferentiableAt_id) fun z _ => (hd z.1).mdifferentiableAt)
  rw [← hT] at h2
  exact ⟨D, (IsEmbeddingFamily.isLooseIsotopic_of_isImage (U := univ) (V := univ)
    (Φ := fun t x => Θ (t, x)) ⟨isOpen_univ, fun x _ => hΘ.eq_id x,
      fun t _ x _ => (hΘ.contDiff.contMDiff.comp (contMDiff_fst.prodMk_space contMDiff_snd)) (t, x),
      fun t _ => (hΘ.injective t).injOn,
      fun t _ x _ => preservesAt_space_of_det3_pos (hΘ.det_pos t x)⟩ (subset_univ _)
    (fun _ _ => subset_univ _) (Prod.mk.inj h2)).isotopic⟩

/-- Closed diagrams that can be deformed into each other are isotopic graphs of space. -/
theorem isotopic_spaceGraph {D D' : Diagram (Boundary.empty : Boundary C) Boundary.empty}
    (h : D.IsDeformableTo D') : Isotopic (spaceGraph D) (spaceGraph D') := by
  induction h with
  | rel E E' h =>
    obtain h | ⟨γ, ν, κ, hγ, hν, hκ, hS, hE, hE'⟩ := h
    · have e : spaceGraph E = spaceGraph E' :=
        InManifold.ext_figure (congrArg (Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id) h)
      exact e ▸ .refl _
    · exact IsDrawnIsotopy.isotopic ⟨spaceDrawing E, spaceDrawing E', rfl, rfl,
        ⟨γ, ν, κ, hγ, hν, hκ, fun t ht => (hS t ht).imp fun S h => ⟨subset_univ _, h⟩, hE, hE'⟩,
        rfl, rfl⟩
  | refl E => exact .refl _
  | symm _ _ _ h => exact h.symm
  | trans _ _ _ _ _ h h' => exact h.trans h'

/-- A closed diagram straightens its own figure. -/
theorem isStraightened_spaceGraph (D : Diagram (Boundary.empty : Boundary C) Boundary.empty) :
    IsStraightened D (spaceGraph D).figure := by
  have hΘ : IsSpaceMotion fun p : ℝ × ℝ × ℝ × ℝ => p.2 :=
    ⟨contDiff_snd, fun _ => injective_id, fun t x => by simp [det3], fun _ => rfl⟩
  have h := hΘ.isStraightened D.isLoose_shape (D := D) (by
    rw [Shape.move, show endMap (fun p : ℝ × ℝ × ℝ × ℝ => p.2) = id from rfl]
    simp only [fderiv_id, ContinuousLinearMap.id_apply, id_eq])
  rwa [shapeFigure_shape] at h

variable [BraidedCategory C] [Preadditive C] {k : Type w} [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}

/-- A relation in a cube depends on the figures of the diagrams alone. -/
theorem isCubeRelation_of_figure_eq {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
    [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] {U : Opens M}
    {X Y X' Y' : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} {n : ℕ} {c : Fin n → k}
    {T : Fin n → SurfaceDiagram U X Y} {T' : Fin n → SurfaceDiagram U X' Y'}
    (h : ∀ i, (T i).figure = (T' i).figure) (hT : SurfaceDiagram.IsCubeRelation k θ c T) :
    SurfaceDiagram.IsCubeRelation k θ c T' := by
  obtain ⟨hθ, ε, A, B, D, hε, h1, h2, h3⟩ := hT
  simp only [h] at h1 h2
  exact ⟨hθ, ε, A, B, D, hε, h1, h2, h3⟩

/-- **Skeins over the plane are skeins of space.** The skein algebra of the plane is isomorphic to
the skein module of space, so that the two classes of every closed diagram of the cube
correspond. -/
theorem exists_skeinAlgebra_linearEquiv_skeinModule (hθ : TensorCat.IsRibbon θ) :
    ∃ e : SkeinAlgebra k θ (⊤ : Opens (ℝ × ℝ)) ≃ₗ[k] skeinModule k θ spaceManifoldOrientation,
      ∀ (D : Diagram (Boundary.empty : Boundary C) Boundary.empty)
        (T : SurfaceDiagram (⊤ : Opens (ℝ × ℝ)) (SurfaceBoundary.empty ⊤ C)
          (SurfaceBoundary.empty ⊤ C)),
        T.figure = D.figure.toSurface →
          e (SkeinAlgebra.mk k θ T) = skeinModule.mk k θ (spaceGraph D) := by
  let u : FreeMonoidalCategory (C × Bool) := FreeMonoidalCategory.unit
  have hev : ∀ f : 𝟙_ C ⟶ 𝟙_ C, RibbonDiagramB.eval θ (RibbonDiagramB.coupon u u f) = f :=
    fun f => RibbonDiagramB.eval_coupon θ u u f
  let g : End (𝟙_ C) →ₗ[k] skeinModule k θ spaceManifoldOrientation :=
    { toFun := fun f => skeinModule.mk k θ
        (drawnGraph (RibbonDiagramB.coupon u u f) (isDrawn_coupon_unit f))
      map_add' := fun a b => mk_drawnGraph_eq_add hθ _ _ _ (by rw [hev, hev, hev]; rfl)
      map_smul' := fun c a => mk_drawnGraph_eq_smul hθ _ _ c (by rw [hev, hev]; rfl) }
  have hg : ∀ (F : RibbonDiagramB C u u)
      (E : Diagram (Boundary.empty : Boundary C) Boundary.empty), E.figure = F.figure →
        skeinModule.mk k θ (spaceGraph E) = g (RibbonDiagramB.eval θ F) := fun F E hE => by
    have h := mk_eq_smul_of_figure_eq (T := spaceGraph E) hθ isOrientedCube_id ⟨E, hE⟩
      (isDrawn_coupon_unit (RibbonDiagramB.eval θ F))
      (congrArg (Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id) hE)
      (figure_drawnGraph _ (isDrawn_coupon_unit _)) (1 : k)
      ((one_smul k _).trans (hev _)).symm
    rwa [one_smul] at h
  let r : (Boundary.empty : Boundary C).evalObj ≅ 𝟙_ C := RibbonDiagramB.rowEval u
  have hval : ∀ f : 𝟙_ C ⟶ 𝟙_ C, spaceVal hθ
      (drawnGraph (RibbonDiagramB.coupon u u f) (isDrawn_coupon_unit f)) =
        r.hom ≫ f ≫ r.inv := fun f => by
    obtain ⟨E, hE⟩ := isDrawn_coupon_unit f
    have e : drawnGraph (RibbonDiagramB.coupon u u f) (isDrawn_coupon_unit f) = spaceGraph E :=
      InManifold.ext_figure ((figure_drawnGraph _ _).trans
        (congrArg (Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id) hE).symm)
    rw [e, spaceVal_eq hθ (isStraightened_spaceGraph E)]
    exact RibbonDiagramB.hasValue_presentedVal hθ (RibbonDiagramB.coupon u u f) E hE
  have hinj : Injective g := fun a b h => by
    have h1 := congrArg (isRegionInvariant_spaceVal (k := k) hθ univ).lift h
    simp only [g, LinearMap.coe_mk, AddHom.coe_mk, IsRegionInvariant.lift_mk, hval] at h1
    exact (cancel_mono r.inv).1 ((cancel_epi r.hom).1 h1)
  have hsurj : Surjective g := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← skeinModule.span_range_mk, Submodule.span_le]
    rintro _ ⟨T, rfl⟩
    obtain ⟨D, hD⟩ := exists_isotopic_spaceGraph T
    obtain ⟨F, E, hE, hdef⟩ := Diagram.exists_isDeformableTo_drawn (X := u) (Y := u) D
    exact ⟨_, (hg F E hE).symm.trans
      (skeinModule.mk_eq_of_isotopic (hD.trans (isotopic_spaceGraph hdef))).symm⟩
  obtain ⟨e, he⟩ := SkeinAlgebra.exists_algEquiv_plane k θ hθ
  refine ⟨e.symm.toLinearEquiv.trans (LinearEquiv.ofBijective g ⟨hinj, hsurj⟩), fun D T hT => ?_⟩
  obtain ⟨F, E, hE, hdef⟩ := Diagram.exists_isDeformableTo_drawn (X := u) (Y := u) D
  obtain ⟨T', hT'⟩ := SurfaceDiagram.exists_figure_eq_toSurface (U := ⊤) le_top F
  have hU : Icc (0 : ℝ × ℝ) 1 ⊆ (⊤ : Opens (ℝ × ℝ)) := fun _ _ => trivial
  have h := SkeinCat.sum_smul_homMk_eq_zero k θ (![1, -1] : Fin 2 → k) ![T, T']
    (isCubeRelation_of_figure_eq (fun i => by
        fin_cases i
        exacts [(Diagram.figure_toSurface D).trans hT.symm,
          (Diagram.figure_toSurface E).trans ((congrArg Figure.toSurface hE).trans hT'.symm)])
      (Diagram.isCubeRelation_toSurface_of_isDeformableTo k θ hθ hU le_top ![1, -1]
        (fun _ => F) ![D, E] (fun _ => E) (fun i => by
          fin_cases i
          exacts [hdef, Relation.EqvGen.refl _]) (fun _ => hE) (by simp [Fin.sum_univ_two])))
  rw [Fin.sum_univ_two] at h
  have h' : SkeinCat.homMk k θ T = SkeinCat.homMk k θ T' := by
    simpa [add_neg_eq_zero] using h
  rw [SkeinAlgebra.mk, h', ← SkeinAlgebra.mk, ← he F T' hT']
  exact (congrArg g (e.symm_apply_apply _)).trans ((hg F E hE).symm.trans
    (skeinModule.mk_eq_of_isotopic (isotopic_spaceGraph hdef)).symm)

end SharedLemmasB
