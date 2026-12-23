/-
A strand that begins inside a cylinder, and mapping cylinders.
-/
import Canon.Lemmas.CGP.CylinderNecessary
import Canon.Lemmas.DefectTQFT.RT.MappingCylinder.MarkRays
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Skein.Proofs.CylinderSquare
import Canon.Lemmas.RefinedNotions.InvariantStates.Proofs.CollarBall
import Canon.Lemmas.RefinedNotions.InvariantStates.Proofs.StubDrawing
import Canon.Lemmas.RefinedNotions.PunctureMotions.Action

/-!
# A strand that begins inside commutes with diffeomorphisms

Let a drawing in the cylinder over a sphere consist of vertical ribbons outside a part of the plane.
The identity of the segment times a diffeomorphism of the sphere that rests on this part carries the
drawing to itself.  So the cylinder commutes with the mapping cylinders of the diffeomorphism.

## Main definitions

* `RefinedNotions.InvariantStates.cylinderMap`: the identity of the segment times a diffeomorphism.
* `RefinedNotions.InvariantStates.LiesOver`: a figure over a part of the plane.
* `RefinedNotions.InvariantStates.IsStub`: a drawing that is vertical outside a part of the plane.

## Main results

* `RefinedNotions.InvariantStates.map_cylinder_comp_cylinderGraph`: the square of such a drawing.
* `RefinedNotions.InvariantStates.map_cylinder_comp_stub`: the square of the strand that begins inside.
-/

open BordismB CategoryTheory MonoidalCategory DGGPR Set Function
open DefectTQFT.MappingCylinder AlgebraicTopology
open scoped Manifold ContDiff Topology

noncomputable section

universe v u

namespace RefinedNotions.InvariantStates

open Supplements RibbonGraphB
open CGP (cylinderPoint)

variable {F : ClosedOrientedManifold 2}

/-- The identity of the segment times a diffeomorphism of the surface. -/
def cylinderMap (f : F.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ F.carrier) :
    (BordismB.cylinder F).carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ (BordismB.cylinder F).carrier :=
  ((cylinderDiffeomorph F).trans ((Diffeomorph.refl (𝓡∂ 1) (Icc (0 : ℝ) 1) ∞).prodCongr f)).trans
    (cylinderDiffeomorph F).symm

variable {f : F.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ F.carrier}

/-- The heights stay and the points of the surface move. -/
theorem cylinderMap_cylinderPoint (t : ℝ) (x : F.carrier) :
    cylinderMap f (cylinderPoint F t x) = cylinderPoint F t (f x) :=
  congrArg (fun z : Icc (0 : ℝ) 1 × F.carrier => (cylinderDiffeomorph F).symm (z.1, f z.2))
    (CGP.cylinderDiffeomorph_cylinderPoint F t x)

/-- Over fixed points the cylinder rests. -/
theorem cylinderMap_eq_self {z : (BordismB.cylinder F).carrier}
    (h : f (CGP.cylinderProj F z) = CGP.cylinderProj F z) : cylinderMap f z = z := by
  obtain ⟨t, -, e⟩ := CGP.exists_eq_cylinderPoint F z
  rw [e, cylinderMap_cylinderPoint, h]

/-- The orientation stays. -/
theorem preserves_cylinderMap (hf : F.orientation.Preserves F.orientation f) :
    (BordismB.cylinder F).orientation.Preserves (BordismB.cylinder F).orientation
      (cylinderMap f) := by
  have h₁ := (CGP.isCylinderMap_cylinder F).1
  have h₂ : ((Manifold.Orientation.icc (0 : ℝ) 1).prod F.orientation).Preserves
      ((Manifold.Orientation.icc 0 1).prod F.orientation)
      ((Diffeomorph.refl (𝓡∂ 1) (Icc (0 : ℝ) 1) ∞).prodCongr f) := fun p =>
    Manifold.Orientation.PreservesAt.prodMap (Manifold.Orientation.preservesAt_id _ p.1)
      (hf p.2) mdifferentiableAt_id (f.mdifferentiable (by simp) p.2)
  exact Manifold.Orientation.Preserves.diffeomorph_trans
    (Manifold.Orientation.Preserves.diffeomorph_trans h₁ h₂)
    (Manifold.Orientation.Preserves.diffeomorph_symm h₁)

/-- The map on the incoming collar. -/
theorem cylinderMap_inCollar (p : EuclideanHalfSpace 1 × F.carrier) :
    cylinderMap f ((BordismB.cylinder F).inCollar p) =
      (BordismB.cylinder F).inCollar (p.1, f p.2) := by
  refine (cylinderDiffeomorph F).injective (((cylinderDiffeomorph F).apply_symm_apply _).trans ?_)
  exact (congrArg (fun z : Icc (0 : ℝ) 1 × F.carrier => (z.1, f z.2))
    (cylinderDiffeomorph_inCollar F p)).trans (cylinderDiffeomorph_inCollar F (p.1, f p.2)).symm

/-- The map on the outgoing collar. -/
theorem cylinderMap_outCollar (p : EuclideanHalfSpace 1 × F.carrier) :
    cylinderMap f ((BordismB.cylinder F).outCollar p) =
      (BordismB.cylinder F).outCollar (p.1, f p.2) := by
  refine (cylinderDiffeomorph F).injective (((cylinderDiffeomorph F).apply_symm_apply _).trans ?_)
  exact (congrArg (fun z : Icc (0 : ℝ) 1 × F.carrier => (z.1, f z.2))
    (cylinderDiffeomorph_outCollar F p)).trans (cylinderDiffeomorph_outCollar F (p.1, f p.2)).symm

variable {C : Type u} [Category.{v} C]

/-- A figure over a part of the plane. -/
def LiesOver (K : Set (ℝ × ℝ)) (G : RibbonGraphB.Figure C) : Prop :=
  (∀ z ∈ G.1, (z.1.1, z.1.2.1) ∈ K) ∧ ∀ w ∈ G.2, ∀ q, ((w.1 q).1, (w.1 q).2.1) ∈ K

/-- A figure over a part of the disc where the diffeomorphism rests stays. -/
theorem map_image_of_liesOver (d : PlaneDisc F) {K : Set (ℝ × ℝ)}
    (hK : ∀ x ∈ K, ∀ᶠ y in 𝓝 (d.coord x), f y = y) {G : RibbonGraphB.Figure C}
    (hG : LiesOver K G) (α : ℝ → ℝ) :
    BordismFigure.map (cylinderMap f) (Figure.image (𝓡∂ (2 + 1)) (d.cylinderChart α) G) =
      Figure.image (𝓡∂ (2 + 1)) (d.cylinderChart α) G := by
  have key (x) (hx : x ∈ K) (t : ℝ) :
      cylinderMap f =ᶠ[𝓝 (cylinderPoint F t (d.coord x))] id := by
    have h := (CGP.continuous_cylinderProj F).tendsto (cylinderPoint F t (d.coord x))
    rw [CGP.cylinderProj_cylinderPoint] at h
    exact (h.eventually (hK x hx)).mono fun z hz => cylinderMap_eq_self hz
  refine Prod.ext ((image_congr ?_).trans (image_id _)) ((image_congr ?_).trans (image_id _))
  · rintro _ ⟨z, hz, rfl⟩
    have h := key _ (hG.1 z hz) (α z.1.2.2)
    refine figurePoint_ext h.self_of_nhds ?_ ?_ _
    · exact congrArg (fun A : EuclideanSpace ℝ (Fin (2 + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) =>
        A _) (h.mfderiv_eq.trans mfderiv_id)
    · exact congrArg (fun A : EuclideanSpace ℝ (Fin (2 + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) =>
        A _) (h.mfderiv_eq.trans mfderiv_id)
  · rintro w ⟨w₀, hw₀, -, ρ, hw, -⟩
    refine Prod.ext (funext fun q => ?_) rfl
    show cylinderMap f (w.1 q) = w.1 q
    rw [hw q]
    exact (key _ (hG.2 w₀ hw₀ (ρ q)) _).self_of_nhds

/-- Vertical ribbons over marked points that go to such with their rays stay. -/
theorem map_verticalFigure_cylinderPoint {S : DecoratedSurface C}
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier}
    (hr : SameRays (MarkedPoint.map f '' S.marks) S.marks) :
    (verticalFigure S (cylinderPoint S.surface)).map (cylinderMap f) =
      verticalFigure S (cylinderPoint S.surface) := by
  have h (t) (ht : t ∈ Ioo (0 : ℝ) 1) (x : S.surface.carrier) :
      MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1))
        (fun q : ℝ × S.surface.carrier => cylinderPoint S.surface q.1 q.2) (t, x) :=
    ((CGP.contMDiffOn_cylinderPoint S.surface).contMDiffAt
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht, mem_univ _⟩)).mdifferentiableAt (by simp)
  refine (verticalFigure_map S _ (cylinderMap f)
    (fun p _ t _ => (cylinderMap f).mdifferentiable (by simp) _) h fun t ht x =>
      ((cylinderMap f).mdifferentiable (by simp) _).comp (t, x) (h t ht x)).trans ?_
  have e : (fun t x => cylinderMap f (cylinderPoint S.surface t x)) =
      fun t x => cylinderPoint S.surface t (f x) :=
    funext fun t => funext fun x => cylinderMap_cylinderPoint t x
  rw [e]
  refine (verticalFigure_rayTarget (S := S) (S' := S) f (cylinderPoint S.surface) fun t ht y =>
    (CGP.contMDiff_cylinderPoint_right S.surface ht).mdifferentiable (by simp) y).symm.trans ?_
  exact verticalFigure_withMarks (T := S) _ _ hr.symm _

variable [MonoidalCategory C] [RightRigidCategory C]

/-- The drawing in the cylinder is carried to itself. -/
theorem map_figure_cylinderGraph (L : BordismB.ExtendedSurface) (d : PlaneDisc L.surface)
    {X Y : FreeMonoidalCategory (C × Bool)} {β : ℝ → ℝ} (hβ : IsCylinderReparam β)
    (D : Diagram (RibbonDiagramB.boundary X) (RibbonDiagramB.boundary Y))
    {G : RibbonGraphB.Figure C} (hD : D.figure = (RibbonDiagramB.boundary X).cylinder ⊔ G)
    {K : Set (ℝ × ℝ)} (hG : LiesOver K G)
    {f : L.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L.surface.carrier}
    (hK : ∀ x ∈ K, ∀ᶠ y in 𝓝 (d.coord x), f y = y)
    (hr : SameRays (MarkedPoint.map f '' (d.surface L (RibbonDiagramB.boundary X)).marks)
      (d.surface L (RibbonDiagramB.boundary X)).marks) :
    (PlaneDisc.cylinderGraph L d hβ D).figure.map (cylinderMap f) =
      (PlaneDisc.cylinderGraph L d hβ D).figure := by
  have hv := (PlaneDisc.figure_cylinderGraph L d hβ (drawing (.id X))).symm.trans
    (PlaneDisc.figure_vertical L d hβ (figure_drawing (.id X)))
  rw [figure_drawing] at hv
  have e : (PlaneDisc.cylinderGraph L d hβ D).figure =
      verticalFigure (d.surface L (RibbonDiagramB.boundary X)) (cylinderPoint L.surface) ⊔
        Figure.image (𝓡∂ (2 + 1)) (d.cylinderChart (invFun β)) (openPart G) := by
    rw [PlaneDisc.figure_cylinderGraph, hD, ← hv, ← Figure.image_sup, openPart_sup]
    rfl
  rw [e]
  exact (BordismFigure.map_sup _ _ _).trans (congrArg₂ (· ⊔ ·)
    (map_verticalFigure_cylinderPoint (S := d.surface L (RibbonDiagramB.boundary X)) hr)
    (map_image_of_liesOver d hK (G := openPart G) ⟨fun z hz => hG.1 z hz.1, hG.2⟩ _))

/-- Every drawing lies over the open square. -/
theorem liesOver_figure {X Y : FreeMonoidalCategory (C × Bool)} (T : RibbonDiagramB C X Y) :
    LiesOver openSquare T.figure := by
  obtain ⟨D, hD⟩ := T.isDrawn
  rw [← hD]
  refine ⟨fun z hz => ?_, fun w hw q => ?_⟩
  · obtain h | ⟨top, a, ha, e⟩ := mem_openCube_or_face D (D.fst_mem_support_of_mem_figure hz)
    · exact h.1
    · rw [e]
      exact Boundary.mem_openSquare _ a ha
  · exact (D.figure_subset_cube.2 w hw q).1

/-- The drawing consists of vertical ribbons over its lower row and of a part over `K`, which also
holds the further points of the upper row. -/
def IsStub {X Y : FreeMonoidalCategory (C × Bool)} (K : Set (ℝ × ℝ)) (T : RibbonDiagramB C X Y) :
    Prop :=
  (∃ G, LiesOver K G ∧ T.figure = (RibbonDiagramB.boundary X).cylinder ⊔ G) ∧
    ∃ G, LiesOver K G ∧ (RibbonDiagramB.boundary Y).cylinder =
      (RibbonDiagramB.boundary X).cylinder ⊔ G

/-- A drawing without lower ends. -/
theorem isStub_of_unit {Y : FreeMonoidalCategory (C × Bool)} (T : RibbonDiagramB C .unit Y) :
    IsStub openSquare T := by
  have h : (RibbonDiagramB.boundary (C := C) .unit).cylinder = ⊥ :=
    Prod.ext (eq_empty_iff_forall_notMem.2 fun _ ⟨_, ha, _⟩ => ha.elim) rfl
  rw [IsStub, h]
  exact ⟨⟨_, liesOver_figure T, (bot_sup_eq _).symm⟩, _, liesOver_figure (.id Y),
    (bot_sup_eq _).symm⟩

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The image of a figure over a part of the plane. -/
theorem LiesOver.map {K K' : Set (ℝ × ℝ)} {G : RibbonGraphB.Figure C} (hG : LiesOver K G)
    {h : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hh : ∀ p, (p.1, p.2.1) ∈ K → ((h p).1, (h p).2.1) ∈ K') :
    LiesOver K' (G.map h) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact hh _ (hG.1 z hz)
  · rintro _ ⟨w, hw, rfl⟩ q
    exact hh _ (hG.2 w hw q)

/-- More vertical ribbons before the drawing. -/
theorem IsStub.tensor {X Y : FreeMonoidalCategory (C × Bool)} {K K' : Set (ℝ × ℝ)}
    {T : RibbonDiagramB C X Y} (hT : IsStub K T)
    (hK : ∀ x ∈ K, (x.1, (1 + x.2) / 2) ∈ K') (V : FreeMonoidalCategory (C × Bool)) :
    IsStub K' ((RibbonDiagramB.id V).tensor T) := by
  have cyl (A B : Boundary C) : (A.tensor B).cylinder =
      A.cylinder.map (Block.tube fun _ => Block.lHalf) ⊔
        B.cylinder.map (Block.tube fun _ => Block.rHalf) := by
    rw [Boundary.cylinder_eq_iSup ![A, B] ![Block.lHalf, Block.rHalf]
      (Boundary.tensor_pts_eq_iUnion A B), iSup_fin_two]
    rfl
  have hh (p : ℝ × ℝ × ℝ) (hp : (p.1, p.2.1) ∈ K) :
      ((Block.tube (fun _ => Block.rHalf) p).1,
        (Block.tube (fun _ => Block.rHalf) p).2.1) ∈ K' := by
    have := hK _ hp
    convert this using 2 <;> simp [Block.tube, Block.rHalf, Block.app_rect]; ring
  obtain ⟨⟨G, hG, e⟩, G', hG', e'⟩ := hT
  refine ⟨⟨_, hG.map hh, ?_⟩, _, hG'.map hh, ?_⟩
  · show (RibbonDiagramB.boundary V).cylinder.map _ ⊔ T.figure.map _ =
      ((RibbonDiagramB.boundary V).tensor (RibbonDiagramB.boundary X)).cylinder ⊔ _
    rw [e, Figure.map_sup, cyl, sup_assoc]
  · show ((RibbonDiagramB.boundary V).tensor (RibbonDiagramB.boundary Y)).cylinder =
      ((RibbonDiagramB.boundary V).tensor (RibbonDiagramB.boundary X)).cylinder ⊔ _
    rw [cyl, e', Figure.map_sup, cyl, sup_assoc]

/-- Vertical ribbons above the drawing. -/
theorem IsStub.exists_figure_comp_id {X Y : FreeMonoidalCategory (C × Bool)} {K : Set (ℝ × ℝ)}
    {T : RibbonDiagramB C X Y} (hT : IsStub K T) :
    ∃ G, LiesOver K G ∧ (T.comp (.id Y)).figure = (RibbonDiagramB.boundary X).cylinder ⊔ G := by
  obtain ⟨⟨G, hG, e⟩, G', hG', e'⟩ := hT
  refine ⟨G.map (squeeze false) ⊔ G'.map (squeeze true), ⟨?_, ?_⟩, ?_⟩
  · rintro z (hz | hz)
    exacts [(hG.map (h := squeeze false) fun _ h => h).1 z hz,
      (hG'.map (h := squeeze true) fun _ h => h).1 z hz]
  · rintro w (hw | hw)
    exacts [(hG.map (h := squeeze false) fun _ h => h).2 w hw,
      (hG'.map (h := squeeze true) fun _ h => h).2 w hw]
  · show T.figure.map _ ⊔ (RibbonDiagramB.boundary Y).cylinder.map _ = _
    rw [e, e', Figure.map_sup, Figure.map_sup, sup_sup_sup_comm, cylinder_sup]

variable {k : Type v} [Field k] {obj : DecoratedSurface C → ModuleCat.{v} k}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {ε : 𝟙_ (ModuleCat.{v} k) ≅ obj DecoratedSurface.empty}

/-- **Drawings and diffeomorphisms.**  A drawing that has vertical ribbons outside a part of the
plane, in the cylinder over a surface without first cohomology, commutes with the mapping cylinders
of diffeomorphisms that rest on this part. -/
theorem map_cylinder_comp_cylinderGraph (hZ : IsGraphFunctor obj map μ ε)
    (L : BordismB.ExtendedSurface) (hL : Subsingleton (singularCohomologyB ℝ L.surface.carrier ℝ 1))
    (d : PlaneDisc L.surface)
    {X Y : FreeMonoidalCategory (C × Bool)} {β : ℝ → ℝ} (hβ : IsCylinderReparam β)
    (D : Diagram (RibbonDiagramB.boundary X) (RibbonDiagramB.boundary Y))
    {G : RibbonGraphB.Figure C} (hD : D.figure = (RibbonDiagramB.boundary X).cylinder ⊔ G)
    {K : Set (ℝ × ℝ)} (hG : LiesOver K G)
    {f : L.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L.surface.carrier}
    (hK : ∀ x ∈ K, ∀ᶠ y in 𝓝 (d.coord x), f y = y)
    {M' : DecoratedCobordism (d.surface L (RibbonDiagramB.boundary X))
      (d.surface L (RibbonDiagramB.boundary X))}
    {M : DecoratedCobordism (d.surface L (RibbonDiagramB.boundary Y))
      (d.surface L (RibbonDiagramB.boundary Y))}
    (hM' : M'.IsMappingCylinder f) (hM : M.IsMappingCylinder f) :
    map M' ≫ map (S := d.surface L (RibbonDiagramB.boundary X))
        (T := d.surface L (RibbonDiagramB.boundary Y))
        ⟨.cylinder _, PlaneDisc.cylinderGraph L d hβ D, 0⟩ =
      map (S := d.surface L (RibbonDiagramB.boundary X))
        (T := d.surface L (RibbonDiagramB.boundary Y))
        ⟨.cylinder _, PlaneDisc.cylinderGraph L d hβ D, 0⟩ ≫ map M := by
  obtain ⟨ψ, hψ, -⟩ := id hM
  have hf := hψ.preserves
  have hsub (A B : Submodule ℝ (singularCohomologyB ℝ L.surface.carrier ℝ 1)) : A = B :=
    Submodule.ext fun x => by rw [Subsingleton.elim x 0]; simp
  have hr' := sameRays_of_isMappingCylinder hM'
  refine FarTopology.ConformalBlocks.Skein.map_square_of_diffeomorph hZ
    (R := d.surface L (RibbonDiagramB.boundary X)) (R' := d.surface L (RibbonDiagramB.boundary X))
    (S := d.surface L (RibbonDiagramB.boundary Y)) (S' := d.surface L (RibbonDiagramB.boundary Y))
    (f := f) (g := f) hf hf hr' (sameRays_of_isMappingCylinder hM) (cylinderMap f)
    (preserves_cylinderMap hf) ⟨1, one_pos, fun p _ => cylinderMap_inCollar p⟩
    ⟨1, one_pos, fun p _ => cylinderMap_outCollar p⟩
    (map_figure_cylinderGraph L d hβ D hD hG hK hr') (A := M') (B := M) ?_ ?_ ?_
  · obtain ⟨ψ, h₁, h₂, -⟩ := hM'
    exact ⟨ψ, h₁, h₂, rfl⟩
  · obtain ⟨ψ, h₁, h₂, -⟩ := hM
    exact ⟨ψ, h₁, h₂, rfl⟩
  · obtain ⟨-, -, -, w⟩ := hM
    obtain ⟨-, -, -, w'⟩ := hM'
    rintro V V' ⟨-, -, -, -, -, -, b, -, e⟩ ⟨-, -, -, -, -, -, b', -, e'⟩
    have hb (b b' : LinearMap.BilinForm ℝ (singularCohomologyB ℝ L.surface.carrier ℝ 1))
        (P P' Q Q' R R' : Submodule ℝ (singularCohomologyB ℝ L.surface.carrier ℝ 1)) :
        b.maslovIndexB P Q R = b'.maslovIndexB P' Q' R' := by
      rw [hsub P P', hsub Q Q', hsub R R', show b = b' from LinearMap.ext fun x => by
        rw [Subsingleton.elim x 0, map_zero, map_zero]]
    rw [e, e', w, w']
    exact congrArg ((0 : ℤ) + 0 - ·) (hb b b' _ _ _ _ _ _)

/-- The strand that begins inside lies behind the letters. -/
theorem isStub_stub : ∀ L : List C,
    IsStub (Ioo (0 : ℝ) 1 ×ˢ Ioo (1 - (1 / 2) ^ L.length) 1) (stub L)
  | [] => by
    have h : Ioo (0 : ℝ) 1 ×ˢ Ioo (1 - (1 / 2) ^ ([] : List C).length) 1 = openSquare := by
      simp [openSquare]
    rw [h]
    exact isStub_of_unit _
  | V :: L => by
    refine (isStub_stub L).tensor (K' := Ioo (0 : ℝ) 1 ×ˢ Ioo (1 - (1 / 2) ^ (V :: L).length) 1)
      (fun x hx => ⟨hx.1, ?_⟩) _
    have h₁ := hx.2.1
    have h₂ := hx.2.2
    rw [List.length_cons, pow_succ]
    constructor <;> linarith

/-- **A strand that begins inside and diffeomorphisms.**  The cylinder with such a strand behind the
letters commutes with the mapping cylinders of diffeomorphisms that rest there. -/
theorem map_cylinder_comp_stub (hZ : IsGraphFunctor obj map μ ε) {L L' : List C}
    (h : L' = L ++ [𝟙_ C]) {f : (ClosedOrientedManifold.sphere 2).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      (ClosedOrientedManifold.sphere 2).carrier}
    (hf : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (1 - (1 / 2) ^ L.length) 1,
      f (BordismPresentation.ModularFunctor.facePoint q) =
        BordismPresentation.ModularFunctor.facePoint q)
    {A : DecoratedCobordism
      (BordismPresentation.ModularFunctor.faceSphere (RibbonDiagramB.boundary
        (BordismPresentation.ModularFunctor.wordRow L)))
      (BordismPresentation.ModularFunctor.faceSphere (RibbonDiagramB.boundary
        (BordismPresentation.ModularFunctor.wordRow L)))}
    {B : DecoratedCobordism
      (BordismPresentation.ModularFunctor.faceSphere (RibbonDiagramB.boundary
        (BordismPresentation.ModularFunctor.wordRow L')))
      (BordismPresentation.ModularFunctor.faceSphere (RibbonDiagramB.boundary
        (BordismPresentation.ModularFunctor.wordRow L')))}
    (hA : A.IsMappingCylinder f) (hB : B.IsMappingCylinder f) :
    map A ≫ map (faceCylinder (h ▸ stub L)) = map (faceCylinder (h ▸ stub L)) ≫ map B := by
  subst h
  obtain ⟨G, hG, e⟩ := (isStub_stub L).exists_figure_comp_id
  have hopen : IsOpenMap faceDisc.coord := IsLocalDiffeomorph.isOpenMap fun z =>
    RefinedNotions.PunctureMotions.isLocalDiffeomorphAt_coord faceDisc z
  exact map_cylinder_comp_cylinderGraph hZ StereoSphere.extended
    (AlgebraicTopology.subsingleton_singularCohomology_one_sphere ℝ ℝ le_rfl) faceDisc
    exists_isCylinderReparam.choose_spec (drawing ((stub L).comp (.id _)))
    ((figure_drawing _).trans e) hG (fun x hx => by
      filter_upwards [hopen.image_mem_nhds ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hx)]
      rintro _ ⟨q, hq, rfl⟩
      exact hf q ⟨Ioo_subset_Icc_self hq.1, Ioo_subset_Icc_self hq.2⟩) hA hB

end RefinedNotions.InvariantStates
