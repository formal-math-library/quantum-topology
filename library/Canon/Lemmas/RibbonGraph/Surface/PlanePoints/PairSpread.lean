/-
Rows at the two planes of a pair are carried to the row of both.
-/
import Canon.Lemmas.RibbonGraph.Surface.PlanePoints.FamilyMotion
import Canon.Lemmas.RibbonGraph.Surface.PlanePoints.PairPlanes
import Canon.Lemmas.RibbonGraph.Surface.PlanePoints.Rows
import Canon.Lemmas.RibbonGraph.Surface.DiscUnion.FamilyInclusion

/-!
# Rows at two planes

The motion of the two planes of a pair to the halves of the unit square carries rows placed in
the two planes to the row of both. These isomorphisms are natural in drawn expressions: an
expression at each plane becomes the two expressions beside each other.

## Main definitions

* `RibbonGraphB.SkeinCat.pairJuxtapose`: what lies in the two planes, beside each other.
* `RibbonGraphB.SkeinCat.pairRows`: the isomorphism.

## Main statements

* `RibbonGraphB.SkeinCat.pairJuxtapose_map_comp_pairRows`: naturality.
* `RibbonGraphB.SkeinCat.arrow_mk_pairRows_hom`: the isomorphism is the traced strands.
-/

open CategoryTheory MonoidalCategory Set Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe w v u

noncomputable section

namespace RibbonGraphB

namespace SkeinCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C)

/-- Equal arrows have equal images. -/
theorem arrow_mk_map_congr {D E : Type*} [Category D] [Category E] (F : D ⥤ E) {X Y X' Y' : D}
    {f : X ⟶ Y} {g : X' ⟶ Y'} (h : Arrow.mk f = Arrow.mk g) :
    Arrow.mk (F.map f) = Arrow.mk (F.map g) :=
  congrArg (fun a : Arrow D => Arrow.mk (F.map a.hom)) h

/-- A commuting square, moved along equalities of objects. -/
theorem comp_conj_eq {D : Type*} [Category D] {P P' Q Q' R R' S S' : D} {a₀ : P ⟶ Q} {η : P ⟶ R}
    {η' : Q ⟶ S} {b₀ : R ⟶ S} {a : P' ⟶ Q'} {b : R' ⟶ S'} (hP : P = P') (hQ : Q = Q')
    (hR : R = R') (hS : S = S') (ha : a = eqToHom hP.symm ≫ a₀ ≫ eqToHom hQ)
    (hn : a₀ ≫ η' = η ≫ b₀) (hb : b₀ = eqToHom hR ≫ b ≫ eqToHom hS.symm) :
    a ≫ eqToHom hQ.symm ≫ η' ≫ eqToHom hS = (eqToHom hP.symm ≫ η ≫ eqToHom hR) ≫ b := by
  subst hP hQ hR hS ha hb
  simpa using hn

section Pieces

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (ℝ × ℝ) M]
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] {n : ℕ} {V : Fin n → Opens M} {U : Opens M}
  (hle : ∀ i, V i ≤ U) (hdisj : Pairwise fun i j => Disjoint (V i : Set M) (V j))

/-- Diagrams in the pieces give the arrow of every diagram with their boundaries and figures. -/
theorem arrow_mk_juxtaposeFamily_map {P Q : ∀ i, SkeinCat k θ (V i) (C := C)} (g : P ⟶ Q)
    {X Y : ∀ i, SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (V i) C} {T : ∀ i, SurfaceDiagram (V i) (X i) (Y i)}
    (hg : ∀ i, Arrow.mk (g i) = Arrow.mk (homMk k θ (T i)))
    {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} (hA : A.pts = ⋃ i, (X i).pts)
    (hB : B.pts = ⋃ i, (Y i).pts) {S : SurfaceDiagram U A B} (hS : S.figure = ⨆ i, (T i).figure) :
    Arrow.mk ((juxtaposeFamily k θ hle hdisj).map g) = Arrow.mk (homMk k θ S) := by
  refine (arrow_mk_map_congr _ (arrow_mk_pi (f := g)
    (g := (fun i => homMk k θ (T i) :
      (fun i => obj k θ (X i)) ⟶ fun i => obj k θ (Y i))) hg)).trans ?_
  obtain ⟨D, hD⟩ := SurfaceDiagram.exists_figure_iSup hle hdisj T
  rw [juxtaposeFamily_map_homMk k θ hle hdisj T hD]
  exact arrow_mk_homMk_eq_of_figure_eq k θ (SurfaceBoundary.ext_pts hA.symm)
    (SurfaceBoundary.ext_pts hB.symm) (hS.trans hD.symm)

end Pieces

/-- What lies in the two planes of a pair, beside each other. -/
def pairJuxtapose : (Fin 2 → SkeinCat k θ (⊤ : Opens (ℝ × ℝ)) (C := C)) ⥤
    SkeinCat k θ (⊤ : Opens (ℝ × ℝ)) :=
  Functor.pi (fun i => planeInduced k θ (pairPlane i)) ⋙
    juxtaposeFamily k θ (fun _ => le_top) pairwiseDisjoint_pairPlane

/-- What lies in the square, carried by the moving maps into the half plane of each. -/
abbrev halfInduced (i : Fin 2) (t : ℝ) :
    SkeinCat k θ openSquareOpens (C := C) ⥤ SkeinCat k θ (pairHalf i) :=
  induced k θ (pairMap i t) (mapsTo_pairMap_openSquare i t) (injective_pairMap i t).injOn
    fun p _ => det_mfderiv_pairMap_pos i t p

/-- The two halves at the time `t`. -/
abbrev halvesAt (t : ℝ) : (Fin 2 → SkeinCat k θ openSquareOpens (C := C)) ⥤
    SkeinCat k θ (⊤ : Opens (ℝ × ℝ)) :=
  Functor.pi (fun i => halfInduced k θ i t) ⋙
    juxtaposeFamily k θ (fun _ => le_top) pairwise_disjoint_pairHalf

/-- The motion of the two halves. -/
def halvesMotion : halvesAt k θ (C := C) 0 ≅ halvesAt k θ 1 :=
  Functor.isoWhiskerRight (NatIso.pi fun i => inducedIsoOfIsotopy k θ (isEmbeddingIsotopy_pairMap i)
    (injective_pairMap i 0) (injective_pairMap i 1) (det_mfderiv_pairMap_pos i 0)
    (det_mfderiv_pairMap_pos i 1)) _

/-- At the start the halves are the two planes. -/
theorem halvesAt_zero : halvesAt k θ (C := C) 0 =
    Functor.pi (fun _ => inclusion k θ (le_top : openSquareOpens ≤ (⊤ : Opens (ℝ × ℝ)))) ⋙
      pairJuxtapose k θ := by
  have hi : ∀ i, halfInduced k θ (C := C) i 0 =
      (inclusion k θ (le_top : openSquareOpens ≤ (⊤ : Opens (ℝ × ℝ))) ⋙
        planeInduced k θ (pairPlane i)) ⋙ inclusion k θ (range_pairPlane_le i) := fun i => by
    have h1 := induced_comp k θ (C := C) id (U := openSquareOpens) (V := (⊤ : Opens (ℝ × ℝ)))
      contMDiff_id Function.injective_id det_mfderiv_id_pos (fun _ _ => trivial)
      (pairPlane i).toFun (pairPlane i).contMDiff (pairPlane i).injective (pairPlane i).det_pos
      (W := (pairPlane i).range) (fun p _ => (pairPlane i).mem_range p) (pairPlane i).contMDiff
      (pairPlane i).injective (pairPlane i).det_pos fun p _ => (pairPlane i).mem_range p
    have h1' : inclusion k θ (C := C) (le_top : openSquareOpens ≤ (⊤ : Opens (ℝ × ℝ))) ⋙
        planeInduced k θ (pairPlane i) = _ :=
      (congrArg (· ⋙ planeInduced k θ (pairPlane i)) (induced_id k θ le_top contMDiff_id
        Function.injective_id det_mfderiv_id_pos fun _ _ => trivial).symm).trans h1
    have h2 := induced_comp k θ (C := C) (pairPlane i).toFun (U := openSquareOpens)
      (V := (pairPlane i).range) (pairPlane i).contMDiff (pairPlane i).injective
      (pairPlane i).det_pos (fun p _ => (pairPlane i).mem_range p) id contMDiff_id
      Function.injective_id det_mfderiv_id_pos (W := pairHalf i)
      (fun p hp => range_pairPlane_le i hp) (contMDiff_pairMap i 0) (injective_pairMap i 0)
      (det_mfderiv_pairMap_pos i 0) (mapsTo_pairMap_openSquare i 0)
    exact h2.symm.trans (congrArg₂ (· ⋙ ·) h1'.symm
      (induced_id k θ (range_pairPlane_le i) contMDiff_id Function.injective_id det_mfderiv_id_pos
        fun p hp => range_pairPlane_le i hp))
  unfold halvesAt
  simp only [hi]
  show Functor.pi (fun _ => inclusion k θ le_top) ⋙
    Functor.pi (fun i => planeInduced k θ (pairPlane i)) ⋙
      (Functor.pi (fun i => inclusion k θ (range_pairPlane_le i)) ⋙
        juxtaposeFamily k θ (fun _ => le_top) pairwise_disjoint_pairHalf) = _
  rw [pi_inclusion_comp_juxtaposeFamily k θ (fun _ => le_top) pairwise_disjoint_pairHalf
    (fun _ => le_top) pairwiseDisjoint_pairPlane (range_pairPlane_le) le_rfl, inclusion_le_rfl]
  rfl

variable {X Y : Fin 2 → FreeMonoidalCategory (C × Bool)}

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [BraidedCategory C]
  [Preadditive C] in
/-- The images of the boundaries of two rows under the maps of the square onto its halves make the
boundary of the row of both. -/
theorem pts_rowBoundary_tensor (X : Fin 2 → FreeMonoidalCategory (C × Bool)) :
    (rowBoundary ((X 0).tensor (X 1))).pts = ⋃ i, ((RibbonDiagramB.boundary (X i)).toSurface.map
      (pairMap i 1) (pairHalf i) (mapsTo_pairMap_openSquare i 1) (injective_pairMap i 1).injOn
      fun p _ => injective_of_det_pos (det_mfderiv_pairMap_pos i 1 p)).pts := by
  have key : ∀ (i : Fin 2) (Z : Boundary C),
      (fun e => (tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (pairMap i 1) e.1, e.2)) '' Z.toSurface.pts =
        (fun a => ((⟨a.1, a.2.1⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)), a.2.2)) ''
          (Boundary.movePt (![Block.lHalf, Block.rHalf] i) '' Z.pts) := fun i Z => by
    show _ '' (_ '' Z.pts) = _
    rw [image_image, image_image]
    refine image_congr fun a _ => Prod.ext (TotalSpace.ext (congrFun (pairMap_one i) a.1)
      (heq_of_eq ?_)) rfl
    have h : HasFDerivAt (![Block.lHalf, Block.rHalf] i).app
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (![Block.lHalf, Block.rHalf] i).2.1 +
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (![Block.lHalf, Block.rHalf] i).2.2) a.1 :=
      ((hasFDerivAt_fst.smul_const _).const_add (![Block.lHalf, Block.rHalf] i).1).add
        (hasFDerivAt_snd.smul_const _)
    exact congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ × ℝ => L a.2.1)
      ((mfderiv_eq_fderiv.trans (congrArg (fderiv ℝ · a.1) (pairMap_one i))).trans h.fderiv)
  show _ '' (_ '' (RibbonDiagramB.boundary (X 0)).pts ∪ _ '' (RibbonDiagramB.boundary (X 1)).pts) =
    ⋃ i : Fin 2, _ '' (RibbonDiagramB.boundary (X i)).toSurface.pts
  simp only [key]
  rw [image_union]
  ext z
  simp [mem_iUnion, Fin.exists_fin_two]

/-- At the end the halves make the row of both. -/
theorem halvesAt_one_obj (X : Fin 2 → FreeMonoidalCategory (C × Bool)) :
    (halvesAt k θ 1).obj (fun i => obj k θ (RibbonDiagramB.boundary (X i)).toSurface) =
      rowObj k θ ((X 0).tensor (X 1)) := by
  have h : (fun i => (halfInduced k θ i 1).obj
      (obj k θ (RibbonDiagramB.boundary (X i)).toSurface)) = fun i => obj k θ
        ((RibbonDiagramB.boundary (X i)).toSurface.map (pairMap i 1) (pairHalf i)
          (mapsTo_pairMap_openSquare i 1) (injective_pairMap i 1).injOn
          fun p _ => injective_of_det_pos (det_mfderiv_pairMap_pos i 1 p)) :=
    funext fun i => induced_obj k θ (pairMap i 1) (contMDiff_pairMap i 1) (injective_pairMap i 1)
      (det_mfderiv_pairMap_pos i 1) (mapsTo_pairMap_openSquare i 1) _
  exact (congrArg (juxtaposeFamily k θ (fun _ => le_top) pairwise_disjoint_pairHalf).obj h).trans
    (congrArg (obj k θ) (SurfaceBoundary.ext_pts (pts_rowBoundary_tensor X).symm))

/-- **Two rows at the planes of a pair and the row of both.** -/
def pairRows (X : Fin 2 → FreeMonoidalCategory (C × Bool)) :
    (pairJuxtapose k θ).obj (fun i => rowObj k θ (X i)) ≅ rowObj k θ ((X 0).tensor (X 1)) :=
  eqToIso (Functor.congr_obj (halvesAt_zero k θ)
      (fun i => obj k θ (RibbonDiagramB.boundary (X i)).toSurface)).symm ≪≫
    (halvesMotion k θ).app _ ≪≫ eqToIso (halvesAt_one_obj k θ X)

theorem pairRows_hom (X : Fin 2 → FreeMonoidalCategory (C × Bool)) :
    (pairRows k θ X).hom =
      eqToHom (Functor.congr_obj (halvesAt_zero k θ)
        (fun i => obj k θ (RibbonDiagramB.boundary (X i)).toSurface)).symm ≫
      (halvesMotion k θ).hom.app (fun i => obj k θ (RibbonDiagramB.boundary (X i)).toSurface) ≫
      eqToHom (halvesAt_one_obj k θ X) :=
  rfl

/-- The expressions beside each other are their images at the end of the motion. -/
theorem arrow_mk_halvesAt_one_map (D : ∀ i, RibbonDiagramB C (X i) (Y i)) :
    Arrow.mk ((halvesAt k θ 1).map
      (fun i => homMk k θ (RibbonDiagramB.isDrawn (D i)).choose.toSurface :
        (fun i => obj k θ (RibbonDiagramB.boundary (X i)).toSurface) ⟶
          fun i => obj k θ (RibbonDiagramB.boundary (Y i)).toSurface)) =
      Arrow.mk (drawn k θ ((D 0).tensor (D 1))) := by
  refine arrow_mk_juxtaposeFamily_map k θ _ _ _
    (T := fun i => (RibbonDiagramB.isDrawn (D i)).choose.toSurface.map (pairMap i 1) (pairHalf i)
      (contMDiff_pairMap i 1) (mapsTo_pairMap_openSquare i 1) (injective_pairMap i 1).injOn
      fun p _ => det_mfderiv_pairMap_pos i 1 p) (fun i => ?_) (pts_rowBoundary_tensor X)
    (pts_rowBoundary_tensor Y) ?_
  · exact arrow_mk_eq_of_heq
      (induced_obj k θ (pairMap i 1) (contMDiff_pairMap i 1) (injective_pairMap i 1)
        (det_mfderiv_pairMap_pos i 1) _ _)
      (induced_obj k θ (pairMap i 1) (contMDiff_pairMap i 1) (injective_pairMap i 1)
        (det_mfderiv_pairMap_pos i 1) _ _)
      (induced_map_homMk k θ (pairMap i 1) (contMDiff_pairMap i 1) (injective_pairMap i 1)
        (det_mfderiv_pairMap_pos i 1) _ _)
  · refine (Diagram.figure_toSurface _).trans ?_
    rw [(RibbonDiagramB.isDrawn ((D 0).tensor (D 1))).choose_spec, iSup_fin_succ, iSup_unique]
    show ((RibbonDiagramB.figure (D 0)).map _ ⊔ (RibbonDiagramB.figure (D 1)).map _).toSurface = _
    rw [Figure.toSurface_sup, Figure.toSurface_map_tube contDiff_const,
      Figure.toSurface_map_tube contDiff_const]
    have key : ∀ (i : Fin 2) (Z : Figure C), Z.toSurface.map (pairMap i 1) =
        Z.toSurface.mapSpace fun q =>
          surfacePt (Block.tube (fun _ => ![Block.lHalf, Block.rHalf] i) (spacePt q)) :=
    fun i Z => by
      rw [SurfaceFigure.map_eq_across_prod _
        fun p => (contMDiff_pairMap i 1).mdifferentiableAt (by simp),
        SurfaceFigure.across_eq_mapSpace,
        pairMap_one]
      rfl
    have hmap : ∀ i, ((RibbonDiagramB.isDrawn (D i)).choose.toSurface.map (pairMap i 1) (pairHalf i)
        (contMDiff_pairMap i 1) (mapsTo_pairMap_openSquare i 1) (injective_pairMap i 1).injOn
        fun p _ => det_mfderiv_pairMap_pos i 1 p).figure =
          (RibbonDiagramB.figure (D i)).toSurface.mapSpace fun q =>
            surfacePt (Block.tube (fun _ => ![Block.lHalf, Block.rHalf] i) (spacePt q)) := fun i =>
      (SurfaceDiagram.figure_map _ _ _ (contMDiff_pairMap i 1) _ _ _).trans
        ((congrArg (SurfaceFigure.map (pairMap i 1)) ((Diagram.figure_toSurface _).trans
          (congrArg Figure.toSurface (RibbonDiagramB.isDrawn (D i)).choose_spec))).trans (key i _))
    exact (congrArg₂ (· ⊔ ·) (hmap 0) (hmap 1)).symm

/-- **Naturality.** Expressions at the two planes become the expressions beside each other. -/
theorem pairJuxtapose_map_comp_pairRows (D : ∀ i, RibbonDiagramB C (X i) (Y i)) :
    (pairJuxtapose k θ).map (fun i => drawn k θ (D i) :
        (fun i => rowObj k θ (X i)) ⟶ fun i => rowObj k θ (Y i)) ≫ (pairRows k θ Y).hom =
      (pairRows k θ X).hom ≫ drawn k θ ((D 0).tensor (D 1)) := by
  set g : (fun i => obj k θ (RibbonDiagramB.boundary (X i)).toSurface) ⟶
      fun i => obj k θ (RibbonDiagramB.boundary (Y i)).toSurface :=
    fun i => homMk k θ (RibbonDiagramB.isDrawn (D i)).choose.toSurface
  have h0 : (Functor.pi (fun _ : Fin 2 =>
      inclusion k θ (le_top : openSquareOpens ≤ (⊤ : Opens (ℝ × ℝ))))).map g =
        (fun i => drawn k θ (D i) : (fun i => rowObj k θ (X i)) ⟶ fun i => rowObj k θ (Y i)) :=
    funext fun i => inclusion_map_homMk k θ _ _
  have h1 : (pairJuxtapose k θ).map (fun i => drawn k θ (D i) :
      (fun i => rowObj k θ (X i)) ⟶ fun i => rowObj k θ (Y i)) =
      eqToHom (Functor.congr_obj (halvesAt_zero k θ) _).symm ≫ (halvesAt k θ 0).map g ≫
        eqToHom (Functor.congr_obj (halvesAt_zero k θ) _) := by
    rw [Functor.congr_hom (halvesAt_zero k θ) g, ← h0]
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    exact (Category.comp_id _).symm
  have h2 := eq_eqToHom_comp_of_arrow_mk_eq (arrow_mk_halvesAt_one_map k θ D)
    (halvesAt_one_obj k θ X) (halvesAt_one_obj k θ Y)
  have hn := (halvesMotion k θ).hom.naturality g
  rw [pairRows_hom, pairRows_hom]
  refine comp_conj_eq (a₀ := (halvesAt k θ 0).map g) (b₀ := (halvesAt k θ 1).map g)
    (Functor.congr_obj (halvesAt_zero k θ)
      (fun i => obj k θ (RibbonDiagramB.boundary (X i)).toSurface))
    (Functor.congr_obj (halvesAt_zero k θ)
      (fun i => obj k θ (RibbonDiagramB.boundary (Y i)).toSurface))
    (halvesAt_one_obj k θ X) (halvesAt_one_obj k θ Y) ?_ hn ?_
  · exact h1
  · exact h2

/-- The isomorphism is the arrow of every diagram of the strands traced on the two rows. -/
theorem arrow_mk_pairRows_hom (X : Fin 2 → FreeMonoidalCategory (C × Bool))
    {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (⊤ : Opens (ℝ × ℝ)) C}
    (hA : A.pts = ⋃ i, ((isEmbeddingIsotopy_pairMap i).image (left_mem_Icc.2 zero_le_one)
      (RibbonDiagramB.boundary (X i)).toSurface).pts)
    (hB : B.pts = ⋃ i, ((isEmbeddingIsotopy_pairMap i).image (right_mem_Icc.2 zero_le_one)
      (RibbonDiagramB.boundary (X i)).toSurface).pts)
    {S : SurfaceDiagram (⊤ : Opens (ℝ × ℝ)) A B}
    (hS : S.figure = ⨆ i, (RibbonDiagramB.boundary (X i)).toSurface.cylinder.across
      (levelMap (pairMap i) traced.time id)) :
    Arrow.mk (pairRows k θ X).hom = Arrow.mk (homMk k θ S) := by
  rw [pairRows_hom]
  refine (arrow_mk_eqToHom_comp
    ((halvesMotion k θ).hom.app fun i => obj k θ (RibbonDiagramB.boundary (X i)).toSurface)
    _ _).trans
    (arrow_mk_juxtaposeFamily_map k θ _ _ _
    (T := fun i => (SurfaceDiagram.verticals (RibbonDiagramB.boundary (X i)).toSurface).mapLevel
      (isEmbeddingIsotopy_pairMap i) isLevelChange_time) (fun i => ?_) hA hB ?_)
  · exact (congrArg Arrow.mk (inducedIsoOfIsotopy_hom_app k θ (isEmbeddingIsotopy_pairMap i)
      (injective_pairMap i 0) (injective_pairMap i 1) (det_mfderiv_pairMap_pos i 0)
      (det_mfderiv_pairMap_pos i 1) (RibbonDiagramB.boundary (X i)).toSurface)).trans
      (arrow_mk_eqToHom_comp _ _ _)
  · simp only [SurfaceDiagram.figure_mapLevel, hS]
    exact iSup_congr fun i => by
      rw [SurfaceDiagram.isVertical_verticals (RibbonDiagramB.boundary (X i)).toSurface]

end SkeinCat

end RibbonGraphB

end
