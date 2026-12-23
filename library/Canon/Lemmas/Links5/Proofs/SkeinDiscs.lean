/-
Skein categories on families of discs: the official values are those with which the proofs about
factorization homology compute.
-/
import Canon.Lemmas.Links5.Proofs.SkeinDiscs.Motion
import Canon.Lemmas.RibbonGraph.Surface.PlanePoints.PointsMap

/-!
# Skein categories on discs

`Published5.SkeinDiscs.IsDiscValue` says how skein categories are a value on the families of
disjoint discs of a surface `U`: a family of discs turns colours into one coloured point in each
disc and morphisms into one coupon in each disc, and a path of families acts by the strands that
the centres trace.  The proofs compute with `RibbonGraphB.pointsValue`, a value on the families of
embedded planes of any surface `S` that is mapped onto `U`.

The two agree: a family of discs is a family of embedded planes of `S`, by the bijection
`Links5.SkeinDiscs.toPlanes`, and along it the value of the proofs has the official values.  They
differ in the topology on the families only.  The official one is the smooth compact-open topology,
that of the proofs also asks for the first derivatives only, so the bijection is continuous.

## Main results

* `Links5.SkeinDiscs.isDiscValue_pointsValue`: the value of the proofs has the official values.
* `Links5.SkeinDiscs.exists_isDiscValue`: every open subset of a surface has a functor with the
  official values.
-/

open CategoryTheory MonoidalCategory Set Function TopologicalSpace
open FactorizationHomology FactorizationHomology.Bridge RibbonGraphB Published5.SkeinDiscs
open scoped Manifold ContDiff

noncomputable section

namespace Links5.SkeinDiscs

universe w v u vM uS

section Strands

variable {M : Type vM} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M]
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {r : ℕ} {U : Opens M} {σ : ℝ → Fin r → ℝ × ℝ → M}
  (hσ : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞
    fun z : ℝ × (ℝ × ℝ) => σ z.1 i z.2)
  (h : ∀ t ∈ Icc (0 : ℝ) 1, ∃ e : DiscFamily r U, e.map = σ t) (X : Fin r → C)

/-- The tangle of the centres consists of the strands of the moving discs. -/
theorem figure_discTangle :
    (discTangle hσ h X isLevelChange_time).figure = strands σ X := by
  have hp : ∀ i, (fun s => levelMap (stripMap σ) SkeinCat.traced.time id (stripCentre i, s)) =
      strand σ i := fun i => funext fun s => Prod.ext
    (congrArg (fun z => z.proj) (tangentMap_stripMap hσ (SkeinCat.traced.time s) i) :) rfl
  have hv : ∀ i s, mapDeriv (stripMap σ (SkeinCat.traced.time s)) (stripCentre i) (1, 0, 0) =
      framing σ i s := fun i s => by
    have e := congrArg (fun z : TangentBundle 𝓘(ℝ, ℝ × ℝ) M => (z.snd : ℝ × ℝ))
      (tangentMap_stripMap hσ (SkeinCat.traced.time s) i)
    exact Prod.ext (congrArg (fun w : ℝ × ℝ => w.1) e :)
      (Prod.ext (congrArg (fun w : ℝ × ℝ => w.2) e :) rfl)
  have hz : ∀ i s y w, spaceMapCLM (levelMap (stripMap σ) SkeinCat.traced.time id)
      (stripCentre i, s) (y, 0, w) = y • framing σ i s + w • spaceDeriv (strand σ i) s 1 :=
    fun i s y w => by
      have e := spaceMapCLM_levelMap_apply (contMDiff_stripMap hσ)
        isLevelChange_time.contDiff_time (stripCentre i) s y w (1, 0)
      rw [hp, hv] at e
      simpa using e
  have key : ∀ i s x y w, (levelMap (stripMap σ) SkeinCat.traced.time id (stripCentre i, s),
      spaceMapCLM (levelMap (stripMap σ) SkeinCat.traced.time id) (stripCentre i, s)
        (0, 0, x * outward true),
      spaceMapCLM (levelMap (stripMap σ) SkeinCat.traced.time id) (stripCentre i, s)
        (y * 1, y * 0, w), X i) =
      (strand σ i s, x • spaceDeriv (strand σ i) s 1,
        y • framing σ i s + w • spaceDeriv (strand σ i) s 1, X i) := fun i s x y w => by
    refine Prod.ext (congrFun (hp i) s) (Prod.ext ?_ (Prod.ext ?_ rfl))
    · simpa [outward] using hz i s 0 x
    · simpa using hz i s y w
  rw [discTangle, SurfaceDiagram.figure_mapLevel, SurfaceDiagram.isVertical_verticals]
  refine Prod.ext ?_ (image_empty _)
  ext z
  simp only [SurfaceFigure.across, SurfaceBoundary.cylinder, stripPoints, mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨_, ⟨i, rfl⟩, s, hs, x, hx, y, hy, w, rfl⟩, rfl⟩
    exact ⟨i, s, hs, x, hx, y, hy, w, key i s x y w⟩
  · rintro ⟨i, s, hs, x, hx, y, hy, w, rfl⟩
    exact ⟨_, ⟨_, ⟨i, rfl⟩, s, hs, x, hx, y, hy, w, rfl⟩, key i s x y w⟩

end Strands

/-- The action of a functor on the image of a path. -/
theorem map_comp_map_fromPath {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] {D : Type*}
    [Category D] (f : C(A, B)) (Φ : FundamentalGroupoid B ⥤ D) {x y : A} (γ : Path x y) :
    (FundamentalGroupoid.map f ⋙ Φ).map (FundamentalGroupoid.fromPath (.mk γ)) =
      Φ.map (X := ⟨f x⟩) (Y := ⟨f y⟩) (Path.Homotopic.Quotient.mk (γ.map f.continuous)) :=
  rfl

variable {M : Type vM} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M]
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C) {r : ℕ} {U : Opens M}

/-- A morphism that is that of a diagram is the morphism of a diagram with the same figure between
equal boundaries. -/
theorem exists_heq_homMk {P Q : SkeinCat k θ U (C := C)} {g : P ⟶ Q}
    {A B A' B' : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} (hA : A = A') (hB : B = B')
    {D : SurfaceDiagram U A B} (h : Arrow.mk g = Arrow.mk (SkeinCat.homMk k θ D)) :
    ∃ T : SurfaceDiagram U A' B', T.figure = D.figure ∧ HEq g (SkeinCat.homMk k θ T) := by
  subst hA hB
  obtain rfl : P = SkeinCat.obj k θ A := congrArg (·.left) h
  obtain rfl : Q = SkeinCat.obj k θ B := congrArg (·.right) h
  exact ⟨D, rfl, heq_of_eq (Arrow.mk_injective _ _ h)⟩

variable [T2Space M] [ParacompactSpace M] (hθ : TensorCat.IsRibbon θ)
  {S : Surface.{max uS vM} false} {ι : S ⟶ orientedSurface.{uS} M}
  (hι : ∀ p ∈ U, ∃ y, surfacePoint (Surface.Hom.toContinuousMap ι y) = p)
  (hU : ∀ y, surfacePoint (Surface.Hom.toContinuousMap ι y) ∈ U)

/-- The points at a family of discs. -/
theorem boundary_pointsAt_obj (e : DiscFamily r U) (X : Fin r → C) :
    SkeinCat.boundary k θ ((pointsAt k θ hθ (planesWithin_postcomp hU (toPlanes hι e))).obj X) =
      e.points X := by
  refine SurfaceBoundary.ext_pts ((pts_pointsAt_obj k θ hθ _ X).trans
    (congrArg range (funext fun i => ?_)))
  rw [planeFamily_toPlanes]
  rfl

section Motion

variable {σ : ℝ → Fin r → ℝ × ℝ → M}
  (hσ : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞
    fun z : ℝ × (ℝ × ℝ) => σ z.1 i z.2)
  (hd : ∀ t ∈ Icc (0 : ℝ) 1, ∃ e : DiscFamily r U, e.map = σ t)

/-- A smooth path of families of discs acts by the tangle of the centres. -/
theorem arrow_mk_map_fromPath_app {e e' : DiscFamily r U} (γ : Path e e')
    (h : ∀ t : unitInterval, (γ t).map = σ t) (X : Fin r → C) :
    Arrow.mk (((FundamentalGroupoid.map (toPlanes (r := r) hι) ⋙
        pointsValue k θ hθ (C := C) hU r).map (FundamentalGroupoid.fromPath (.mk γ))).app X) =
      Arrow.mk (SkeinCat.homMk k θ (discTangle hσ hd X isLevelChange_time)) := by
  rw [← arrow_mk_pointsValue_map_app k θ hθ hU hσ hd (γ := γ.map (toPlanes hι).continuous)
    (fun t i => by
      rw [← h t]
      exact congrArg PlaneEmbedding.toFun (planeFamily_toPlanes hι (γ t) i)) X isLevelChange_time]
  exact congrArg (fun a => Arrow.mk (NatTrans.app a X)) (map_comp_map_fromPath (toPlanes hι)
    (pointsValue k θ hθ (C := C) hU r) γ)

end Motion

/-- **The value of skein categories on discs.**  Read on the families of discs in an open set `U`
of a surface, the value with which the proofs compute has the official values. -/
theorem isDiscValue_pointsValue :
    IsDiscValue k θ (FundamentalGroupoid.map (toPlanes (r := r) hι) ⋙
      pointsValue k θ hθ (C := C) hU r) where
  obj_obj e X := (SkeinCat.obj_boundary k θ _).symm.trans
    (congrArg (SkeinCat.obj k θ) (boundary_pointsAt_obj k θ hθ hι hU e X))
  obj_map e X Y f := by
    obtain ⟨D, hD, hDf⟩ := SkeinCat.exists_pointsOf_map_eq_homMk k θ hθ
      (pairwiseDisjoint_planeFamily ((toPlanes hι e).postcomp ι))
      (planesWithin_postcomp hU (toPlanes hι e)) f
    obtain ⟨T, hT, hg⟩ := exists_heq_homMk k θ (boundary_pointsAt_obj k θ hθ hι hU e X)
      (boundary_pointsAt_obj k θ hθ hι hU e Y) (congrArg Arrow.mk hD)
    refine ⟨T, (hT.trans hDf).trans (iSup_congr fun i => ?_), hg⟩
    rw [planeFamily_toPlanes, SurfaceFigure.image_eq_map, Diagram.figure_toSurface,
      SkeinCat.couponDiagram_figure]
    rfl
  map_app {e e'} γ σ hσ h X := by
    have hd : ∀ t ∈ Icc (0 : ℝ) 1, ∃ e : DiscFamily r U, e.map = σ t := fun t ht =>
      ⟨γ ⟨t, ht⟩, h ⟨t, ht⟩⟩
    obtain ⟨T, hT, hg⟩ := exists_heq_homMk k θ
      (image_stripPoints hσ hd (left_mem_Icc.2 zero_le_one) e (by rw [← γ.source]; exact h 0) X)
      (image_stripPoints hσ hd (right_mem_Icc.2 zero_le_one) e' (by rw [← γ.target]; exact h 1) X)
      (arrow_mk_map_fromPath_app k θ hθ hι hU hσ hd γ h X)
    exact ⟨T, hT.trans (figure_discTangle hσ hd X), hg⟩

include hθ in
/-- **Skein categories have a value on discs**: for a ribbon category and an open subset of a
Hausdorff and paracompact surface there is a functor with the official values. -/
theorem exists_isDiscValue (r : ℕ) (U : Opens M) :
    ∃ Φ : FundamentalGroupoid (DiscFamily r U) ⥤ ((Fin r → C) ⥤ SkeinCat k θ U),
      IsDiscValue k θ Φ := by
  let S := orientedSurface.{vM} M
  let V : Opens S := ⟨surfacePoint ⁻¹' U, U.isOpen.preimage contMDiff_surfacePoint.continuous⟩
  have hV : ∀ y : V, surfacePoint (Surface.Hom.toContinuousMap (S.ofRestrict V) y) =
      surfacePoint y.1 := fun y => congrArg surfacePoint (S.toContinuousMap_ofRestrict V y)
  exact ⟨_, isDiscValue_pointsValue k θ hθ (ι := S.ofRestrict V)
    (fun p hp => ⟨⟨orientedPoint p, hp⟩, hV _⟩) fun y => (hV y).symm ▸ y.2⟩

end Links5.SkeinDiscs
