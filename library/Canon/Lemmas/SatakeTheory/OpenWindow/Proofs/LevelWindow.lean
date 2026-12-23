import Canon.Lemmas.SatakeTheory.Existence.PointCharts.Proofs.PointMaps
import Canon.Lemmas.SatakeTheory.Existence.PointCharts.Proofs.PointSigns
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.SchemeWindow
import Canon.Lemmas.SatakeTheory.OpenWindow.MovingChains
import Canon.Lemmas.SatakeTheory.OpenWindow.Proofs.MovingWindow

/-!
# The window of a level of the Grassmannian over an open of the curve

The charted points of level `N` of the Grassmannian of one point over an affine open with a
coordinate, with an isomorphism from the canonical root to their root, are a window in the product
of the open and the lattice ambient of level `N`.

## Main definitions

* `SatakeTheory.OpenWindow.openSign`: the change of the sign of the root.
* `SatakeTheory.OpenWindow.openSchemeWindow`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  DerivedGeometry

namespace SatakeTheory.OpenWindow

section Maps

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] (V : X.left.Opens)

variable (H) in
/-- The change of the sign of the root of the points over the open. -/
def openSign : (openGrassmannian H V).baseCenter :=
  restrictCentre (P := grassmannianGerbe k H X 0) (fun f h => IsLabelIn.of_hom h f.hom)
    (grassmannianSign k H X 0)

/-- The chains with roots of the points over the open. -/
abbrev openRooted : (openGrassmannian H V).obj ⥤ RootedChainPoint.{u, u + 1} k H X :=
  ObjectProperty.ι _ ⋙ RootedGrassmannianPoint.toRooted k H X 0

variable {V}

/-- **Maps of points are the maps of chains with roots that keep the trivialisations.** -/
theorem existsUnique_openHom {a b : (openGrassmannian H V).obj}
    (ψ : a.obj.obj.point ⟶ b.obj.obj.point)
    (hψ : IsFramed a.obj.obj b.obj.obj (RootedChainPoint.Hom.chain ψ)) :
    ∃! φ : a ⟶ b, (openRooted V).map φ = ψ :=
  ⟨ObjectProperty.homMk (ObjectProperty.homMk ⟨ψ, hψ.operation_eq, hψ.frame_eq _⟩), rfl,
    fun _ h => ObjectProperty.hom_ext _ <| ObjectProperty.hom_ext _ <|
      RootedGrassmannianPoint.Hom.ext h⟩

end Maps

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {V : X.left.Opens} {s : Γ(X.left, V)} (hV : IsAffineOpen V) (hs : IsCoordinate X.hom s)
  (hH : IsReductive k H) (𝒜 : HalfFormAtlas X) (F : AdjointForm k H)

section Level

variable (ρ : MatrixRealisation k H) (N : ℕ)

/-- The chains with roots of the charted points of a level. -/
abbrev openLevelRooted : ((chartedMovingClass hV hs hH 𝒜 F).levelPart ρ N).obj ⥤
    RootedChainPoint.{u, u + 1} k H X :=
  ((chartedMovingClass hV hs hH 𝒜 F).level ρ N).ι ⋙ (isChartedIn V 𝒜 F).ι ⋙ openRooted V

/-- The isomorphisms from the canonical root to the root of a point of the level. -/
abbrev openLevelRoots : ((chartedMovingClass hV hs hH 𝒜 F).levelPart ρ N).obj ⥤ Type u :=
  canonicalRoots hH (spinorRootChain hH 𝒜 F) (openLevelRooted hV hs hH 𝒜 F ρ N) fun a =>
    a.obj.property

variable {N}

/-- **Maps of points with an isomorphism from the canonical root are maps of windows.** -/
theorem bijective_map_openWindow
    (a b : (ClassicalPrestack.elementsPrestack _ (openLevelRoots hV hs hH 𝒜 F ρ N)).obj) :
    Function.Bijective (((ClassicalPrestack.elementsProj _ (openLevelRoots hV hs hH 𝒜 F ρ N)).comp
      (chartedOpenWindow hV hs hH 𝒜 F)).map : (a ⟶ b) → _) := by
  refine bijective_map_canonicalRoots hH (spinorRootChain hH 𝒜 F)
    (openLevelRooted hV hs hH 𝒜 F ρ N) (fun a => a.obj.property)
    (chartedOpenWindow hV hs hH 𝒜 F).map fun y => ?_
  obtain ⟨⟨⟨⟨A, hA⟩, i, hi⟩, hA'⟩, -⟩ := a
  obtain ⟨⟨⟨⟨B, hB⟩, j, hj⟩, hB'⟩, -⟩ := b
  obtain ⟨sA, hsA⟩ := hi.exists_frame (ChainPoint.endNode A.obj.isHecke)
  obtain ⟨sB, hsB⟩ := hj.exists_frame (ChainPoint.endNode B.obj.isHecke)
  obtain ⟨hl, hc⟩ := (map_labelledPoint_eq_iff _ _ _ _ y.1).1 y.2
  obtain ⟨c, ⟨hc, hcy⟩, hu⟩ := existsUnique_isFramed hV hs hA hB hsA hsB y.1 (fun i => by
    rw [hB.eq_point, hA.eq_point]
    exact hl.symm) hc
  refine ⟨c, fun ψ hψ => ?_, fun φ => ⟨fun h => hu _ ⟨isFramed_chain φ.hom.hom.hom.hom,
    congrArg (·.1) h⟩, fun h => CategoryOfElements.ext _ _ _
      ((congrArg ChainPoint.Hom.map h).trans hcy)⟩⟩
  obtain ⟨φ, hφ, hu'⟩ := existsUnique_openHom (a := ⟨A, hA⟩) (b := ⟨B, hB⟩) ψ
    ((congrArg (IsFramed A.obj B.obj) hψ).mpr hc)
  exact ⟨ObjectProperty.homMk (ObjectProperty.homMk φ), hφ, fun φ' h =>
    ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _ (hu' _ h))⟩

/-- **The classes of charted points are those of loops.** -/
theorem exists_loopTorsorClass_eq_movingClass (a : (chartedOpen V 𝒜 F hH).obj) :
    ∃ g, loopTorsorClass k H _ g = (chartedMovingClass hV hs hH 𝒜 F).cls a := by
  obtain ⟨⟨a, hA⟩, i, hi⟩ := a
  obtain ⟨s, hs⟩ := hi.exists_frame (ChainPoint.endNode a.obj.isHecke)
  obtain ⟨b, hb, -⟩ := LanglandsTheory.ChainMoves.existsUnique_isMove
    (PointFibre.firstNode_le_offNode a.obj)
    ((ChainPoint.endNode a.obj.isHecke).around_le_offPoints Set.univ) a.obj.frame_proj hs
  exact ⟨_, (openClass_eq_loopTorsorClass _ _ hA hb).symm⟩

end Level

variable {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (P : BorelTorus k H Λ)
  {ρ : MatrixRealisation k H}

/-- **The window of a level of the Grassmannian over an open of the curve**, for a self-dual
realisation. -/
def openSchemeWindow (hρ : IsSelfDual ρ) (N : ℕ) : SchemeWindow (chartedOpen V 𝒜 F hH)
    (restrictCentre (isChartedIn.map hH) (openSign H V)) where
  level := (chartedMovingClass hV hs hH 𝒜 F).level ρ N
  level_of_hom := (chartedMovingClass hV hs hH 𝒜 F).level_of_hom
  off := _
  cutOut := (chartedMovingClass hV hs hH 𝒜 F).cutOut
    (exists_loopTorsorClass_eq_movingClass hV hs hH 𝒜 F)
  roots := openLevelRoots hV hs hH 𝒜 F ρ N
  isDoubleCover := isDoubleCover_canonicalRoots hH (spinorRootChain hH 𝒜 F)
    (openLevelRooted hV hs hH 𝒜 F ρ N) (fun a => a.obj.property) (Iso.refl _)
    fun a => isNegation_grassmannianSign a.obj.obj.obj
  scheme := openAmbientSmooth V ρ N hV
  compl := openCompl V ρ N
  dim := openDim ρ N
  subset_dimensionLocus := openCompl_compl_subset V hρ
  window := chartedOpenWindow hV hs hH 𝒜 F
  coversLocus := coversLocus_chartedOpenWindow hV hs hH P 𝒜 F
  bijective_map a b _ := bijective_map_openWindow hV hs hH 𝒜 F ρ a b

end SatakeTheory.OpenWindow

end
