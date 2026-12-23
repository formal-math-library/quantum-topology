import Canon.Lemmas.SatakeTheory.Existence.OneLabel.LevelCodimension
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.SatakeInvariance
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.SelfDual
import Canon.Lemmas.SatakeTheory.Existence.PointCharts.Proofs.CoveredWindow
import Canon.Lemmas.SatakeTheory.Existence.PointCharts.Proofs.PointMaps
import Canon.Lemmas.SatakeTheory.Existence.PointCharts.Proofs.PointSigns
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.SchemeWindow

/-!
# The window of a level of the Grassmannian at a rational point

The charted points of level `N` of the Grassmannian at a rational point, with an isomorphism from
the canonical root to their root, are a window in the lattice ambient of level `N`.

## Main definitions

* `SatakeTheory.pointWindow`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  DerivedGeometry
open SatakeTheory.OneLabel (ambientSmooth fibreClass levelDegree)
open SatakeTheory.OpenWindow (IsFramed isFramed_chain)
open SatakeTheory.PointFibre (existsUnique_isFramed_of_pointClass_eq ratPoint)

namespace SatakeTheory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  (hH : IsReductive k H) {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (P : BorelTorus k H Λ) {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (𝒜 : HalfFormAtlas X) (F : AdjointForm k H) {x : testScheme (CommAlgCat.of k k) ⟶ X}
  {t : X.left.presheaf.stalk (ratPointImage (ratPoint x))} (ht : IsUniformizerAt (ratPoint x) t)
  (ρ : MatrixRealisation k H) (N : ℕ)

/-- The chains with roots of the charted points of level `N`. -/
abbrev levelRooted : ((chartedClass hH 𝒜 F ht).levelPart ρ N).obj ⥤
    RootedChainPoint.{u, u + 1} k H X :=
  ((chartedClass hH 𝒜 F ht).level ρ N).ι ⋙ (isChartedAt 𝒜 F x).ι ⋙ fibreRooted x

/-- The isomorphisms from the canonical root to the root of a point of level `N`. -/
abbrev levelRoots : ((chartedClass hH 𝒜 F ht).levelPart ρ N).obj ⥤ Type u :=
  canonicalRoots hH (spinorRootChain hH 𝒜 F) (levelRooted hH 𝒜 F ht ρ N) fun a => a.obj.property

variable {N}

/-- **Maps of points with an isomorphism from the canonical root are maps of windows.** -/
theorem bijective_map_levelWindow
    (a b : (ClassicalPrestack.elementsPrestack _ (levelRoots hH 𝒜 F ht ρ N)).obj) :
    Function.Bijective (((ClassicalPrestack.elementsProj _ (levelRoots hH 𝒜 F ht ρ N)).comp
      ((chartedClass hH 𝒜 F ht).window ρ N)).map : (a ⟶ b) → _) := by
  refine bijective_map_canonicalRoots hH (spinorRootChain hH 𝒜 F) (levelRooted hH 𝒜 F ht ρ N)
    (fun a => a.obj.property) ((chartedClass hH 𝒜 F ht).window ρ N).map fun y => ?_
  obtain ⟨⟨⟨⟨A, hA⟩, i, hi⟩, hA'⟩, -⟩ := a
  obtain ⟨⟨⟨⟨B, hB⟩, j, hj⟩, hB'⟩, -⟩ := b
  obtain ⟨sA, hsA⟩ := hi.exists_frame (ChainPoint.endNode A.obj.isHecke)
  obtain ⟨sB, hsB⟩ := hj.exists_frame (ChainPoint.endNode B.obj.isHecke)
  obtain ⟨c, ⟨hc, hcy⟩, hu⟩ := existsUnique_isFramed_of_pointClass_eq ht hA hB hsA hsB y.1
    ((chartedClass hH 𝒜 F ht).windowHomEquiv ρ N _ _ y).2
  refine ⟨c, fun ψ hψ => ?_, fun φ => ⟨fun h => hu _ ⟨isFramed_chain φ.hom.hom.hom.hom,
    congrArg (·.1) h⟩, fun h => CategoryOfElements.ext _ _ _
      ((congrArg ChainPoint.Hom.map h).trans hcy)⟩⟩
  obtain ⟨φ, hφ, hu'⟩ := existsUnique_fibreHom (a := ⟨A, hA⟩) (b := ⟨B, hB⟩) ψ
    ((congrArg (IsFramed A.obj B.obj) hψ).mpr hc)
  exact ⟨ObjectProperty.homMk (ObjectProperty.homMk φ), hφ, fun φ' h =>
    ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _ (hu' _ h))⟩

variable {ρ}

omit [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] [Algebra.FinitePresentation k H]
  [ConnectedSpace (PrimeSpectrum H)] in
/-- The closed part of a level lies in the part of one dimension. -/
theorem IsSelfDual.closure_levelPoints_subset (hρ : IsSelfDual ρ) (N : ℕ) :
    closure (ρ.levelPoints N Set.univ) ⊆
      ClassicalLanglands.dimensionLocus (ρ.latticeAmbient N k) (levelDegree ρ N) := by
  have := ρ.smooth_latticeAmbient N k
  refine closure_minimal ?_ (isClosed_of_cover (pairwise_disjoint_dimensionLocus _)
    (iSup_dimensionLocus _) _)
  rintro _ ⟨g, ⟨hg, -⟩, rfl⟩
  have h := hρ.loopClosedPoint_mem_dimensionLocus hg
  rwa [show ∑ j, (N * ρ.size j) ^ 2 = levelDegree ρ N by
    simp only [levelDegree, Finset.mul_sum, mul_pow]] at h

/-- **The window of a level of the Grassmannian at a rational point**, for a self-dual
realisation. -/
def pointWindow (hρ : IsSelfDual ρ) (N : ℕ) : SchemeWindow (chartedFibre 𝒜 F x hH)
    (restrictCentre (isChartedAt.map hH) (pointSign x)) where
  level := (chartedClass hH 𝒜 F ht).level ρ N
  level_of_hom := (chartedClass hH 𝒜 F ht).level_of_hom
  off := _
  cutOut := (chartedClass hH 𝒜 F ht).cutOut (exists_loopTorsorClass_eq_chartedClass hH 𝒜 F ht)
  roots := levelRoots hH 𝒜 F ht ρ N
  isDoubleCover := isDoubleCover_canonicalRoots hH (spinorRootChain hH 𝒜 F)
    (levelRooted hH 𝒜 F ht ρ N) (fun a => a.obj.property) (Iso.refl _)
    fun a => isNegation_grassmannianSign a.obj.obj.obj
  scheme := ambientSmooth ρ N
  compl := ⟨(closure (ρ.levelPoints N Set.univ))ᶜ, isClosed_closure.isOpen_compl⟩
  dim := levelDegree ρ N
  subset_dimensionLocus := (compl_compl _).trans_subset (hρ.closure_levelPoints_subset N)
  window := (chartedClass hH 𝒜 F ht).window ρ N
  coversLocus := by
    have h := coversLocus_chartedWindow hH 𝒜 F ht P ρ N
    rwa [← compl_compl (closure (ρ.levelPoints N Set.univ))] at h
  bijective_map a b _ := bijective_map_levelWindow hH 𝒜 F ht ρ a b

end SatakeTheory

end
