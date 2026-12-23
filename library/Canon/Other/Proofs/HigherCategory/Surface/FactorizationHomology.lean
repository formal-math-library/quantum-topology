import Canon.Other.Proofs.HigherCategory.Quasicategory.SectionFunctor
import Canon.Other.Proofs.HigherCategory.Quasicategory.SymmetricMonoidal
import Canon.Other.Proofs.HigherCategory.Surface.Disk
import Canon.Other.Proofs.HigherCategory.Surface.IntervalTuple
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.Equivalence
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.FunctorEquivalence
import Canon.Other.Proofs.Lemmas.HigherCategory.Surface.Excision.IntervalAlgebra
import Canon.Other.Proofs.Lemmas.Manifold.Interval.Homeomorph
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Topology.Homotopy.Contractible

/-!
# Factorization homology of framed or oriented surfaces

Factorization homology is the symmetric monoidal functor on surfaces whose value at each surface
is the colimit of its values on the discs in it. A homeomorphism of a surface with a product with
the line gives the value an `E₁`-structure, and a collar-gluing gives modules over such an algebra.
-/

open CategoryTheory MonoidalCategory Opposite Set Simplicial TopologicalSpace
open scoped Manifold ContDiff

universe u

namespace Canon

/-- An algebra on the intervals in a part `T` of the real line: a section over tuples of disjoint
intervals with the laws of a locally constant algebra. For an open interval this is an
`E₁`-algebra, for `[-1, 1]` an `E₁`-algebra with a right module at the left end and a left module
at the right end.


-/
structure IntervalAlgebra (T : Set ℝ) (C : SymmetricMonoidalQuasicategory.{u}) where
  /-- The values at tuples of intervals, with the maps given by inclusions. -/
  toSection : NerveSection (nerveMap (IntervalTuple.toGamma T)) C.diagram
  /-- The laws of a locally constant algebra. -/
  isIntervalAlgebra : IsIntervalAlgebra toSection

variable (k : SurfaceStructureKind) (C : SymmetricMonoidalQuasicategory.{1})

/-- The `∞`-category of algebras over discs in framed surfaces, which the source calls
`E₂`-algebras, or in oriented surfaces, its framed `E₂`-algebras: symmetric monoidal functors on
unions of discs.


-/
noncomputable def SurfaceDiskAlgebra : SSet.{1} :=
  RelativeNerve.functorSpace (surfaceDiskDiagram k) C.diagram

/-- The `∞`-category of symmetric monoidal functors on framed or oriented surfaces.


-/
noncomputable abbrev SurfaceFunctor : SSet.{1} :=
  RelativeNerve.functorSpace (surfaceDiagram k) C.diagram

variable {k C}

/-- The functor of underlying `∞`-categories of a symmetric monoidal functor on surfaces. -/
noncomputable abbrev surfaceValue (F : (SurfaceFunctor k C) _⦋0⦌) :
    (surfaceDiagram k).obj (SegalGamma.mk 1) ⟶ C.underlying :=
  RelativeNerve.fibreMap F (SegalGamma.mk 1)

/-- A functor on surfaces restricts to a given algebra on discs, up to equivalence of algebras:
its composite with the inclusion of discs is equivalent to the algebra. Nothing is asked of the
values at other surfaces; extending by colimits is `IsSurfaceFactorizationHomology`.

-/
def RestrictsToAlgebra (F : (SurfaceFunctor k C) _⦋0⦌) (A : (SurfaceDiskAlgebra k C) _⦋0⦌) :
    Prop :=
  ∃ e : SSet.Edge ((RelativeNerve.precomp (G := C.diagram) (surfaceDiskIncl k)).app _ F) A,
    SSet.IsEquivalenceEdge_o e

/-- Factorization homology of surfaces: at every surface the functor carries the tautological
cocone on the discs in the surface to a colimit cocone, so it is the left Kan extension of its
restriction to discs.


-/
def IsSurfaceFactorizationHomology (F : (SurfaceFunctor k C) _⦋0⦌) : Prop :=
  ∀ A : LabelledSurface k (SegalGamma.mk 1),
    SSet.IsColimitCocone_o ((SSet.coconeSpace_o.map _ (surfaceValue F)).app _
      (surfaceDisksOver.cocone A))

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanQuadrant 2) M]
  [IsManifold surfaceModel ∞ M]

/-- An open subset as a tuple of one member. -/
def SurfaceTuple.single (U : Opens M) (h : IsFinitarySurface (U : Set M)) : SurfaceTuple M :=
  ⟨⟨SegalGamma.mk 1, fun _ ↦ U⟩,
    fun _ _ hne ↦ absurd (Subsingleton.elim (α := Fin 1) _ _) hne, fun _ ↦ h⟩

/-- An inclusion of open subsets as a map of tuples. -/
def SurfaceTuple.singleHom {U V : Opens M} (hU : IsFinitarySurface (U : Set M))
    (hV : IsFinitarySurface (V : Set M)) (h : U ≤ V) :
    SurfaceTuple.single U hU ⟶ SurfaceTuple.single V hV :=
  ObjectProperty.homMk ⟨𝟙 _, fun _ _ _ ↦ h,
    fun _ _ _ hne _ _ ↦ absurd (Subsingleton.elim (α := Fin 1) _ _) hne⟩

/-- The value of a functor at a contractible surface is its value at a disc: the inclusion of
every open disc into a contractible surface goes to an equivalence.


-/
def SendsContractibleToDiscValue (F : (SurfaceFunctor k C) _⦋0⦌) : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanQuadrant 2) M]
    [IsManifold surfaceModel ∞ M] (σ : SurfaceStructure M k) (D U : Opens M)
    (hD : IsFinitarySurface (D : Set M)) (hU : IsFinitarySurface (U : Set M)) (h : D ≤ U),
    ContractibleSpace (U : Set M) →
    Nonempty ((D : Set M) ≃ₜ EuclideanSpace ℝ (Fin 2)) →
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' ((surfaceValue F).app (op ⦋1⦌)
        (SurfaceTuple.chainSimplex σ (m := op ⦋1⦌)
          (ComposableArrows.mk₁ (SurfaceTuple.singleHom hD hU h)))))

/-- The section which a functor induces on the tuples of intervals through preimages: to a tuple of
intervals it attaches the values at the preimages, to inclusions the maps of inclusions. -/
noncomputable def intervalSection {T : Set ℝ} (σ : SurfaceStructure M k)
    (F : (SurfaceFunctor k C) _⦋0⦌) (f : C(M, T))
    (h : ∀ J : Opens T, _root_.IsConnected (J : Set T) →
      IsFinitarySurface (f ⁻¹' (J : Set T))) :
    NerveSection (nerveMap (IntervalTuple.toGamma T)) C.diagram :=
  ((SurfaceTuple.toSurfaces σ).mapFunctor F).pullback (nerveMap (IntervalTuple.preimage f h))

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanQuadrant 1) Y]

/-- A height whose part over the open interval is a product gives a locally constant algebra of
the values at the parts over intervals: inclusions with the same end points are isotopic to
equivalences. -/
theorem isIntervalAlgebra_intervalSection {T : Set ℝ} (hT₁ : openInterval ⊆ T)
    (hT₂ : T ⊆ closedInterval) (f : C(M, T))
    (h : ∀ J : Opens T, _root_.IsConnected (J : Set T) → IsFinitarySurface (f ⁻¹' (J : Set T)))
    (e : Diffeomorph surfaceModel cylinderModel
      (⟨{x | (f x : ℝ) ∈ openInterval},
        isOpen_Ioo.preimage (continuous_subtype_val.comp f.continuous)⟩ : Opens M)
      (Y × openIntervalOpens) ∞) (he : ∀ x, ((e x).2 : ℝ) = f x.1)
    (σ : SurfaceStructure M k) (F : (SurfaceFunctor k C) _⦋0⦌) :
    IsIntervalAlgebra (intervalSection σ F f h) := by
  refine ⟨fun c hc hi ↦ ?_, fun c _ _ hi hend ↦ ?_⟩
  · refine NerveSection.isEquivalenceEdge_mapFunctor_app (SurfaceTuple.toSurfaces σ) F _
      (isEquivalenceEdge_chainSimplex_preimage hT₁ hT₂ f h e he σ c hi fun i j hij t _ ↦ ?_)
    rw [IntervalTuple.member_eq_of_isStronglyCocartesian c.hom hi hc hij]
  · exact NerveSection.isEquivalenceEdge_mapFunctor_app (SurfaceTuple.toSurfaces σ) F _
      (isEquivalenceEdge_chainSimplex_preimage hT₁ hT₂ f h e he σ c hi hend)

/-- The coordinate on the line of a product decomposition `M ≅ Y × ℝ`, the line written as
`(-1, 1)`. -/
noncomputable def cylinderCoordinate
    (h : Diffeomorph surfaceModel cylinderModel M (Y × openIntervalOpens) ∞) :
    C(M, openInterval) :=
  ⟨fun x ↦ (h x).2, continuous_snd.comp h.continuous⟩

omit [T2Space M] [IsManifold surfaceModel ∞ M] in
/-- The preimage of an interval under the coordinate of a product decomposition of a finitary
surface is finitary, being homeomorphic to the surface. -/
theorem isFinitarySurface_preimage_cylinderCoordinate (hM : IsFinitarySurface M)
    (h : Diffeomorph surfaceModel cylinderModel M (Y × openIntervalOpens) ∞)
    (J : Opens openInterval) (hJ : _root_.IsConnected (J : Set openInterval)) :
    IsFinitarySurface (cylinderCoordinate h ⁻¹' (J : Set openInterval)) := by
  obtain ⟨e⟩ := nonempty_homeomorph_openInterval_of_isConnected J hJ
  let g : (cylinderCoordinate h ⁻¹' (J : Set openInterval) : Set M) ≃ₜ
      Y × (J : Set openInterval) :=
    { toFun := fun x ↦ ((h x.1).1, ⟨cylinderCoordinate h x.1, x.2⟩)
      invFun := fun p ↦ ⟨h.symm (p.1, p.2.1),
        show ((h (h.symm (p.1, p.2.1))).2 : openInterval) ∈ (J : Set openInterval) by
          rw [h.apply_symm_apply]; exact p.2.2⟩
      left_inv := fun x ↦ Subtype.ext (h.symm_apply_apply x.1)
      right_inv := fun p ↦ by
        have hp := h.apply_symm_apply (p.1, (p.2.1 : openIntervalOpens))
        refine Prod.ext ?_ (Subtype.ext ?_)
        · exact (congrArg Prod.fst hp :)
        · exact (congrArg Prod.snd hp :)
      continuous_toFun := (continuous_fst.comp (h.continuous.comp continuous_subtype_val)).prodMk
        (((cylinderCoordinate h).continuous.comp continuous_subtype_val).subtype_mk _)
      continuous_invFun :=
        have hv : Continuous fun p : Y × ↥(J : Set openInterval) ↦
            ((p.1, p.2.1) : Y × openIntervalOpens) :=
          Continuous.prodMk continuous_fst (Continuous.comp (Y := ↥(J : Set openInterval))
            continuous_subtype_val continuous_snd)
        (h.symm.continuous.comp hv).subtype_mk _ }
  have q : (Y × openIntervalOpens) ≃ₜ (Y × ↥(J : Set openInterval)) :=
    { toFun := fun p ↦ (p.1, e.symm p.2)
      invFun := fun p ↦ (p.1, e p.2)
      left_inv := fun p ↦ Prod.ext rfl (e.apply_symm_apply _)
      right_inv := fun p ↦ Prod.ext rfl (e.symm_apply_apply _)
      continuous_toFun := continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)
      continuous_invFun := continuous_fst.prodMk (e.continuous.comp continuous_snd) }
  exact hM.of_homeomorph (h.toHomeomorph.trans (Homeomorph.trans q g.symm))

/-- A surface as a tuple of one member. -/
noncomputable def LabelledSurface.single (σ : SurfaceStructure M k) (hM : IsFinitarySurface M) :
    LabelledSurface k (SegalGamma.mk 1) :=
  (SurfaceTuple.single ⊤ (hM.of_homeomorph (Homeomorph.Set.univ M).symm)).toLabelled σ

/-- A map of framed or oriented surfaces is an embedding of such surfaces, that is a morphism
between them in the category of surfaces: a smooth open embedding which preserves the orientations,
or carries the framing to one homotopic to that of the target.


-/
def IsSurfaceEmbedding {N : Type} [TopologicalSpace N] [T2Space N]
    [ChartedSpace (EuclideanQuadrant 2) N] [IsManifold surfaceModel ∞ N]
    (σ : SurfaceStructure M k) (τ : SurfaceStructure N k) (hM : IsFinitarySurface M)
    (hN : IsFinitarySurface N) (g : M → N) : Prop :=
  ∃ φ : SurfaceEmbeddingFamily (LabelledSurface.single σ hM) (LabelledSurface.single τ hN) 0,
    ∀ p, (φ.toFun p).1 = g p.2.1

variable (σ : SurfaceStructure M k) (F : (SurfaceFunctor k C) _⦋0⦌)

/-- The `E₁`-algebra structure which a homeomorphism `M ≅ Y × ℝ` gives to the value of a symmetric
monoidal functor at the surface `M`: the values at the parts over intervals, with the operations
induced by inclusions of disjoint intervals into larger ones, and the laws of a locally constant
algebra.


-/
noncomputable def cylinderAlgebra (hM : IsFinitarySurface M)
    (h : Diffeomorph surfaceModel cylinderModel M (Y × openIntervalOpens) ∞) :
    IntervalAlgebra openInterval C :=
  ⟨intervalSection σ F (cylinderCoordinate h)
    (isFinitarySurface_preimage_cylinderCoordinate hM h),
    isIntervalAlgebra_intervalSection Subset.rfl Ioo_subset_Icc_self (cylinderCoordinate h) _
      { toFun := fun x ↦ h x.1
        invFun := fun p ↦ ⟨h.symm p, (h (h.symm p)).2.2⟩
        left_inv := fun x ↦ Subtype.ext (h.symm_apply_apply x.1)
        right_inv := fun p ↦ h.apply_symm_apply p
        contMDiff_toFun := h.contMDiff.comp contMDiff_subtype_val
        contMDiff_invFun := (ContMDiff.subtypeVal_comp_iff _ _).1 h.symm.contMDiff }
      (fun _ ↦ rfl) σ F⟩

/-- Two algebras on the intervals in `T` are equivalent: they are joined by an edge of the
`∞`-category of algebras all of whose components are equivalences.


-/
def AreEquivalentIntervalAlgebras {T : Set ℝ}
    (s t : NerveSection (nerveMap (IntervalTuple.toGamma T)) C.diagram) : Prop :=
  s.IsEquivalentTo fun {_} x ↦ t.app x

/-- A collar-gluing of a surface: a map to `[-1, 1]` which over the open interval is the
projection of a product of a `1`-dimensional manifold with corners with the interval, such that
the parts over intervals are finitary.


-/
structure IsSurfaceCollarGluing [IsManifold surfaceModel ∞ M] (f : C(M, closedInterval)) :
    Prop where
  /-- The part over every interval is finitary. -/
  finitary_interval : ∀ J : Opens closedInterval, _root_.IsConnected (J : Set closedInterval) →
    IsFinitarySurface (f ⁻¹' (J : Set closedInterval))
  /-- Over the open interval the map is a projection from a product. -/
  exists_trivialization :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace (EuclideanQuadrant 1) Y)
      (_ : IsManifold (modelWithCornersEuclideanQuadrant 1) ∞ Y)
      (e : Diffeomorph surfaceModel cylinderModel
        (⟨{x | (f x : ℝ) ∈ openInterval},
          isOpen_Ioo.preimage (continuous_subtype_val.comp f.continuous)⟩ : Opens M)
        (Y × openIntervalOpens) ∞),
      ∀ x, ((e x).2 : ℝ) = f x.1

/-- The modules given by the two pieces of a collar-gluing over the `E₁`-algebra of its collar
`f⁻¹(-1, 1) ≅ Y × ℝ`, as one algebra on the intervals of `[-1, 1]`: those without end point carry
the algebra of the collar, those with the left end point the right module of the piece there,
those with the right end point the left module, acted on through inclusions, with the laws of a
locally constant algebra.


-/
noncomputable def collarModules {f : C(M, closedInterval)} (hf : IsSurfaceCollarGluing f) :
    IntervalAlgebra closedInterval C :=
  ⟨intervalSection σ F f hf.finitary_interval, by
    obtain ⟨Y', _, _, _, e, he⟩ := hf.exists_trivialization
    exact isIntervalAlgebra_intervalSection Ioo_subset_Icc_self Subset.rfl _ _ e he σ F⟩

end Canon
