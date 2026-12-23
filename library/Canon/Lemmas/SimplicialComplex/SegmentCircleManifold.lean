/-
Rational homology manifolds of dimension one: the boundary of a triangle is one, the segment is
not.
-/
import Canon.Lemmas.SimplicialComplex.CycleOrientationReorder
import Canon.Lemmas.SimplicialComplex.PointManifold
import Canon.Lemmas.SimplicialComplex.TriangleBoundaryLocal
import Canon.Lemmas.SimplicialComplex.UnitSegment
import Canon.Lemmas.SingularHomology.RelativeUniv

/-!
# The circle and the segment as rational homology manifolds

* `Geometry.SimplicialComplex.IsLocallyFinite.isRationalHomologyManifold_of_homeomorph`: a
  locally finite complex whose polyhedron is homeomorphic to a manifold modelled on a real
  normed space of dimension `n` is a rational homology `n`-manifold.
* `Geometry.SimplicialComplex.isRationalHomologyManifold_triangleBoundary_iff`: the boundary of a
  triangle is a rational homology manifold of dimension `1` and of no other dimension.
* `Geometry.SimplicialComplex.IsBasisRealization.cycleOrientationEquiv`: the orientations of a
  complex on the basis vectors of `ℝ^V` correspond to the simplicial cycles with coefficients
  `±1` of the abstract complex on `V` which it realises.
* `Geometry.SimplicialComplex.natCard_cycleOrientation_triangleBoundary`: the boundary of a
  triangle has exactly two orientations.
* `Geometry.SimplicialComplex.isRationalManifoldPoint_unitSegment_iff`: the segment `[0, 1]`
  has the local rational homology of a `1`-manifold exactly at the points `0 < x < 1`.
* `Geometry.SimplicialComplex.not_isRationalHomologyManifold_unitSegment`: the segment is not a
  rational homology manifold of any dimension.
-/

open CategoryTheory Limits AbstractSimplicialComplex

namespace Geometry.SimplicialComplex

section General

variable {E : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] [T2Space E]

/-- **Triangulated manifolds are rational homology manifolds.**  A locally finite simplicial
complex whose polyhedron is homeomorphic to a manifold modelled on a real normed space of finite
dimension `n` is a rational homology `n`-manifold. -/
theorem IsLocallyFinite.isRationalHomologyManifold_of_homeomorph {K : SimplicialComplex ℝ E}
    (hK : K.IsLocallyFinite) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {M : Type} [TopologicalSpace M] [ChartedSpace F M]
    (h : K.space ≃ₜ M) : K.IsRationalHomologyManifold (Module.finrank ℝ F) :=
  ⟨hK, fun _ hx =>
    ⟨TopCat.nonempty_iso_relativeSingularHomology_of_homeomorph ℚ h
      (Set.setOf_val_ne_eq_compl_singleton hx),
    fun _ hi => TopCat.isZero_relativeSingularHomology_of_homeomorph ℚ h
      (Set.setOf_val_ne_eq_compl_singleton hx) hi⟩⟩

/-- A complex has the local rational homology of a manifold of at most one dimension at a
point. -/
theorem IsRationalManifoldPoint.eq {K : SimplicialComplex ℝ E} {x : E} {m n : ℕ}
    (hm : K.IsRationalManifoldPoint x m) (hn : K.IsRationalManifoldPoint x n) : m = n := by
  by_contra hne
  obtain ⟨e⟩ := hm.1
  have hz : IsZero (ModuleCat.of ℚ ℚ) := (hn.2 m hne).of_iso e.symm
  have : Subsingleton ℚ := ModuleCat.subsingleton_of_isZero hz
  exact zero_ne_one (Subsingleton.elim (0 : ℚ) 1)

/-- At a point off its polyhedron a complex has the local rational homology of no manifold: the
local homology vanishes in every degree. -/
theorem not_isRationalManifoldPoint_of_notMem {K : SimplicialComplex ℝ E} {x : E}
    (hx : x ∉ K.space) (n : ℕ) : ¬ K.IsRationalManifoldPoint x n := by
  rintro ⟨⟨e⟩, -⟩
  have hloc : IsZero (K.localHomology x n) :=
    TopCat.isZero_relativeSingularHomologyFunctor_obj_pair_of_forall_mem ℚ
      (X := TopCat.of K.space) {p : K.space | (p : E) ≠ x} (fun p hp => hx (hp ▸ p.2)) _
  have hz : IsZero (ModuleCat.of ℚ ℚ) := hloc.of_iso e.symm
  have : Subsingleton ℚ := ModuleCat.subsingleton_of_isZero hz
  exact zero_ne_one (Subsingleton.elim (0 : ℚ) 1)

end General

/-! ### The boundary of a triangle -/

/-- The boundary of a triangle has the local rational homology of a `1`-manifold at each of its
points. -/
theorem isRationalManifoldPoint_triangleBoundary {x : Fin 3 → ℝ}
    (hx : x ∈ triangleBoundary.space) : triangleBoundary.IsRationalManifoldPoint x 1 :=
  ⟨nonempty_iso_relativeSingularHomology_triangleBoundary hx,
    fun _ hi => isZero_relativeSingularHomology_triangleBoundary hx hi⟩

/-- The boundary of a triangle is a rational homology manifold of dimension `1`. -/
theorem isRationalHomologyManifold_triangleBoundary :
    triangleBoundary.IsRationalHomologyManifold 1 :=
  ⟨isLocallyFinite_of_finite finite_faces_triangleBoundary,
    fun _ hx => isRationalManifoldPoint_triangleBoundary hx⟩

/-- The boundary of a triangle is a rational homology manifold of dimension `1` and of no other
dimension. -/
theorem isRationalHomologyManifold_triangleBoundary_iff (n : ℕ) :
    triangleBoundary.IsRationalHomologyManifold n ↔ n = 1 := by
  refine ⟨fun h => ?_, fun h => h ▸ isRationalHomologyManifold_triangleBoundary⟩
  have hx : (Pi.single 0 1 : Fin 3 → ℝ) ∈ triangleBoundary.space :=
    vertices_subset_space ((isBasisRealization_triangleBoundary.single_mem_vertices_iff 0).2
      ((simplexSphere 1).singleton_mem 0))
  exact (h.isRationalManifoldPoint _ hx).eq (isRationalManifoldPoint_triangleBoundary hx)

section Basis

variable {V : Type} [Fintype V] [DecidableEq V] [LinearOrder V] {A : AbstractSimplicialComplex V}
  {L : SimplicialComplex ℝ (V → ℝ)}

/-- The vertices of a complex on the basis vectors of `ℝ^V` which realises an abstract complex
on `V` correspond to the elements of `V`. -/
noncomputable def IsBasisRealization.vertexEquiv
    (h : IsBasisRealization L A.toPreAbstractSimplicialComplex) : V ≃ L.vertices :=
  Equiv.ofBijective
    (fun v => ⟨Pi.single v 1, (h.single_mem_vertices_iff v).2 (A.singleton_mem v)⟩)
    ⟨fun _ _ hab => single_one_injective' (congrArg Subtype.val hab), fun x => by
      obtain ⟨v, -, hv⟩ := h.exists_single_eq_of_mem_vertices x.2
      exact ⟨v, Subtype.ext hv⟩⟩

omit [LinearOrder V] in
/-- A set of elements of `V` is a simplex of the abstract complex exactly when the basis vectors
with these indices are the vertices of a simplex of its realisation. -/
theorem IsBasisRealization.mem_iff_map_vertexEquiv_mem
    (h : IsBasisRealization L A.toPreAbstractSimplicialComplex) (s : Finset V) :
    s ∈ A ↔ s.map h.vertexEquiv.toEmbedding ∈ L.abstractComplex := by
  rw [mem_abstractComplex_iff, Finset.map_map, Finset.map_eq_image]
  exact (h.image_mem_faces_iff s).symm

variable [LinearOrder L.vertices]

/-- The orientations in dimension `n` of a complex on the basis vectors of `ℝ^V` which realises
an abstract complex `A` on `V` correspond to the simplicial `n`-cycles of `A` with coefficients
`±1`, for any orders of `V` and of the vertices of the complex. -/
noncomputable def IsBasisRealization.cycleOrientationEquiv
    (h : IsBasisRealization L A.toPreAbstractSimplicialComplex) (n : ℕ) :
    L.CycleOrientation n ≃ {c : A.Simplex n →₀ ℤ // (∀ s, IsUnit (c s)) ∧
      ((A.simplicialChainComplex ℤ).d n (n - 1)).hom c = 0} :=
  CycleOrientation.equivOfEquiv h.vertexEquiv h.mem_iff_map_vertexEquiv_mem h.finite_faces n

end Basis

/-- The boundary of a triangle has exactly two orientations in dimension `1`, for every order of
its vertices. -/
theorem natCard_cycleOrientation_triangleBoundary [LinearOrder triangleBoundary.vertices] :
    Nat.card (triangleBoundary.CycleOrientation 1) = 2 := by
  rw [Nat.card_congr ((isBasisRealization_triangleBoundary.cycleOrientationEquiv 1).trans
    (simplexSphere.unitCycleEquiv 0)), Nat.card_eq_fintype_card, Fintype.card_units_int]

/-- The boundary of a triangle has an orientation in dimension `1`, for every order of its
vertices. -/
theorem nonempty_cycleOrientation_triangleBoundary [LinearOrder triangleBoundary.vertices] :
    Nonempty (triangleBoundary.CycleOrientation 1) :=
  ⟨(isBasisRealization_triangleBoundary.cycleOrientationEquiv 1).symm
    ⟨simplexSphere.cycle 1, simplexSphere.isUnit_cycle_apply 1, simplexSphere.d_cycle 1⟩⟩

/-- The boundary of a triangle is an oriented rational homology manifold of dimension `1`. -/
theorem isOrientedRationalHomologyManifold_triangleBoundary :
    triangleBoundary.IsOrientedRationalHomologyManifold 1 := by
  obtain ⟨o, -⟩ := exists_wellFoundedLT triangleBoundary.vertices
  exact ⟨isRationalHomologyManifold_triangleBoundary, o, nonempty_cycleOrientation_triangleBoundary⟩

/-! ### The segment -/

/-- The local homology of the segment `[0, 1]` at its end `0` vanishes in every degree. -/
theorem isZero_localHomology_unitSegment_zero (i : ℕ) :
    IsZero (unitSegment.localHomology 0 i) :=
  isZero_relativeSingularHomology_unitSegment_zero i

/-- The segment `[0, 1]` has the local rational homology of a `1`-manifold at the point `x`
exactly when `0 < x < 1`: at its two ends the local homology vanishes in every degree. -/
theorem isRationalManifoldPoint_unitSegment_iff (x : ℝ) :
    unitSegment.IsRationalManifoldPoint x 1 ↔ 0 < x ∧ x < 1 := by
  have hzero : ∀ {y : ℝ}, IsZero (unitSegment.localHomology y 1) →
      ¬ unitSegment.IsRationalManifoldPoint y 1 := by
    rintro y hy ⟨⟨e⟩, -⟩
    have hz : IsZero (ModuleCat.of ℚ ℚ) := hy.of_iso e.symm
    have : Subsingleton ℚ := ModuleCat.subsingleton_of_isZero hz
    exact zero_ne_one (Subsingleton.elim (0 : ℚ) 1)
  constructor
  · intro h
    have hx : x ∈ unitSegment.space := by
      by_contra hx
      exact not_isRationalManifoldPoint_of_notMem hx 1 h
    have hx' : x ∈ Set.Icc (0 : ℝ) 1 := space_unitSegment ▸ hx
    refine ⟨hx'.1.lt_of_ne ?_, hx'.2.lt_of_ne ?_⟩
    · rintro rfl
      exact hzero (isZero_relativeSingularHomology_unitSegment_zero 1) h
    · rintro rfl
      exact hzero (isZero_relativeSingularHomology_unitSegment_one 1) h
  · rintro ⟨h0, h1⟩
    have hx : x ∈ unitSegment.space := by rw [space_unitSegment]; exact ⟨h0.le, h1.le⟩
    exact ⟨nonempty_iso_relativeSingularHomology_unitSegment h0 h1,
      fun _ hi => isZero_relativeSingularHomology_unitSegment_of_ne_one hx hi⟩

/-- The segment `[0, 1]` is not a rational homology manifold of any dimension: at its end `0`
the local homology vanishes in every degree. -/
theorem not_isRationalHomologyManifold_unitSegment (n : ℕ) :
    ¬ unitSegment.IsRationalHomologyManifold n := by
  intro h
  have h0 : (0 : ℝ) ∈ unitSegment.space := by rw [space_unitSegment]; simp
  obtain ⟨⟨e⟩, -⟩ := h.isRationalManifoldPoint 0 h0
  have hz : IsZero (ModuleCat.of ℚ ℚ) :=
    (isZero_relativeSingularHomology_unitSegment_zero n).of_iso e.symm
  have : Subsingleton ℚ := ModuleCat.subsingleton_of_isZero hz
  exact zero_ne_one (Subsingleton.elim (0 : ℚ) 1)

end Geometry.SimplicialComplex
