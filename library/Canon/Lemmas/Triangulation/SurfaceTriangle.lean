/-
The triangles of a `C¹` triangulation of a surface, parametrised by the corner triangle.
-/
import Canon.Lemmas.Triangulation.Linearisation
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Triangles of a triangulated surface

A triangle of a triangulation with an ordering of its vertices is parametrised by the corner
triangle of the plane, affinely in barycentric coordinates.  For a triangulation of class `C¹` of
a surface without boundary this parametrisation is `C¹` with injective differentials, and every
simplex has at most three vertices.

## Main definitions

* `TriangulationB.coord T x i`: the barycentric coordinates of a point.
* `TriangulationB.cornerTriangle`: the corner triangle.
* `TriangulationB.IsTriangle T a b c`: the three vertices span a triangle.
* `TriangulationB.triangleMap T a b c`: the parametrisation of the triangle.

## Main results

* `TriangulationB.contMDiffOn_triangleMap`, `TriangulationB.injective_mfderivWithin_triangleMap`
* `TriangulationB.exists_triangleDifferential`: the differential read in a Euclidean space.
* `TriangulationB.support_subset_triangle`: three positive coordinates exhaust the others.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace TriangulationB

variable {M : Type*} [TopologicalSpace M] (T : TriangulationB M)

open AbstractSimplicialComplex (closedFace)

/-- The barycentric coordinate of a point of a triangulated space at a vertex. -/
def coord (x : M) (i : Fin T.numVertices) : ℝ :=
  (T.toHomeomorph.symm x : Fin T.numVertices → ℝ) i

/-- Barycentric coordinates are continuous. -/
theorem continuous_coord (i : Fin T.numVertices) : Continuous fun x => T.coord x i :=
  (continuous_apply i).comp (continuous_subtype_val.comp T.toHomeomorph.symm.continuous)

/-- Barycentric coordinates are not negative. -/
theorem coord_nonneg (x : M) (i : Fin T.numVertices) : 0 ≤ T.coord x i := by
  obtain ⟨s, -, hs⟩ := mem_iUnion₂.1 (T.toHomeomorph.symm x).2
  exact hs.1.1 i

/-- Barycentric coordinates add up to one. -/
theorem sum_coord (x : M) : ∑ i, T.coord x i = 1 := by
  obtain ⟨s, -, hs⟩ := mem_iUnion₂.1 (T.toHomeomorph.symm x).2
  exact hs.1.2

/-- The coordinates that are not zero belong to one simplex. -/
theorem exists_face_support (x : M) :
    ∃ s ∈ T.faces, ∀ i, T.coord x i ≠ 0 → i ∈ s := by
  obtain ⟨s, hs, hy⟩ := mem_iUnion₂.1 (T.toHomeomorph.symm x).2
  exact ⟨s, hs, fun i hi => by_contra fun h => hi (hy.2 i h)⟩

/-- Points with the same coordinates are equal. -/
theorem ext_coord {x y : M} (h : ∀ i, T.coord x i = T.coord y i) : x = y :=
  T.toHomeomorph.symm.injective (Subtype.ext (funext h))

/-- The corner triangle of the plane. -/
def cornerTriangle : Set (EuclideanSpace ℝ (Fin 2)) :=
  {q | 0 ≤ q 0 ∧ 0 ≤ q 1 ∧ q 0 + q 1 ≤ 1}

/-- The corner triangle is convex. -/
theorem convex_cornerTriangle : Convex ℝ cornerTriangle := by
  rintro x ⟨hx0, hx1, hx2⟩ y ⟨hy0, hy1, hy2⟩ a b ha hb hab
  refine ⟨?_, ?_, ?_⟩ <;> simp <;> nlinarith

/-- The inside of the corner triangle is open. -/
theorem isOpen_cornerInterior :
    IsOpen {q : EuclideanSpace ℝ (Fin 2) | 0 < q 0 ∧ 0 < q 1 ∧ q 0 + q 1 < 1} := by
  have h : ∀ i, Continuous fun q : EuclideanSpace ℝ (Fin 2) => q i :=
    fun i => PiLp.continuous_apply 2 _ i
  exact (isOpen_lt continuous_const (h 0)).inter
    ((isOpen_lt continuous_const (h 1)).inter (isOpen_lt ((h 0).add (h 1)) continuous_const))

/-- The corner triangle is a neighbourhood of its inner points. -/
theorem cornerTriangle_mem_nhds {q : EuclideanSpace ℝ (Fin 2)} (h0 : 0 < q 0) (h1 : 0 < q 1)
    (h2 : q 0 + q 1 < 1) : cornerTriangle ∈ 𝓝 q :=
  Filter.mem_of_superset (isOpen_cornerInterior.mem_nhds ⟨h0, h1, h2⟩)
    fun _ h => ⟨h.1.le, h.2.1.le, h.2.2.le⟩

/-- Derivatives within the corner triangle are unique. -/
theorem uniqueDiffOn_cornerTriangle : UniqueDiffOn ℝ cornerTriangle :=
  uniqueDiffOn_convex convex_cornerTriangle
    ⟨!₂[(1 : ℝ) / 4, 1 / 4], mem_interior_iff_mem_nhds.2 (cornerTriangle_mem_nhds
      (by norm_num) (by norm_num) (by norm_num [show (1 : ℝ) / 4 + 1 / 4 = 1 / 2 by norm_num]))⟩

/-- The linear part of the barycentric parametrisation of the triangle `a b c`. -/
def triangleDir (a b c : Fin T.numVertices) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] Fin T.numVertices → ℝ :=
  (EuclideanSpace.proj (0 : Fin 2)).smulRight (Pi.single b 1 - Pi.single a 1) +
    (EuclideanSpace.proj (1 : Fin 2)).smulRight (Pi.single c 1 - Pi.single a 1)

/-- The point with coordinates `q 0` at `b`, `q 1` at `c` and the rest at `a`. -/
def trianglePoint (a b c : Fin T.numVertices) (q : EuclideanSpace ℝ (Fin 2)) :
    Fin T.numVertices → ℝ :=
  Pi.single a 1 + T.triangleDir a b c q

/-- The three vertices span a triangle of `T`. -/
structure IsTriangle (a b c : Fin T.numVertices) : Prop where
  ne_ab : a ≠ b
  ne_ac : a ≠ c
  ne_bc : b ≠ c
  mem : {a, b, c} ∈ T.faces

/-- A vertex as a point of the realisation. -/
def vertexPoint (a : Fin T.numVertices) : ↥(⋃ s ∈ T.faces, closedFace s) :=
  ⟨Pi.single a 1, mem_iUnion₂.2 ⟨{a}, T.singleton_mem a, single_mem_stdSimplex ℝ a,
    fun _ hi => Pi.single_eq_of_ne (Finset.notMem_singleton.1 hi) _⟩⟩

open Classical in
/-- The parametrisation of the triangle `a b c` by the corner triangle. -/
def triangleMap (a b c : Fin T.numVertices) (q : EuclideanSpace ℝ (Fin 2)) : M :=
  T.toHomeomorph (if h : T.trianglePoint a b c q ∈ ⋃ s ∈ T.faces, closedFace s then ⟨_, h⟩
    else T.vertexPoint a)

variable {T} {a b c : Fin T.numVertices}

/-- The linear part, vertex by vertex. -/
theorem triangleDir_apply (ht : T.IsTriangle a b c) (q : EuclideanSpace ℝ (Fin 2)) :
    T.triangleDir a b c q a = -(q 0) - q 1 ∧ T.triangleDir a b c q b = q 0 ∧
      T.triangleDir a b c q c = q 1 ∧
      ∀ i, i ∉ ({a, b, c} : Finset _) → T.triangleDir a b c q i = 0 := by
  refine ⟨?_, ?_, ?_, fun i hi => ?_⟩
  · simp [triangleDir, ht.ne_ab, ht.ne_ac]
    ring
  · simp [triangleDir, ht.ne_ab.symm, ht.ne_bc]
  · simp [triangleDir, ht.ne_ac.symm, ht.ne_bc.symm]
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    simp [triangleDir, Pi.single_eq_of_ne hi.1, Pi.single_eq_of_ne hi.2.1,
      Pi.single_eq_of_ne hi.2.2]

/-- The coordinates of the parametrising point. -/
theorem trianglePoint_apply (ht : T.IsTriangle a b c) (q : EuclideanSpace ℝ (Fin 2)) :
    T.trianglePoint a b c q a = 1 - q 0 - q 1 ∧ T.trianglePoint a b c q b = q 0 ∧
      T.trianglePoint a b c q c = q 1 ∧
      ∀ i, i ∉ ({a, b, c} : Finset _) → T.trianglePoint a b c q i = 0 := by
  obtain ⟨ha, hb, hc, ho⟩ := triangleDir_apply ht q
  refine ⟨?_, ?_, ?_, fun i hi => ?_⟩
  · simp [trianglePoint, ha]
    ring
  · simp [trianglePoint, hb, ht.ne_ab.symm]
  · simp [trianglePoint, hc, ht.ne_ac.symm]
  · simp only [trianglePoint, Pi.add_apply, ho i hi, add_zero]
    exact Pi.single_eq_of_ne (fun h => hi (by simp [h])) _

/-- The parametrising point lies in the closed simplex. -/
theorem trianglePoint_mem (ht : T.IsTriangle a b c) {q : EuclideanSpace ℝ (Fin 2)}
    (hq : q ∈ cornerTriangle) : T.trianglePoint a b c q ∈ closedFace {a, b, c} := by
  obtain ⟨ha, hb, hc, ho⟩ := trianglePoint_apply ht q
  obtain ⟨h0, h1, h2⟩ := hq
  refine ⟨⟨fun i => ?_, ?_⟩, ho⟩
  · by_cases hi : i ∈ ({a, b, c} : Finset _)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl <;> linarith
    · rw [ho i hi]
  · rw [← Finset.sum_subset (Finset.subset_univ {a, b, c}) fun i _ hi => ho i hi,
      Finset.sum_insert (by simp [ht.ne_ab, ht.ne_ac]), Finset.sum_pair ht.ne_bc, ha, hb, hc]
    ring

/-- The coordinates of a point of the parametrised triangle. -/
theorem coord_triangleMap (ht : T.IsTriangle a b c) {q : EuclideanSpace ℝ (Fin 2)}
    (hq : q ∈ cornerTriangle) (i : Fin T.numVertices) :
    T.coord (T.triangleMap a b c q) i = T.trianglePoint a b c q i := by
  have h : T.trianglePoint a b c q ∈ ⋃ s ∈ T.faces, closedFace s :=
    mem_iUnion₂.2 ⟨_, ht.mem, trianglePoint_mem ht hq⟩
  simp [coord, triangleMap, dif_pos h]

/-- A point whose coordinates vanish off the triangle is one of the parametrisation. -/
theorem exists_triangleMap_eq (ht : T.IsTriangle a b c) {x : M}
    (hx : ∀ i, i ∉ ({a, b, c} : Finset _) → T.coord x i = 0) :
    (!₂[T.coord x b, T.coord x c] : EuclideanSpace ℝ (Fin 2)) ∈ cornerTriangle ∧
      T.triangleMap a b c !₂[T.coord x b, T.coord x c] = x := by
  have hs : T.coord x a + (T.coord x b + T.coord x c) = 1 := by
    rw [← T.sum_coord x, ← Finset.sum_subset (Finset.subset_univ {a, b, c}) fun i _ hi => hx i hi,
      Finset.sum_insert (by simp [ht.ne_ab, ht.ne_ac]), Finset.sum_pair ht.ne_bc]
  have hmem : (!₂[T.coord x b, T.coord x c] : EuclideanSpace ℝ (Fin 2)) ∈ cornerTriangle := by
    refine ⟨?_, ?_, ?_⟩ <;> simp <;>
      linarith [T.coord_nonneg x a, T.coord_nonneg x b, T.coord_nonneg x c]
  refine ⟨hmem, T.ext_coord fun i => ?_⟩
  rw [coord_triangleMap ht hmem]
  obtain ⟨ha, hb, hc, ho⟩ := trianglePoint_apply ht !₂[T.coord x b, T.coord x c]
  by_cases hi : i ∈ ({a, b, c} : Finset _)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · rw [ha]
      simp
      linarith
    · simp [hb]
    · simp [hc]
  · rw [ho i hi, hx i hi]

/-- The parameter is read from the coordinates. -/
theorem eq_of_triangleMap_eq (ht : T.IsTriangle a b c) {q : EuclideanSpace ℝ (Fin 2)}
    (hq : q ∈ cornerTriangle) {x : M} (h : T.triangleMap a b c q = x) :
    q = !₂[T.coord x b, T.coord x c] := by
  subst h
  obtain ⟨-, hb, hc, -⟩ := trianglePoint_apply ht q
  ext i
  fin_cases i <;> simp [coord_triangleMap ht hq, hb, hc]

/-- The parametrisation is injective on the corner triangle. -/
theorem injOn_triangleMap (ht : T.IsTriangle a b c) :
    InjOn (T.triangleMap a b c) cornerTriangle := fun _ hq _ hq' h =>
  (eq_of_triangleMap_eq ht hq h).trans (eq_of_triangleMap_eq ht hq' rfl).symm

section Surface

-- `IsOfClass` takes the manifold structure as an argument, which the linter does not see.
set_option linter.unusedSectionVars false

variable [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) 1 M]
  (hT : T.IsOfClass (𝓡 2) 1)

include hT

/-- A simplex of a triangulated surface without boundary has at most three vertices. -/
theorem IsOfClass.card_le_three {s : Finset (Fin T.numVertices)} (hs : s ∈ T.faces) :
    s.card ≤ 3 := by
  simpa using hT.card_le (fun y => BoundarylessManifold.isInteriorPoint) (s := s) hs

/-- If three coordinates of a point of a triangulated surface are positive, no other one is, and
the three vertices span a triangle. -/
theorem support_subset_triangle {x : M} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : 0 < T.coord x a) (hb : 0 < T.coord x b) (hc : 0 < T.coord x c) :
    T.IsTriangle a b c ∧ ∀ i, i ∉ ({a, b, c} : Finset _) → T.coord x i = 0 := by
  obtain ⟨s, hs, hsupp⟩ := T.exists_face_support x
  have hsub : ({a, b, c} : Finset _) ⊆ s := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    exacts [hsupp _ ha.ne', hsupp _ hb.ne', hsupp _ hc.ne']
  have he : ({a, b, c} : Finset _) = s := Finset.eq_of_subset_of_card_le hsub
    ((hT.card_le_three hs).trans_eq (Finset.card_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩).symm)
  exact ⟨⟨hab, hac, hbc, he ▸ hs⟩, fun i hi => by_contra fun h => hi (he ▸ hsupp i h)⟩


/-- The parametrisation of a triangle is of class `C¹` on the corner triangle. -/
theorem contMDiffOn_triangleMap (ht : T.IsTriangle a b c) :
    ContMDiffOn (𝓡 2) (𝓡 2) 1 (T.triangleMap a b c) cornerTriangle := by
  obtain ⟨g, hg, hsm, -⟩ := hT.2 _ ht.mem
  have he : ContMDiff (𝓡 2) 𝓘(ℝ, Fin T.numVertices → ℝ) 1 (T.trianglePoint a b c) :=
    (contDiff_const.add (T.triangleDir a b c).contDiff).contMDiff
  refine (hsm.comp he.contMDiffOn fun q hq => trianglePoint_mem ht hq).congr fun q hq => ?_
  have h : T.trianglePoint a b c q ∈ ⋃ s ∈ T.faces, closedFace s :=
    mem_iUnion₂.2 ⟨_, ht.mem, trianglePoint_mem ht hq⟩
  rw [Function.comp_apply, hg ⟨_, h⟩ (trianglePoint_mem ht hq), triangleMap, dif_pos h]

/-- The differential of the parametrisation within the corner triangle is injective. -/
theorem injective_mfderivWithin_triangleMap (ht : T.IsTriangle a b c)
    {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ cornerTriangle) :
    Function.Injective (mfderivWithin (𝓡 2) (𝓡 2) (T.triangleMap a b c) cornerTriangle q) := by
  obtain ⟨g, hg, hsm, hinj⟩ := hT.2 _ ht.mem
  have hmem : MapsTo (T.trianglePoint a b c) cornerTriangle (closedFace {a, b, c}) :=
    fun q hq => trianglePoint_mem ht hq
  have hg' := ((hsm _ (hmem hq)).mdifferentiableWithinAt one_ne_zero).hasMFDerivWithinAt
  have he : HasMFDerivWithinAt (𝓡 2) 𝓘(ℝ, Fin T.numVertices → ℝ) (T.trianglePoint a b c)
      cornerTriangle q (T.triangleDir a b c) :=
    hasMFDerivWithinAt_iff_hasFDerivWithinAt.2
      ((T.triangleDir a b c).hasFDerivAt.const_add _).hasFDerivWithinAt
  have hd := (hg'.comp q he hmem).congr_of_eventuallyEq
    (f₁ := T.triangleMap a b c) (eventually_of_mem self_mem_nhdsWithin fun z hz => ?_) ?_
  · rw [hd.mfderivWithin (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2
      (uniqueDiffOn_cornerTriangle q hq))]
    refine (injective_iff_map_eq_zero _).2 fun (v : EuclideanSpace ℝ (Fin 2)) hv => ?_
    obtain ⟨ha, hb, hc, ho⟩ := triangleDir_apply ht v
    have h0 := hinj _ (hmem hq) _ hg' (T.triangleDir a b c v) ho ?_ hv
    · have e0 := congrFun h0 b
      have e1 := congrFun h0 c
      rw [hb] at e0
      rw [hc] at e1
      refine PiLp.ext fun i => ?_
      fin_cases i
      exacts [e0, e1]
    · rw [← Finset.sum_subset (Finset.subset_univ {a, b, c}) fun i _ hi => ho i hi,
        Finset.sum_insert (by simp [ht.ne_ab, ht.ne_ac]), Finset.sum_pair ht.ne_bc, ha, hb, hc]
      ring
  · have h : T.trianglePoint a b c z ∈ ⋃ s ∈ T.faces, closedFace s :=
      mem_iUnion₂.2 ⟨_, ht.mem, hmem hz⟩
    rw [Function.comp_apply, hg ⟨_, h⟩ (hmem hz), triangleMap, dif_pos h]
  · have h : T.trianglePoint a b c q ∈ ⋃ s ∈ T.faces, closedFace s :=
      mem_iUnion₂.2 ⟨_, ht.mem, hmem hq⟩
    rw [Function.comp_apply, hg ⟨_, h⟩ (hmem hq), triangleMap, dif_pos h]

/-- The differential of a triangle followed by a map into a Euclidean space: continuous, injective
where the differential of that map is, and with values among those of its differential. -/
theorem exists_triangleDifferential (ht : T.IsTriangle a b c) {N : ℕ}
    {ι : M → EuclideanSpace ℝ (Fin N)} (hι : ContMDiff (𝓡 2) (𝓡 N) 1 ι)
    (hd : ∀ y, Function.Injective (mfderiv (𝓡 2) (𝓡 N) ι y)) :
    ∃ D : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin N),
      ContinuousOn D cornerTriangle ∧ ∀ q ∈ cornerTriangle,
        HasFDerivWithinAt (ι ∘ T.triangleMap a b c) (D q) cornerTriangle q ∧
          Function.Injective (D q) ∧
          D q = (mfderiv (𝓡 2) (𝓡 N) ι (T.triangleMap a b c q)).comp
            (mfderivWithin (𝓡 2) (𝓡 2) (T.triangleMap a b c) cornerTriangle q) := by
  have hH : ContDiffOn ℝ 1 (ι ∘ T.triangleMap a b c) cornerTriangle :=
    contMDiffOn_iff_contDiffOn.1 (hι.comp_contMDiffOn (contMDiffOn_triangleMap hT ht))
  refine ⟨fderivWithin ℝ (ι ∘ T.triangleMap a b c) cornerTriangle,
    hH.continuousOn_fderivWithin uniqueDiffOn_cornerTriangle le_rfl, fun q hq => ?_⟩
  have hu := uniqueDiffOn_cornerTriangle q hq
  have h1 := ((contMDiffOn_triangleMap hT ht) q hq).mdifferentiableWithinAt one_ne_zero
  have h2 : mfderivWithin (𝓡 2) (𝓡 N) (ι ∘ T.triangleMap a b c) cornerTriangle q =
      (mfderiv (𝓡 2) (𝓡 N) ι (T.triangleMap a b c q)).comp
        (mfderivWithin (𝓡 2) (𝓡 2) (T.triangleMap a b c) cornerTriangle q) :=
    ((hι.mdifferentiableAt one_ne_zero).hasMFDerivAt.comp_hasMFDerivWithinAt q
      h1.hasMFDerivWithinAt).mfderivWithin (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 hu)
  rw [mfderivWithin_eq_fderivWithin] at h2
  refine ⟨((hH q hq).differentiableWithinAt one_ne_zero).hasFDerivWithinAt, ?_, h2⟩
  rw [h2]
  exact (hd _).comp (injective_mfderivWithin_triangleMap hT ht hq)

end Surface

end TriangulationB

end
