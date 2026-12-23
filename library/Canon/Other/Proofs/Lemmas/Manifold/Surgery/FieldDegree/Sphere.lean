import Canon.Other.Proofs.Lemmas.Manifold.FundamentalCycle.HomologyClass
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.CubeChain
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EuclideanDegree
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.StraightSimplex

/-!
# Degrees of two-cycles of space about a point

The degree of a three-chain of space at a point is normalised so that positive tetrahedra have
degree one. The degree about the origin of a two-cycle is that of a chain bounding it; it is
additive, invariant under homotopies missing the origin and reversed by the antipodal map.

## Main definitions

* `Canon.FieldDegree.chainDegree`
* `Canon.FieldDegree.sphereDegree`, `Canon.FieldDegree.windingNumber`
-/

noncomputable section

open Set Metric Topology Module

namespace Canon.FieldDegree

/-- The vertices of a positive tetrahedron with barycentre the origin. -/
def tetrahedronVertices : Fin 4 → (EuclideanSpace ℝ (Fin 3)) :=
  ![!₂[-1, -1, -1], !₂[3, -1, -1], !₂[-1, 3, -1], !₂[-1, -1, 3]]

/-- The edges of the tetrahedron have determinant `64` in the standard basis. -/
theorem det_edges_tetrahedronVertices :
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det (simplexEdges tetrahedronVertices) = 64 := by
  rw [Basis.det_apply]
  simp [Matrix.det_fin_three, Basis.toMatrix_apply, simplexEdges, tetrahedronVertices]
  norm_num

theorem linearIndependent_edges_tetrahedronVertices :
    LinearIndependent ℝ (simplexEdges tetrahedronVertices) :=
  linearIndependent_of_det_ne_zero (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    (by rw [det_edges_tetrahedronVertices]; norm_num)

theorem barycenter_apply (k : Fin 4) :
    (stdSimplex.barycenter : stdSimplex ℝ (Fin 4)) k = (4 : ℝ)⁻¹ :=
  (stdSimplex.barycenter_apply k).trans (by simp)

theorem barycenter_pos (k : Fin 4) : 0 < (stdSimplex.barycenter : stdSimplex ℝ (Fin 4)) k := by
  rw [barycenter_apply]
  norm_num

/-- The barycentre of the tetrahedron is the origin. -/
theorem straightSimplex_tetrahedronVertices_barycenter :
    straightSimplex tetrahedronVertices stdSimplex.barycenter = 0 := by
  ext i
  fin_cases i <;>
    simp [straightSimplex_apply, tetrahedronVertices, Fin.sum_univ_four, barycenter_apply] <;>
    norm_num

/-- The positive tetrahedron about the origin, as a chain. -/
def tetrahedron : singularChains (EuclideanSpace ℝ (Fin 3)) 3 :=
  SingularSimplex.toChain (straightSimplex tetrahedronVertices)

/-- The unit that makes the degree of the positive tetrahedron one. -/
def orientationUnit : ℤ := degreeAt (0 : (EuclideanSpace ℝ (Fin 3))) tetrahedron

/-- The tetrahedron is a cycle away from the origin. -/
theorem isCycleAway_tetrahedron : IsCycleAway ({0} : Set (EuclideanSpace ℝ (Fin 3))) tetrahedron :=
    by
  rw [tetrahedron, isCycleAway_succ, ← ContinuousMap.comp_id (straightSimplex tetrahedronVertices),
    ← pushChain_toChain, ← pushChain_singularBoundary]
  have hm : MapsTo (straightSimplex tetrahedronVertices) (simplexFrontier 3)
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) :=
    fun t ht h => straightSimplex_ne_of_interior linearIndependent_edges_tetrahedronVertices
      barycenter_pos ht (h.trans straightSimplex_tetrahedronVertices_barycenter.symm)
  exact pushChain_mem_chainsWithin _ hm (singularBoundary_id_mem_simplexFrontier 2)

/-- The tetrahedron generates, so the unit is one or minus one. -/
theorem orientationUnit_mul_self : orientationUnit * orientationUnit = 1 := by
  obtain ⟨g, -, hg, hg1, -⟩ := exists_degreeAt_eq_one (0 : (EuclideanSpace ℝ (Fin 3))) one_pos
  have hc := isCycleAway_tetrahedron
  have h0 : IsNullAway ({0} : Set (EuclideanSpace ℝ (Fin 3)))
      ((1 : ℤ) • tetrahedron - orientationUnit • g) := by
    rw [one_zsmul, sub_eq_add_neg, ← neg_zsmul]
    refine isNullAway_of_degreeAt_eq_zero (m := 2) ?_ ?_
    · rw [IsCycleAway, map_add]
      exact add_mem hc (hg.zsmul _)
    · rw [degreeAt_add hc (hg.zsmul _), degreeAt_zsmul hg, hg1, mul_one]
      exact add_neg_cancel _
  have h := dvd_of_isNullAway_straightSimplex_sub (m := 2) finrank_euclideanSpace_fin
    linearIndependent_edges_tetrahedronVertices (t₀ := stdSimplex.barycenter) barycenter_pos
    (n := 1) (p := orientationUnit) (z := g)
    (by rwa [straightSimplex_tetrahedronVertices_barycenter])
    (by rw [straightSimplex_tetrahedronVertices_barycenter]; exact h0)
  exact Int.isUnit_mul_self (isUnit_of_dvd_one h)

/-- The degree at a point of a three-chain, positive tetrahedra having degree one. -/
def chainDegree (p : (EuclideanSpace ℝ (Fin 3))) (c : singularChains (EuclideanSpace ℝ (Fin 3)) 3)
    : ℤ := orientationUnit * degreeAt p c

theorem chainDegree_tetrahedron : chainDegree 0 tetrahedron = 1 := orientationUnit_mul_self

/-- A chain with boundary off a point is a cycle away from it. -/
theorem isCycleAway_of_boundary {p : (EuclideanSpace ℝ (Fin 3))}
    {c : singularChains (EuclideanSpace ℝ (Fin 3)) 3} {z : singularChains (EuclideanSpace ℝ (Fin 3)) 2}
    (hz : z ∈ chainsWithin ({p}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) 2)
        (hc : singularBoundary (EuclideanSpace ℝ (Fin 3)) 2 c = z) :
    IsCycleAway ({p} : Set (EuclideanSpace ℝ (Fin 3))) c := by
  rw [isCycleAway_succ, hc]
  exact hz

theorem chainDegree_add {p : (EuclideanSpace ℝ (Fin 3))}
    {c c' : singularChains (EuclideanSpace ℝ (Fin 3)) 3} (hc : IsCycleAway ({p} : Set (EuclideanSpace ℝ (Fin 3))) c)
    (hc' : IsCycleAway ({p} : Set (EuclideanSpace ℝ (Fin 3))) c') :
    chainDegree p (c + c') = chainDegree p c + chainDegree p c' := by
  rw [chainDegree, chainDegree, chainDegree, degreeAt_add hc hc', mul_add]

theorem chainDegree_zsmul {p : (EuclideanSpace ℝ (Fin 3))}
    {c : singularChains (EuclideanSpace ℝ (Fin 3)) 3} (hc : IsCycleAway ({p} : Set (EuclideanSpace ℝ (Fin 3))) c)
    (k : ℤ) : chainDegree p (k • c) = k * chainDegree p c := by
  rw [chainDegree, chainDegree, degreeAt_zsmul hc, mul_left_comm]

theorem chainDegree_neg {p : (EuclideanSpace ℝ (Fin 3))}
    {c : singularChains (EuclideanSpace ℝ (Fin 3)) 3} (hc : IsCycleAway ({p} : Set (EuclideanSpace ℝ (Fin 3))) c) :
    chainDegree p (-c) = -chainDegree p c := by
  rw [← neg_one_zsmul, chainDegree_zsmul hc, neg_one_mul]

theorem chainDegree_sub {p : (EuclideanSpace ℝ (Fin 3))}
    {c c' : singularChains (EuclideanSpace ℝ (Fin 3)) 3} (hc : IsCycleAway ({p} : Set (EuclideanSpace ℝ (Fin 3))) c)
    (hc' : IsCycleAway ({p} : Set (EuclideanSpace ℝ (Fin 3))) c') :
    chainDegree p (c - c') = chainDegree p c - chainDegree p c' := by
  have hn : IsCycleAway ({p} : Set (EuclideanSpace ℝ (Fin 3))) (-c') := by
    simpa using hc'.zsmul (-1)
  rw [sub_eq_add_neg, chainDegree_add hc hn, chainDegree_neg hc', sub_eq_add_neg]

theorem isCycleAway_sub {p : (EuclideanSpace ℝ (Fin 3))}
    {c c' : singularChains (EuclideanSpace ℝ (Fin 3)) 3} (hc : IsCycleAway ({p} : Set (EuclideanSpace ℝ (Fin 3))) c)
    (hc' : IsCycleAway ({p} : Set (EuclideanSpace ℝ (Fin 3))) c') : IsCycleAway
        ({p} : Set (EuclideanSpace ℝ (Fin 3))) (c - c') := by
  rw [IsCycleAway, map_sub]
  exact sub_mem hc hc'

theorem chainDegree_eq_zero_of_isNullAway {p : (EuclideanSpace ℝ (Fin 3))}
    {c : singularChains (EuclideanSpace ℝ (Fin 3)) 3}
    (hc : IsNullAway ({p} : Set (EuclideanSpace ℝ (Fin 3))) c) : chainDegree p c = 0 := by
  rw [chainDegree, degreeAt_eq_zero_of_isNullAway hc, mul_zero]

theorem isNullAway_of_chainDegree_eq_zero {p : (EuclideanSpace ℝ (Fin 3))}
    {c : singularChains (EuclideanSpace ℝ (Fin 3)) 3}
    (hc : IsCycleAway ({p} : Set (EuclideanSpace ℝ (Fin 3))) c) (h : chainDegree p c = 0) :
    IsNullAway ({p} : Set (EuclideanSpace ℝ (Fin 3))) c :=
  isNullAway_of_degreeAt_eq_zero hc ((mul_eq_zero.1 h).resolve_left fun h0 => by
    simpa [h0] using orientationUnit_mul_self)

/-- The degree only depends on the class modulo the chains missing the point. -/
theorem chainDegree_eq_of_isNullAway {p : (EuclideanSpace ℝ (Fin 3))}
    {c c' : singularChains (EuclideanSpace ℝ (Fin 3)) 3}
    (hc : IsCycleAway ({p} : Set (EuclideanSpace ℝ (Fin 3))) c)
        (hc' : IsCycleAway ({p} : Set (EuclideanSpace ℝ (Fin 3))) c')
    (h : IsNullAway ({p} : Set (EuclideanSpace ℝ (Fin 3))) (c - c')) : chainDegree p c =
        chainDegree p c' := by
  have h0 := chainDegree_eq_zero_of_isNullAway h
  rw [chainDegree_sub hc hc'] at h0
  linarith

/-- Every cycle away from the origin is, modulo the chains missing it, its degree times the
tetrahedron. -/
theorem isNullAway_sub_zsmul_tetrahedron {c : singularChains (EuclideanSpace ℝ (Fin 3)) 3}
    (hc : IsCycleAway ({0} : Set (EuclideanSpace ℝ (Fin 3))) c) :
    IsNullAway ({0} : Set (EuclideanSpace ℝ (Fin 3))) (c - chainDegree 0 c • tetrahedron) := by
  have ht := isCycleAway_tetrahedron.zsmul (-chainDegree 0 c)
  rw [sub_eq_add_neg, ← neg_zsmul]
  refine isNullAway_of_chainDegree_eq_zero ?_ ?_
  · rw [IsCycleAway, map_add]
    exact add_mem hc ht
  · rw [chainDegree_add hc ht, chainDegree_zsmul isCycleAway_tetrahedron,
      chainDegree_tetrahedron, mul_one, add_neg_cancel]

/-- A map fixing the origin and nothing else sent there multiplies degrees by that of the
tetrahedron. -/
theorem chainDegree_pushChain {f : C((EuclideanSpace ℝ (Fin 3)), (EuclideanSpace ℝ (Fin 3)))}
    (hf : MapsTo f ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) {0}ᶜ)
    {c : singularChains (EuclideanSpace ℝ (Fin 3)) 3}
        (hc : IsCycleAway ({0} : Set (EuclideanSpace ℝ (Fin 3))) c) :
    chainDegree 0 (pushChain f 3 c) =
      chainDegree 0 c * chainDegree 0 (pushChain f 3 tetrahedron) := by
  have h := (isNullAway_sub_zsmul_tetrahedron hc).pushChain f hf
  rw [map_sub, map_zsmul] at h
  rw [chainDegree_eq_of_isNullAway (hc.pushChain f hf)
    ((isCycleAway_tetrahedron.pushChain f hf).zsmul _) h,
    chainDegree_zsmul (isCycleAway_tetrahedron.pushChain f hf)]

open scoped Classical in
/-- The degree about the origin of a two-cycle missing it: that of a chain bounding it. -/
def sphereDegree (z : singularChains (EuclideanSpace ℝ (Fin 3)) 2) : ℤ :=
  if h : ∃ c, singularBoundary (EuclideanSpace ℝ (Fin 3)) 2 c = z then chainDegree 0 h.choose else 0

theorem sphereDegree_eq {z : singularChains (EuclideanSpace ℝ (Fin 3)) 2}
    {c : singularChains (EuclideanSpace ℝ (Fin 3)) 3}
    (hz : z ∈ chainsWithin ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) 2)
        (hc : singularBoundary (EuclideanSpace ℝ (Fin 3)) 2 c = z) :
    sphereDegree z = chainDegree 0 c := by
  have h : ∃ c, singularBoundary (EuclideanSpace ℝ (Fin 3)) 2 c = z := ⟨c, hc⟩
  rw [sphereDegree, dif_pos h]
  obtain ⟨a, ha⟩ := exists_boundary_eq_of_cycle (z := h.choose - c)
    (by rw [map_sub, h.choose_spec, hc, sub_self])
  exact chainDegree_eq_of_isNullAway (isCycleAway_of_boundary hz h.choose_spec)
    (isCycleAway_of_boundary hz hc) (ha ▸ isNullAway_boundary a)

theorem sphereDegree_add {z z' : singularChains (EuclideanSpace ℝ (Fin 3)) 2}
    (hz : z ∈ chainsWithin ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) 2)
        (hz0 : singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 z = 0)
    (hz' : z' ∈ chainsWithin ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) 2)
        (hz'0 : singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 z' = 0) :
    sphereDegree (z + z') = sphereDegree z + sphereDegree z' := by
  obtain ⟨c, hc⟩ := exists_boundary_eq_of_cycle hz0
  obtain ⟨c', hc'⟩ := exists_boundary_eq_of_cycle hz'0
  rw [sphereDegree_eq (add_mem hz hz') (c := c + c') (by rw [map_add, hc, hc']),
    sphereDegree_eq hz hc, sphereDegree_eq hz' hc',
    chainDegree_add (isCycleAway_of_boundary hz hc) (isCycleAway_of_boundary hz' hc')]

theorem sphereDegree_neg {z : singularChains (EuclideanSpace ℝ (Fin 3)) 2}
    (hz : z ∈ chainsWithin ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) 2)
        (hz0 : singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 z = 0) :
    sphereDegree (-z) = -sphereDegree z := by
  obtain ⟨c, hc⟩ := exists_boundary_eq_of_cycle hz0
  rw [sphereDegree_eq (neg_mem hz) (c := -c) (by rw [map_neg, hc]), sphereDegree_eq hz hc,
    chainDegree_neg (isCycleAway_of_boundary hz hc)]

theorem sphereDegree_sub {z z' : singularChains (EuclideanSpace ℝ (Fin 3)) 2}
    (hz : z ∈ chainsWithin ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) 2)
        (hz0 : singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 z = 0)
    (hz' : z' ∈ chainsWithin ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) 2)
        (hz'0 : singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 z' = 0) :
    sphereDegree (z - z') = sphereDegree z - sphereDegree z' := by
  rw [sub_eq_add_neg, sphereDegree_add hz hz0 (neg_mem hz') (by rw [map_neg, hz'0, neg_zero]),
    sphereDegree_neg hz' hz'0, sub_eq_add_neg]

theorem sphereDegree_boundary {w : singularChains (EuclideanSpace ℝ (Fin 3)) 3}
    (hw : w ∈ chainsWithin ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) 3) : sphereDegree
        (singularBoundary (EuclideanSpace ℝ (Fin 3)) 2 w) = 0 := by
  rw [sphereDegree_eq (singularBoundary_mem_chainsWithin hw) rfl,
    chainDegree_eq_zero_of_isNullAway (isNullAway_of_mem hw)]

theorem sphereDegree_zero : sphereDegree 0 = 0 := by
  simpa using sphereDegree_boundary (zero_mem (chainsWithin ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3)))
      3))

/-- The map on a set where it misses the origin, into the punctured space. -/
def offOrigin {X : Type} [TopologicalSpace X] {A : Set X} (f : C(X, (EuclideanSpace ℝ (Fin 3))))
    (h : ∀ x ∈ A, f x ≠ 0) : C(A, ↥({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3)))) :=
  ⟨fun x => ⟨f x, h x x.2⟩, (f.continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- The degree of a chain carried into space is unchanged by a homotopy that keeps the boundary
off the origin. -/
theorem chainDegree_pushChain_eq_of_homotopy {X : Type} [TopologicalSpace X] {B : Set X}
    {c : singularChains X 3} (hc : singularBoundary X 2 c ∈ chainsWithin B 2)
        {f g : C(X, (EuclideanSpace ℝ (Fin 3)))}
    (H : C(unitInterval × X, (EuclideanSpace ℝ (Fin 3)))) (h0 : ∀ x ∈ B, H (0, x) = f x)
        (h1 : ∀ x ∈ B, H (1, x) = g x)
    (hne : ∀ t, ∀ x ∈ B, H (t, x) ≠ 0) :
    chainDegree 0 (pushChain f 3 c) = chainDegree 0 (pushChain g 3 c) := by
  obtain ⟨y, hy⟩ := exists_pushChain_eq hc
  have hyc : y ∈ reducedCycles B 2 :=
    mem_reducedCycles_of_pushChain (by rw [hy]; exact singularBoundary_mem_reducedCycles c)
  have hfB : ∀ x ∈ B, f x ≠ 0 := fun x hx => h0 x hx ▸ hne 0 x hx
  have hgB : ∀ x ∈ B, g x ≠ 0 := fun x hx => h1 x hx ▸ hne 1 x hx
  have key : ∀ (k : C(X, (EuclideanSpace ℝ (Fin 3)))) (hk : ∀ x ∈ B, k x ≠ 0), chainDegree 0
      (pushChain k 3 c) =
      orientationUnit * sphereIndex 2
        (reducedMap ((directionFrom 0).comp (offOrigin k hk)) 2 (reducedClass ⟨y, hyc⟩)) := by
    intro k hk
    have hcyc : IsCycleAway ({0} : Set (EuclideanSpace ℝ (Fin 3))) (pushChain k 3 c) := by
      rw [isCycleAway_succ, ← pushChain_singularBoundary]
      exact pushChain_mem_chainsWithin k (show MapsTo k B ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3)))
          from hk) hc
    rw [chainDegree, degreeAt_eq hcyc (y := pushChain (offOrigin k hk) 2 y)
      (by rw [← pushChain_comp, ← pushChain_singularBoundary, ← hy, ← pushChain_comp]; rfl)
      (pushChain_mem_reducedCycles _ hyc), reducedMap_comp]
    rfl
  rw [key f hfB, key g hgB]
  have hhom : (offOrigin f hfB).Homotopic (offOrigin g hgB) :=
    ⟨{ toFun := fun q => ⟨H (q.1, (q.2 : X)), hne _ _ q.2.2⟩
       continuous_toFun := (H.continuous.comp
         (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
       map_zero_left := fun x => Subtype.ext (h0 x x.2)
       map_one_left := fun x => Subtype.ext (h1 x x.2) }⟩
  rw [reducedMap_eq_of_homotopic ((ContinuousMap.Homotopic.refl _).comp hhom)]

/-- Maps joined by a homotopy that misses the origin on the cycle give the same degree. -/
theorem sphereDegree_pushChain_eq_of_homotopy {X : Type} [TopologicalSpace X] {A : Set X}
    {z : singularChains X 2} (hz : z ∈ chainsWithin A 2) (hz0 : singularBoundary X 1 z = 0)
    {f g : C(X, (EuclideanSpace ℝ (Fin 3)))} (H : C(unitInterval × X, (EuclideanSpace ℝ (Fin 3))))
        (h0 : ∀ x ∈ A, H (0, x) = f x)
    (h1 : ∀ x ∈ A, H (1, x) = g x) (hne : ∀ t, ∀ x ∈ A, H (t, x) ≠ 0) :
    sphereDegree (pushChain f 2 z) = sphereDegree (pushChain g 2 z) := by
  obtain ⟨y, hy⟩ := exists_pushChain_eq hz
  have hy0 : singularBoundary A 1 y = 0 := pushChain_subtypeInclusion_injective A (by
    rw [pushChain_singularBoundary, hy, hz0, map_zero])
  have hfA : ∀ x ∈ A, f x ≠ 0 := fun x hx => h0 x hx ▸ hne 0 x hx
  have hgA : ∀ x ∈ A, g x ≠ 0 := fun x hx => h1 x hx ▸ hne 1 x hx
  have hm : ∀ (k : C(X, (EuclideanSpace ℝ (Fin 3)))), (∀ x ∈ A, k x ≠ 0) →
      pushChain k 2 z ∈ chainsWithin ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) 2 ∧
      singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 (pushChain k 2 z) = 0 := fun k hk =>
    ⟨pushChain_mem_chainsWithin k (show MapsTo k A ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) from hk)
        hz,
      by rw [← pushChain_singularBoundary, hz0, map_zero]⟩
  let F := offOrigin f hfA
  let G := offOrigin g hgA
  have hhom : F.Homotopic G :=
    ⟨{ toFun := fun q => ⟨H (q.1, (q.2 : X)), hne _ _ q.2.2⟩
       continuous_toFun := (H.continuous.comp
         (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
       map_zero_left := fun x => Subtype.ext (h0 x x.2)
       map_one_left := fun x => Subtype.ext (h1 x x.2) }⟩
  obtain ⟨w, hw⟩ := exists_boundary_eq_sub_of_homotopic hhom hy0
  have e : pushChain f 2 z - pushChain g 2 z =
      singularBoundary (EuclideanSpace ℝ (Fin 3)) 2 (pushChain (subtypeInclusion _) 3 w) := by
    rw [← pushChain_singularBoundary, hw, map_sub, ← pushChain_comp, ← pushChain_comp, ← hy,
      ← pushChain_comp, ← pushChain_comp]
    rfl
  have h := sphereDegree_sub (hm f hfA).1 (hm f hfA).2 (hm g hgA).1 (hm g hgA).2
  rw [e, sphereDegree_boundary (pushChain_mem _ (fun p => p.2) _)] at h
  linarith

/-- The antipodal map. -/
def antipode : C((EuclideanSpace ℝ (Fin 3)), (EuclideanSpace ℝ (Fin 3))) :=
    ⟨fun x => -x, continuous_neg⟩

theorem mapsTo_antipode : MapsTo antipode ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) {0}ᶜ :=
  fun _ hx => neg_ne_zero.2 hx

/-- The antipodal map reverses the tetrahedron. -/
theorem chainDegree_antipode_tetrahedron :
    chainDegree 0 (pushChain antipode 3 tetrahedron) = -1 := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let v := tetrahedronVertices
  let w : Fin 4 → (EuclideanSpace ℝ (Fin 3)) := fun k => -v k
  let c : stdSimplex ℝ (Fin 4) := stdSimplex.barycenter
  have hw : straightSimplex w c = 0 := by
    simp only [straightSimplex_apply, w, smul_neg, Finset.sum_neg_distrib]
    rw [← straightSimplex_apply, straightSimplex_tetrahedronVertices_barycenter, neg_zero]
  have hwe : simplexEdges w = fun k => -simplexEdges v k := funext fun k => by
    simp [simplexEdges, w, sub_eq_neg_add, add_comm]
  have hind : LinearIndependent ℝ (simplexEdges w) := by
    rw [hwe]
    exact linearIndependent_edges_tetrahedronVertices.neg
  let w' : Fin 4 → (EuclideanSpace ℝ (Fin 3)) := w ∘ Equiv.swap 0 1
  have hdet : 0 < b.det (simplexEdges v) * b.det (simplexEdges w') := by
    rw [det_edges_tetrahedronVertices, Basis.det_apply]
    simp [b, Matrix.det_fin_three, Basis.toMatrix_apply, simplexEdges, tetrahedronVertices, w', w,
      v, Equiv.swap_apply_of_ne_of_ne]
    norm_num
  have hw' : straightSimplex w' c = 0 := by
    rw [straightSimplex_apply, ← hw, straightSimplex_apply]
    simp only [c, w', Function.comp_apply]
    exact Equiv.sum_comp (Equiv.swap 0 1) fun k => (4 : ℝ)⁻¹ • w k
  let O : (univ : Set (EuclideanSpace ℝ (Fin 3))) := ⟨0, mem_univ _⟩
  have hincl : MapsTo (subtypeInclusion (univ : Set (EuclideanSpace ℝ (Fin 3))))
      ({O}ᶜ : Set (univ : Set (EuclideanSpace ℝ (Fin 3))))
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) := fun y hy h => hy (Subtype.ext h)
  have h1 := (isNullAway_straight b convex_univ (p := O) Filter.univ_mem (fun _ => mem_univ _)
    (fun _ => mem_univ _) hdet barycenter_pos barycenter_pos
    (straightSimplex_tetrahedronVertices_barycenter) hw').pushChain _ hincl
  have h2 := (isNullAway_swap convex_univ (p := O) (v := w) (fun _ => mem_univ _) hind
    barycenter_pos hw).pushChain _ hincl
  have hv' : pushChain antipode 3 tetrahedron = (straightSimplex w).toChain := by
    rw [tetrahedron, pushChain_toChain]
    refine congrArg SingularSimplex.toChain (ContinuousMap.ext fun t => ?_)
    simp [antipode, straightSimplex_apply, w, v]
  rw [map_sub, pushChain_toChain, pushChain_toChain] at h1
  rw [map_add, pushChain_toChain, pushChain_toChain] at h2
  have hsum : IsNullAway ({0} : Set (EuclideanSpace ℝ (Fin 3)))
      (pushChain antipode 3 tetrahedron + tetrahedron) := by
    have h12 := h1.add h2
    have e : ∀ (u : Fin 4 → (EuclideanSpace ℝ (Fin 3)))
        (hu : ∀ k, u k ∈ (univ : Set (EuclideanSpace ℝ (Fin 3)))),
        (subtypeInclusion (univ : Set (EuclideanSpace ℝ (Fin 3)))).comp
            (straightSimplexIn convex_univ u hu) =
          straightSimplex u := fun u hu => ContinuousMap.ext fun t => rfl
    simp only [e] at h12
    rw [hv']
    convert h12 using 1
    rw [tetrahedron]
    simp only [w', v]
    abel
  have h := chainDegree_eq_zero_of_isNullAway hsum
  rw [chainDegree_add (isCycleAway_tetrahedron.pushChain _ mapsTo_antipode)
    isCycleAway_tetrahedron, chainDegree_tetrahedron] at h
  linarith

/-- The antipodal map reverses degrees. -/
theorem sphereDegree_antipode {z : singularChains (EuclideanSpace ℝ (Fin 3)) 2}
    (hz : z ∈ chainsWithin ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) 2)
        (hz0 : singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 z = 0) :
    sphereDegree (pushChain antipode 2 z) = -sphereDegree z := by
  obtain ⟨c, hc⟩ := exists_boundary_eq_of_cycle hz0
  rw [sphereDegree_eq (pushChain_mem_chainsWithin _ mapsTo_antipode hz)
      (c := pushChain antipode 3 c) (by rw [← pushChain_singularBoundary, hc]),
    chainDegree_pushChain mapsTo_antipode (isCycleAway_of_boundary hz hc),
    chainDegree_antipode_tetrahedron, sphereDegree_eq hz hc, mul_neg_one]

/-- The translation that takes `p` to the origin. -/
def translation (p : (EuclideanSpace ℝ (Fin 3))) : C((EuclideanSpace ℝ (Fin 3)),
    (EuclideanSpace ℝ (Fin 3))) := ⟨fun x => x - p, continuous_id.sub continuous_const⟩

theorem mapsTo_translation (p : (EuclideanSpace ℝ (Fin 3))) : MapsTo (translation p)
    ({p}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) {0}ᶜ :=
  fun _ hx => sub_ne_zero.2 hx

/-- The translation keeps the degree. -/
theorem chainDegree_translation {p : (EuclideanSpace ℝ (Fin 3))}
    {c : singularChains (EuclideanSpace ℝ (Fin 3)) 3}
    (hc : IsCycleAway ({p} : Set (EuclideanSpace ℝ (Fin 3))) c) :
    chainDegree 0 (pushChain (translation p) 3 c) = chainDegree p c := by
  obtain ⟨y, hy⟩ := exists_pushChain_eq (isCycleAway_succ.1 hc)
  have hyc : y ∈ reducedCycles ↥({p}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) 2 :=
    mem_reducedCycles_of_pushChain (by rw [hy]; exact singularBoundary_mem_reducedCycles c)
  let π := offOrigin (translation p) (mapsTo_translation p)
  rw [chainDegree, chainDegree, degreeAt_eq hc hy hyc,
    degreeAt_eq (hc.pushChain _ (mapsTo_translation p)) (y := pushChain π 2 y)
      (by rw [← pushChain_comp, ← pushChain_singularBoundary, ← hy, ← pushChain_comp]; rfl)
      (pushChain_mem_reducedCycles _ hyc)]
  refine congrArg (fun x => orientationUnit * sphereIndex 2 x) ?_
  show reducedMap (directionFrom 0) 2 (reducedMap π 2 (reducedClass ⟨y, hyc⟩)) = _
  rw [← reducedMap_comp]
  congr 2
  refine ContinuousMap.ext fun x => Subtype.ext ?_
  simp [directionFrom, π, offOrigin, translation]

/-- How often a two-cycle encloses a point. -/
def windingNumber (z : singularChains (EuclideanSpace ℝ (Fin 3)) 2)
    (p : (EuclideanSpace ℝ (Fin 3))) : ℤ :=
  sphereDegree (pushChain (translation p) 2 z)

theorem windingNumber_eq_chainDegree {z : singularChains (EuclideanSpace ℝ (Fin 3)) 2}
    {c : singularChains (EuclideanSpace ℝ (Fin 3)) 3} {p : (EuclideanSpace ℝ (Fin 3))}
    (hz : z ∈ chainsWithin ({p}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) 2)
        (hc : singularBoundary (EuclideanSpace ℝ (Fin 3)) 2 c = z) :
    windingNumber z p = chainDegree p c := by
  rw [windingNumber, sphereDegree_eq (pushChain_mem_chainsWithin _ (mapsTo_translation p) hz)
    (c := pushChain (translation p) 3 c) (by rw [← pushChain_singularBoundary, hc]),
    chainDegree_translation (isCycleAway_of_boundary hz hc)]

end Canon.FieldDegree

end
