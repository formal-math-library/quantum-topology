/-
Orientations and fundamental classes of a simplex and of its boundary.
-/
import Canon.Lemmas.SimplicialComplex.CycleOrientationReorder
import Canon.Lemmas.SimplicialComplex.FreeFace
import Canon.Lemmas.SimplicialComplex.OnFinsuppChains
import Canon.Lemmas.SimplicialComplex.SimplexBoundaryChains

/-!
# Orientations of a simplex and of its boundary

The standard realisation of `AbstractSimplicialComplex.simplexSphere n` is the boundary of the
standard `(n + 1)`-simplex, a triangulated `n`-sphere.

For every total order of its vertices:

* `Geometry.SimplicialComplex.natCard_cycleOrientation_sphere`: for `n ≥ 1` there are exactly two
  orientations;
* `Geometry.SimplicialComplex.existsUnique_zsmul_fundamentalClass_sphere`: for `n ≥ 1` the
  fundamental class of any orientation generates the simplicial homology in degree `n` freely;
* `Geometry.SimplicialComplex.isEmpty_cycleOrientation_simplex`: the standard realisation of the
  full `(n + 1)`-simplex has no orientation in dimension `n + 1`.

For the order of the vertices by their indices:

* `Geometry.SimplicialComplex.sphereOrientation`: the orientation in which the `n`-simplex
  opposite to the vertex `k` has the sign `(-1) ^ k`.
-/

open AlgebraicTopology CategoryTheory AbstractSimplicialComplex

namespace Geometry.SimplicialComplex

section AnyOrder

/-- For any order of the vertices of the standard realisation of a complex `P` on a finite
type, the orientations in dimension `n` correspond to the simplicial `n`-cycles of `P` with
unit coefficients. -/
noncomputable def onFinsuppCycleOrientationEquivOfLinearOrder {ι : Type} [DecidableEq ι]
    [LinearOrder ι] [Finite ι] (P : AbstractSimplicialComplex ι)
    [LinearOrder (onFinsupp (𝕜 := ℝ) P.toPreAbstractSimplicialComplex).vertices] (n : ℕ) :
    (onFinsupp (𝕜 := ℝ) P.toPreAbstractSimplicialComplex).CycleOrientation n ≃
      {c : P.Simplex n →₀ ℤ // (∀ s, IsUnit (c s)) ∧
        ((P.simplicialChainComplex ℤ).d n (n - 1)).hom c = 0} :=
  CycleOrientation.equivOfEquiv (onFinsuppVertexEquiv P) (mem_iff_map_onFinsuppVertexEquiv_mem P)
    (finite_faces_onFinsupp _) n

variable (q : ℕ)
  [LinearOrder (onFinsupp (𝕜 := ℝ) (simplexSphere (q + 1)).toPreAbstractSimplicialComplex).vertices]

/-- The boundary of the standard `(q + 2)`-simplex has exactly two orientations, for every
order of its vertices. -/
theorem natCard_cycleOrientation_sphere :
    Nat.card ((onFinsupp (𝕜 := ℝ)
      (simplexSphere (q + 1)).toPreAbstractSimplicialComplex).CycleOrientation (q + 1)) = 2 := by
  rw [Nat.card_congr ((onFinsuppCycleOrientationEquivOfLinearOrder (simplexSphere (q + 1))
    (q + 1)).trans (simplexSphere.unitCycleEquiv q)), Nat.card_eq_fintype_card,
    Fintype.card_units_int]

/-- The fundamental class of an orientation of the boundary of the standard `(q + 2)`-simplex
is the image of a multiple, by `1` or `-1`, of the class of the alternating sum of the
`(q + 1)`-simplices. -/
theorem fundamentalClass_sphere
    (o : (onFinsupp (𝕜 := ℝ)
      (simplexSphere (q + 1)).toPreAbstractSimplicialComplex).CycleOrientation (q + 1)) :
    o.fundamentalClass =
      (onFinsuppCycleOrientationEquivOfLinearOrder (simplexSphere (q + 1)) (q + 1) o).1
          (simplexSphere.facet (q + 1) 0) •
        (HomologicalComplex.homologyMap (chainIsoOfEquiv
          (onFinsuppVertexEquiv (simplexSphere (q + 1)))
          (mem_iff_map_onFinsuppVertexEquiv_mem (simplexSphere (q + 1))) ℤ).hom (q + 1)).hom
          (cycleClass ℤ ((simplexSphere (q + 1)).simplicialChainComplex ℤ) (q + 1)
            (simplexSphere.cycle (q + 1))) := by
  rw [CycleOrientation.fundamentalClass_eq_homologyMap_chainIsoOfEquiv
    (onFinsuppVertexEquiv (simplexSphere (q + 1)))
    (mem_iff_map_onFinsuppVertexEquiv_mem (simplexSphere (q + 1))) (finite_faces_onFinsupp _),
    ← map_zsmul, ← simplexSphere.cycleClass_zsmul_cycle]
  exact congrArg _ (congrArg _ (simplexSphere.eq_smul_cycle_of_d_eq_zero q _
    (onFinsuppCycleOrientationEquivOfLinearOrder (simplexSphere (q + 1)) (q + 1) o).2.2))

/-- The fundamental class of an orientation of the boundary of the standard `(q + 2)`-simplex
generates its simplicial homology in degree `q + 1`. -/
theorem exists_zsmul_fundamentalClass_sphere
    (o : (onFinsupp (𝕜 := ℝ)
      (simplexSphere (q + 1)).toPreAbstractSimplicialComplex).CycleOrientation (q + 1))
    (x : ((onFinsupp (𝕜 := ℝ) (simplexSphere
      (q + 1)).toPreAbstractSimplicialComplex).abstractComplex.simplicialChainComplex ℤ).homology
        (q + 1)) :
    ∃ m : ℤ, x = m • o.fundamentalClass := by
  have hu := (onFinsuppCycleOrientationEquivOfLinearOrder (simplexSphere (q + 1))
    (q + 1) o).2.1 (simplexSphere.facet (q + 1) 0)
  have huu : ∀ u : ℤ, IsUnit u → u * u = 1 := fun u hu => by
    rcases Int.isUnit_iff.1 hu with rfl | rfl <;> norm_num
  have hinv : (HomologicalComplex.homologyMap (chainIsoOfEquiv
      (onFinsuppVertexEquiv (simplexSphere (q + 1)))
      (mem_iff_map_onFinsuppVertexEquiv_mem (simplexSphere (q + 1))) ℤ).hom (q + 1)).hom
      ((HomologicalComplex.homologyMap (chainIsoOfEquiv
        (onFinsuppVertexEquiv (simplexSphere (q + 1)))
        (mem_iff_map_onFinsuppVertexEquiv_mem (simplexSphere (q + 1))) ℤ).inv (q + 1)).hom x) =
      x := by
    have h : HomologicalComplex.homologyMap (chainIsoOfEquiv
        (onFinsuppVertexEquiv (simplexSphere (q + 1)))
        (mem_iff_map_onFinsuppVertexEquiv_mem (simplexSphere (q + 1))) ℤ).inv (q + 1) ≫
        HomologicalComplex.homologyMap (chainIsoOfEquiv
          (onFinsuppVertexEquiv (simplexSphere (q + 1)))
          (mem_iff_map_onFinsuppVertexEquiv_mem (simplexSphere (q + 1))) ℤ).hom (q + 1) =
        𝟙 _ := by
      rw [← HomologicalComplex.homologyMap_comp, Iso.inv_hom_id,
        HomologicalComplex.homologyMap_id]
    exact congrArg (fun f => f.hom x) h
  obtain ⟨m, hm⟩ := simplexSphere.exists_zsmul_cycleClass q ((HomologicalComplex.homologyMap
    (chainIsoOfEquiv (onFinsuppVertexEquiv (simplexSphere (q + 1)))
      (mem_iff_map_onFinsuppVertexEquiv_mem (simplexSphere (q + 1))) ℤ).inv (q + 1)).hom x)
  refine ⟨m * (onFinsuppCycleOrientationEquivOfLinearOrder (simplexSphere (q + 1))
    (q + 1) o).1 (simplexSphere.facet (q + 1) 0), ?_⟩
  rw [fundamentalClass_sphere, smul_smul, mul_assoc, huu _ hu, mul_one, ← map_zsmul, ← hm, hinv]

/-- An integer multiple of the fundamental class of an orientation of the boundary of the
standard `(q + 2)`-simplex vanishes only for the multiple `0`. -/
theorem zsmul_fundamentalClass_sphere_eq_zero_iff
    (o : (onFinsupp (𝕜 := ℝ)
      (simplexSphere (q + 1)).toPreAbstractSimplicialComplex).CycleOrientation (q + 1))
    (m : ℤ) : m • o.fundamentalClass = 0 ↔ m = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, zero_smul]⟩
  have hu := (onFinsuppCycleOrientationEquivOfLinearOrder (simplexSphere (q + 1))
    (q + 1) o).2.1 (simplexSphere.facet (q + 1) 0)
  rw [fundamentalClass_sphere, smul_smul, ← map_zsmul] at h
  have hinj : Function.Injective (HomologicalComplex.homologyMap (chainIsoOfEquiv
      (onFinsuppVertexEquiv (simplexSphere (q + 1)))
      (mem_iff_map_onFinsuppVertexEquiv_mem (simplexSphere (q + 1))) ℤ).hom (q + 1)).hom := by
    have h : HomologicalComplex.homologyMap (chainIsoOfEquiv
        (onFinsuppVertexEquiv (simplexSphere (q + 1)))
        (mem_iff_map_onFinsuppVertexEquiv_mem (simplexSphere (q + 1))) ℤ).hom (q + 1) ≫
        HomologicalComplex.homologyMap (chainIsoOfEquiv
          (onFinsuppVertexEquiv (simplexSphere (q + 1)))
          (mem_iff_map_onFinsuppVertexEquiv_mem (simplexSphere (q + 1))) ℤ).inv (q + 1) =
        𝟙 _ := by
      rw [← HomologicalComplex.homologyMap_comp, Iso.hom_inv_id,
        HomologicalComplex.homologyMap_id]
    exact Function.LeftInverse.injective fun y => congrArg (fun f => f.hom y) h
  have h0 := (simplexSphere.zsmul_cycleClass_eq_zero_iff q _).1
    (hinj (h.trans (map_zero _).symm))
  exact (mul_eq_zero.1 h0).resolve_right hu.ne_zero

/-- Every class of the simplicial homology in degree `q + 1` of the boundary of the standard
`(q + 2)`-simplex is a multiple of the fundamental class of an orientation by exactly one
integer. -/
theorem existsUnique_zsmul_fundamentalClass_sphere
    (o : (onFinsupp (𝕜 := ℝ)
      (simplexSphere (q + 1)).toPreAbstractSimplicialComplex).CycleOrientation (q + 1))
    (x : ((onFinsupp (𝕜 := ℝ) (simplexSphere
      (q + 1)).toPreAbstractSimplicialComplex).abstractComplex.simplicialChainComplex ℤ).homology
        (q + 1)) :
    ∃! m : ℤ, x = m • o.fundamentalClass := by
  obtain ⟨m, hm⟩ := exists_zsmul_fundamentalClass_sphere q o x
  refine ⟨m, hm, fun m' hm' => ?_⟩
  have hm'' : x = m' • o.fundamentalClass := hm'
  have h0 : (m' - m) • o.fundamentalClass = 0 := by
    rw [sub_zsmul, ← hm, ← hm'', add_neg_cancel]
  exact sub_eq_zero.1 ((zsmul_fundamentalClass_sphere_eq_zero_iff q o _).1 h0)

/-- The standard realisation of the full `(n + 1)`-simplex has no orientation in dimension
`n + 1`, for any order of its vertices: the boundary of its only `(n + 1)`-simplex is not
zero. -/
theorem isEmpty_cycleOrientation_simplex (n : ℕ)
    [LinearOrder (onFinsupp (𝕜 := ℝ) (⊤ : AbstractSimplicialComplex
      (Fin (n + 2))).toPreAbstractSimplicialComplex).vertices] :
    IsEmpty ((onFinsupp (𝕜 := ℝ) (⊤ : AbstractSimplicialComplex
      (Fin (n + 2))).toPreAbstractSimplicialComplex).CycleOrientation (n + 1)) := by
  refine ⟨fun o => ?_⟩
  have hsub : Subsingleton ((⊤ : AbstractSimplicialComplex (Fin (n + 2))).Simplex (n + 1)) :=
    ⟨fun s t => Simplex.ext (((Finset.card_eq_iff_eq_univ _).1
      (by rw [s.card_eq, Fintype.card_fin])).trans ((Finset.card_eq_iff_eq_univ _).1
        (by rw [t.card_eq, Fintype.card_fin])).symm)⟩
  let c := onFinsuppCycleOrientationEquivOfLinearOrder
    (⊤ : AbstractSimplicialComplex (Fin (n + 2))) (n + 1) o
  have hc : c.1 = 0 := eq_zero_of_d_eq_zero_of_subsingleton c.1 c.2.2
  let top : (⊤ : AbstractSimplicialComplex (Fin (n + 2))).Simplex (n + 1) :=
    ⟨Finset.univ, Finset.univ_nonempty, by rw [Finset.card_univ, Fintype.card_fin]⟩
  have hu := c.2.1 top
  rw [hc] at hu
  exact not_isUnit_zero hu

end AnyOrder

section IndexOrder

attribute [local instance] onFinsuppVertexOrder

/-- The orientation of the boundary of the standard `(n + 1)`-simplex, with its vertices ordered
by their indices, in which the `n`-simplex opposite to the vertex `k` has the sign
`(-1) ^ k`. -/
noncomputable def sphereOrientation (n : ℕ) :
    (onFinsupp (𝕜 := ℝ) (simplexSphere n).toPreAbstractSimplicialComplex).CycleOrientation n :=
  (onFinsuppCycleOrientationEquiv (simplexSphere n) n).symm
    ⟨simplexSphere.cycle n, simplexSphere.isUnit_cycle_apply n, simplexSphere.d_cycle n⟩

/-- In the standard orientation of the boundary of the `(n + 1)`-simplex, the simplex opposite
to the vertex `k` has the sign `(-1) ^ k`. -/
theorem sphereOrientation_sign (n : ℕ) (k : Fin (n + 2)) :
    ((sphereOrientation n).sign
      (onFinsuppSimplexEquiv (simplexSphere n) n (simplexSphere.facet n k)) : ℤ) =
      (-1) ^ (k : ℕ) := by
  rw [← onFinsuppCycleOrientationEquiv_apply, sphereOrientation, Equiv.apply_symm_apply]
  exact simplexSphere.cycle_apply_facet n k

/-- In the standard orientation of the boundary of the `(n + 1)`-simplex, an `n`-simplex which
does not contain the vertex with index `k` has the sign `(-1) ^ k`. -/
theorem sphereOrientation_sign_of_notMem (n : ℕ)
    (s : (onFinsupp (𝕜 := ℝ)
      (simplexSphere n).toPreAbstractSimplicialComplex).abstractComplex.Simplex n)
    (k : Fin (n + 2)) (hk : ∀ v ∈ s.vertices, (v : Fin (n + 2) →₀ ℝ) ≠ Finsupp.single k 1) :
    ((sphereOrientation n).sign s : ℤ) = (-1) ^ (k : ℕ) := by
  obtain ⟨t, rfl⟩ := (onFinsuppSimplexEquiv (simplexSphere n) n).surjective s
  obtain ⟨j, rfl⟩ := (simplexSphere.facet_bijective n).2 t
  by_cases hjk : j = k
  · subst hjk
    exact sphereOrientation_sign n j
  · exfalso
    refine hk (onFinsuppVertex (simplexSphere n) k) ?_ rfl
    change onFinsuppVertexOrderIso (simplexSphere n) k ∈
      (Simplex.orderIsoEquiv (onFinsuppVertexOrderIso (simplexSphere n))
        (mem_iff_map_onFinsuppVertexOrderIso_mem (simplexSphere n)) n
          (simplexSphere.facet n j)).vertices
    rw [Simplex.vertices_orderIsoEquiv]
    refine Finset.mem_map_of_mem _ ?_
    change k ∈ ({j}ᶜ : Finset (Fin (n + 2)))
    rw [Finset.mem_compl, Finset.mem_singleton]
    exact fun h => hjk h.symm

end IndexOrder

end Geometry.SimplicialComplex
