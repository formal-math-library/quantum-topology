/-
The walks on the boundary torus of a triangulated knot exterior.
-/
import Canon.NormalSurfaces.Knottedness.Proofs.LakeShift
import Canon.NormalSurfaces.Knottedness.Proofs.StageComplex
import Canon.Other.Proofs.Lemmas.Knot.CompanionTorus.InjectiveTorus
import Canon.Other.Proofs.Lemmas.Knot.ExteriorGroup.TorusClassBasis
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.TubeExteriorCusped
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.Straightening
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubeFillingGroup
import Canon.Other.Proofs.Lemmas.Manifold.Tube.Retraction
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedManifold.Polyhedral
import Mathlib.Algebra.Group.End

/-!
# The first homology of the boundary torus at the start

In a triangulation of the exterior of a tube about a knot, listed by its tetrahedra, the faces
without partner make the boundary torus. A closed walk there on which a face cocycle is odd
changes the sheets of the double cover of the cocycle, so it is not null on the torus, nor in the
exterior of a knotted core. The shifts along the loops of the torus are those along two
generators, so there are at most four classes of face cocycles.

## Main results

* `hasOddWalksEssential_of_not_isUnknotInSphere`
* `hasFourFaceClasses_of_isTube`
-/

open Set Topology Canon

namespace NormalSurfaces.Knottedness

open Stage

section Complex

variable {M : Type*} [TopologicalSpace M] {T : Triangulation M} {n : ℕ}
  {v : Fin n → Fin 4 → Fin T.numVertices} (h : IsStageData v)
  (hv : IsListing v T.tetraComplex)

include h hv in
/-- The boundary triangles are the faces without partner. -/
theorem isBoundaryTriangle_iff_exists_partner {F : Finset (Fin T.numVertices)} :
    T.tetraComplex.IsBoundaryTriangle F ↔ ∃ p, partner v p = none ∧ faceSet v p = F := by
  refine ⟨fun hF => ?_, fun ⟨p, hp, e⟩ => e ▸ (h.isBoundaryTriangle_faceSet_iff hv p).2 hp⟩
  obtain ⟨s, hs⟩ := TetraComplex.tetsAt_nonempty hF.1
  obtain ⟨p, -, rfl⟩ := h.exists_faceSet_eq hv hs (TetraComplex.card_of_mem_triangles hF.1)
  exact ⟨p, (h.isBoundaryTriangle_faceSet_iff hv p).1 hF, rfl⟩

include h hv in
/-- A face without partner is a face. -/
theorem faceSet_mem_faces (p : Fin n × Fin 4) (hp : partner v p = none) :
    faceSet v p ∈ T.complex.faces := by
  obtain ⟨t, ht, hsub, hcard⟩ := (TetraComplex.mem_triangles _).1
    ((isBoundaryTriangle_iff_exists_partner h hv).2 ⟨p, hp, rfl⟩).1
  exact Triangulation.mem_faces_of_subset_tet ht hsub (Finset.card_pos.1 (by omega))

include h hv in
/-- The faces without partner fill the boundary. -/
theorem space_lakeComplex (hX : IsPLManifoldSet 3 T.geometricComplex.space) :
    (lakeComplex T v).space = plBoundary 3 T.geometricComplex.space := by
  refine Subset.antisymm (fun x hx => ?_) fun x hx => ?_
  · obtain ⟨s, ⟨-, p, hp, hsp⟩, hxs⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hx
    refine Triangulation.closedSimplex_subset_plBoundary hX
      ((isBoundaryTriangle_iff_exists_partner h hv).2 ⟨p, hp, rfl⟩) ?_
    rw [← convexHull_map_unitVertex]
    exact convexHull_mono (Finset.coe_subset.2 hsp) hxs
  · obtain ⟨F, hF, hxF⟩ := Triangulation.exists_isBoundaryTriangle_of_mem_plBoundary hX hx
    obtain ⟨p, hp, rfl⟩ := (isBoundaryTriangle_iff_exists_partner h hv).1 hF
    rw [← convexHull_map_unitVertex] at hxF
    exact Geometry.SimplicialComplex.mem_space_iff.2
      ⟨_, map_faceSet_mem (faceSet_mem_faces h hv) hp, hxF⟩

variable (T v)

/-- The boundary subcomplex lies in the realization. -/
theorem space_lakeComplex_subset : (lakeComplex T v).space ⊆ T.geometricComplex.space :=
  fun _ hx => by
    obtain ⟨s, hs, hxs⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hx
    exact T.geometricComplex.convexHull_subset_space hs.1 hxs

/-- The subcomplex inside the triangulated space. -/
noncomputable def lakeInclusion : C((lakeComplex T v).space, M) :=
  (⟨T.spaceHomeo, T.spaceHomeo.continuous⟩ : C(T.geometricComplex.space, M)).comp
    ⟨inclusion (space_lakeComplex_subset T v), continuous_inclusion _⟩

open Classical in
/-- The classes at a base point of the segments between vertices of a tetrahedron. -/
noncomputable def edgeClass [PathConnectedSpace M] (y₀ : M) (a b : Fin T.numVertices) :
    (FundamentalGroup M y₀)ᵐᵒᵖ :=
  if hab : segment ℝ (unitVertex a) (unitVertex b) ⊆ T.geometricComplex.space then
    MulOpposite.op (basedLoop y₀
      ((segmentClass hab).map ⟨T.spaceHomeo, T.spaceHomeo.continuous⟩))
  else 1

variable {T v}

include hv in
/-- They multiply round each tetrahedron. -/
theorem isTetraCocycle_edgeClass [PathConnectedSpace M] (y₀ : M) :
    IsTetraCocycle v (edgeClass T y₀) := by
  intro t a b c
  let C : Set (Fin T.numVertices → ℝ) :=
    convexHull ℝ ((Finset.univ.image (v t)).map unitVertex : Set (Fin T.numVertices → ℝ))
  have hC : Convex ℝ C := convex_convexHull ℝ _
  have hCS : C ⊆ T.geometricComplex.space := by
    refine T.geometricComplex.convexHull_subset_space (T.map_mem_faces_geometricComplex.2 ?_)
    exact Triangulation.mem_faces_of_subset_tet
      (hv.tets_eq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ t)) subset_rfl
      ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩
  have hmem : ∀ i, unitVertex (v t i) ∈ C := fun i => subset_convexHull ℝ _
    (Finset.mem_coe.2 (Finset.mem_map_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
  rw [edgeClass, edgeClass, edgeClass, dif_pos ((hC.segment_subset (hmem a) (hmem b)).trans hCS),
    dif_pos ((hC.segment_subset (hmem b) (hmem c)).trans hCS),
    dif_pos ((hC.segment_subset (hmem a) (hmem c)).trans hCS), ← MulOpposite.op_mul,
    ← basedLoop_trans, ← segmentClass_trans hC hCS (hmem a) (hmem b) (hmem c)]
  congr 2
  simp only [segmentClass, ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_trans,
    ← Path.map_trans]

/-- On the segments of the boundary they are the classes of the boundary. -/
theorem edgeClass_eq [PathConnectedSpace M] (y₀ : M) {a b : Fin T.numVertices}
    (hab : segment ℝ (unitVertex a) (unitVertex b) ⊆ (lakeComplex T v).space) :
    edgeClass T y₀ a b =
      MulOpposite.op (basedLoop y₀ ((segmentClass hab).map (lakeInclusion T v))) := by
  rw [edgeClass, dif_pos (hab.trans (space_lakeComplex_subset T v)), lakeInclusion,
    Path.Homotopic.Quotient.map_comp, map_segmentClass hab (space_lakeComplex_subset T v)]

end Complex

variable {τ : SolidTorus → SphereThree} {T : Triangulation (knotExterior τ)} {n : ℕ}
  {v : Fin n → Fin 4 → Fin T.numVertices} (hτ : IsTube τ) (h : IsStageData v)
  (hv : IsListing v T.tetraComplex)

include hτ h hv

/-- The faces without partner make the boundary torus of the tube. -/
theorem exists_torusHomeomorph :
    ∃ ψ : Torus ≃ₜ (lakeComplex T v).space,
      ∀ u, lakeInclusion T v (ψ u) = hτ.exteriorTorusMap u := by
  have hM :=
    hτ.isTopologicalManifoldWithBoundary_knotExterior manifoldInterior_eq_univ_of_chartedSpace
  have hX := T.isPLManifoldSet_geometricComplex hM
  have hb : manifoldBoundary 3 (knotExterior τ) = range hτ.exteriorTorusMap :=
    hτ.manifoldBoundary_knotExterior manifoldInterior_eq_univ_of_chartedSpace
  have hmem : ∀ u, (T.spaceHomeo.symm (hτ.exteriorTorusMap u) : Fin T.numVertices → ℝ) ∈
      (lakeComplex T v).space := fun u => by
    rw [space_lakeComplex h hv hX, T.mem_plBoundary_iff hM,
      T.spaceHomeo.apply_symm_apply, hb]
    exact mem_range_self u
  let f : Torus → (lakeComplex T v).space := fun u => ⟨_, hmem u⟩
  have hf : Continuous f := (continuous_subtype_val.comp
    (T.spaceHomeo.symm.continuous.comp hτ.exteriorTorusMap.continuous)).subtype_mk _
  have hval : ∀ u, lakeInclusion T v (f u) = hτ.exteriorTorusMap u := fun u =>
    T.spaceHomeo.apply_symm_apply _
  have hbij : Function.Bijective f := by
    refine ⟨fun u u' he => ?_, fun x => ?_⟩
    · exact SolidTorus.boundaryMap_injective (hτ.isEmbedding.injective (congrArg Subtype.val
        ((hval u).symm.trans ((congrArg (lakeInclusion T v) he).trans (hval u')))))
    · have hx : lakeInclusion T v x ∈ range hτ.exteriorTorusMap :=
        hb ▸ (T.mem_plBoundary_iff hM _).1 (space_lakeComplex h hv hX ▸ x.2)
      obtain ⟨u, hu⟩ := hx
      exact ⟨u, Subtype.ext
        (show (T.spaceHomeo.symm (hτ.exteriorTorusMap u) : Fin T.numVertices → ℝ) = x.1 from
          congrArg Subtype.val (T.spaceHomeo.symm_apply_eq.2 hu))⟩
  exact ⟨hf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hbij), hval⟩

/-- **A loop of the boundary that is null in the exterior of a knot is null on the boundary.** -/
theorem eq_refl_of_map_lakeInclusion_eq_refl (hk : ¬ IsUnknotInSphere (tubeCore τ))
    {r : (lakeComplex T v).space} {q : Path.Homotopic.Quotient r r}
    (hq : q.map (lakeInclusion T v) = .refl _) : q = .refl r := by
  obtain ⟨ψ, hψ⟩ := exists_torusHomeomorph hτ h hv
  induction q using Path.Homotopic.Quotient.ind with | mk p => ?_
  have hnull : (p.map (lakeInclusion T v).continuous).Homotopic (Path.refl _) :=
    Path.Homotopic.Quotient.eq.1 hq
  have hc : (p.map (lakeInclusion T v).continuous).circleCurve.Nullhomotopic := by
    refine ⟨lakeInclusion T v r, ?_⟩
    convert homotopic_circleCurve hnull using 1
    exact ContinuousMap.ext fun z => by
      obtain ⟨t, rfl⟩ := surjective_exp_two_pi z
      simp [Path.circleCurve_exp]
  by_cases hγ : (p.map ψ.symm.continuous).circleCurve.Nullhomotopic
  · have hback := ((homotopic_refl_of_nullhomotopic_circleCurve hγ).map
      ⟨ψ, ψ.continuous⟩).pathCast (ψ.apply_symm_apply r).symm (ψ.apply_symm_apply r).symm
    refine Path.Homotopic.Quotient.eq.2 ?_
    convert hback using 1 <;> ext t <;> simp
  · refine absurd (IsTube.isUnknotInSphere_of_nullhomotopic Smoothing.handleStraightens hτ hγ _
      (fun z => ?_) hc) hk
    obtain ⟨t, rfl⟩ := surjective_exp_two_pi z
    rw [Path.circleCurve_exp, Path.circleCurve_exp]
    exact congrArg Subtype.val ((congrArg (lakeInclusion T v) (ψ.apply_symm_apply (p t))).symm.trans
      (hψ (ψ.symm (p t))))

/-- **A closed walk on the boundary on which a face cocycle is odd is not null in the exterior.** -/
theorem hasOddWalksEssential_of_not_isUnknotInSphere (hk : ¬ IsUnknotInSphere (tubeCore τ)) :
    HasOddWalksEssential v := by
  intro w hw x k hx hodd
  have hk0 : 0 < k := Nat.pos_of_ne_zero fun e => by simp [e] at hodd
  have hbd := faceSet_mem_faces h hv
  have : LocallyPathConnectedSpace SphereThree :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) SphereThree
  have : SimplyConnectedSpace SphereThree := simplyConnectedSpace_sphere (by simp)
  have := hτ.pathConnectedSpace_knotExterior
  obtain ⟨p₀, hp₀, ha₀, -⟩ := hx.2 0 hk0
  have h0 : unitVertex (x 0) ∈ (lakeComplex T v).space :=
    segment_subset_lakeComplex hbd hp₀ ha₀ ha₀ (left_mem_segment ℝ _ _)
  let y₀ := lakeInclusion T v ⟨_, h0⟩
  refine ⟨(FundamentalGroup (knotExterior τ) y₀)ᵐᵒᵖ, inferInstance, edgeClass T y₀,
    isTetraCocycle_edgeClass hv y₀, fun hone => ?_⟩
  have key : ∀ i ≤ k, ∃ (hi : unitVertex (x i) ∈ (lakeComplex T v).space)
      (q : Path.Homotopic.Quotient (⟨_, h0⟩ : (lakeComplex T v).space) ⟨_, hi⟩),
      Shifts T (x 0) (x i) q (fun w => ∑ l ∈ Finset.range i, w (x l) (x (l + 1))) ∧
        MulOpposite.op (basedLoop y₀ (q.map (lakeInclusion T v))) =
          ((List.range i).map fun l => edgeClass T y₀ (x l) (x (l + 1))).prod := by
    intro i hi
    induction i with
    | zero =>
      refine ⟨h0, .refl _, by simpa [Pi.zero_def] using Shifts.refl, ?_⟩
      have e : (Path.Homotopic.Quotient.refl (⟨_, h0⟩ : (lakeComplex T v).space)).map
          (lakeInclusion T v) = .refl y₀ := congrArg Path.Homotopic.Quotient.mk (Path.ext rfl)
      rw [e, basedLoop_refl]
      rfl
    | succ i ih =>
      obtain ⟨hi₀, q, hq, hval⟩ := ih (by omega)
      obtain ⟨p, hp, ha, hb⟩ := hx.2 i (by omega)
      have hseg := segment_subset_lakeComplex hbd hp ha hb
      refine ⟨hseg (right_mem_segment ℝ _ _), q.trans (segmentClass hseg), ?_, ?_⟩
      · simpa [Finset.sum_range_succ, Pi.add_def] using hq.trans (shifts_segmentClass hbd hp ha hb)
      · rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton,
          List.prod_singleton, ← hval, edgeClass_eq y₀ hseg, ← MulOpposite.op_mul,
          ← basedLoop_trans]
        congr 2
        induction q using Path.Homotopic.Quotient.ind with | mk a => ?_
        simp only [segmentClass, ← Path.Homotopic.Quotient.mk_map,
          ← Path.Homotopic.Quotient.mk_trans, ← Path.map_trans]
  have last : ∀ (b : Fin T.numVertices), b = x 0 →
      ∀ (hb : unitVertex b ∈ (lakeComplex T v).space)
      (q : Path.Homotopic.Quotient (⟨_, h0⟩ : (lakeComplex T v).space) ⟨_, hb⟩) σ,
      Shifts T (x 0) b q σ → σ w = 1 → basedLoop y₀ (q.map (lakeInclusion T v)) ≠ 1 := by
    rintro b rfl hb q σ hq hσ h1
    have hrefl := eq_refl_of_map_lakeInclusion_eq_refl hτ h hv hk
      (eq_refl_of_basedLoop_eq_one y₀ h1)
    have h2 := (hq.monodromy_eq_id_iff hbd ⟨p₀, hp₀, ha₀⟩ rfl hw).1
      (by rw [hrefl, (isCoveringMap_sheetMap T hw).monodromy_refl])
    exact absurd (hσ.symm.trans h2) one_ne_zero
  obtain ⟨hk', q, hq, hval⟩ := key k le_rfl
  exact last _ hx.1 hk' q _ hq hodd (MulOpposite.op_injective (hval.trans hone))

omit hτ h hv in
/-- A space homeomorphic to the torus has two classes of loops at each point that give all. -/
theorem exists_two_generators_of_homeomorph_torus {Y : Type*} [TopologicalSpace Y]
    (ψ : Torus ≃ₜ Y) (y : Y) :
    ∃ g₁ g₂ : FundamentalGroup Y y, ∀ g, ∃ p q : ℤ, g = g₁ ^ p * g₂ ^ q := by
  let θ : Torus ≃ₜ Y := (Homeomorph.mulLeft (ψ.symm y)).trans ψ
  have hθ : θ 1 = y := by simp [θ]
  let gen : ℤ → ℤ → FundamentalGroup Y y := fun p q =>
    FundamentalGroup.mapOfEq ⟨θ, θ.continuous⟩ hθ (torusBaseClass p q)
  refine ⟨gen 1 0, gen 0 1, fun g => ?_⟩
  obtain ⟨l, hl⟩ : ∃ l, FundamentalGroup.mapOfEq ⟨θ, θ.continuous⟩ hθ l = g := by
    induction g using Path.Homotopic.Quotient.ind with | mk a => ?_
    have e : θ.symm y = 1 := θ.symm_apply_eq.2 hθ.symm
    refine ⟨.mk ((a.map θ.symm.continuous).cast e.symm e.symm), ?_⟩
    rw [FundamentalGroup.mapOfEq_apply, ← Path.Homotopic.Quotient.mk_map,
      ← Path.Homotopic.Quotient.mk_cast]
    exact congrArg Path.Homotopic.Quotient.mk
      (Path.ext (funext fun t => θ.apply_symm_apply _))
  obtain ⟨p, q, rfl⟩ := exists_eq_torusBaseClass l
  refine ⟨p, q, ?_⟩
  simp only [gen, ← map_zpow, ← map_mul, torusBaseClass_zpow, torusBaseClass_mul, mul_zero,
    mul_one, add_zero, zero_add] at hl ⊢
  exact hl.symm

open Classical in
/-- **The face cocycles of the boundary torus have at most four classes.** -/
theorem hasFourFaceClasses_of_isTube : HasFourFaceClasses v := by
  obtain ⟨ψ, -⟩ := exists_torusHomeomorph hτ h hv
  have hbd := faceSet_mem_faces h hv
  have := ψ.surjective.pathConnectedSpace ψ.continuous
  obtain ⟨s, ⟨hs, p₀, hp₀, hsp⟩, -⟩ := Geometry.SimplicialComplex.mem_space_iff.1 (ψ 1).2
  obtain ⟨y, hy⟩ := T.geometricComplex.nonempty_of_mem_faces hs
  obtain ⟨a₀, ha₀, -⟩ := Finset.mem_map.1 (hsp hy)
  let x₀ : (lakeComplex T v).space :=
    ⟨_, segment_subset_lakeComplex hbd hp₀ ha₀ ha₀ (left_mem_segment ℝ _ _)⟩
  obtain ⟨g₁, g₂, hgen⟩ := exists_two_generators_of_homeomorph_torus ψ x₀
  let χ : ∀ w, IsFaceCocycle v w → FundamentalGroup _ x₀ →* Equiv.Perm (ZMod 2) :=
    fun w hw => (nonempty_sheetEquiv hbd ⟨p₀, hp₀, ha₀⟩ rfl hw).some.permCongrHom.toMonoidHom.comp
      ((isCoveringMap_sheetMap T hw).monodromyPerm x₀)
  have hχ : ∀ w hw g, χ w hw g = 1 ↔ (isCoveringMap_sheetMap T hw).monodromy g = id := by
    intro w hw g
    rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, EmbeddingLike.map_eq_one_iff,
      ← IsCoveringMap.coe_monodromyPerm, ← Equiv.Perm.coe_one, Equiv.coe_fn_injective.eq_iff]
  let bit : Equiv.Perm (ZMod 2) → ZMod 2 := fun π => if π = 1 then 0 else 1
  have hbit : Function.Injective bit := fun π π' hπ =>
    (by decide : ∀ π π' : Equiv.Perm (ZMod 2), ((π = 1) ↔ π' = 1) → π = π') π π' (by
      by_cases h₁ : π = 1 <;> by_cases h₂ : π' = 1 <;> simp_all [bit])
  refine ⟨fun w => if hw : IsFaceCocycle v w then (bit (χ w hw g₁), bit (χ w hw g₂)) else 0,
    fun w w' hw hw' hF => ?_⟩
  simp only [dif_pos hw, dif_pos hw', Prod.mk.injEq] at hF
  have hloops : ∀ g, χ w hw g = χ w' hw' g := fun g => by
    obtain ⟨p, q, rfl⟩ := hgen g
    simp only [map_mul, map_zpow, hbit hF.1, hbit hF.2]
  refine exists_add_eq_of_forall_shifts hbd w w' fun a ha x hx l σ hl => ?_
  let β := Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x₀ x)
  have conj : ∀ u (hu : IsFaceCocycle v u),
      χ u hu (FundamentalGroup.fromPath (β.trans (l.trans β.symm))) = 1 ↔ σ u = 0 := by
    intro u hu
    rw [hχ, ← hl.monodromy_eq_id_iff hbd ha hx hu]
    set cov := isCoveringMap_sheetMap T hu
    constructor <;> intro hid <;> funext e
    · have h₁ := congrFun hid (cov.monodromy β.symm e)
      simp only [cov.monodromy_trans_apply, id] at h₁
      have h₂ := congrArg (cov.monodromy β) h₁
      simpa [← cov.monodromy_trans_apply, cov.monodromy_refl] using h₂
    · simp [cov.monodromy_trans_apply, hid, ← cov.monodromy_trans_apply β β.symm,
        cov.monodromy_refl]
  have h₀ : σ w = 0 ↔ σ w' = 0 := by rw [← conj w hw, ← conj w' hw', hloops]
  exact (by decide : ∀ i j : ZMod 2, (i = 0 ↔ j = 0) → i = j) _ _ h₀

end NormalSurfaces.Knottedness
