import Canon.Other.Proofs.Lemmas.Manifold.PL.Arrangement
import Canon.Other.Proofs.Lemmas.Manifold.Simplex.Derivative
import Canon.Other.Proofs.Lemmas.Manifold.Triangulation.BarycentricCells
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedExterior.Realization
import Canon.Other.Proofs.Manifold.Torsion.Subdivision

/-!
# Smooth subdivisions of smooth triangulations

A subdivision of the complex of a smooth triangulation on the unit vectors is again a smooth
triangulation, its barycentric cells subdivide the cells of the triangulation, and the hulls of
finitely many finite sets of points can be made full subcomplexes, with simplices of small mesh.

## Main results

* `Canon.SmoothTriangulation.exists_ofSubdivision`
* `Canon.SmoothTriangulation.exists_fine_smooth_subdivision`
* `Canon.SmoothTriangulation.exists_smooth_subdivision`
-/

noncomputable section

open Set Metric Topology
open scoped Manifold

namespace Canon

section Numbering

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The space of a finite complex is the realisation of an abstract complex on numbered vertices,
by the linear map of the unit vectors to the vertices. -/
theorem exists_realization_homeomorph {K : Geometry.SimplicialComplex ℝ E} (hK : K.faces.Finite) :
    ∃ (N : ℕ) (C : AbstractSimplicialComplex (Fin N)) (ι : Fin N ↪ E)
      (e : geometricRealization C ≃ₜ K.space),
      (∀ s, s ∈ C.faces ↔ s.map ι ∈ K.faces) ∧
        ∀ x, (e x : E) = ∑ i, (x : Fin N → ℝ) i • ι i := by
  classical
  let V : Finset E := hK.toFinset.biUnion id
  let ι : Fin V.card ↪ E := V.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have hι : ∀ v, v ∈ V ↔ ∃ i, ι i = v := fun v ↦
    ⟨fun hv ↦ ⟨V.equivFin ⟨v, hv⟩, by simp [ι]⟩, by rintro ⟨i, rfl⟩; exact (V.equivFin.symm i).2⟩
  let C : AbstractSimplicialComplex (Fin V.card) :=
    { faces := {s | s.map ι ∈ K.faces}
      isRelLowerSet_faces := fun {s} hs ↦
        ⟨Finset.map_nonempty.1 (K.nonempty_of_mem_faces hs), fun r hrs hr ↦
          K.down_closed hs (Finset.map_subset_map.2 hrs) (hr.map)⟩
      singleton_mem := fun i ↦ by
        obtain ⟨t, ht, hit⟩ := Finset.mem_biUnion.1 ((hι (ι i)).2 ⟨i, rfl⟩)
        exact K.down_closed (hK.mem_toFinset.1 ht)
          (by simpa using (hit : ι i ∈ t)) ((Finset.singleton_nonempty i).map) }
  let F : (Fin V.card → ℝ) → E := fun x ↦ ∑ i, x i • ι i
  let w : (Fin V.card → ℝ) → E → ℝ := fun x v ↦ ∑ i with ι i = v, x i
  have hw : ∀ x i, w x (ι i) = x i := fun x i ↦ by
    simp only [w, ι.injective.eq_iff]
    rw [Finset.sum_filter]
    simp
  have hpt : ∀ {s : Finset (Fin V.card)} {x}, x ∈ closedSimplex s →
      (∀ v ∈ s.map ι, 0 ≤ w x v) ∧ ∑ v ∈ s.map ι, w x v = 1 ∧ ∑ v ∈ s.map ι, w x v • v = F x := by
    intro s x hx
    refine ⟨fun v hv ↦ ?_, ?_, ?_⟩
    · obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hv
      rw [hw]
      exact hx.1.1 i
    · simp only [Finset.sum_map, hw]
      exact (Finset.sum_subset (Finset.subset_univ s) fun i _ hi ↦ hx.2 i hi).trans hx.1.2
    · simp only [Finset.sum_map, hw]
      exact Finset.sum_subset (Finset.subset_univ s) fun i _ hi ↦ by simp [hx.2 i hi]
  have hbary : ∀ x ∈ geometricRealization C, ∀ i, bary K (ι i) (F x) = x i := by
    intro x hx i
    obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 hx
    obtain ⟨h0, h1, h2⟩ := hpt hxs
    rw [← h2, bary_eq (t := s.map ι) hs h0 h1]
    split_ifs with hi
    · exact hw x i
    · exact (hxs.2 i fun h ↦ hi (Finset.mem_map_of_mem ι h)).symm
  have hmaps : MapsTo F (geometricRealization C) K.space := fun x hx ↦ by
    obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 hx
    obtain ⟨h0, h1, h2⟩ := hpt hxs
    exact K.convexHull_subset_space hs (Finset.mem_convexHull'.2 ⟨w x, h0, h1, h2⟩)
  have hback : ∀ y ∈ K.space, ∃ x ∈ geometricRealization C, F x = y := by
    intro y hy
    obtain ⟨t, ht, hyt⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hy
    obtain ⟨h0, h1, h2, h3⟩ := bary_spec ht hyt
    let s : Finset (Fin V.card) := {i | ι i ∈ t}
    have hst : s.map ι = t := by
      ext v
      simp only [Finset.mem_map, s, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨by rintro ⟨i, hi, rfl⟩; exact hi, fun hv ↦ ?_⟩
      obtain ⟨i, rfl⟩ := (hι v).1 (Finset.mem_biUnion.2 ⟨t, hK.mem_toFinset.2 ht, hv⟩)
      exact ⟨i, hv, rfl⟩
    have hzero : ∀ i ∉ s, bary K (ι i) y = 0 := fun i hi ↦
      h1 _ fun h ↦ hi (by simp [s, h])
    refine ⟨fun i ↦ bary K (ι i) y, mem_iUnion₂.2 ⟨s, show s.map ι ∈ K.faces from hst ▸ ht,
      ⟨⟨fun i ↦ h0 _, ?_⟩, hzero⟩⟩, ?_⟩
    · rw [← Finset.sum_subset (Finset.subset_univ s) fun i _ hi ↦ hzero i hi]
      rw [← hst, Finset.sum_map] at h2
      exact h2
    · show ∑ i, bary K (ι i) y • ι i = y
      rw [← Finset.sum_subset (Finset.subset_univ s) fun i _ hi ↦ by rw [hzero i hi, zero_smul]]
      rw [← hst, Finset.sum_map] at h3
      exact h3
  have hcpt : CompactSpace (geometricRealization C) :=
    isCompact_iff_compactSpace.1 ((Set.toFinite C.faces).isCompact_biUnion fun s _ ↦
      (isCompact_stdSimplex ℝ _).of_isClosed_subset (isClosed_closedSimplex s) fun x hx ↦ hx.1)
  let G : geometricRealization C → K.space := fun x ↦ ⟨F x, hmaps x.2⟩
  have hG : Continuous G := Continuous.subtype_mk (by fun_prop) _
  have hbij : Function.Bijective G := by
    refine ⟨fun x y hxy ↦ Subtype.ext (funext fun i ↦ ?_), fun p ↦ ?_⟩
    · rw [← hbary x x.2 i, ← hbary y y.2 i, show F x = F y from congrArg Subtype.val hxy]
    · obtain ⟨x, hx, hxp⟩ := hback p p.2
      exact ⟨⟨x, hx⟩, Subtype.ext hxp⟩
  exact ⟨V.card, C, ι, Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective G hbij) hG,
    fun _ ↦ Iff.rfl, fun _ ↦ rfl⟩

end Numbering

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) 1 M] (T : SmoothTriangulation n M)

namespace SmoothTriangulation

/-- A triangulation whose simplices are mapped affinely into those of a smooth triangulation,
injectively on the vectors parallel to them, is smooth. -/
theorem exists_smooth_of_linear {N : ℕ} (C : AbstractSimplicialComplex (Fin N))
    (e : geometricRealization C ≃ₜ M) (p : Fin N → Fin T.numVertices → ℝ)
    (hface : ∀ s ∈ C.faces, ∃ t ∈ T.complex.faces, ∀ i ∈ s, p i ∈ closedSimplex t)
    (hh : ∀ x : geometricRealization C, ∃ y : geometricRealization T.complex,
      (y : Fin T.numVertices → ℝ) = ∑ i, (x : Fin N → ℝ) i • p i ∧ e x = T.homeo y)
    (hind : ∀ s ∈ C.faces, ∀ w : Fin N → ℝ, ∑ i, w i = 0 → (∀ i ∉ s, w i = 0) →
      ∑ i, w i • p i = 0 → w = 0) :
    ∃ T' : SmoothTriangulation n M, T'.toTriangulation = ⟨N, C, e⟩ := by
  let F : (Fin N → ℝ) →L[ℝ] (Fin T.numVertices → ℝ) :=
    ∑ i, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) i).smulRight (p i)
  have hF : ∀ x, F x = ∑ i, x i • p i := fun x => by simp [F]
  have hFmaps : ∀ s ∈ C.faces, ∀ t : Finset (Fin T.numVertices),
      (∀ i ∈ s, p i ∈ closedSimplex t) → MapsTo F (closedSimplex s) (closedSimplex t) := by
    intro s _ t hst x hx
    rw [hF, ← Finset.sum_subset (Finset.subset_univ s) fun i _ hi => by simp [hx.2 i hi]]
    refine (convexHull_map_unitVertex t ▸ convex_convexHull ℝ _).sum_mem
      (fun i _ => hx.1.1 i) ?_ hst
    exact (Finset.sum_subset (Finset.subset_univ s) fun i _ hi => hx.2 i hi).trans hx.1.2
  let T₀ : Triangulation M := ⟨N, C, e⟩
  have hext : ∀ [Nonempty M], ∀ s ∈ C.faces,
      EqOn T₀.extend (T.extend ∘ F) (closedSimplex s) := by
    intro _ s hs x hx
    have hxC : x ∈ geometricRealization C := mem_iUnion₂.2 ⟨s, hs, hx⟩
    obtain ⟨y, hy, hxy⟩ := hh ⟨x, hxC⟩
    show T₀.extend x = T.extend (F x)
    rw [hF, ← hy, T.extend_apply y, ← hxy]
    exact T₀.extend_apply ⟨x, hxC⟩
  refine ⟨⟨T₀, fun {_} s hs => ?_, fun {_} s hs x hx w hw0 hws hzero => ?_⟩, rfl⟩
  · obtain ⟨t, ht, hst⟩ := hface s hs
    exact ((T.contMDiffOn t ht).comp (F.contMDiff.contMDiffOn) (hFmaps s hs t hst)).congr
      (hext s hs)
  · obtain ⟨t, ht, hst⟩ := hface s hs
    have hmaps := hFmaps s hs t hst
    have hd := ((T.contMDiffOn t ht).mdifferentiableOn one_ne_zero (F x) (hmaps hx))
    have hcomp : HasMFDerivWithinAt 𝓘(ℝ, Fin N → ℝ) (𝓡 n) T₀.extend (closedSimplex s) x
        ((mfderivWithin 𝓘(ℝ, Fin T.numVertices → ℝ) (𝓡 n) T.extend (closedSimplex t) (F x)).comp
          F) :=
      (hd.hasMFDerivWithinAt.comp x F.hasMFDerivWithinAt hmaps).congr_of_eventuallyEq
        (eventually_nhdsWithin_of_forall (hext s hs)) (hext s hs hx)
    have hFw : mfderivWithin 𝓘(ℝ, Fin T.numVertices → ℝ) (𝓡 n) T.extend (closedSimplex t) (F x)
        (F w) = 0 := by
      have h1 := hcomp.2
      have h2 := hcomp.mdifferentiableWithinAt.hasMFDerivWithinAt.2
      simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq,
        modelWithCornersSelf_coe, range_id, inter_univ] at h1 h2
      have := hasFDerivWithinAt_closedSimplex_unique hx h2 h1 hw0 hws
      exact this.symm.trans hzero
    have hFws : ∀ v, F w v = ∑ i ∈ s, w i * p i v := fun v => by
      rw [hF, Finset.sum_apply]
      exact (Finset.sum_subset (Finset.subset_univ s) fun i _ hi => by simp [hws i hi]).symm
    have hsum : ∑ i ∈ s, w i = 0 :=
      (Finset.sum_subset (Finset.subset_univ s) fun i _ hi => hws i hi).trans hw0
    have hzero' : F w = 0 := T.injective_mfderivWithin t ht (F x) (hmaps hx) (F w)
      (by simp only [hFws]
          rw [Finset.sum_comm]
          simp only [← Finset.mul_sum]
          rw [Finset.sum_congr rfl fun i hi => by rw [(hst i hi).1.2, mul_one], hsum])
      (fun v hv => by
        rw [hFws]
        exact Finset.sum_eq_zero fun i hi => by rw [(hst i hi).2 v hv, mul_zero])
      hFw
    exact hind s hs w hw0 hws ((hF w).symm.trans hzero')

/-- A subdivision of the complex of a smooth triangulation is a smooth triangulation. -/
theorem exists_ofSubdivision {K : Geometry.SimplicialComplex ℝ (Fin T.numVertices → ℝ)}
    (hK : K.faces.Finite) (hsub : IsSubdivision K T.geometricComplex) :
    ∃ (T' : SmoothTriangulation n M) (ι : Fin T'.numVertices ↪ (Fin T.numVertices → ℝ)),
      (∀ s, s ∈ T'.complex.faces ↔ s.map ι ∈ K.faces) ∧
        ∀ x : geometricRealization T'.complex, ∃ y : geometricRealization T.complex,
          (y : Fin T.numVertices → ℝ) = ∑ i, (x : Fin T'.numVertices → ℝ) i • ι i ∧
            T'.homeo x = T.homeo y := by
  classical
  obtain ⟨N, C, ι, e, hC, he⟩ := exists_realization_homeomorph hK
  let h : K.space ≃ₜ M := (Homeomorph.setCongr hsub.space_eq).trans T.spaceHomeo
  have hh : ∀ (x : geometricRealization C), ∃ y : geometricRealization T.complex,
      (y : Fin T.numVertices → ℝ) = ∑ i, (x : Fin N → ℝ) i • ι i ∧
        (e.trans h) x = T.homeo y := fun x =>
    ⟨⟨e x, T.space_geometricComplex ▸ hsub.space_eq ▸ (e x).2⟩, he x, rfl⟩
  -- a simplex of the subdivision lies in one of the triangulation
  have hface : ∀ s ∈ C.faces, ∃ t ∈ T.complex.faces, ∀ i ∈ s, ι i ∈ closedSimplex t := by
    intro s hs
    obtain ⟨_, ⟨t, ht, rfl⟩, hst⟩ := hsub.exists_face _ ((hC s).1 hs)
    rw [convexHull_map_unitVertex] at hst
    exact ⟨t, ht, fun i hi => hst (Finset.mem_coe.2 (Finset.mem_map_of_mem ι hi))⟩
  have hind : ∀ s ∈ C.faces, ∀ w : Fin N → ℝ, ∑ i, w i = 0 → (∀ i ∉ s, w i = 0) →
      ∑ i, w i • ι i = 0 → w = 0 := fun s hs w hw0 hws hzero => by
    have hsum : ∑ i ∈ s, w i = 0 :=
      (Finset.sum_subset (Finset.subset_univ s) fun i _ hi => hws i hi).trans hw0
    have hind := weights_unique (K.indep ((hC s).1 hs))
      (w := fun v => ∑ i with ι i = v, w i) (w' := fun _ => 0) ?_ ?_
    · funext i
      by_cases hi : i ∈ s
      · simpa [ι.injective.eq_iff, Finset.sum_filter] using hind (ι i) (Finset.mem_map_of_mem ι hi)
      · exact hws i hi
    · simp [Finset.sum_map, ι.injective.eq_iff, Finset.sum_filter]
      exact hsum
    · simp only [Finset.sum_map, ι.injective.eq_iff, zero_smul, Finset.sum_const_zero]
      rw [← hzero, ← Finset.sum_subset (Finset.subset_univ s) fun i _ hi => by simp [hws i hi]]
      exact Finset.sum_congr rfl fun i _ => by simp [Finset.sum_filter]
  obtain ⟨⟨T₁, hc, hd⟩, hT'⟩ := T.exists_smooth_of_linear C (e.trans h) ι hface hh hind
  obtain rfl : T₁ = ⟨N, C, e.trans h⟩ := hT'
  exact ⟨⟨⟨N, C, e.trans h⟩, hc, hd⟩, ι, hC, hh⟩

/-- The point of a smooth triangulation with given weights on the unit vectors lies in the open
simplex of its support. -/
theorem openFace_map_unitVertex (t : Finset (Fin T.numVertices)) :
    openFace (t.map unitVertex) = openSimplex t := by
  classical
  ext x
  constructor
  · intro hx
    refine ⟨convexHull_map_unitVertex t ▸ openFace_subset_convexHull _ hx, fun v hv => ?_⟩
    obtain ⟨w, hw, -, rfl⟩ := hx
    rw [Finset.sum_map, Finset.sum_apply, Finset.sum_eq_single v]
    · simpa [unitVertex_apply] using hw _ (Finset.mem_map_of_mem unitVertex hv)
    · exact fun u _ hu => by simp [unitVertex_apply, Ne.symm hu]
    · exact fun h => (h hv).elim
  · rintro ⟨hx, hpos⟩
    refine ⟨fun y => ∑ v with unitVertex v = y, x v, fun y hy => ?_, ?_, ?_⟩
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_map.1 hy
      simpa [unitVertex.injective.eq_iff, Finset.sum_filter] using hpos v hv
    · simp only [Finset.sum_map, unitVertex.injective.eq_iff, Finset.sum_filter,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
      exact (Finset.sum_subset (Finset.subset_univ t) fun v _ hv => hx.2 v hv).trans hx.1.2
    · funext u
      simp only [Finset.sum_map, unitVertex.injective.eq_iff, Finset.sum_filter,
        Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_apply, Pi.smul_apply,
        unitVertex_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
      split_ifs with hu
      · rfl
      · exact (hx.2 u hu).symm

variable [T2Space M] [CT : CWComplex (univ : Set M)]

/-- A cell structure of open simplices each inside an open simplex of a triangulation is a
subdivision of the cells of that triangulation. -/
theorem exists_cellularSubdivision (hT : T.IsCellStructure)
    (T' : SmoothTriangulation n M)
    (h : ∀ s ∈ T'.complex.faces, ∃ t ∈ T.complex.faces,
      T'.openSimplexImage s ⊆ T.openSimplexImage t) :
    ∃ X' : CellularSubdivision M, letI := X'.cw; T'.IsBarycentricCellStructure := by
  obtain ⟨cw, hfin, hcw⟩ := T'.exists_isBarycentricCellStructure
  obtain ⟨cellT, hcellT⟩ := hT
  obtain ⟨⟨cell', hcell'⟩, -⟩ := id hcw
  refine ⟨@CellularSubdivision.mk M _ CT cw
    (RelCWComplex.finite_cells_of_finite (C := (univ : Set M))) fun k b => ?_, hcw⟩
  obtain ⟨t, ht, hst⟩ := h _ (cell' ⟨k, b⟩).2
  have ha := (hcellT (cellT.symm ⟨t, ht⟩)).2
  rw [Equiv.apply_symm_apply] at ha
  exact ⟨cellT.symm ⟨t, ht⟩, ((hcell' ⟨k, b⟩).2.subset.trans hst).trans ha.superset⟩

/-- A smooth triangulation has a smooth subdivision in which the hulls of given finite sets of
points span full subcomplexes, whose simplices are small, and whose barycentric cells subdivide
the cells of the triangulation. -/
theorem exists_fine_smooth_subdivision (hT : T.IsCellStructure)
    (S : Finset (Finset (Fin T.numVertices → ℝ))) {ε : ℝ} (hε : 0 < ε) :
    ∃ (T' : SmoothTriangulation n M) (X' : CellularSubdivision M)
      (p : Fin T'.numVertices → Fin T.numVertices → ℝ),
      (letI := X'.cw; T'.IsBarycentricCellStructure) ∧
      (∀ x : geometricRealization T'.complex, ∃ y : geometricRealization T.complex,
        (y : Fin T.numVertices → ℝ) = ∑ v, (x : Fin T'.numVertices → ℝ) v • p v ∧
          T'.homeo x = T.homeo y) ∧
      (∀ s ∈ T'.complex.faces, ∀ v ∈ s, ∀ w ∈ s, dist (p v) (p w) ≤ ε) ∧
      ∀ S' ⊆ S, ∃ Q : Finset (Fin T'.numVertices),
        T'.simplex Q = T.homeo '' (Subtype.val ⁻¹' ⋃ e ∈ S', convexHull ℝ (e : Set _)) := by
  classical
  obtain ⟨Φ, hΦ⟩ := exists_dist_le_of_isSignFace
    (isBounded_space T.finite_faces_geometricComplex) (half_pos hε)
  obtain ⟨K, hK, hsub, hsign, hfull⟩ := exists_subdivision T.finite_faces_geometricComplex Φ
    (S := (S : Set (Finset (Fin T.numVertices → ℝ)))) S.finite_toSet
  obtain ⟨T', ι, hι, hh⟩ := T.exists_ofSubdivision hK hsub
  have hopen : ∀ s ∈ T'.complex.faces, ∀ x : geometricRealization T'.complex,
      (x : Fin T'.numVertices → ℝ) ∈ openSimplex s →
        ∑ i, (x : Fin T'.numVertices → ℝ) i • ι i ∈ openFace (s.map ι) := by
    intro s hs x hx
    refine ⟨fun v => ∑ i with ι i = v, x.1 i, fun v hv => ?_, ?_, ?_⟩
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hv
      simpa [ι.injective.eq_iff, Finset.sum_filter] using hx.2 i hi
    · simp only [Finset.sum_map, ι.injective.eq_iff, Finset.sum_filter, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
      exact (Finset.sum_subset (Finset.subset_univ s) fun i _ hi => hx.1.2 i hi).trans hx.1.1.2
    · simp only [Finset.sum_map, ι.injective.eq_iff, Finset.sum_filter, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
      exact Finset.sum_subset (Finset.subset_univ s) fun i _ hi => by simp [hx.1.2 i hi]
  obtain ⟨X', hcw⟩ := T.exists_cellularSubdivision hT T' fun s hs => by
    obtain ⟨_, ⟨t, ht, rfl⟩, hst⟩ := hsub.exists_openFace_subset ((hι _).1 hs)
    rw [T.openFace_map_unitVertex] at hst
    refine ⟨t, ht, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hxy⟩ := hh x
    exact ⟨y, mem_preimage.2 (hst (hy ▸ hopen _ hs x hx)), hxy.symm⟩
  have hsmall : ∀ s ∈ T'.complex.faces, ∀ v ∈ s, ∀ w ∈ s, dist (ι v) (ι w) ≤ ε := by
    intro s hs v hv w hw
    have hne := (T'.complex.isRelLowerSet_faces hs).1
    have hb := simplexBarycentre_mem_openSimplex hne
    have hbK : simplexBarycentre s ∈ geometricRealization T'.complex :=
      mem_iUnion₂.2 ⟨s, hs, hb.1⟩
    set c : Fin T.numVertices → ℝ := ∑ i, simplexBarycentre s i • ι i
    have hc : c ∈ openFace (s.map ι) := hopen s hs ⟨_, hbK⟩ hb
    have hcK : c ∈ T.geometricComplex.space := hsub.space_eq ▸
      K.convexHull_subset_space ((hι s).1 hs) (openFace_subset_convexHull _ hc)
    have key : ∀ y ∈ openFace (s.map ι), dist y c ≤ ε / 2 := fun y hy => hΦ c hcK y fun φ =>
      Or.inr (hsign _ ((hι s).1 hs) φ.1 φ.2 y hy c hc)
    have hvert : ∀ u ∈ s, dist (ι u) c ≤ ε / 2 := fun u hu => by
      have hmem : ∀ᶠ θ in 𝓝[>] (0 : ℝ), (1 - θ) • ι u + θ • c ∈ openFace (s.map ι) := by
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with θ hθ hθ'
        obtain ⟨a, ha, ha₁, hac⟩ := hc
        refine ⟨fun y => (1 - θ) * (if y = ι u then 1 else 0) + θ * a y, fun y hy => ?_, ?_, ?_⟩
        · refine add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 (le_of_lt hθ')) ?_)
            (mul_pos hθ (ha y hy))
          split_ifs <;> norm_num
        · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ha₁,
            Finset.sum_ite_eq', if_pos (Finset.mem_map_of_mem ι hu)]
          ring
        · simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, ite_smul,
            one_smul, zero_smul, Finset.sum_ite_eq', if_pos (Finset.mem_map_of_mem ι hu), hac]
      refine le_of_tendsto (x := 𝓝[>] (0 : ℝ))
        (f := fun θ : ℝ => dist ((1 - θ) • ι u + θ • c) c) ?_ (hmem.mono fun θ hθ => key _ hθ)
      have : Continuous fun θ : ℝ => dist ((1 - θ) • ι u + θ • c) c := by fun_prop
      simpa using (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    linarith [dist_triangle_right (ι v) (ι w) c, hvert v hv, hvert w hw]
  refine ⟨T', X', ι, hcw, hh, hsmall, fun S' hS' => ?_⟩
  let U : Set (Fin T.numVertices → ℝ) := ⋃ e ∈ S', convexHull ℝ (e : Set _)
  have hfull' : ∀ s ∈ K.faces, ((s : Set _) ⊆ U ∨ (openFace s ∩ U).Nonempty) →
      convexHull ℝ (s : Set _) ⊆ U := by
    intro s hs h
    simpa [U] using hfull (S' : Set _) (Finset.coe_subset.2 hS') s hs (by simpa [U] using h)
  refine ⟨Finset.univ.filter fun i => ι i ∈ U, ?_⟩
  have key : ∀ x : geometricRealization T'.complex,
      (x : Fin T'.numVertices → ℝ) ∈ closedSimplex (Finset.univ.filter fun i => ι i ∈ U) ↔
        ∑ i, (x : Fin T'.numVertices → ℝ) i • ι i ∈ U := by
    intro x
    obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 x.2
    obtain ⟨r, hrs, hrne, hxr⟩ := exists_subset_mem_openSimplex hxs
    have hr : r ∈ T'.complex.faces := (T'.complex.isRelLowerSet_faces hs).2 hrs hrne
    have hxo := hopen r hr x hxr
    constructor
    · intro hx
      refine hfull' _ ((hι r).1 hr) (Or.inl fun v hv => ?_) (openFace_subset_convexHull _ hxo)
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hv)
      by_contra hU
      exact (hxr.2 i hi).ne' (hx.2 i (by simp [hU]))
    · intro hx
      refine ⟨hxr.1.1, fun i hi => hxr.1.2 i fun hir => hi (Finset.mem_filter.2
        ⟨Finset.mem_univ _, hfull' _ ((hι r).1 hr) (Or.inr ⟨_, hxo, hx⟩)
          (subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_map_of_mem ι hir)))⟩)⟩
  ext m
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hxy⟩ := hh x
    exact ⟨y, mem_preimage.2 (hy ▸ (key x).1 hx), hxy.symm⟩
  · rintro ⟨y, hy, rfl⟩
    refine ⟨T'.homeo.symm (T.homeo y), ?_, T'.homeo.apply_symm_apply _⟩
    obtain ⟨y', hy', hxy⟩ := hh (T'.homeo.symm (T.homeo y))
    rw [Homeomorph.apply_symm_apply] at hxy
    rw [T.homeo.injective hxy.symm] at hy'
    exact (key _).2 (hy' ▸ hy)

/-- A smooth triangulation has a smooth subdivision in which the hulls of given finite sets of
points span full subcomplexes, and its barycentric cells subdivide the cells of the
triangulation. -/
theorem exists_smooth_subdivision (hT : T.IsCellStructure)
    (S : Finset (Finset (Fin T.numVertices → ℝ))) :
    ∃ (T' : SmoothTriangulation n M) (X' : CellularSubdivision M)
      (p : Fin T'.numVertices → Fin T.numVertices → ℝ),
      (letI := X'.cw; T'.IsBarycentricCellStructure) ∧
      (∀ x : geometricRealization T'.complex, ∃ y : geometricRealization T.complex,
        (y : Fin T.numVertices → ℝ) = ∑ v, (x : Fin T'.numVertices → ℝ) v • p v ∧
          T'.homeo x = T.homeo y) ∧
      ∀ S' ⊆ S, ∃ Q : Finset (Fin T'.numVertices),
        T'.simplex Q = T.homeo '' (Subtype.val ⁻¹' ⋃ e ∈ S', convexHull ℝ (e : Set _)) := by
  obtain ⟨T', X', p, hbar, hp, -, hS⟩ := T.exists_fine_smooth_subdivision hT S one_pos
  exact ⟨T', X', p, hbar, hp, hS⟩

end SmoothTriangulation

end Canon

end
