/-
Triangulations in which a surface and the two sides of its slab are made of faces.
-/
import Canon.Bridge.Proofs.StateSum.FourManifold.Existence.Smooth.Triangulation
import Canon.Lemmas.NormalSurfaces.Haken.Hierarchy.LayerRealisation
import Canon.Manifold3.Hierarchy.Proofs.Realise.CollarStretch
import Canon.Manifold3.Hierarchy.Proofs.Realise.FaceImage

/-!
# Triangulations adapted to a slab

A compact smooth 3-manifold with a surface and a slab is read on weights of finitely many
vertices, such that the levels between zero and two and the rest are unions of tetrahedra and the
surface is a union of triangles.

## Main results

* `NormalSurfaces.Haken.exists_slabTriangulation`.
-/

noncomputable section

open Set Function Filter Topology Metric Geometry Module Canon
open scoped Manifold ContDiff

namespace NormalSurfaces.Haken

section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {S : Set M} {D : CutFrame S} {ε : ℝ}
  {m : ℕ} {K : SimplicialComplex ℝ (Fin m → ℝ)} {h : (Fin m → ℝ) → M}

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- The surface is the level zero of the slab. -/
theorem levelSet_zero : levelSet D {0} = S := by
  refine Subset.antisymm ?_ fun z hz => ⟨(⟨z, hz⟩, ⟨0, by norm_num⟩), rfl, D.slab_zero _⟩
  rintro _ ⟨⟨s, t⟩, ht : (t : ℝ) = 0, rfl⟩
  rw [show t = ⟨0, by norm_num⟩ from Subtype.ext ht, D.slab_zero]
  exact s.2

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- The surface in the pushed-in manifold lies in both sides. -/
theorem surface_subset_sides : S ∩ pushedIn D ε ⊆ upperSide D ε ∩ lowerSide D ε := by
  rintro z ⟨hz, hzX⟩
  rw [← levelSet_zero (D := D)] at hz
  refine ⟨⟨hzX, levelSet_mono (by simp) hz⟩, hzX, fun h' => ?_⟩
  have h2 := (mem_levelSet_iff.1 h').2
  rw [(mem_levelSet_iff.1 hz).2] at h2
  exact lt_irrefl _ h2.1

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- A convex part of the space mapped into both sides is mapped into the surface or off it. -/
theorem mapsTo_surface_or (hc : ContinuousOn h K.space) {u : Set (Fin m → ℝ)} (hu : u ⊆ K.space)
    (hconv : Convex ℝ u) (hmaps : MapsTo h u (upperSide D ε ∩ lowerSide D ε)) :
    MapsTo h u S ∨ ∀ x ∈ u, h x ∉ S := by
  have hsub : h '' u ⊆ levelSet D (Ioo (-1) 1) ∪ levelSet D (Ioo 1 3) := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨⟨-, q, ⟨h0, h2⟩, e⟩, -, hno⟩ := hmaps hx
    rcases h0.eq_or_lt with e0 | h0'
    · exact .inl ⟨q, show (q.2 : ℝ) ∈ Ioo (-1) 1 by rw [← e0]; norm_num, e⟩
    rcases h2.eq_or_lt with e2 | h2'
    · exact .inr ⟨q, show (q.2 : ℝ) ∈ Ioo 1 3 by rw [e2]; norm_num, e⟩
    · exact absurd ⟨q, ⟨h0', h2'⟩, e⟩ hno
  have hdisj : Disjoint (levelSet D (Ioo (-1) 1)) (levelSet D (Ioo 1 3)) :=
    disjoint_left.2 fun z hz hz' => (mem_levelSet_iff.1 hz').2.1.not_gt (mem_levelSet_iff.1 hz).2.2
  rcases (hconv.isPreconnected.image h (hc.mono hu)).subset_or_subset (isOpen_levelSet isOpen_Ioo)
    (isOpen_levelSet isOpen_Ioo) hdisj hsub with h' | h'
  · refine .inl fun x hx => ?_
    obtain ⟨⟨-, q, ⟨h0, h2⟩, e⟩, -, hno⟩ := hmaps hx
    have hlt := (mem_levelSet_iff.1 (h' ⟨x, hx, rfl⟩)).2
    rw [← e, D.level_slab] at hlt
    rw [← levelSet_zero (D := D)]
    refine ⟨q, (h0.eq_or_lt.resolve_right fun h0' => hno ⟨q, ⟨h0', ?_⟩, e⟩).symm, e⟩
    linarith [hlt.2]
  · refine .inr fun x hx hxS => ?_
    have := (mem_levelSet_iff.1 (h' ⟨x, hx, rfl⟩)).2
    rw [← levelSet_zero (D := D)] at hxS
    rw [(mem_levelSet_iff.1 hxS).2] at this
    linarith [this.1]

/-- Weights on vertices give a point of the hull of the vertices that carry them. -/
theorem sum_smul_mem_convexHull_map {n : ℕ} (ι : Fin n ↪ (Fin m → ℝ)) {w : Fin n → ℝ}
    {B : Finset (Fin n)} (hw : w ∈ stdSimplex ℝ (Fin n)) (hB : ∀ v, w v ≠ 0 → v ∈ B) :
    ∑ i, w i • ι i ∈ convexHull ℝ (↑(B.map ι) : Set (Fin m → ℝ)) := by
  have hz : ∀ i ∉ B, w i = 0 := fun i hi => not_not.1 fun hn => hi (hB i hn)
  rw [show ∑ i, w i • ι i = ∑ i ∈ B, w i • ι i from
    (Finset.sum_subset (Finset.subset_univ B) fun i _ hi => by rw [hz i hi, zero_smul]).symm]
  exact (convex_convexHull ℝ _).sum_mem (fun i _ => hw.1 i)
    ((Finset.sum_subset (Finset.subset_univ B) fun i _ hi => hz i hi).trans hw.2)
    fun i hi => subset_convexHull ℝ _ (Finset.mem_map_of_mem _ hi)

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- The vertices of the faces of a triangulated complex are vertices of the triangulation. -/
theorem exists_map_eq_face (hh : IsSmoothComplexIn (𝓡∂ 3) K h)
    (T : Triangulation (h '' K.space)) (ι : Fin T.numVertices ↪ (Fin m → ℝ))
    (hT : ∀ B, B ∈ T.complex.faces ↔ B.map ι ∈ K.faces)
    (hTh : ∀ x : geometricRealization T.complex, (T.homeo x : M) = h (∑ i, x.1 i • ι i))
    {t : Finset (Fin m → ℝ)} (ht : t ∈ K.faces) :
    ∃ B : Finset (Fin T.numVertices), B.map ι = t := by
  classical
  refine ⟨Finset.univ.filter fun i => ι i ∈ t, Finset.ext fun v => ?_⟩
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨by rintro ⟨i, hi, rfl⟩; exact hi, fun hv => ?_⟩
  obtain ⟨x, hx⟩ := T.homeo.surjective ⟨h v, mem_image_of_mem h
    (K.convexHull_subset_space ht (subset_convexHull ℝ _ hv))⟩
  obtain ⟨B, hB, hxB⟩ := mem_iUnion₂.1 x.2
  have hxF : ∑ i, x.1 i • ι i ∈ convexHull ℝ (↑(B.map ι) : Set (Fin m → ℝ)) :=
    sum_smul_mem_convexHull_map ι hxB.1 fun i hi => by_contra fun hn => hi (hxB.2 i hn)
  have hxv : ∑ i, x.1 i • ι i = v := hh.injOn (K.convexHull_subset_space ((hT B).1 hB) hxF)
    (K.convexHull_subset_space ht (subset_convexHull ℝ _ hv))
    ((hTh x).symm.trans (congrArg Subtype.val hx))
  have hvB : v ∈ B.map ι := by
    by_contra hnot
    have h0 := (bary_spec ((hT B).1 hB) (hxv ▸ hxF)).2.1 v hnot
    have h1 := bary_eq (v := v) ht (w := fun y => if y = v then (1 : ℝ) else 0)
      (fun y _ => by split_ifs <;> norm_num) (by simp [hv])
    rw [show ∑ y ∈ t, (if y = v then (1 : ℝ) else 0) • y = v by simp [hv], h0, if_pos hv,
      if_pos rfl] at h1
    exact zero_ne_one h1
  obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hvB
  exact ⟨i, hv, rfl⟩

open scoped Classical in
/-- The weights carried by the faces of a given size in a set. -/
def facesIn (K : SimplicialComplex ℝ (Fin m → ℝ)) (h : (Fin m → ℝ) → M) {n : ℕ}
    (ι : Fin n ↪ (Fin m → ℝ)) (k : ℕ) (A : Set M) : Finset (Finset (Fin n)) :=
  Finset.univ.filter fun B => B.card = k ∧ B.map ι ∈ K.faces ∧
    MapsTo h (convexHull ℝ (↑(B.map ι) : Set (Fin m → ℝ))) A

omit [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] in
/-- The weights carried by faces in a set fill these faces. -/
theorem image_supportedWeights_facesIn {n : ℕ} (ι : Fin n ↪ (Fin m → ℝ))
    (hvert : ∀ t ∈ K.faces, ∃ B : Finset (Fin n), B.map ι = t) (k : ℕ) (A : Set M) :
    (fun w => h (∑ i, w i • ι i)) '' supportedWeights (facesIn K h ι k A) =
      ⋃ t ∈ {t ∈ K.faces | t.card = k ∧ MapsTo h (convexHull ℝ (t : Set (Fin m → ℝ))) A},
        h '' convexHull ℝ (t : Set (Fin m → ℝ)) := by
  classical
  refine Subset.antisymm ?_ (iUnion₂_subset fun t ht => ?_)
  · rintro _ ⟨w, ⟨hw, B, hB, hs⟩, rfl⟩
    obtain ⟨hk, hBf, hBA⟩ := (Finset.mem_filter.1 hB).2
    exact mem_biUnion (show B.map ι ∈ {t ∈ K.faces | t.card = k ∧ _} from
      ⟨hBf, by rwa [Finset.card_map], hBA⟩)
      (mem_image_of_mem h (sum_smul_mem_convexHull_map ι hw hs))
  · obtain ⟨B, rfl⟩ := hvert t ht.1
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨g, hg0, hg1, hgx⟩ := Finset.mem_convexHull'.1 hx
    rw [Finset.sum_map] at hg1 hgx
    refine ⟨fun i => if i ∈ B then g (ι i) else 0, ⟨⟨fun i => ?_, ?_⟩, B, Finset.mem_filter.2
      ⟨Finset.mem_univ _, by simpa using ht.2.1, ht.1, ht.2.2⟩, fun i hi => ?_⟩, ?_⟩
    · show 0 ≤ if i ∈ B then g (ι i) else 0
      split_ifs with hi
      exacts [hg0 _ (Finset.mem_map_of_mem ι hi), le_rfl]
    · rw [Finset.sum_ite_mem, Finset.univ_inter]
      exact hg1
    · by_contra hn
      exact hi (if_neg hn)
    · show h (∑ i, (if i ∈ B then g (ι i) else 0) • ι i) = h x
      simp only [ite_smul, zero_smul]
      rw [Finset.sum_ite_mem, Finset.univ_inter, hgx]

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- A point common to weights in the two sides is carried into the surface with the face of its
vertices, if one of these vertices is. -/
theorem mem_surface_of_common (hc : ContinuousOn h K.space) {n : ℕ} (ι : Fin n ↪ (Fin m → ℝ))
    {w : Fin n → ℝ} (hp : w ∈ supportedWeights (facesIn K h ι 4 (upperSide D ε)))
    (hm : w ∈ supportedWeights (facesIn K h ι 4 (lowerSide D ε))) {v : Fin n} (hv : w v ≠ 0)
    (hvS : h (ι v) ∈ S) : h (∑ i, w i • ι i) ∈ S ∩ pushedIn D ε := by
  classical
  obtain ⟨hw1, B, hB, hBs⟩ := hp
  obtain ⟨-, C, hC, hCs⟩ := hm
  obtain ⟨-, hBf, hBA⟩ := (Finset.mem_filter.1 hB).2
  obtain ⟨-, -, hCA⟩ := (Finset.mem_filter.1 hC).2
  let u : Finset (Fin n) := Finset.univ.filter fun i => w i ≠ 0
  have hu : ∀ {G : Finset (Fin n)}, (∀ i, w i ≠ 0 → i ∈ G) →
      (↑(u.map ι) : Set (Fin m → ℝ)) ⊆ ↑(G.map ι) := fun {G} hG => by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hx
    exact Finset.mem_map_of_mem ι (hG i (Finset.mem_filter.1 hi).2)
  have hsupp : ∀ i, w i ≠ 0 → i ∈ u := fun i hi => Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩
  have hmaps : MapsTo h (convexHull ℝ (↑(u.map ι) : Set (Fin m → ℝ)))
      (upperSide D ε ∩ lowerSide D ε) := fun x hx =>
    ⟨hBA (convexHull_mono (hu hBs) hx), hCA (convexHull_mono (hu hCs) hx)⟩
  have hvu : ι v ∈ convexHull ℝ (↑(u.map ι) : Set (Fin m → ℝ)) :=
    subset_convexHull ℝ _ (Finset.mem_map_of_mem ι (hsupp v hv))
  have hmapsS := (mapsTo_surface_or hc (fun x hx =>
    K.convexHull_subset_space hBf (convexHull_mono (hu hBs) hx))
    (convex_convexHull ℝ _) hmaps).resolve_right fun h' => h' _ hvu hvS
  have hwu := sum_smul_mem_convexHull_map ι hw1 hsupp
  exact ⟨hmapsS hwu, (hmaps hwu).1.1⟩

variable [T2Space M]

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- The points reached by faces of given size in a set form a closed set. -/
theorem isClosed_faces (hh : IsSmoothComplexIn (𝓡∂ 3) K h) (n : ℕ) (A : Set M) :
    IsClosed (⋃ t ∈ {t ∈ K.faces | t.card = n ∧ MapsTo h (convexHull ℝ (t : Set (Fin m → ℝ))) A},
      h '' convexHull ℝ (t : Set (Fin m → ℝ))) :=
  (hh.finite.sep _).isClosed_biUnion fun t ht =>
    ((t.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).image_of_continuousOn
      (hh.continuousOn.mono (K.convexHull_subset_space ht.1))).isClosed

/-- An open part of a set along which a complex is cut lies, with its closure, in the tetrahedra
in the set. -/
theorem closure_subset_tetrahedra (hh : IsSmoothComplexIn (𝓡∂ 3) K h) {O A : Set M}
    (hO : IsOpen O) (hOA : O ⊆ A) (hint : ∀ z ∈ O, (𝓡∂ 3).IsInteriorPoint z)
    (hcov : O ⊆ h '' K.space) (hcut : IsCutAlong K h A) :
    closure O ⊆
      ⋃ t ∈ {t ∈ K.faces | t.card = 4 ∧ MapsTo h (convexHull ℝ (t : Set (Fin m → ℝ))) A},
        h '' convexHull ℝ (t : Set (Fin m → ℝ)) := by
  refine closure_minimal (fun z hz => ?_) (isClosed_faces hh 4 A)
  rw [← (isClosed_faces hh 4 A).closure_eq, _root_.mem_closure_iff]
  intro W hW hzW
  obtain ⟨φ, hφ, hφ', -, hpφ, -⟩ := exists_interiorCubicalChart (𝓡∂ 3) z (hint z hz)
  obtain ⟨y, ⟨hys, hyW, hyO⟩, hy⟩ := exists_notMem_faces hh hφ hφ'
    (ContinuousLinearMap.id ℝ _) (A := φ.source ∩ (W ∩ O)) inter_subset_left
    ⟨φ z, interior_maximal (by rintro _ ⟨w, hw, rfl⟩; exact ⟨w, hw, rfl⟩)
      (φ.isOpen_image_of_subset_source (φ.open_source.inter (hW.inter hO)) inter_subset_left)
      ⟨z, ⟨hpφ, hzW, hz⟩, rfl⟩⟩
  obtain ⟨x, hx, rfl⟩ := hcov hyO
  obtain ⟨t, ht, hxt, htA⟩ := hcut x hx (hOA hyO)
  refine ⟨h x, hyW, mem_biUnion (show t ∈ {t ∈ K.faces | t.card = 4 ∧ _} from ⟨ht, ?_, htA⟩)
    (mem_image_of_mem h hxt)⟩
  have h1 := card_le_finrank_ker hh hφ hφ' ht hxt hys
    (0 : _ →L[ℝ] ℝ) fun _ _ _ => rfl
  have h2 : ¬ t.card ≤ finrank ℝ (EuclideanSpace ℝ (Fin 3)) := fun hle =>
    hy t ht (by rwa [finrank_fin_fun]) (mem_image_of_mem h hxt)
  have h3 := h1.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  rw [finrank_fin_fun] at h3
  rw [finrank_euclideanSpace_fin] at h2 h3
  omega

variable [CompactSpace M]

/-- The surface in the pushed-in manifold lies in triangles of faces in it. -/
theorem surface_subset_triangles (hh : IsSmoothComplexIn (𝓡∂ 3) K h) (hε : 0 < ε)
    (hεd : ε < D.depth) (hcov : pushedIn D ε ⊆ h '' K.space)
    (hup : IsCutAlong K h (upperSide D ε)) (hlo : IsCutAlong K h (lowerSide D ε)) :
    S ∩ pushedIn D ε ⊆
      ⋃ t ∈ {t ∈ K.faces |
          t.card = 3 ∧ MapsTo h (convexHull ℝ (t : Set (Fin m → ℝ))) (S ∩ pushedIn D ε)},
        h '' convexHull ℝ (t : Set (Fin m → ℝ)) := by
  classical
  refine (subset_closure_surface hεd).trans (closure_minimal (fun z hz => ?_)
    (isClosed_faces hh 3 _))
  rw [← (isClosed_faces hh 3 _).closure_eq, _root_.mem_closure_iff]
  intro W hW hzW
  have hzr : z ∈ range D.slab := ⟨_, D.slab_zero ⟨z, hz.1⟩⟩
  have hz0 : D.level z = 0 := (mem_levelSet_iff.1 ((levelSet_zero (D := D)).symm ▸ hz.1)).2
  have hU : IsOpen (W ∩ (collarPart D ε)ᶜ ∩ (range D.slab ∩ D.level ⁻¹' Ioo (-1) 1)) :=
    (hW.inter (isClosed_collarPart hεd).isOpen_compl).inter
      (D.smooth_level.continuousOn.isOpen_inter_preimage D.isOpenEmbedding.isOpen_range isOpen_Ioo)
  obtain ⟨v, hv⟩ := D.regular z hzr
  have hv' : (mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.level z v : ℝ) ≠ 0 := hv
  let dl : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.level z
  obtain ⟨φ, ℓ, hφ, hφ', -, hpφ, hφz, hsub, hsurj, hℓ⟩ := exists_linearChart (I := 𝓡∂ 3)
    (f := fun _ : Unit => D.level) hU
    (fun _ => D.smooth_level.mono fun w hw => hw.2.1)
    ⟨⟨hzW, hz.2⟩, hzr, by simp [hz0]⟩
    (isInteriorPoint_of_mem_pushedIn hε (compl_collarPart_subset hz.2)) fun w =>
      ⟨(w () / dl v) • v, fun _ => show dl ((w () / dl v) • v) = w () by
        rw [map_smul, smul_eq_mul]
        exact div_mul_cancel₀ _ hv'⟩
  have hmemS : ∀ y ∈ φ.source, y ∈ S ↔ ℓ (φ y) = 0 := fun y hy => by
    rw [← levelSet_zero (D := D), mem_levelSet_iff, mem_singleton_iff, funext_iff]
    simp [hℓ y hy, hz0, (hsub hy).2.1]
  obtain ⟨B, hB⟩ := ℓ.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 hsurj)
  have hker : finrank ℝ ℓ.ker = 2 := by
    have h1 := ℓ.toLinearMap.finrank_range_add_finrank_ker
    have h3 : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, finrank_fin_fun] at h1
    simp only [Module.finrank_pi, Fintype.card_unit] at h1
    omega
  let π : (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3))) → ℝ) →L[ℝ] ℓ.ker :=
    LinearMap.toContinuousLinearMap ((LinearMap.id - B.comp ℓ.toLinearMap).codRestrict ℓ.ker
      fun y => by
        show ℓ (y - B (ℓ y)) = 0
        rw [map_sub]
        exact sub_eq_zero.2 (LinearMap.congr_fun hB (ℓ y)).symm)
  have hπ : ∀ y, ℓ y = 0 → (π y : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3))) → ℝ) = y :=
    fun y hy => by
      show y - B (ℓ y) = y
      rw [hy, map_zero, sub_zero]
  obtain ⟨y, ⟨hys, hy0⟩, hy⟩ := exists_notMem_faces hh hφ hφ' π
    (A := φ.source ∩ {y | ℓ (φ y) = 0}) inter_subset_left
    ⟨0, interior_maximal (t := Subtype.val ⁻¹' φ.target) (fun w hw => by
        rw [mem_preimage] at hw
        have hw0 : ℓ w = 0 := w.2
        refine ⟨φ.symm w, ⟨φ.map_target hw, by
          show ℓ (φ (φ.symm w)) = 0
          rw [φ.right_inv hw, hw0]⟩, Subtype.ext ?_⟩
        rw [Function.comp_apply, φ.right_inv hw, hπ _ hw0])
      (φ.open_target.preimage continuous_subtype_val)
      (show ((0 : ℓ.ker) : _ → ℝ) ∈ φ.target from by
        simpa [hφz] using φ.map_source hpφ)⟩
  have hyU := hsub hys
  have hyX : y ∈ pushedIn D ε := compl_collarPart_subset hyU.1.2
  have hyS : y ∈ S := (hmemS y hys).2 hy0
  obtain ⟨x, hx, rfl⟩ := hcov hyX
  have hylev : h x ∈ levelSet D {0} := (levelSet_zero (D := D)).symm ▸ hyS
  obtain ⟨tp, htp, hxp, htpA⟩ := hup x hx ⟨hyX, levelSet_mono (by simp) hylev⟩
  obtain ⟨tm, htm, hxm, htmA⟩ := hlo x hx ⟨hyX, fun h' => by
    have h1 := (mem_levelSet_iff.1 hylev).2
    have h2 := (mem_levelSet_iff.1 h').2
    rw [h1] at h2
    exact lt_irrefl _ h2.1⟩
  obtain ⟨u, hu, hxu⟩ := exists_face_mem_openFace K hx
  have hxu' := openFace_subset_convexHull u hxu
  have hboth : MapsTo h (convexHull ℝ (u : Set (Fin m → ℝ))) (upperSide D ε ∩ lowerSide D ε) :=
    fun w hw =>
      ⟨htpA (convexHull_subset_of_openFace_mem hu htp (subset_convexHull ℝ _) hxu hxp hw),
        htmA (convexHull_subset_of_openFace_mem hu htm (subset_convexHull ℝ _) hxu hxm hw)⟩
  have huS : MapsTo h (convexHull ℝ (u : Set (Fin m → ℝ))) S :=
    (mapsTo_surface_or hh.continuousOn (K.convexHull_subset_space hu) (convex_convexHull ℝ _)
      hboth).resolve_right fun h' => h' x hxu' hyS
  refine ⟨h x, hyU.1.1, mem_biUnion (show u ∈ {t ∈ K.faces | t.card = 3 ∧ _} from
    ⟨hu, ?_, fun w hw => ⟨huS hw, (hboth hw).1.1⟩⟩) (mem_image_of_mem h hxu')⟩
  have h1 := card_le_finrank_ker hh hφ hφ' hu hxu' hys ℓ fun w hw hws =>
    (hmemS _ hws).1 (huS hw)
  have h2 : ¬ u.card ≤ finrank ℝ ℓ.ker := fun hle => hy u hu hle (mem_image_of_mem h hxu')
  omega

/-- **A triangulation adapted to a slab.**  The manifold is read on weights of vertices so that
the levels between zero and two and the rest are made of tetrahedra and the surface of triangles
whose vertices are marked, and elsewhere the common part of the sides has no marked vertex. -/
theorem exists_slabTriangulation [Nonempty M] (hS : IsClosed S) (D : CutFrame S) :
    ∃ (n : ℕ) (inS : Fin n → Bool) (Tp Tm Tr : Finset (Finset (Fin n)))
      (P : (Fin n → ℝ) → M),
      (∀ t ∈ Tp, t.card = 4) ∧ (∀ t ∈ Tm, t.card = 4) ∧
      (∀ u ∈ Tr, u.card = 3 ∧ ∀ v ∈ u, inS v = true) ∧
      supportedWeights Tr ⊆ supportedWeights Tp ∩ supportedWeights Tm ∧
      (∀ w ∈ supportedWeights Tp ∩ supportedWeights Tm, w ∉ supportedWeights Tr →
        ∀ v, w v ≠ 0 → inS v = false) ∧
      ContinuousOn P (supportedWeights Tp ∪ supportedWeights Tm) ∧
      InjOn P (supportedWeights Tp ∪ supportedWeights Tm) ∧
      P '' supportedWeights Tp = levelSet D (Icc 0 2) ∧
      P '' supportedWeights Tm = (levelSet D (Ioo 0 2))ᶜ ∧
      P '' supportedWeights Tr = S := by
  classical
  obtain ⟨ε, hε, hεd⟩ : ∃ ε, 0 < ε ∧ ε < D.depth :=
    ⟨D.depth / 2, half_pos D.depth_pos, half_lt_self D.depth_pos⟩
  obtain ⟨σ, hσc, hσi, hσo, hσT, hσS⟩ := exists_collarStretch (D := D) hε hεd
  obtain ⟨m, K, h, hh, hcov, hcut⟩ := exists_isCutAlong_covering (𝓡∂ 3)
    (isClosed_pushedIn (D := D) (ε := ε)).isCompact (sideSets D ε)
    (fun p hp => exists_sides_chart hε hεd hS hp) (sides_invariant hε hεd hS)
  have hcov' : pushedIn D ε ⊆ h '' K.space := hcov.trans interior_subset
  have hup : IsCutAlong K h (upperSide D ε) := hcut 2
  have hlo : IsCutAlong K h (lowerSide D ε) := hcut 3
  obtain ⟨T, ι, hT, hTh⟩ := hh.exists_triangulation
  let F : (Fin T.numVertices → ℝ) → Fin m → ℝ := fun w => ∑ i, w i • ι i
  let P : (Fin T.numVertices → ℝ) → M := fun w => σ (h (F w))
  let members : ℕ → Set M → Finset (Finset (Fin T.numVertices)) := facesIn K h ι
  have hmem : ∀ {k A B}, B ∈ members k A → B.card = k ∧ B.map ι ∈ K.faces ∧
      MapsTo h (convexHull ℝ (↑(B.map ι) : Set (Fin m → ℝ))) A := fun hB =>
    (Finset.mem_filter.1 hB).2
  have himage : ∀ k A, (fun w => h (F w)) '' supportedWeights (members k A) = _ :=
    image_supportedWeights_facesIn ι fun t ht => exists_map_eq_face hh T ι hT hTh ht
  have hreal : ∀ k A, supportedWeights (members k A) ⊆ geometricRealization T.complex := by
    rintro k A w ⟨hw, B, hB, hs⟩
    exact mem_iUnion₂.2 ⟨B, (hT B).2 (hmem hB).2.1, hw, fun i hi => not_not.1 fun hn =>
      hi (hs i hn)⟩
  have hinto : ∀ k A, MapsTo (fun w => h (F w)) (supportedWeights (members k A)) A := by
    rintro k A w ⟨hw, B, hB, hs⟩
    exact (hmem hB).2.2 (sum_smul_mem_convexHull_map ι hw hs)
  have hinj : ∀ w ∈ geometricRealization T.complex, ∀ w' ∈ geometricRealization T.complex,
      h (F w) = h (F w') → w = w' := fun w hw w' hw' e =>
    congrArg Subtype.val (T.homeo.injective (a₁ := ⟨w, hw⟩) (a₂ := ⟨w', hw'⟩)
      (Subtype.ext ((hTh ⟨w, hw⟩).trans (e.trans (hTh ⟨w', hw'⟩).symm))))
  set Tp := members 4 (upperSide D ε)
  set Tm := members 4 (lowerSide D ε)
  set Tr := members 3 (S ∩ pushedIn D ε)
  have hint : ∀ z ∈ (collarPart D ε)ᶜ, (𝓡∂ 3).IsInteriorPoint z := fun z hz =>
    isInteriorPoint_of_mem_pushedIn hε (compl_collarPart_subset hz)
  have hup_eq : (fun w => h (F w)) '' supportedWeights Tp = upperSide D ε :=
    Subset.antisymm (image_subset_iff.2 (hinto _ _)) (by
      rw [himage]
      exact (subset_closure_openUpper hεd).trans (closure_subset_tetrahedra hh
        ((isOpen_levelSet isOpen_Ioo).sdiff (isClosed_collarPart hεd))
        (fun z hz => ⟨compl_collarPart_subset hz.2, levelSet_mono Ioo_subset_Icc_self hz.1⟩)
        (fun z hz => hint z hz.2) (fun z hz => hcov' (compl_collarPart_subset hz.2)) hup))
  have hlo_eq : (fun w => h (F w)) '' supportedWeights Tm = lowerSide D ε :=
    Subset.antisymm (image_subset_iff.2 (hinto _ _)) (by
      rw [himage]
      exact (subset_closure_openLower hεd).trans (closure_subset_tetrahedra hh
        ((isCompact_levelSet_Icc hS (by norm_num) (by norm_num)).isClosed.isOpen_compl.sdiff
          (isClosed_collarPart hεd))
        (fun z hz => ⟨compl_collarPart_subset hz.2,
          fun h' => hz.1 (levelSet_mono Ioo_subset_Icc_self h')⟩)
        (fun z hz => hint z hz.2) (fun z hz => hcov' (compl_collarPart_subset hz.2)) hlo))
  have hS_eq : (fun w => h (F w)) '' supportedWeights Tr = S ∩ pushedIn D ε :=
    Subset.antisymm (image_subset_iff.2 (hinto _ _)) (by
      rw [himage]
      exact surface_subset_triangles hh hε hεd hcov' hup hlo)
  have hT' : ∀ A : Set M, (∀ z, σ z ∈ A ↔ z ∈ A) → σ '' (pushedIn D ε ∩ A) = A := fun A hA => by
    conv_lhs => rw [show A = σ ⁻¹' A from (Set.ext hA).symm]
    rw [image_inter_preimage, hσo, univ_inter]
  refine ⟨T.numVertices, fun v => decide (h (ι v) ∈ S), Tp, Tm, Tr, P, fun t ht => (hmem ht).1,
    fun t ht => (hmem ht).1, fun u hu => ⟨(hmem hu).1, fun v hv => decide_eq_true
      ((hmem hu).2.2 (subset_convexHull ℝ _ (Finset.mem_map_of_mem ι hv))).1⟩,
    fun w hw => ?_, fun w hw hwr v hv => decide_eq_false fun hvS => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hmemw := surface_subset_sides (hS_eq.subset ⟨w, hw, rfl⟩)
    refine ⟨?_, ?_⟩
    · obtain ⟨w', hw', e⟩ := hup_eq.superset hmemw.1
      rwa [← hinj w' (hreal _ _ hw') w (hreal _ _ hw) e]
    · obtain ⟨w', hw', e⟩ := hlo_eq.superset hmemw.2
      rwa [← hinj w' (hreal _ _ hw') w (hreal _ _ hw) e]
  · have hwS : h (F w) ∈ S ∩ pushedIn D ε :=
      mem_surface_of_common hh.continuousOn ι hw.1 hw.2 hv hvS
    obtain ⟨w', hw', e⟩ := hS_eq.superset hwS
    exact hwr (hinj w' (hreal _ _ hw') w (hreal _ _ hw.1) e ▸ hw')
  · refine hσc.comp_continuousOn (hh.continuousOn.comp (by fun_prop) ?_)
    rintro w (⟨hw, B, hB, hs⟩ | ⟨hw, B, hB, hs⟩) <;>
      exact K.convexHull_subset_space (hmem hB).2.1 (sum_smul_mem_convexHull_map ι hw hs)
  · intro w hw w' hw' e
    refine hinj w (hw.elim (hreal _ _ ·) (hreal _ _ ·)) w'
      (hw'.elim (hreal _ _ ·) (hreal _ _ ·))
      (hσi (hw.elim (fun h => (hinto _ _ h).1) fun h => (hinto _ _ h).1)
        (hw'.elim (fun h => (hinto _ _ h).1) fun h => (hinto _ _ h).1) e)
  · rw [show P '' supportedWeights Tp = σ '' ((fun w => h (F w)) '' supportedWeights Tp) from
      (image_image _ _ _).symm, hup_eq]
    exact hT' _ (hσT _)
  · rw [show P '' supportedWeights Tm = σ '' ((fun w => h (F w)) '' supportedWeights Tm) from
      (image_image _ _ _).symm, hlo_eq]
    exact hT' _ fun z => not_congr (hσT _ z)
  · rw [show P '' supportedWeights Tr = σ '' ((fun w => h (F w)) '' supportedWeights Tr) from
      (image_image _ _ _).symm, hS_eq, inter_comm]
    exact hT' _ hσS

end

end NormalSurfaces.Haken
