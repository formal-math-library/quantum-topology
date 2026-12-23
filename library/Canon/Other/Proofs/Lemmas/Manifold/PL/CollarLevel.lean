import Canon.Other.Proofs.Lemmas.Manifold.PL.BoundaryTriangles
import Canon.Other.Proofs.Lemmas.Manifold.PL.EulerStar
import Canon.Other.Proofs.Lemmas.Manifold.PL.LevelEuler
import Mathlib.Data.Nat.Choose.Sum

/-!
# A level parallel to a part of the boundary

Let `B` be an open and closed part of the boundary of a polyhedral 3-manifold which, in a finite
complex on it, is a full subcomplex. The function with value `-1/2` at the vertices in `B` and
`1/2` at the others is less than `1/2` on a neighbourhood of `B` which retracts onto it along
segments. Over each connected open and closed piece of `B` its level zero is connected, and the
faces it crosses there have the Euler characteristic of the piece as crossing sum.
-/

open Set Topology Geometry Filter

noncomputable section

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A preconnected set in `Y` which meets a closed set open in `Y` lies in it. -/
theorem _root_.IsPreconnected.subset_of_inter_isOpen {X : Type*} [TopologicalSpace X]
    {A Y C U : Set X}
    (hA : IsPreconnected A) (hAY : A ⊆ Y) (hC : IsClosed C) (hU : IsOpen U) (hCU : C = U ∩ Y)
    (hne : (A ∩ C).Nonempty) : A ⊆ C := by
  intro x hx
  by_contra hxC
  obtain ⟨y, hy, hyU, hyC⟩ := hA U Cᶜ hU hC.isOpen_compl
    (fun z _ ↦ (em (z ∈ C)).imp (fun h ↦ (hCU.subset h).1) id)
    (hne.mono fun z hz ↦ ⟨hz.1, (hCU.subset hz.2).1⟩) ⟨x, hx, hxC⟩
  exact hyC (hCU.superset ⟨hyU, hAY hy⟩)

open Classical in
/-- The vertex values `-1/2` in `B` and `1/2` off it. -/
def offPartValue (B : Set E) (v : E) : ℝ :=
  if v ∈ B then -(1 / 2) else 1 / 2

open Classical in
/-- The mean of the vertices in `B` of the face of a point, with the weights of the point. -/
def towardPart (K : SimplicialComplex ℝ E) (B : Set E) (x : E) : E :=
  (vertexMap K (fun v ↦ if v ∈ B then (1 : ℝ) else 0) x)⁻¹ •
    vertexMap K (fun v ↦ if v ∈ B then v else 0) x

variable {K : SimplicialComplex ℝ E} {B : Set E} {s : Finset E} {x : E}

open Classical in
/-- In an open face the function is less than `1/2` exactly when some vertex is in `B`, it is
`-1/2` when all are, and then the mean of those vertices is in their open face. -/
theorem vertexMap_offPartValue_spec (hs : s ∈ K.faces) (hx : x ∈ openFace s) :
    (vertexMap K (offPartValue B) x < 1 / 2 ↔ (s.filter (· ∈ B)).Nonempty) ∧
      (vertexMap K (offPartValue B) x = -(1 / 2) ↔ ∀ v ∈ s, v ∈ B) ∧
      -(1 / 2) ≤ vertexMap K (offPartValue B) x ∧
      ((s.filter (· ∈ B)).Nonempty → towardPart K B x ∈ openFace (s.filter (· ∈ B))) := by
  obtain ⟨w, hw, hw₁, rfl⟩ := hx
  have hmem : ∑ v ∈ s, w v • v ∈ convexHull ℝ (s : Set E) :=
    openFace_subset_convexHull s ⟨w, hw, hw₁, rfl⟩
  have hb : ∀ v ∈ s, bary K v (∑ y ∈ s, w y • y) = w v := fun v hv ↦ by
    rw [bary_eq_of_pos hs hw hw₁, if_pos hv]
  set σ := ∑ v ∈ s.filter (· ∈ B), w v with hσ
  have hσw : vertexMap K (fun v ↦ if v ∈ B then (1 : ℝ) else 0) (∑ y ∈ s, w y • y) = σ := by
    rw [vertexMap_eq_sum hs hmem, hσ, Finset.sum_filter]
    exact Finset.sum_congr rfl fun v hv ↦ by rw [hb v hv]; split_ifs <;> simp
  have hk : vertexMap K (offPartValue B) (∑ y ∈ s, w y • y) = 1 / 2 - σ := by
    rw [vertexMap_eq_sum hs hmem, hσ, Finset.sum_filter, show (1 : ℝ) / 2 = ∑ v ∈ s, w v * (1 / 2)
      by rw [← Finset.sum_mul, hw₁, one_mul], ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v hv ↦ by
      rw [hb v hv, offPartValue, smul_eq_mul]
      split_ifs <;> ring
  have hsplit : σ + ∑ v ∈ s.filter (· ∉ B), w v = 1 := by
    rw [hσ, Finset.sum_filter_add_sum_filter_not, hw₁]
  have hpos : (s.filter (· ∈ B)).Nonempty → 0 < σ := fun h ↦
    Finset.sum_pos (fun v hv ↦ hw v (Finset.mem_filter.1 hv).1) h
  have hnn : 0 ≤ ∑ v ∈ s.filter (· ∉ B), w v :=
    Finset.sum_nonneg fun v hv ↦ (hw v (Finset.mem_filter.1 hv).1).le
  refine ⟨⟨fun h ↦ ?_, fun h ↦ ?_⟩, ⟨fun h v hv ↦ ?_, fun h ↦ ?_⟩, ?_, fun h ↦ ?_⟩
  · refine Finset.nonempty_of_sum_ne_zero (f := w) ?_
    rw [← hσ]
    intro h0
    rw [hk, h0] at h
    linarith
  · rw [hk]
    linarith [hpos h]
  · by_contra hvB
    have := Finset.single_le_sum (f := w) (s := s.filter (· ∉ B))
      (fun u hu ↦ (hw u (Finset.mem_filter.1 hu).1).le) (Finset.mem_filter.2 ⟨hv, hvB⟩)
    rw [hk] at h
    linarith [hw v hv]
  · rw [hk, hσ, Finset.filter_true_of_mem h, hw₁]
    norm_num
  · rw [hk]
    linarith
  · refine ⟨fun v ↦ σ⁻¹ * w v, fun v hv ↦ mul_pos (inv_pos.2 (hpos h))
      (hw v (Finset.mem_filter.1 hv).1), ?_, ?_⟩
    · rw [← Finset.mul_sum, ← hσ, inv_mul_cancel₀ (hpos h).ne']
    · rw [towardPart, hσw, vertexMap_eq_sum hs hmem, Finset.smul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      rw [hb v hv]
      split_ifs <;> simp [smul_smul]

/-- A part of the boundary which is a full union of faces. -/
structure IsBoundaryPart (K : SimplicialComplex ℝ E) (B : Set E) : Prop where
  finite : K.faces.Finite
  manifold : IsPLManifoldSet 3 K.space
  subset : B ⊆ plBoundary 3 K.space
  isCompact : IsCompact B
  exists_isOpen : ∃ U, IsOpen U ∧ B = U ∩ plBoundary 3 K.space
  full : ∀ s ∈ K.faces, ((s : Set E) ⊆ B ∨ (openFace s ∩ B).Nonempty) →
    convexHull ℝ (s : Set E) ⊆ B

variable [FiniteDimensional ℝ E]

/-- A compact open part of the boundary is full in some subdivision. -/
theorem exists_subdivision_isBoundaryPart (hK : K.faces.Finite)
    (hX : IsPLManifoldSet 3 K.space) (hB : B ⊆ plBoundary 3 K.space) (hBc : IsCompact B)
    (hBo : ∃ U, IsOpen U ∧ B = U ∩ plBoundary 3 K.space) :
    ∃ K', IsSubdivision K' K ∧ IsBoundaryPart K' B := by
  classical
  obtain ⟨U, hU, hBU⟩ := hBo
  set T := {t ∈ K.faces | convexHull ℝ (t : Set E) ⊆ B}
  have hT : ⋃ t ∈ T, convexHull ℝ (t : Set E) = B := by
    refine subset_antisymm (iUnion₂_subset fun t ht ↦ ht.2) fun x hx ↦ ?_
    obtain ⟨s, hs, hxs⟩ := exists_face_mem_openFace K (hB hx).1
    obtain ⟨u, hu, hsu⟩ := exists_boundaryTriangle_superset hK hX hs hxs (hB hx)
    have hxu := convexHull_mono (Finset.coe_subset.2 hsu) (openFace_subset_convexHull s hxs)
    refine mem_biUnion (show u ∈ T from ⟨((mem_boundaryTriangles_topFaces hK).1 hu).1, ?_⟩) hxu
    exact IsPreconnected.subset_of_inter_isOpen (convex_convexHull ℝ _).isPreconnected
      (convexHull_subset_plBoundary hK hX hu) hBc.isClosed hU hBU ⟨x, hxu, hx⟩
  obtain ⟨K', hK', hsub, -, hfull⟩ := exists_subdivision hK ∅ (hK.sep _ : T.Finite)
  rw [← hsub.space_eq] at hX hB hBU
  exact ⟨K', hsub, hK', hX, hB, hBc, ⟨U, hU, hBU⟩, fun s hs h ↦
    hT ▸ hfull T subset_rfl s hs (hT.symm ▸ h)⟩

namespace IsBoundaryPart

variable (h : IsBoundaryPart K B)
include h

omit [FiniteDimensional ℝ E] in
open Classical in
/-- The vertices in `B` of a face span a face in `B`. -/
theorem convexHull_filter_subset (hs : s ∈ K.faces) (hne : (s.filter (· ∈ B)).Nonempty) :
    s.filter (· ∈ B) ∈ K.faces ∧ convexHull ℝ ((s.filter (· ∈ B) : Finset E) : Set E) ⊆ B := by
  have hf := K.down_closed hs (Finset.filter_subset _ _) hne
  exact ⟨hf, h.full _ hf (.inl fun v hv ↦ (Finset.mem_filter.1 hv).2)⟩

omit [FiniteDimensional ℝ E] in
/-- The function is `-1/2` exactly on `B`. -/
theorem vertexMap_eq_iff (hx : x ∈ K.space) :
    vertexMap K (offPartValue B) x = -(1 / 2) ↔ x ∈ B := by
  obtain ⟨s, hs, hxs⟩ := exists_face_mem_openFace K hx
  rw [(vertexMap_offPartValue_spec hs hxs).2.1]
  exact ⟨fun hv ↦ h.full s hs (.inl hv) (openFace_subset_convexHull s hxs),
    fun hxB v hv ↦ h.full s hs (.inr ⟨x, hxs, hxB⟩) (subset_convexHull ℝ _ hv)⟩

/-- A boundary point where the function is less than `1/2` lies in `B`. -/
theorem mem_of_lt (hx : x ∈ plBoundary 3 K.space)
    (hlt : vertexMap K (offPartValue B) x < 1 / 2) : x ∈ B := by
  classical
  obtain ⟨s, hs, hxs⟩ := exists_face_mem_openFace K hx.1
  obtain ⟨v, hv⟩ := (vertexMap_offPartValue_spec hs hxs).1.1 hlt
  obtain ⟨hvs, hvB⟩ := Finset.mem_filter.1 hv
  obtain ⟨u, hu, hsu⟩ := exists_boundaryTriangle_superset h.finite h.manifold hs hxs hx
  obtain ⟨U, hU, hBU⟩ := h.exists_isOpen
  exact IsPreconnected.subset_of_inter_isOpen (convex_convexHull ℝ _).isPreconnected
    (convexHull_subset_plBoundary h.finite h.manifold hu) h.isCompact.isClosed hU hBU
    ⟨v, subset_convexHull ℝ _ (hsu hvs), hvB⟩
    (convexHull_mono (Finset.coe_subset.2 hsu) (openFace_subset_convexHull s hxs))

/-- Below `1/2` the mean lies in `B`, in the closed face of the point, and the segment to it stays
below the value at the point. -/
theorem towardPart_spec (hx : x ∈ K.space) (hlt : vertexMap K (offPartValue B) x < 1 / 2) :
    towardPart K B x ∈ B ∧ ∀ y ∈ segment ℝ (towardPart K B x) x,
      y ∈ K.space ∧ vertexMap K (offPartValue B) y ≤ vertexMap K (offPartValue B) x := by
  classical
  obtain ⟨s, hs, hxs⟩ := exists_face_mem_openFace K hx
  obtain ⟨hne, -, hge, hπ⟩ := vertexMap_offPartValue_spec (B := B) hs hxs
  have hf := h.convexHull_filter_subset hs (hne.1 hlt)
  have hmem := openFace_subset_convexHull _ (hπ (hne.1 hlt))
  have hπs : towardPart K B x ∈ convexHull ℝ (s : Set E) :=
    convexHull_mono (Finset.coe_subset.2 (Finset.filter_subset _ _)) hmem
  refine ⟨hf.2 hmem, fun y hy ↦ ?_⟩
  have hys := (convex_convexHull ℝ _).segment_subset hπs (openFace_subset_convexHull s hxs) hy
  obtain ⟨g, hg⟩ := exists_affine_interpolation (K.indep hs) (offPartValue B)
  refine ⟨K.convexHull_subset_space hs hys, ?_⟩
  have hπk : g (towardPart K B x) = -(1 / 2) := by
    rw [← vertexMap_eq_affine hs hπs hg]
    exact (h.vertexMap_eq_iff (K.convexHull_subset_space hs hπs)).2 (hf.2 hmem)
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hy
  rw [vertexMap_eq_affine hs hys hg,
    vertexMap_eq_affine hs (openFace_subset_convexHull s hxs) hg] at *
  rw [show (g : E → ℝ) (a • towardPart K B x + b • x) = a • g (towardPart K B x) + b • g x from
    Convex.combo_affine_apply hab (f := (g : E →ᵃ[ℝ] ℝ)), hπk, smul_eq_mul, smul_eq_mul]
  calc a * -(1 / 2) + b * g x ≤ a * g x + b * g x := by gcongr
    _ = g x := by rw [← add_mul, hab, one_mul]

omit [FiniteDimensional ℝ E] in
/-- The mean is the point itself on `B`. -/
theorem towardPart_eq_self (hx : x ∈ B) : towardPart K B x = x := by
  classical
  obtain ⟨s, hs, hxs⟩ := exists_face_mem_openFace K (h.subset hx).1
  have hall : ∀ v ∈ s, v ∈ B := fun v hv ↦
    h.full s hs (.inr ⟨x, hxs, hx⟩) (subset_convexHull ℝ _ hv)
  obtain ⟨w, hw, hw₁, rfl⟩ := hxs
  have hmem : ∑ v ∈ s, w v • v ∈ convexHull ℝ (s : Set E) :=
    openFace_subset_convexHull s ⟨w, hw, hw₁, rfl⟩
  have hb : ∀ v ∈ s, bary K v (∑ y ∈ s, w y • y) = w v := fun v hv ↦ by
    rw [bary_eq_of_pos hs hw hw₁, if_pos hv]
  rw [towardPart, vertexMap_eq_sum hs hmem, vertexMap_eq_sum hs hmem,
    Finset.sum_congr rfl (g := w) fun v hv ↦ by simp [hall v hv, hb v hv], hw₁, inv_one, one_smul]
  exact Finset.sum_congr rfl fun v hv ↦ by simp [hall v hv, hb v hv]

/-- The mean is continuous below `1/2`. -/
theorem continuousOn_towardPart :
    ContinuousOn (towardPart K B) {x | x ∈ K.space ∧ vertexMap K (offPartValue B) x < 1 / 2} := by
  classical
  refine (((isPiecewiseAffineOn_vertexMap h.finite _).1.mono fun x hx ↦ hx.1).inv₀
    fun x hx ↦ ?_).smul
    ((isPiecewiseAffineOn_vertexMap h.finite _).1.mono fun x hx ↦ hx.1)
  obtain ⟨hxK, hlt⟩ := hx
  obtain ⟨s, hs, hxs⟩ := exists_face_mem_openFace K hxK
  obtain ⟨v, hv⟩ := (vertexMap_offPartValue_spec hs hxs).1.1 hlt
  obtain ⟨hvs, hvB⟩ := Finset.mem_filter.1 hv
  have hxc := openFace_subset_convexHull s hxs
  rw [vertexMap_eq_sum hs hxc]
  refine (Finset.sum_pos' (fun u _ ↦ ?_) ⟨v, hvs, ?_⟩).ne'
  · split_ifs <;> simp [(bary_spec hs hxc).1 u]
  · rw [if_pos hvB, smul_eq_mul, mul_one]
    exact (bary_pos_iff hs hxs v).2 hvs

variable {B' : Set E} (hB' : B' ⊆ B) (hB'c : IsClosed B')
  (hB'o : ∃ U, IsOpen U ∧ B' = U ∩ B)
include hB' hB'c hB'o

omit [FiniteDimensional ℝ E] hB' in
open Classical in
/-- The mean lies in a piece of `B` exactly when the vertices in `B` span a face in the piece. -/
theorem towardPart_mem_iff (hs : s ∈ K.faces) (hne : (s.filter (· ∈ B)).Nonempty)
    (hx : x ∈ openFace s) :
    towardPart K B x ∈ B' ↔ convexHull ℝ ((s.filter (· ∈ B) : Finset E) : Set E) ⊆ B' := by
  have hmem := openFace_subset_convexHull _ ((vertexMap_offPartValue_spec hs hx).2.2.2 hne)
  refine ⟨fun hxB ↦ ?_, fun hsub ↦ hsub hmem⟩
  obtain ⟨U, hU, hBU⟩ := hB'o
  exact IsPreconnected.subset_of_inter_isOpen (convex_convexHull ℝ _).isPreconnected
    (h.convexHull_filter_subset hs hne).2 hB'c hU hBU ⟨_, hmem, hxB⟩

/-- The crossing sum of the level over a piece is the Euler characteristic of the piece. -/
theorem crossingSum_eq {χ : ℤ} (hχ : HasPLEulerChar B' χ) :
    crossingSum h.finite
      {y | y ∈ K.space ∧ vertexMap K (offPartValue B) y = 0 ∧ towardPart K B y ∈ B'} = χ := by
  classical
  obtain ⟨U, hU, hBU⟩ := hB'o
  have hhull : ∀ t ∈ K.faces, (openFace t ∩ B').Nonempty →
      convexHull ℝ (t : Set E) ⊆ B' := fun t ht ⟨y, hyt, hy⟩ ↦
    IsPreconnected.subset_of_inter_isOpen (convex_convexHull ℝ _).isPreconnected
      (h.full t ht (.inr ⟨y, hyt, hB' hy⟩)) hB'c hU hBU ⟨y, openFace_subset_convexHull t hyt, hy⟩
  obtain ⟨L, hL, hLs, hLf⟩ := exists_subcomplex_space h.finite
    (fun y hy ↦ (h.subset (hB' hy)).1) hhull
  set F := h.finite.toFinset
  set A₀ := F.filter fun t : Finset E ↦ convexHull ℝ (t : Set E) ⊆ B'
  have hχA : χ = ∑ t ∈ A₀, (-1 : ℤ) ^ (t.card - 1) := by
    refine hχ.unique ⟨L, hL, hLs, Finset.sum_congr ?_ fun _ _ ↦ rfl⟩
    ext t
    simp [A₀, F, hLf]
  set A := F.filter fun s : Finset E ↦ (s.filter (· ∈ B)).Nonempty ∧
    convexHull ℝ ((s.filter (· ∈ B) : Finset E) : Set E) ⊆ B'
  -- the open stars of the boundary faces have sum zero
  have hA : ∑ s ∈ A, (-1 : ℤ) ^ (s.card - 1) = 0 := by
    have hstar : ∀ t ∈ A₀, ∑ s ∈ F.filter (t ⊆ ·), (-1 : ℤ) ^ (s.card - 1) = 0 := fun t ht ↦ by
      obtain ⟨htF, htB⟩ := Finset.mem_filter.1 ht
      have htK := h.finite.mem_toFinset.1 htF
      obtain ⟨y, hy⟩ := openFace_nonempty (K.nonempty_of_mem_faces htK)
      obtain ⟨V, f, hf, hyV⟩ := h.manifold y (openFace_subset_space htK hy)
      rw [euler_star_eq h.finite hf htK hy hyV,
        if_pos (h.subset (hB' (htB (openFace_subset_convexHull t hy))))]
    have hsets : ∀ t s, t ∈ A₀ ∧ s ∈ F.filter (t ⊆ ·) ↔
        t ∈ (s.filter (· ∈ B)).powerset.erase ∅ ∧ s ∈ A := by
      intro t s
      simp only [A₀, A, F, Finset.mem_filter, Finset.mem_erase, Finset.mem_powerset,
        h.finite.mem_toFinset]
      constructor
      · rintro ⟨⟨htK, htB⟩, hs, hts⟩
        have hts' : t ⊆ s.filter (· ∈ B) := fun v hv ↦
          Finset.mem_filter.2 ⟨hts hv, hB' (htB (subset_convexHull ℝ _ hv))⟩
        obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces htK
        refine ⟨⟨(K.nonempty_of_mem_faces htK).ne_empty, hts'⟩, hs, ⟨v, hts' hv⟩, ?_⟩
        exact IsPreconnected.subset_of_inter_isOpen (convex_convexHull ℝ _).isPreconnected
          (h.convexHull_filter_subset hs ⟨v, hts' hv⟩).2 hB'c hU hBU
          ⟨v, subset_convexHull ℝ _ (hts' hv), htB (subset_convexHull ℝ _ hv)⟩
      · rintro ⟨⟨htne, hts⟩, hs, -, hsB⟩
        exact ⟨⟨K.down_closed hs (hts.trans (Finset.filter_subset _ _))
          (Finset.nonempty_iff_ne_empty.2 htne), (convexHull_mono (Finset.coe_subset.2 hts)).trans
            hsB⟩, hs, hts.trans (Finset.filter_subset _ _)⟩
    have h0 : ∑ t ∈ A₀, ∑ s ∈ F.filter (t ⊆ ·), (-1 : ℤ) ^ (t.card - 1) * (-1) ^ (s.card - 1) =
        0 := Finset.sum_eq_zero fun t ht ↦ by rw [← Finset.mul_sum, hstar t ht, mul_zero]
    rw [Finset.sum_comm' hsets] at h0
    refine Eq.trans (Finset.sum_congr rfl fun s hs ↦ ?_) h0
    have hu := (Finset.mem_filter.1 hs).2.1
    rw [← Finset.sum_mul]
    suffices ∑ t ∈ (s.filter (· ∈ B)).powerset.erase ∅, (-1 : ℤ) ^ (t.card - 1) = 1 by
      rw [this, one_mul]
    have := Finset.sum_powerset_neg_one_pow_card_of_nonempty hu
    rw [← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset _), Finset.card_empty,
      pow_zero] at this
    refine Eq.trans ?_ (neg_eq_iff_eq_neg.2 (eq_neg_of_add_eq_zero_right this))
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_one.2
      (Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 (Finset.ne_of_mem_erase ht)))
    rw [hn, Nat.add_sub_cancel, pow_succ]
    ring
  have hcross : ∀ s ∈ F, (openFace s ∩
      {y | y ∈ K.space ∧ vertexMap K (offPartValue B) y = 0 ∧ towardPart K B y ∈ B'}).Nonempty ↔
      s ∈ A ∧ s ∉ A₀ := by
    intro s hsF
    have hs := h.finite.mem_toFinset.1 hsF
    simp only [A, A₀, Finset.mem_filter, hsF, true_and]
    constructor
    · rintro ⟨y, hys, hyK, hy0, hyB⟩
      have hlt : vertexMap K (offPartValue B) y < 1 / 2 := by rw [hy0]; norm_num
      have hne := (vertexMap_offPartValue_spec hs hys).1.1 hlt
      refine ⟨⟨hne, (h.towardPart_mem_iff hB'c ⟨U, hU, hBU⟩ hs hne hys).1 hyB⟩, fun hsB ↦ ?_⟩
      have := (h.vertexMap_eq_iff hyK).2 (hB' (hsB (openFace_subset_convexHull s hys)))
      rw [hy0] at this
      norm_num at this
    · rintro ⟨⟨hne, hsB⟩, hnot⟩
      have hne' : (s.filter (· ∉ B)).Nonempty := by
        by_contra he
        have hall : s.filter (· ∈ B) = s := Finset.filter_true_of_mem fun v hv ↦
          by_contra fun hvB ↦ he ⟨v, Finset.mem_filter.2 ⟨hv, hvB⟩⟩
        exact hnot (hall ▸ hsB)
      let w : E → ℝ := fun v ↦ if v ∈ B then 1 / (2 * (s.filter (· ∈ B)).card)
        else 1 / (2 * (s.filter (· ∉ B)).card)
      have hc := Nat.cast_pos (α := ℝ) |>.2 hne.card_pos
      have hc' := Nat.cast_pos (α := ℝ) |>.2 hne'.card_pos
      have hw : ∀ v ∈ s, 0 < w v := fun v _ ↦ by
        simp only [w]
        split_ifs <;> positivity
      have hw₁ : ∑ v ∈ s, w v = 1 := by
        simp only [w, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]
        field_simp
        norm_num
      have hys : ∑ v ∈ s, w v • v ∈ openFace s := ⟨w, hw, hw₁, rfl⟩
      have hy0 : vertexMap K (offPartValue B) (∑ v ∈ s, w v • v) = 0 := by
        rw [vertexMap_eq_sum hs (openFace_subset_convexHull s hys),
          Finset.sum_congr rfl fun v hv ↦ by rw [bary_eq_of_pos hs hw hw₁, if_pos hv]]
        simp only [w, offPartValue, smul_eq_mul, ite_mul, mul_ite, Finset.sum_ite,
          Finset.filter_filter, and_self, and_not_self, not_and_self, Finset.sum_const,
          nsmul_eq_mul, Finset.filter_false]
        field_simp
        norm_num
        ring
      exact ⟨_, hys, openFace_subset_space hs hys, hy0,
        (h.towardPart_mem_iff hB'c ⟨U, hU, hBU⟩ hs hne hys).2 hsB⟩
  have hA₀ : A₀ ⊆ A := fun t ht ↦ by
    obtain ⟨htF, htB⟩ := Finset.mem_filter.1 ht
    have hall : t.filter (· ∈ B) = t :=
      Finset.filter_true_of_mem fun v hv ↦ hB' (htB (subset_convexHull ℝ _ hv))
    exact Finset.mem_filter.2 ⟨htF, by
      rw [hall]; exact K.nonempty_of_mem_faces (h.finite.mem_toFinset.1 htF), by rwa [hall]⟩
  rw [crossingSum, Finset.filter_congr hcross, show F.filter (fun s ↦ s ∈ A ∧ s ∉ A₀) = A \ A₀ by
    ext s; simpa [A] using fun h₁ _ _ _ ↦ h₁]
  rw [← Finset.sum_sdiff hA₀, ← hχA] at hA
  rw [eq_neg_of_add_eq_zero_right hA, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_one.2 (Finset.card_pos.2
    (K.nonempty_of_mem_faces (h.finite.mem_toFinset.1
      (Finset.mem_filter.1 (Finset.mem_sdiff.1 hs).1).1)))
  rw [hn, Nat.add_sub_cancel, pow_succ]
  ring

/-- The level over a connected piece is connected. -/
theorem isConnected_level (hconn : _root_.IsConnected B') :
    _root_.IsConnected
      {y | y ∈ K.space ∧ vertexMap K (offPartValue B) y = 0 ∧ towardPart K B y ∈ B'} := by
  classical
  set k := vertexMap K (offPartValue B) with hk
  set W := {y | y ∈ K.space ∧ k y < 1 / 2 ∧ y ∉ B ∧ towardPart K B y ∈ B'}
  obtain ⟨U, hU, hBU⟩ := hB'o
  -- near each point of the piece `W` is connected and not empty
  have hloc : ∀ b ∈ B', ∃ N ∈ 𝓝[K.space] b, IsPreconnected (N ∩ W) ∧
      ∀ b' ∈ B', ∀ N' ∈ 𝓝[K.space] b', N ∈ 𝓝[K.space] b' → (N' ∩ N ∩ W).Nonempty := by
    intro b hb
    have hbX := h.subset (hB' hb)
    obtain ⟨V, f, hf, hbV⟩ := h.manifold b hbX.1
    have hkb : k b < 1 / 2 := by
      rw [hk, (h.vertexMap_eq_iff hbX.1).2 (hB' hb)]; norm_num
    have hev : ∀ᶠ y in 𝓝[K.space] b, k y < 1 / 2 ∧ towardPart K B y ∈ U := by
      have h1 : ∀ᶠ y in 𝓝[K.space] b, k y < 1 / 2 :=
        ((isPiecewiseAffineOn_vertexMap h.finite _).1 b hbX.1).eventually (gt_mem_nhds hkb)
      refine h1.and ?_
      have hc : ContinuousWithinAt (towardPart K B) K.space b :=
        (h.continuousOn_towardPart b ⟨hbX.1, hkb⟩).mono_of_mem_nhdsWithin
          (eventually_mem_nhdsWithin.and h1)
      exact hc.eventually_mem (hU.mem_nhds (by
        rw [h.towardPart_eq_self (hB' hb)]; exact (hBU.subset hb).1))
    obtain ⟨O, hO, hbO, hOev⟩ := mem_nhdsWithin.1 hev
    obtain ⟨Ω, hΩ, hbΩ, -, g, hgc, -, hgm, -, hgf⟩ := hf.exists_param hO
      ⟨⟨hbX.1, hbV⟩, hbO⟩ (c := fun p : {y : Fin 3 → ℝ // 0 ≤ y 0} ↦ p.1) continuous_subtype_val
      Subtype.val_injective isOpen_univ (z₀ := ⟨f b, hf.nonneg ⟨hbX.1, hbV⟩⟩) trivial rfl
      fun z _ ↦ z.2
    obtain ⟨Ω', hΩ', rfl⟩ := isOpen_induced_iff.1 hΩ
    obtain ⟨ε, hε, hεΩ⟩ := Metric.isOpen_iff.1 hΩ' _ hbΩ
    set N := {y | y ∈ K.space ∧ y ∈ V ∧ f y ∈ Metric.ball (f b) ε}
    have hN : ∀ y ∈ N, ∃ z : {y : Fin 3 → ℝ // 0 ≤ y 0}, z ∈ Subtype.val ⁻¹' Ω' ∧
        z.1 = f y ∧ g z = y ∧ y ∈ O := fun y hy ↦ by
      have hz : (⟨f y, hf.nonneg ⟨hy.1, hy.2.1⟩⟩ : {y : Fin 3 → ℝ // 0 ≤ y 0}) ∈
          Subtype.val ⁻¹' Ω' := hεΩ hy.2.2
      have he := hf.injOn (hgm hz).1 ⟨hy.1, hy.2.1⟩ (hgf _ hz)
      exact ⟨_, hz, rfl, he, he ▸ (hgm hz).2⟩
    have hNW : ∀ y ∈ N, y ∈ W ↔ y ∉ plBoundary 3 K.space := fun y hy ↦ by
      obtain ⟨-, -, -, -, hyO⟩ := hN y hy
      obtain ⟨hlt, hyU⟩ := hOev ⟨hyO, hy.1⟩
      exact ⟨fun hyW hyb ↦ hyW.2.2.1 (h.mem_of_lt hyb hlt), fun hyb ↦ ⟨hy.1, hlt,
        fun hyB ↦ hyb (h.subset hyB),
        hBU.superset ⟨hyU, (h.towardPart_spec hy.1 hlt).1⟩⟩⟩
    have hNn : ∀ b' ∈ N, N ∈ 𝓝[K.space] b' := fun b' hb' ↦ by
      have hfc : ContinuousWithinAt f K.space b' :=
        (hf.continuousOn b' ⟨hb'.1, hb'.2.1⟩).mono_of_mem_nhdsWithin
          (inter_mem eventually_mem_nhdsWithin
            (mem_nhdsWithin_of_mem_nhds (hf.isOpen.mem_nhds hb'.2.1)))
      filter_upwards [eventually_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (hf.isOpen.mem_nhds hb'.2.1),
        hfc.eventually_mem (Metric.isOpen_ball.mem_nhds hb'.2.2)] with y h1 h2 h3
      exact ⟨h1, h2, h3⟩
    refine ⟨N, hNn b ⟨hbX.1, hbV, Metric.mem_ball_self hε⟩, ?_, fun b' hb' N' hN' hNb' ↦ ?_⟩
    · have heq : N ∩ W =
          g '' (Subtype.val ⁻¹' (Metric.ball (f b) ε ∩ {z : Fin 3 → ℝ | 0 < z 0})) := by
        ext y
        constructor
        · rintro ⟨hy, hyW⟩
          obtain ⟨z, hz, hzy, hgz, -⟩ := hN y hy
          refine ⟨z, ⟨hzy ▸ hy.2.2, ?_⟩, hgz⟩
          show 0 < z.1 0
          rw [hzy]
          exact (hf.nonneg ⟨hy.1, hy.2.1⟩).lt_of_ne fun h0 ↦
            (hNW y hy).1 hyW ((hf.mem_plBoundary_iff ⟨hy.1, hy.2.1⟩).2 h0.symm)
        · rintro ⟨z, ⟨hzε, hz0⟩, rfl⟩
          have hzm := hgm (hεΩ hzε : z ∈ Subtype.val ⁻¹' Ω')
          have hzN : g z ∈ N := ⟨hzm.1.1, hzm.1.2, by rw [hgf z (hεΩ hzε)]; exact hzε⟩
          refine ⟨hzN, (hNW _ hzN).2 fun hb ↦ ?_⟩
          rw [hf.mem_plBoundary_iff hzm.1, hgf z (hεΩ hzε)] at hb
          exact (ne_of_gt (show 0 < z.1 0 from hz0)) hb
      rw [heq]
      refine IsPreconnected.image ?_ g (hgc.mono fun z hz ↦ hεΩ hz.1)
      rw [← (Topology.IsInducing.subtypeVal
        (t := {z : Fin 3 → ℝ | 0 ≤ z 0})).isPreconnected_image]
      rw [image_preimage_eq_of_subset (f := Subtype.val) (s := Metric.ball (f b) ε ∩ {z | 0 < z 0})
        fun z hz ↦ ⟨⟨z, le_of_lt hz.2⟩, rfl⟩]
      exact ((convex_ball _ _).inter
        (convex_halfSpace_gt (LinearMap.proj (R := ℝ) (0 : Fin 3)).isLinear 0)).isPreconnected
    · have hb'X := (h.subset (hB' hb')).1
      obtain ⟨V', f', hf', hb'V'⟩ := h.manifold b' hb'X
      obtain ⟨O', hO', hb'O', hO'sub⟩ := mem_nhdsWithin.1 (inter_mem hN' hNb')
      obtain ⟨y, ⟨⟨hyX, hyV'⟩, hyO'⟩, hypos⟩ := hf'.exists_pos_mem hO' ⟨⟨hb'X, hb'V'⟩, hb'O'⟩
      have hyN := hO'sub ⟨hyO', hyX⟩
      exact ⟨y, hyN, (hNW y hyN.2).2 fun hb ↦
        hypos.ne' ((hf'.mem_plBoundary_iff ⟨hyX, hyV'⟩).1 hb)⟩
  choose! N hN hNc hNne using hloc
  have hNW : ∀ b ∈ B', (N b ∩ W).Nonempty := fun b hb ↦ by
    obtain ⟨y, hy, hyW⟩ := hNne b hb b hb (N b) (hN b hb) (hN b hb)
    exact ⟨y, hy.2, hyW⟩
  choose! p hp using hNW
  have hlc : ∀ b ∈ B', ∀ᶠ b' in 𝓝[B'] b,
      connectedComponentIn W (p b') = connectedComponentIn W (p b) := by
    intro b hb
    obtain ⟨O, hO, hbO, hOs⟩ := mem_nhdsWithin.1 (hN b hb)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hbO), eventually_mem_nhdsWithin]
      with b' hb'O hb'
    obtain ⟨y, hy, hyW⟩ := hNne b hb b' hb' (N b') (hN b' hb') (mem_nhdsWithin.2 ⟨O, hO, hb'O, hOs⟩)
    rw [connectedComponentIn_eq ((hNc b hb).subset_connectedComponentIn (hp b hb)
      inter_subset_right ⟨hy.2, hyW⟩), connectedComponentIn_eq
      ((hNc b' hb').subset_connectedComponentIn (hp b' hb') inter_subset_right ⟨hy.1, hyW⟩)]
  obtain ⟨⟨b₀, hb₀⟩, hpre⟩ := hconn
  have hconst : ∀ b ∈ B', connectedComponentIn W (p b) = connectedComponentIn W (p b₀) := by
    intro b hb
    have := Subtype.preconnectedSpace hpre
    refine IsLocallyConstant.apply_eq_of_preconnectedSpace
      (f := fun b : B' ↦ connectedComponentIn W (p b))
      ((IsLocallyConstant.iff_eventually_eq _).2 fun b ↦ ?_) ⟨b, hb⟩ ⟨b₀, hb₀⟩
    rw [nhds_subtype_eq_comap_nhdsWithin]
    exact (hlc b b.2).comap _
  have hrun : ∀ y ∈ W, y ∈ connectedComponentIn W (p b₀) := by
    rintro y ⟨hyK, hylt, hyB, hyπ⟩
    set b := towardPart K B y
    obtain ⟨-, hseg⟩ := h.towardPart_spec hyK hylt
    have hray : ∀ t ∈ Ioc (0 : ℝ) 1, (1 - t) • b + t • y ∈ W := fun t ht ↦ by
      obtain ⟨s, hs, hys⟩ := exists_face_mem_openFace K hyK
      have hne := (vertexMap_offPartValue_spec hs hys).1.1 hylt
      have hz : (1 - t) • b + t • y ∈ openFace s := combo_mem_openFace
        (convexHull_mono (Finset.coe_subset.2 (Finset.filter_subset _ _))
          (openFace_subset_convexHull _ ((vertexMap_offPartValue_spec hs hys).2.2.2 hne)))
        hys ht.1 ht.2
      refine ⟨openFace_subset_space hs hz, (hseg _ ⟨1 - t, t, by linarith [ht.2], ht.1.le,
        by ring, rfl⟩).2.trans_lt hylt, fun hzB ↦ hyB ?_, ?_⟩
      · exact h.full s hs (.inr ⟨_, hz, hzB⟩) (openFace_subset_convexHull s hys)
      · exact (h.towardPart_mem_iff hB'c ⟨U, hU, hBU⟩ hs hne hz).2
          ((h.towardPart_mem_iff hB'c ⟨U, hU, hBU⟩ hs hne hys).1 hyπ)
    obtain ⟨O, hO, hbO, hOs⟩ := mem_nhdsWithin.1 (hN b hyπ)
    have hc : Continuous fun t : ℝ ↦ (1 - t) • b + t • y := by fun_prop
    obtain ⟨t, htO, ht⟩ := (((hc.tendsto 0).mono_left nhdsWithin_le_nhds).eventually_mem
      (hO.mem_nhds (by simpa using hbO)) |>.and (Ioc_mem_nhdsGT one_pos)).exists
    have h1 := (hNc b hyπ).subset_connectedComponentIn (hp b hyπ) inter_subset_right
      ⟨hOs ⟨htO, (hray t ht).1⟩, hray t ht⟩
    rw [hconst b hyπ] at h1
    have hyray : y ∈ (fun t : ℝ ↦ (1 - t) • b + t • y) '' Ioc (0 : ℝ) 1 :=
      ⟨1, ⟨one_pos, le_rfl⟩, by simp⟩
    have hsubW : (fun t : ℝ ↦ (1 - t) • b + t • y) '' Ioc (0 : ℝ) 1 ⊆ W := image_subset_iff.2 hray
    rw [connectedComponentIn_eq h1]
    exact (isPreconnected_Ioc.image _ hc.continuousOn).subset_connectedComponentIn ⟨t, ht, rfl⟩
      hsubW hyray
  have hW : IsPreconnected W := by
    rw [show W = connectedComponentIn W (p b₀) from
      subset_antisymm hrun (connectedComponentIn_subset _ _)]
    exact isPreconnected_connectedComponentIn
  have hP : ∀ s ∈ K.faces, ∀ v ∈ s, (1 / 2 : ℝ) ≤ |offPartValue B v| := fun s _ v _ ↦ by
    unfold offPartValue
    split_ifs <;> norm_num
  have h0 : |(0 : ℝ)| < 1 / 2 := by norm_num
  have hband : ∀ y ∈ W, |k y| < 1 / 2 := fun y hy ↦ by
    obtain ⟨s, hs, hys⟩ := exists_face_mem_openFace K hy.1
    exact abs_lt.2 ⟨(vertexMap_offPartValue_spec hs hys).2.2.1.lt_of_ne
      fun he ↦ hy.2.2.1 ((h.vertexMap_eq_iff hy.1).1 he.symm), hy.2.1⟩
  have himg : (fun y ↦ levelFlow K (offPartValue B) y 0) '' W =
      {y | y ∈ K.space ∧ k y = 0 ∧ towardPart K B y ∈ B'} := by
    refine subset_antisymm ?_ fun y ⟨hyK, hy0, hyπ⟩ ↦ ?_
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨hface, hlev, -⟩ := levelFlow_spec hP hy.1 (hband y hy) h0
      obtain ⟨s, hs, hys⟩ := exists_face_mem_openFace K hy.1
      have hne := (vertexMap_offPartValue_spec hs hys).1.1 hy.2.1
      exact ⟨openFace_subset_space hs (hface s hs hys), hlev,
        (h.towardPart_mem_iff hB'c ⟨U, hU, hBU⟩ hs hne (hface s hs hys)).2
          ((h.towardPart_mem_iff hB'c ⟨U, hU, hBU⟩ hs hne hys).1 hy.2.2.2)⟩
    · refine ⟨y, ⟨hyK, by rw [hy0]; norm_num, fun hyB ↦ ?_, hyπ⟩, ?_⟩
      · have := (h.vertexMap_eq_iff hyK).2 hyB
        rw [← hk, hy0] at this
        norm_num at this
      · show levelFlow K (offPartValue B) y 0 = y
        conv_lhs => rw [← hy0]
        exact levelFlow_self
  rw [← himg]
  refine IsConnected.image ⟨⟨p b₀, (hp b₀ hb₀).2⟩, hW⟩ _ ?_
  exact (continuousOn_levelFlow hP h.finite).comp (continuousOn_id.prodMk continuousOn_const)
    fun y hy ↦ ⟨⟨hy.1, hband y hy⟩, trivial⟩

end IsBoundaryPart

/-- A compact open part of the boundary of a polyhedral 3-manifold has a parallel level: in some
subdivision a function affine on the faces, never zero at vertices, is `-1/2` on the part, and
where it is at most `1/4` it retracts onto the part along segments. Over each connected open and
closed piece the level zero is connected with the Euler characteristic of the piece as crossing
sum. -/
theorem exists_collar_level (hK : K.faces.Finite) (hX : IsPLManifoldSet 3 K.space)
    (hB : B ⊆ plBoundary 3 K.space) (hBc : IsCompact B)
    (hBo : ∃ U, IsOpen U ∧ B = U ∩ plBoundary 3 K.space) :
    ∃ (K' : SimplicialComplex ℝ E) (hK' : K'.faces.Finite) (P : E → ℝ) (π : E → E),
      IsSubdivision K' K ∧ (∀ v, P v ≠ 0) ∧ (∀ b ∈ B, vertexMap K' P b = -(1 / 2)) ∧
      {y | y ∈ K'.space ∧ vertexMap K' P y ≤ 1 / 4} ∩ plBoundary 3 K.space = B ∧
      (ContinuousOn π {y | y ∈ K'.space ∧ vertexMap K' P y ≤ 1 / 4} ∧
        MapsTo π {y | y ∈ K'.space ∧ vertexMap K' P y ≤ 1 / 4} B ∧ EqOn π id B ∧
        ∀ y ∈ {y | y ∈ K'.space ∧ vertexMap K' P y ≤ 1 / 4},
          segment ℝ (π y) y ⊆ {y | y ∈ K'.space ∧ vertexMap K' P y ≤ 1 / 4}) ∧
      ∀ B' ⊆ B, _root_.IsConnected B' → IsClosed B' → (∃ U, IsOpen U ∧ B' = U ∩ B) →
        _root_.IsConnected {y | y ∈ K'.space ∧ vertexMap K' P y = 0 ∧ π y ∈ B'} ∧
        ∀ χ, HasPLEulerChar B' χ →
          crossingSum hK' {y | y ∈ K'.space ∧ vertexMap K' P y = 0 ∧ π y ∈ B'} = χ := by
  obtain ⟨K', hsub, h⟩ := exists_subdivision_isBoundaryPart hK hX hB hBc hBo
  have hlt : ∀ {y}, vertexMap K' (offPartValue B) y ≤ 1 / 4 →
      vertexMap K' (offPartValue B) y < 1 / 2 := fun hy ↦ hy.trans_lt (by norm_num)
  refine ⟨K', h.finite, offPartValue B, towardPart K' B, hsub, fun v ↦ ?_,
    fun b hb ↦ (h.vertexMap_eq_iff (h.subset hb).1).2 hb, ?_,
    ⟨h.continuousOn_towardPart.mono fun y hy ↦ ⟨hy.1, hlt hy.2⟩,
      fun y hy ↦ (h.towardPart_spec hy.1 (hlt hy.2)).1, fun y hy ↦ h.towardPart_eq_self hy,
      fun y hy z hz ↦ ⟨((h.towardPart_spec hy.1 (hlt hy.2)).2 z hz).1,
        ((h.towardPart_spec hy.1 (hlt hy.2)).2 z hz).2.trans hy.2⟩⟩,
    fun B' hB' hconn hcl hop ↦ ⟨h.isConnected_level hB' hcl hop hconn,
      fun χ hχ ↦ h.crossingSum_eq hB' hcl hop hχ⟩⟩
  · unfold offPartValue
    split_ifs <;> norm_num
  · rw [← hsub.space_eq]
    refine subset_antisymm (fun y hy ↦ h.mem_of_lt hy.2 (hlt hy.1.2)) fun y hy ↦
      ⟨⟨(h.subset hy).1, ?_⟩, h.subset hy⟩
    rw [(h.vertexMap_eq_iff (h.subset hy).1).2 hy]
    norm_num

end Canon
