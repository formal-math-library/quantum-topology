import Canon.Other.Proofs.Lemmas.Manifold.PL.CellUnion

/-!
# The complement of an open band

Let a function affine on the faces of a complex on a 3-manifold avoid zero at the vertices, and
let `S` be a compact open part of its level zero. For a suitable width the manifold without the
open band at `S` is again a manifold, whose boundary consists of the two rims of the band and what
is left of the old boundary; a subdivision has these pieces and the closed band as unions of
cells.
-/

open Set Topology Geometry

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {K : SimplicialComplex ℝ E}

/-- A complex has a subdivision in which each closed face is on one side of each of given levels
of a function affine on the faces. -/
theorem exists_subdivision_levels (hK : K.faces.Finite) (P : E → ℝ) (T : Finset ℝ) :
    ∃ L : SimplicialComplex ℝ E, L.faces.Finite ∧ IsSubdivision L K ∧
      ∀ u ∈ L.faces, ∀ t ∈ T, ∀ y ∈ openFace u,
        (t ≤ vertexMap K P y → ∀ z ∈ convexHull ℝ (u : Set E), t ≤ vertexMap K P z) ∧
        (vertexMap K P y ≤ t → ∀ z ∈ convexHull ℝ (u : Set E), vertexMap K P z ≤ t) := by
  classical
  choose g hg using fun s : K.faces ↦ exists_affine_interpolation (K.indep s.2) P
  have := hK.fintype
  let Φ : Finset (E →ᴬ[ℝ] ℝ) := (Finset.univ ×ˢ T).image fun st : K.faces × ℝ ↦
    g st.1 - ContinuousAffineMap.const ℝ E st.2
  obtain ⟨L, hL, hsub, hsign, -⟩ := exists_subdivision hK Φ (S := ∅) finite_empty
  refine ⟨L, hL, hsub, fun u hu t ht y hy ↦ ?_⟩
  obtain ⟨s, hs, hus⟩ := hsub.exists_face u hu
  have hsub' := convexHull_min hus (convex_convexHull ℝ _)
  have hval : ∀ z ∈ convexHull ℝ (u : Set E), vertexMap K P z = g ⟨s, hs⟩ z := fun z hz ↦
    vertexMap_eq_affine hs (hsub' hz) (hg ⟨s, hs⟩)
  have hφ : g ⟨s, hs⟩ - ContinuousAffineMap.const ℝ E t ∈ Φ :=
    Finset.mem_image.2 ⟨(⟨s, hs⟩, t), Finset.mem_product.2 ⟨Finset.mem_univ _, ht⟩, rfl⟩
  have hsgn : ∀ z ∈ openFace u,
      SignType.sign (g ⟨s, hs⟩ z - t) = SignType.sign (g ⟨s, hs⟩ y - t) := fun z hz ↦ by
    simpa using hsign u hu _ hφ z hz y hy
  have hyu := openFace_subset_convexHull u hy
  constructor
  · intro h z hz
    rw [hval y hyu] at h
    rw [hval z hz]
    by_contra! hlt
    obtain ⟨w, hw, hwlt⟩ :=
      exists_mem_openFace_inter hz (isOpen_lt (g ⟨s, hs⟩).continuous continuous_const) hlt
    have := hsgn w hw
    rw [sign_neg (sub_neg.2 (show g ⟨s, hs⟩ w < t from hwlt)), eq_comm, sign_eq_neg_one_iff] at this
    linarith
  · intro h z hz
    rw [hval y hyu] at h
    rw [hval z hz]
    by_contra! hlt
    obtain ⟨w, hw, hwlt⟩ :=
      exists_mem_openFace_inter hz (isOpen_lt continuous_const (g ⟨s, hs⟩).continuous) hlt
    have := hsgn w hw
    rw [sign_pos (sub_pos.2 (show t < g ⟨s, hs⟩ w from hwlt)), eq_comm, sign_eq_one_iff] at this
    linarith

/-- Outside the open band of some width at a compact open part of the level zero the manifold is a
manifold, with the rims of the band and the old boundary there as boundary; in some subdivision
this complement, the rims and the closed band are unions of cells. -/
theorem exists_band_complement (hK : K.faces.Finite) (hX : IsPLManifoldSet 3 K.space) {P : E → ℝ}
    {η : ℝ} (hη : 0 < η) (hP : ∀ s ∈ K.faces, ∀ v ∈ s, η ≤ |P v|) {S : Set E} (hSc : IsCompact S)
    (hSo : ∃ U, IsOpen U ∧ S = U ∩ {y | y ∈ K.space ∧ vertexMap K P y = 0}) :
    ∃ r, 0 < r ∧ r < η ∧ ∃ L : SimplicialComplex ℝ E, L.faces.Finite ∧ IsSubdivision L K ∧
      (∀ t : ℝ, t = r ∨ t = -r →
        IsCellUnion L {x | x ∈ levelBand K P η S ∧ vertexMap K P x = t}) ∧
      IsCellUnion L {x | x ∈ levelBand K P η S ∧ |vertexMap K P x| ≤ r} ∧
      IsCellUnion L (K.space \ {x | x ∈ levelBand K P η S ∧ |vertexMap K P x| < r}) ∧
      IsPLManifoldSet 3 (K.space \ {x | x ∈ levelBand K P η S ∧ |vertexMap K P x| < r}) ∧
      plBoundary 3 (K.space \ {x | x ∈ levelBand K P η S ∧ |vertexMap K P x| < r}) =
        {x | x ∈ levelBand K P η S ∧ |vertexMap K P x| = r} ∪
          plBoundary 3 K.space \ {x | x ∈ levelBand K P η S ∧ |vertexMap K P x| < r} := by
  classical
  -- a connected part of the band is in the band of `S` as soon as it meets it
  have hall : ∀ C : Set E, IsPreconnected C → C ⊆ K.space →
      (∀ z ∈ C, |vertexMap K P z| < η) → ∀ y ∈ C, y ∈ levelBand K P η S →
      C ⊆ levelBand K P η S := fun C hC hCK hCη y hy hyS ↦
    subset_levelBand_of_isPreconnected hK hP hSc.isClosed hSo hC
      (fun z hz ↦ ⟨hCK hz, hCη z hz⟩) ⟨y, hy, hyS⟩
  set c := η / 2 with hc
  have hc0 : 0 < c := half_pos hη
  have hcη : c < η := half_lt_self hη
  -- the function which is `|vertexMap K P|` near `S` and constant elsewhere, on a subdivision
  let g : E → ℝ := fun x ↦ if x ∈ levelBand K P η S then min |vertexMap K P x| c else c
  obtain ⟨K₁, hK₁, hsub₁, hlev₁⟩ := exists_subdivision_levels hK P {0, c, -c}
  have hg : ∀ y ∈ K₁.space, vertexMap K₁ g y = g y := by
    intro y hy
    obtain ⟨u, hu, hyu⟩ := exists_face_mem_openFace K₁ hy
    obtain ⟨s, hs, hus⟩ := hsub₁.exists_face u hu
    have hus' := convexHull_min hus (convex_convexHull ℝ _)
    obtain ⟨a, ha⟩ := exists_affine_interpolation (K.indep hs) P
    have hval : ∀ z ∈ convexHull ℝ (u : Set E), vertexMap K P z = a z := fun z hz ↦
      vertexMap_eq_affine hs (hus' hz) ha
    have hyc := openFace_subset_convexHull u hyu
    suffices ∃ b : E →ᴬ[ℝ] ℝ, ∀ z ∈ convexHull ℝ (u : Set E), g z = b z by
      obtain ⟨b, hb⟩ := this
      rw [vertexMap_eq_affine hu hyc fun v hv ↦ (hb v (subset_convexHull ℝ _ hv)).symm, hb y hyc]
    have hconst : (∀ z ∈ convexHull ℝ (u : Set E), g z = c) →
        ∃ b : E →ᴬ[ℝ] ℝ, ∀ z ∈ convexHull ℝ (u : Set E), g z = b z :=
      fun h ↦ ⟨ContinuousAffineMap.const ℝ E c, fun z hz ↦ by simp [h z hz]⟩
    rcases le_or_gt c |vertexMap K P y| with h | h
    · refine hconst fun z hz ↦ ?_
      have : c ≤ |vertexMap K P z| := by
        rcases le_abs'.1 h with h | h
        · exact le_abs'.2 (.inl ((hlev₁ u hu (-c) (by simp) y hyu).2 h z hz))
        · exact le_abs'.2 (.inr ((hlev₁ u hu c (by simp) y hyu).1 h z hz))
      simp only [g, min_eq_right this, ite_self]
    obtain ⟨h1, h2⟩ := abs_lt.1 h
    have habs : ∀ z ∈ convexHull ℝ (u : Set E), |vertexMap K P z| ≤ c := fun z hz ↦
      abs_le.2 ⟨(hlev₁ u hu (-c) (by simp) y hyu).1 h1.le z hz,
        (hlev₁ u hu c (by simp) y hyu).2 h2.le z hz⟩
    have hsame : ∀ z ∈ convexHull ℝ (u : Set E),
        z ∈ levelBand K P η S → convexHull ℝ (u : Set E) ⊆ levelBand K P η S := fun z hz hzS ↦
      hall _ (convex_convexHull ℝ _).isPreconnected
        (fun w hw ↦ K.convexHull_subset_space hs (hus' hw))
        (fun w hw ↦ (habs w hw).trans_lt hcη) z hz hzS
    by_cases hyS : y ∈ levelBand K P η S
    · rcases le_total 0 (vertexMap K P y) with h0 | h0
      · refine ⟨a, fun z hz ↦ ?_⟩
        rw [show g z = min |vertexMap K P z| c from if_pos (hsame y hyc hyS hz),
          min_eq_left (habs z hz), abs_of_nonneg ((hlev₁ u hu 0 (by simp) y hyu).1 h0 z hz),
          hval z hz]
      · refine ⟨-a, fun z hz ↦ ?_⟩
        rw [show g z = min |vertexMap K P z| c from if_pos (hsame y hyc hyS hz),
          min_eq_left (habs z hz), abs_of_nonpos ((hlev₁ u hu 0 (by simp) y hyu).2 h0 z hz),
          hval z hz, ContinuousAffineMap.neg_apply]
    · exact hconst fun z hz ↦ if_neg fun hzS ↦ hyS (hsame z hz hzS hyc)
  -- a width which no vertex attains
  obtain ⟨r, ⟨hr0, hrc⟩, hrv⟩ :=
    (Ioo_infinite hc0).exists_notMem_finset ((hK₁.toFinset.biUnion id).image g)
  have hrη : r < η := hrc.trans hcη
  have hgr : ∀ x ∈ K.space,
      (r ≤ g x ↔ ¬ (x ∈ levelBand K P η S ∧ |vertexMap K P x| < r)) ∧
      (g x = r ↔ x ∈ levelBand K P η S ∧ |vertexMap K P x| = r) := by
    intro x _
    simp only [g]
    split_ifs with h
    · simp only [h, true_and, not_lt, le_min_iff, hrc.le, and_true]
      refine ⟨fun e ↦ ?_, fun e ↦ by rw [e, min_eq_left hrc.le]⟩
      rcases min_choice |vertexMap K P x| c with e' | e' <;> rw [e'] at e
      · exact e
      · exact absurd e hrc.ne'
    · simp [h, hrc.le, hrc.ne']
  have hW : K.space \ {x | x ∈ levelBand K P η S ∧ |vertexMap K P x| < r} =
      {x | x ∈ K₁.space ∧ r ≤ vertexMap K₁ g x} := by
    ext x
    rw [mem_sdiff, mem_ofPred_eq, mem_ofPred_eq, hsub₁.space_eq]
    exact and_congr_right fun hx ↦ by rw [hg x (hsub₁.space_eq.symm ▸ hx)]; exact (hgr x hx).1.symm
  have hX₁ : IsPLManifoldSet 3 K₁.space := hsub₁.space_eq ▸ hX
  obtain ⟨hWm, hWb⟩ := isPLManifoldSet_superlevel (n := 3) (P := g) (c := r) hK₁
    (fun t ht v hv e ↦ hrv (Finset.mem_image.2
      ⟨v, Finset.mem_biUnion.2 ⟨t, hK₁.mem_toFinset.2 ht, hv⟩, e⟩))
    fun x hx _ ↦ hX₁ x hx
  refine ⟨r, hr0, hrη, ?_⟩
  obtain ⟨L, hL, hsub, hlev⟩ := exists_subdivision_levels hK P {r, -r}
  have hband : ∀ u ∈ L.faces, ∀ y ∈ openFace u, |vertexMap K P y| ≤ r →
      (∀ z ∈ convexHull ℝ (u : Set E), |vertexMap K P z| ≤ r) ∧
      (y ∈ levelBand K P η S → convexHull ℝ (u : Set E) ⊆ levelBand K P η S) ∧
      ((convexHull ℝ (u : Set E) ∩ levelBand K P η S).Nonempty → y ∈ levelBand K P η S) := by
    intro u hu y hy h
    obtain ⟨h1, h2⟩ := abs_le.1 h
    have habs : ∀ z ∈ convexHull ℝ (u : Set E), |vertexMap K P z| ≤ r := fun z hz ↦
      abs_le.2 ⟨(hlev u hu (-r) (by simp) y hy).1 h1 z hz,
        (hlev u hu r (by simp) y hy).2 h2 z hz⟩
    have key : ∀ z ∈ convexHull ℝ (u : Set E), z ∈ levelBand K P η S →
        convexHull ℝ (u : Set E) ⊆ levelBand K P η S := fun z hz hzS ↦
      hall _ (convex_convexHull ℝ _).isPreconnected
        (hsub.space_eq ▸ L.convexHull_subset_space hu) (fun w hw ↦ (habs w hw).trans_lt hrη)
        z hz hzS
    exact ⟨habs, key y (openFace_subset_convexHull u hy),
      fun ⟨z, hz, hzS⟩ ↦ key z hz hzS (openFace_subset_convexHull u hy)⟩
  refine ⟨L, hL, hsub, fun t ht ↦ ⟨fun x hx ↦ hsub.space_eq.superset hx.1.1, ?_⟩,
    ⟨fun x hx ↦ hsub.space_eq.superset hx.1.1, ?_⟩,
    ⟨sdiff_subset.trans hsub.space_eq.superset, ?_⟩, hW ▸ hWm, ?_⟩
  · rintro u hu ⟨y, hy, hyS, hyt⟩ z hz
    have h : |vertexMap K P y| ≤ r := by
      rw [hyt]; rcases ht with rfl | rfl <;> simp [abs_of_pos hr0]
    refine ⟨(hband u hu y hy h).2.1 hyS hz, le_antisymm ?_ ?_⟩
    · exact (hlev u hu t (by simpa using ht) y hy).2 hyt.le z hz
    · exact (hlev u hu t (by simpa using ht) y hy).1 hyt.ge z hz
  · rintro u hu ⟨y, hy, hyS, h⟩ z hz
    exact ⟨(hband u hu y hy h).2.1 hyS hz, (hband u hu y hy h).1 z hz⟩
  · rintro u hu ⟨y, hy, hyK, hyn⟩ z hz
    refine ⟨hsub.space_eq ▸ L.convexHull_subset_space hu hz, fun ⟨hzS, hzr⟩ ↦ ?_⟩
    obtain ⟨hz1, hz2⟩ := abs_lt.1 hzr
    rcases le_or_gt r |vertexMap K P y| with h | h
    · rcases le_abs'.1 h with h | h
      · linarith [(hlev u hu (-r) (by simp) y hy).2 h z hz]
      · linarith [(hlev u hu r (by simp) y hy).1 h z hz]
    · exact hyn ⟨(hband u hu y hy h.le).2.2 ⟨z, hz, hzS⟩, h⟩
  · rw [hW, hWb, hsub₁.space_eq]
    ext x
    simp only [mem_union, mem_inter_iff, mem_ofPred_eq, mem_sdiff]
    refine or_congr ⟨fun ⟨hx, e⟩ ↦ ?_, fun h ↦ ⟨h.1.1, ?_⟩⟩
      (and_congr_right fun hx ↦ ?_)
    · rw [hg x (hsub₁.space_eq.symm ▸ hx)] at e
      exact (hgr x hx).2.1 e
    · rw [hg x (hsub₁.space_eq.symm ▸ h.1.1)]
      exact (hgr x h.1.1).2.2 h
    · rw [hg x (hsub₁.space_eq.symm ▸ hx.1)]
      exact (hgr x hx.1).1

end Canon
