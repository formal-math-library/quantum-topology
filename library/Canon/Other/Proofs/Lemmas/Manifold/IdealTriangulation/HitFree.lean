import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.BoundaryEdges
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.ChordUnique
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.DevelopedPairs
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.HitPieces

/-!
# Paths without hits and the edges sharing a cusp pair

A path without hits runs in one face between two corners, so on every sheet it has a lift joining
these corners: it has all cusp pairs of the side between them. Two edges of a triangulation with a
common cusp pair are one edge, and an isotopy relative to the marked points keeps the open
boundary edges.

## Main results

* `Canon.IdealTriangulation.IsFacePiece.exists_liftJoins`
* `Canon.IdealTriangulation.edge_eq_of_mem_cuspPairs`
* `Canon.IdealTriangulation.isotopy_mem_inner_of_isBoundary`,
  `Canon.IdealTriangulation.image_inner_of_isBoundary`
-/

noncomputable section

open scoped Manifold Topology unitInterval
open Set Filter

namespace Canon.IdealTriangulation

variable {S : MarkedSurface} {T T' : IdealTriangulation S}

/-- On every sheet a piece of the whole path between two corners has a lift joining them. -/
theorem IsFacePiece.exists_liftJoins {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    {w : Fin T.numFaces → Fin 3 → Equiv.Perm A} {γ : ℝ → S.carrier} {f : Fin T.numFaces}
    {z : ℝ → EuclideanSpace ℝ (Fin 2)} (h : T.IsFacePiece γ f 0 1 z) (hγ : IsMarkedPath γ)
    {n n' : Fin 3} (h₀ : z 0 = stdTriangleVertex n) (h₁ : z 1 = stdTriangleVertex n') (a : A) :
    ∃ G, T.LiftJoins w γ G (T.cuspMk w f n a) (T.cuspMk w f n' a) := by
  classical
  have hmem : ∀ s ∈ Ioo (0 : ℝ) 1, γ s ∈ T.openFace f := fun s hs => by
    rw [← h.face_eq s (Ioo_subset_Icc_self hs)]
    exact mem_image_of_mem _ (h.mapsTo hs)
  let x : Ioo (0 : ℝ) 1 → S.punctured := fun s => ⟨γ s, hγ.notMem_marked s s.2⟩
  let L : Ioo (0 : ℝ) 1 → T.CrossingSpace w := fun s => T.sheetPoint w (.inl f) (x s) a
  have hx : ∀ s, x s ∈ T.chartSet (.inl f) := fun s => hmem s s.2
  have hL : Continuous L :=
    ((T.crossingCore w).localTriv
      (.inl f)).toOpenPartialHomeomorph.continuousOn_symm.comp_continuous
      (((hγ.continuousOn.comp_continuous continuous_subtype_val fun s =>
        Ioo_subset_Icc_self s.2).subtype_mk _).prodMk continuous_const)
      fun s => ⟨hx s, mem_univ _⟩
  let G : ℝ → T.CrossingSpace w := fun s =>
    if hs : s ∈ Ioo (0 : ℝ) 1 then L ⟨s, hs⟩ else L ⟨1 / 2, by norm_num⟩
  have hG : ∀ s (hs : s ∈ Ioo (0 : ℝ) 1), G s = L ⟨s, hs⟩ := fun s hs => dif_pos hs
  have hproj : ∀ s ∈ Ioo (0 : ℝ) 1, (T.crossingProj w (G s)).1 = γ s := fun s hs => by
    rw [hG s hs]
    exact congrArg Subtype.val (T.crossingProj_sheetPoint w (hx ⟨s, hs⟩) a)
  have hcorner : ∀ {m : Fin 3} {l : Filter ℝ}, Ioo (0 : ℝ) 1 ∈ l → Tendsto z l
      (𝓝 (stdTriangleVertex m)) → ∀ᶠ s in l, T.HasCusp w (G s) (T.cuspMk w f m a) := by
    intro m l hl hlim
    have hd : ∀ᶠ s in l, 1 - T.depth < stdTriangleCoord m (z s) :=
      ((continuous_stdTriangleCoord m).tendsto _ |>.comp hlim).eventually (lt_mem_nhds (by
        rw [stdTriangleCoord_vertex, if_pos rfl]; linarith [T.isSmallDepth_depth.1]))
    filter_upwards [hd, hl] with s hs hsI
    refine ⟨((f, m), a), ⟨z s, ?_, hs, .inl ⟨h.mapsTo hsI, ?_⟩⟩, rfl⟩
    · rw [h.face_eq s (Ioo_subset_Icc_self hsI), hproj s hsI]
    · rw [hG s hsI]
      exact T.sheet_sheetPoint w (hx ⟨s, hsI⟩) a
  have hlim : ∀ {e : ℝ} {l : Filter ℝ}, l ≤ 𝓝 e → Ioo (0 : ℝ) 1 ∈ l → e ∈ Icc (0 : ℝ) 1 →
      Tendsto z l (𝓝 (z e)) := fun hle hl he =>
    Tendsto.mono_left (h.continuousOn _ he)
      (le_inf hle (le_principal_iff.2 (mem_of_superset hl Ioo_subset_Icc_self)))
  refine ⟨G, ?_, hproj, hcorner (Ioo_mem_nhdsGT one_pos) (h₀ ▸ hlim nhdsWithin_le_nhds
    (Ioo_mem_nhdsGT one_pos) (left_mem_Icc.2 zero_le_one)), hcorner
    (Ioo_mem_nhdsLT zero_lt_one) (h₁ ▸ hlim nhdsWithin_le_nhds (Ioo_mem_nhdsLT zero_lt_one)
      (right_mem_Icc.2 zero_le_one))⟩
  rw [continuousOn_iff_continuous_domRestrict]
  exact hL.congr fun s => (hG _ s.2).symm

/-- Under an isotopy relative to the marked points a point that is not marked stays so. -/
lemma isotopy_notMem_marked {F : I × S.carrier ≃ₜ I × S.carrier} (hF : ∀ z, (F z).1 = z.1)
    (hFm : ∀ t, ∀ p ∈ S.marked, F (t, p) = (t, p)) {x : S.carrier} (hxm : x ∉ S.marked) (t : I) :
    (F (t, x)).2 ∉ S.marked := fun h => hxm (by
  have e : (t, x) = (t, (F (t, x)).2) := F.injective
    ((Prod.ext (hF _) rfl : F (t, x) = (t, (F (t, x)).2)).trans (hFm t _ h).symm)
  rw [show x = (F (t, x)).2 from congrArg Prod.snd e]
  exact h)

/-- Under an isotopy relative to the marked points a point of an open boundary edge stays on it. -/
theorem isotopy_mem_inner_of_isBoundary {F : I × S.carrier ≃ₜ I × S.carrier}
    (hF : ∀ z, (F z).1 = z.1) (hF₀ : ∀ x, F (0, x) = (0, x))
    (hFm : ∀ t, ∀ p ∈ S.marked, F (t, p) = (t, p)) {i : Fin T.numEdges}
    (hi : (T.edge i).IsBoundary) {x : S.carrier} (hx : x ∈ (T.edge i).inner) (t : I) :
    (F (t, x)).2 ∈ (T.edge i).inner := by
  have hxm : x ∉ S.marked := by
    obtain ⟨s, hs, rfl⟩ := hx
    exact (T.edge i).notMem_marked s hs
  set p : I → S.carrier := fun t => (F (t, x)).2
  have hp : Continuous p := continuous_snd.comp (F.continuous.comp (Continuous.prodMk_left x))
  have hpm : ∀ t, p t ∉ S.marked := isotopy_notMem_marked hF hFm hxm
  have hcov : ∀ t, ∃ j, (T.edge j).IsBoundary ∧ p t ∈ (T.edge j).inner := fun t => by
    let h : S.carrier ≃ₜ S.carrier :=
      { toFun := fun y => (F (t, y)).2
        invFun := fun y => (F.symm (t, y)).2
        left_inv := fun y => by
          show (F.symm (t, (F (t, y)).2)).2 = y
          rw [show ((t, (F (t, y)).2) : I × S.carrier) = F (t, y) from
              Prod.ext (hF (t, y)).symm rfl,
            F.symm_apply_apply]
        right_inv := fun y => by
          show (F (t, (F.symm (t, y)).2)).2 = y
          have e : (F.symm (t, y)).1 = t := by
            have := hF (F.symm (t, y))
            rwa [F.apply_symm_apply, eq_comm] at this
          rw [show ((t, (F.symm (t, y)).2) : I × S.carrier) = F.symm (t, y) from
            Prod.ext e.symm rfl, F.apply_symm_apply]
        continuous_toFun := continuous_snd.comp (F.continuous.comp (Continuous.prodMk_right t))
        continuous_invFun :=
          continuous_snd.comp (F.symm.continuous.comp (Continuous.prodMk_right t)) }
    have hb : (𝓡∂ 2).IsBoundaryPoint (p t) := ((𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint
      (p t)).resolve_left fun hint => by
        have := isInteriorPoint_homeomorph h.symm hint
        rw [show h.symm (p t) = x from h.symm_apply_apply x] at this
        exact (𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left this (hi hx)
    rcases T.cover (p t) with h' | ⟨j, hj⟩ | ⟨f, h'⟩
    · exact absurd h' (hpm t)
    · exact ⟨j, (T.edge j).isInterior_or_isBoundary.resolve_left fun hint =>
        (𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left (hint hj) hb, hj⟩
    · exact absurd hb ((𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left
        (T.isInteriorPoint_of_mem_openFace h'))
  have hclosed : ∀ j, IsClosed (p ⁻¹' (T.edge j).image) := fun j =>
    (isCompact_Icc.image_of_continuousOn (T.edge j).continuousOn).isClosed.preimage hp
  have hinner : ∀ {j t}, p t ∈ (T.edge j).image → p t ∈ (T.edge j).inner := by
    rintro j t ⟨s, hs, e⟩
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with rfl | rfl | hs'
    exacts [absurd (e ▸ (T.edge j).zero_mem) (hpm t), absurd (e ▸ (T.edge j).one_mem) (hpm t),
      ⟨s, hs', e⟩]
  have hopen : IsOpen (p ⁻¹' (T.edge i).image) := by
    rw [← isClosed_compl_iff]
    have : (p ⁻¹' (T.edge i).image)ᶜ = ⋃ j : {j // j ≠ i}, p ⁻¹' (T.edge j).image := by
      ext t
      simp only [mem_compl_iff, mem_preimage, mem_iUnion, Subtype.exists, exists_prop]
      refine ⟨fun h => ?_, fun ⟨j, hj, hjt⟩ h =>
        (T.edge_disjoint hj).notMem_of_mem_left (hinner hjt) (hinner h)⟩
      obtain ⟨j, -, hj⟩ := hcov t
      exact ⟨j, fun e => h (e ▸ image_mono Ioo_subset_Icc_self hj),
        image_mono Ioo_subset_Icc_self hj⟩
    rw [this]
    exact isClosed_iUnion_of_finite fun j => hclosed _
  have h0 : p 0 = x := congrArg Prod.snd (hF₀ x)
  have hall := IsClopen.eq_univ ⟨hclosed i, hopen⟩
    ⟨0, show p 0 ∈ _ from h0.symm ▸ image_mono Ioo_subset_Icc_self hx⟩
  exact hinner (show p t ∈ _ from (hall.symm ▸ mem_univ _ : t ∈ p ⁻¹' (T.edge i).image))

/-- An isotopy relative to the marked points maps every open boundary edge to itself. -/
theorem image_inner_of_isBoundary {φ : S.carrier ≃ₜ S.carrier}
    (hφ : MarkedSurface.IsIsotopicToId φ) {i : Fin T.numEdges} (hi : (T.edge i).IsBoundary) :
    φ '' (T.edge i).inner = (T.edge i).inner := by
  suffices key : ∀ {φ : S.carrier ≃ₜ S.carrier}, MarkedSurface.IsIsotopicToId φ →
      φ '' (T.edge i).inner ⊆ (T.edge i).inner by
    refine (key hφ).antisymm fun x hx => ⟨φ.symm x, key hφ.symm (mem_image_of_mem _ hx), by simp⟩
  intro φ ⟨F, hF, hF₀, hF₁, hFm⟩
  rintro _ ⟨x, hx, rfl⟩
  simpa [hF₁] using T.isotopy_mem_inner_of_isBoundary hF hF₀ hFm hi hx 1

variable [TopologicalSpace ModularWord] [DiscreteTopology ModularWord]

/-- Two edges of a triangulation with a common cusp pair are one edge. -/
theorem edge_eq_of_mem_cuspPairs {j j' : Fin T'.numEdges} {z : Sym2 (T.Cusp T.fareyCocycle)}
    (h : z ∈ T.cuspPairs T.fareyCocycle (T'.edge j))
    (h' : z ∈ T.cuspPairs T.fareyCocycle (T'.edge j')) : j = j' := by
  obtain ⟨G, c, c', hG, rfl⟩ := h
  obtain ⟨L, e, e', hL, he⟩ := h'
  have hm : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  obtain ⟨f, y, b, hp⟩ := exists_inPiece (G (1 / 2))
  obtain ⟨d, hd⟩ : ∃ d, T.IsNode d f b := by
    refine ⟨T.gluing.develop (f, 0) b⁻¹, ?_⟩
    rw [IsNode, ← TriangleGluing.develop_mul]
    simp
  have hN : G (1 / 2) ∈ devDomain (T.IsNode d) := ⟨f, y, b, hp, hd⟩
  have hN' : L (1 / 2) ∈ devDomain (T.IsNode d) := by
    rcases Sym2.eq_iff.1 he with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact (hL.mem_devDomain_iff hm).1.2 ((hG.mem_devDomain_iff hm).1.1 hN)
    · exact (hL.mem_devDomain_iff hm).2.2 ((hG.mem_devDomain_iff hm).1.1 hN)
  refine edge_eq_of_chord_eq hG hL ⟨_, hm, hN⟩ ⟨_, hm, hN'⟩ ?_
  simpa using (congrArg (Sym2.map T.cuspFarey) he).symm

end Canon.IdealTriangulation

end
