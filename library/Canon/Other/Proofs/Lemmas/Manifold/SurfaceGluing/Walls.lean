import Canon.Other.Proofs.Lemmas.Manifold.EdgeOrientation
import Canon.Other.Proofs.Lemmas.Skein.Triangulation.Mirror
import Mathlib.Analysis.InnerProductSpace.EuclideanDist

/-!
# Two boundary segments in each part of a triangulated surface

When all marked points lie on the boundary, the faces joined across interior edges fill clopen
parts of the surface: a marked point of the boundary has neighbourhoods that stay connected when
it is removed. So a part holds two marked points if its components do, and the two turnings about
them end at two different boundary sides.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Canon

/-- A boundary point of a surface has a connected neighbourhood inside any given one, which stays
connected when the point is removed. -/
theorem MarkedSurface.exists_nhds_punctured_preconnected {S : MarkedSurface} {p : S.carrier}
    (hp : p ∈ S.boundary) {N : Set S.carrier} (hN : N ∈ 𝓝 p) :
    ∃ W ∈ 𝓝 p, W ⊆ N ∧ IsPreconnected (W \ {p}) := by
  set φ := extChartAt (𝓡∂ 2) p with hφ
  set q := φ p with hq
  have hran : range (𝓡∂ 2) = {u : EuclideanSpace ℝ (Fin 2) | 0 ≤ u 0} :=
    range_modelWithCornersEuclideanHalfSpace 2
  have hq0 : q 0 = 0 := by
    have : q ∈ frontier (range (𝓡∂ 2)) := hp
    rw [hran, frontier_halfSpace 2 0 0] at this
    exact this.symm
  have h₁ : φ.target ∈ 𝓝[range (𝓡∂ 2)] q := extChartAt_target_mem_nhdsWithin p
  have h₂ : φ.symm ⁻¹' N ∈ 𝓝[range (𝓡∂ 2)] q := by
    have := (continuousAt_extChartAt_symm (I := 𝓡∂ 2) p).preimage_mem_nhds
      (show N ∈ 𝓝 (φ.symm q) by rwa [φ.left_inv (mem_extChartAt_source p)])
    exact mem_nhdsWithin_of_mem_nhds this
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhdsWithin_iff.1 (inter_mem h₁ h₂)
  rw [hran] at hsub
  set C : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball q r ∩ {u | 0 ≤ u 0} with hC
  set C' : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball q r ∩ {u | 0 < u 0}
  refine ⟨φ.source ∩ φ ⁻¹' C, ?_, ?_, ?_⟩
  · refine inter_mem (extChartAt_source_mem_nhds p) ?_
    have hb : φ ⁻¹' Metric.ball q r ∈ 𝓝 p :=
      (continuousAt_extChartAt p).preimage_mem_nhds (Metric.ball_mem_nhds q hr)
    filter_upwards [hb, extChartAt_source_mem_nhds (I := 𝓡∂ 2) p] with x hx hxs
    refine ⟨hx, ?_⟩
    exact hran.subset (extChartAt_target_subset_range p (φ.map_source hxs))
  · rintro x ⟨hxs, hx⟩
    have := (hsub hx).2
    rwa [mem_preimage, φ.left_inv hxs] at this
  · have himage : φ.symm '' (C \ {q}) = (φ.source ∩ φ ⁻¹' C) \ {p} := by
      refine Subset.antisymm ?_ fun x ⟨⟨hxs, hx⟩, hne⟩ =>
        ⟨φ x, ⟨hx, fun h => hne ?_⟩, φ.left_inv hxs⟩
      · rintro _ ⟨u, ⟨hu, hne⟩, rfl⟩
        have hut := (hsub hu).1
        refine ⟨⟨φ.map_target hut, by rwa [mem_preimage, φ.right_inv hut]⟩, fun h => hne ?_⟩
        show u = q
        rw [← φ.right_inv hut, h]
      · exact φ.injOn hxs (mem_extChartAt_source p) h
    rw [← himage]
    refine IsPreconnected.image ?_ _ ((continuousOn_extChartAt_symm p).mono
      (sdiff_subset.trans fun u hu => (hsub hu).1))
    have hcoord : IsLinearMap ℝ fun u : EuclideanSpace ℝ (Fin 2) => u 0 :=
      ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    refine ((convex_ball q r).inter (convex_halfSpace_gt hcoord 0)).isPreconnected.subset_closure
      ?_ ?_
    · rintro u ⟨hu, hu0⟩
      refine ⟨⟨hu, show 0 ≤ u 0 from le_of_lt hu0⟩, fun h => ?_⟩
      obtain rfl : u = q := h
      exact absurd hu0 (by simp [hq0])
    · rintro u ⟨⟨hu, hu0⟩, -⟩
      refine mem_closure_of_tendsto (f := fun t : ℝ => u + t • EuclideanSpace.single (0 : Fin 2)
        (1 : ℝ))
        (b := 𝓝[>] (0 : ℝ)) ?_ ?_
      · have hc : Continuous fun t : ℝ => u + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
          fun_prop
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      · have hc : Continuous fun t : ℝ => u + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
          fun_prop
        filter_upwards [eventually_mem_nhdsWithin, (hc.tendsto' 0 u (by simp)).eventually
          (Metric.isOpen_ball.mem_nhds hu) |>.filter_mono nhdsWithin_le_nhds] with t ht htb
        exact ⟨htb, by simp; linarith [show (0 : ℝ) < t from ht, show (0 : ℝ) ≤ u 0 from hu0]⟩

namespace IdealTriangulation

variable {S : MarkedSurface} (T : IdealTriangulation S)

/-- Every part of a triangulated surface has two sides on its boundary, when all marked points lie
on the boundary, every component has two of them and turning about a vertex never comes back. -/
theorem gluing_hasTwoWalls (hb : S.BoundaryMarked)
    (h2 : ∀ x : S.carrier, ∃ p ∈ S.marked, ∃ p' ∈ S.marked,
      p ≠ p' ∧ p ∈ connectedComponent x ∧ p' ∈ connectedComponent x)
    (hc : ∀ c, ¬Relation.TransGen T.gluing.NextCorner c c) :
    T.gluing.HasTwoWalls (T.gluing.interiorEdges : Set (Fin T.numEdges)) := by
  classical
  set M : Set (Fin T.numEdges) := (T.gluing.interiorEdges : Set (Fin T.numEdges)) with hMdef
  intro f₀
  let part : Prop → Set S.carrier := fun P =>
    ⋃ g ∈ {g : Fin T.numFaces | T.gluing.Linked M f₀ g ↔ P}, T.face g '' stdTriangle
  set A := part True with hA
  set B := part False with hB
  have hclosed : ∀ P, IsClosed (part P) := fun P =>
    ((toFinite _).isCompact_biUnion fun g _ =>
      isCompact_stdTriangle.image_of_continuousOn (T.face_continuousOn g)).isClosed
  have hside : ∀ (g : Fin T.numFaces) (k : Fin 3), ∀ z ∈ stdTriangleSide k, z ∈ stdTriangle :=
    fun g k z hz => by
    obtain ⟨s, hs, rfl⟩ := (sidePath_image k).symm.subset hz
    exact sidePath_mem_stdTriangle k (Ioo_subset_Icc_self hs)
  have hcov : ∀ x, x ∈ A ∪ B ∪ (S.marked : Set S.carrier) := by
    intro x
    have key : ∀ g, x ∈ T.face g '' stdTriangle → x ∈ A ∪ B ∪ (S.marked : Set S.carrier) :=
      fun g hg => by
        by_cases h : T.gluing.Linked M f₀ g
        · exact .inl (.inl (mem_biUnion (show g ∈ {g : Fin T.numFaces | T.gluing.Linked M f₀ g ↔
            True} by simpa using h) hg))
        · exact .inl (.inr (mem_biUnion (show g ∈ {g : Fin T.numFaces | T.gluing.Linked M f₀ g ↔
            False} by simpa using h) hg))
    rcases T.cover x with h | ⟨i, hi⟩ | ⟨g, z, hz, rfl⟩
    · exact .inr h
    · obtain ⟨⟨g, k⟩, hgk⟩ : ({p : Fin T.numFaces × Fin 3 | T.side p.1 p.2 = i}).Nonempty := by
        refine Set.nonempty_of_ncard_ne_zero ?_
        rcases T.gluing.ncard_incidences i with h | h <;> simp only [gluing] at h <;> omega
      obtain ⟨z, hz, rfl⟩ := (T.face_side g k).surjOn (show x ∈ (T.edge (T.side g k)).inner by
        rw [show T.side g k = i from hgk]; exact hi)
      exact key g (mem_image_of_mem _ (hside g k z hz))
    · exact key g (mem_image_of_mem _ ⟨hz.1.le, hz.2.1.le, hz.2.2.le⟩)
  -- a point of a closed face that is not marked is inside it or inside one of its sides
  have hcases : ∀ g, ∀ z ∈ stdTriangle, T.face g z ∉ S.marked →
      z ∈ stdTriangleInterior ∨ ∃ k, z ∈ stdTriangleSide k := fun g z hz hm => by
    rcases mem_stdTriangle_cases hz with h | h | ⟨k, rfl⟩
    exacts [.inl h, .inr h, absurd (T.face_vertex_mem_marked g k) hm]
  have hAB : ∀ x ∈ A, x ∈ B → x ∈ S.marked := by
    intro x hxA hxB
    by_contra hm
    simp only [A, B, part, mem_iUnion, mem_ofPred_eq, iff_true, iff_false, exists_prop] at hxA hxB
    obtain ⟨g, hg, z, hz, rfl⟩ := hxA
    obtain ⟨g', hg', z', hz', he⟩ := hxB
    have hne : g ≠ g' := fun h => hg' (h ▸ hg)
    rcases hcases g z hz hm with hi | ⟨k, hk⟩ <;>
      rcases hcases g' z' hz' (he ▸ hm) with hi' | ⟨k', hk'⟩
    · exact Set.disjoint_left.1 (T.face_disjoint hne) (mem_image_of_mem _ hi) ⟨z', hi', he⟩
    · exact Set.disjoint_left.1 (T.edge_face_disjoint _ g) ((T.face_side g' k').mapsTo hk')
        ⟨z, hi, he.symm⟩
    · exact Set.disjoint_left.1 (T.edge_face_disjoint _ g') ((T.face_side g k).mapsTo hk)
        ⟨z', hi', he⟩
    · have hsame : T.side g k = T.side g' k' := by
        by_contra h
        exact Set.disjoint_left.1 (T.edge_disjoint h) ((T.face_side g k).mapsTo hk)
          (he ▸ (T.face_side g' k').mapsTo hk')
      have hgl : T.gluing.Glued M (g, k) (g', k') := by
        refine ⟨fun h => hne (congrArg Prod.fst h), hsame, ?_⟩
        have hi := T.edge_isInterior_of_side_eq (p := (g, k)) (q := (g', k'))
          (fun h => hne (congrArg Prod.fst h)) hsame
        simp only [hMdef, Finset.mem_coe, TriangleGluing.interiorEdges, Set.Finite.mem_toFinset,
          mem_ofPred_eq]
        exact T.ncard_interior _ hi
      exact hg' (hg.trans hgl.linked)
  have hAopen : IsOpen A := by
    refine isOpen_iff_mem_nhds.2 fun x hx => ?_
    by_cases hm : x ∈ S.marked
    · have hfin : IsClosed ((S.marked : Set S.carrier) \ {x}) :=
        (S.marked.finite_toSet.subset sdiff_subset).isClosed
      obtain ⟨W, hW, hWN, hWc⟩ :=
        MarkedSurface.exists_nhds_punctured_preconnected (hb hm)
          (hfin.isOpen_compl.mem_nhds (show x ∉ (S.marked : Set S.carrier) \ {x} by simp))
      have hWm : ∀ y ∈ W \ {x}, y ∉ S.marked := fun y hy h => hWN hy.1 ⟨h, hy.2⟩
      -- near the point there are inner points of a face of the part
      simp only [A, part, mem_iUnion, mem_ofPred_eq, iff_true, exists_prop] at hx
      obtain ⟨g, hg, z, hz, hzx⟩ := hx
      let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t =>
        (1 - t) • z + t • (1 / 4 : ℝ) • (stdTriangleVertex 1 + stdTriangleVertex 2)
      have hγ : ∀ᶠ t in 𝓝[>] (0 : ℝ), γ t ∈ stdTriangleInterior := by
        filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
        obtain ⟨z₀, z₁, z₂⟩ := hz
        obtain ⟨t₀, t₁⟩ := ht
        refine ⟨?_, ?_, ?_⟩ <;> simp [γ, stdTriangleVertex] <;>
          nlinarith [mul_nonneg (sub_nonneg.2 t₁.le) z₀, mul_nonneg (sub_nonneg.2 t₁.le) z₁]
      have hγt : Tendsto (fun t => T.face g (γ t)) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
        rw [← hzx]
        refine (T.face_continuousOn g z hz).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
        · exact ((show Continuous γ by fun_prop).tendsto' 0 z (by simp [γ])).mono_left
            nhdsWithin_le_nhds
        · exact hγ.mono fun t ht => ⟨ht.1.le, ht.2.1.le, ht.2.2.le⟩
      obtain ⟨t, htW, htI⟩ := ((hγt.eventually hW).and hγ).exists
      have htA : T.face g (γ t) ∈ A :=
        mem_biUnion (show g ∈ {g : Fin T.numFaces | T.gluing.Linked M f₀ g ↔
          True} by simpa using hg)
          (mem_image_of_mem _ ⟨htI.1.le, htI.2.1.le, htI.2.2.le⟩)
      have hsub : W \ {x} ⊆ Bᶜ := by
        refine hWc.subset_left_of_subset_union (hclosed _).isOpen_compl
          (v := (A ∪ (S.marked : Set S.carrier))ᶜ)
          ((hclosed _).union S.marked.finite_toSet.isClosed).isOpen_compl ?_ ?_ ?_
        · refine Set.disjoint_left.2 fun y hy hy' => ?_
          rcases hcov y with (h | h) | h
          exacts [hy' (.inl h), hy h, hy' (.inr h)]
        · intro y hy
          by_cases hyA : y ∈ A
          · exact .inl fun hyB => hWm y hy (hAB y hyA hyB)
          · exact .inr fun h => h.elim hyA (hWm y hy)
        · have hne : T.face g (γ t) ≠ x := fun e => T.notMem_marked g _ htI (e ▸ hm)
          exact ⟨_, ⟨htW, hne⟩, fun hB => T.notMem_marked g _ htI (hAB _ htA hB)⟩
      filter_upwards [hW] with y hy
      by_cases hyx : y = x
      · subst hyx
        exact mem_biUnion (show g ∈ {g : Fin T.numFaces | T.gluing.Linked M f₀ g ↔
          True} by simpa using hg) ⟨z, hz, hzx⟩
      · rcases hcov y with (h | h) | h
        exacts [h, absurd h (hsub ⟨hy, hyx⟩), absurd h (hWm y ⟨hy, hyx⟩)]
    · have hxB : x ∉ B := fun h => hm (hAB x hx h)
      filter_upwards [(hclosed False).isOpen_compl.mem_nhds hxB,
        S.marked.finite_toSet.isClosed.isOpen_compl.mem_nhds hm] with y hy hy'
      rcases hcov y with (h | h) | h
      exacts [h, absurd h hy, absurd h hy']
  have hmemA : T.face f₀ (stdTriangleVertex 0) ∈ A :=
    mem_biUnion (show f₀ ∈ {g | T.gluing.Linked M f₀ g ↔ True} by simpa using .refl f₀)
      (mem_image_of_mem _ (by simp [stdTriangle, stdTriangleVertex]))
  obtain ⟨p, hp, p', hp', hpp, hpc, hpc'⟩ := h2 (T.face f₀ (stdTriangleVertex 0))
  have hcomp := (show IsClopen A from ⟨hclosed _, hAopen⟩).connectedComponent_subset hmemA
  -- the marked points of the part are tails of its sides
  have htail : ∀ y ∈ S.marked, y ∈ A → ∃ d : Fin T.numFaces × Fin 3,
      T.gluing.Linked M f₀ d.1 ∧ T.face d.1 (stdTriangleVertex d.2) = y := fun y hy hyA => by
    simp only [A, part, mem_iUnion, mem_ofPred_eq, iff_true, exists_prop] at hyA
    obtain ⟨g, hg, z, hz, rfl⟩ := hyA
    rcases mem_stdTriangle_cases hz with h | ⟨k, h⟩ | ⟨k, rfl⟩
    · exact absurd hy (T.notMem_marked g z h)
    · obtain ⟨s, hs, he⟩ := (T.face_side g k).mapsTo h
      exact absurd (he ▸ hy) ((T.edge _).notMem_marked s hs)
    · exact ⟨(g, k), hg, rfl⟩
  obtain ⟨d, hd, hdp⟩ := htail p hp (hcomp hpc)
  obtain ⟨d', hd', hdp'⟩ := htail p' hp' (hcomp hpc')
  obtain ⟨r, hr⟩ := TriangleGluing.exists_height hc
  have hM : M ⊆ {e | T.gluing.IsInteriorEdge e} := fun e he => by
    simpa [hMdef, TriangleGluing.interiorEdges] using he
  obtain ⟨w, hw, hwl, hwv⟩ := hr.exists_wall hM d
  obtain ⟨w', hw', hwl', hwv'⟩ := hr.exists_wall hM d'
  have hlab : T.gluing.IsLabelling M fun a : Fin T.numFaces × Fin 3 =>
      T.face a.1 (stdTriangleVertex a.2) := fun a b h =>
    (T.face_vertex_eq_of_side_eq (p := b) (q := a) h.1.symm h.2.1.symm).symm
  refine ⟨w, w', fun e => hpp ?_, hd.trans hwl, hd'.trans hwl', hw, hw'⟩
  rw [← hdp, ← hdp']
  exact (hwv _ _ hlab).trans (e ▸ (hwv' _ _ hlab).symm)

end IdealTriangulation

end Canon

end
