import Canon.Other.Proofs.Lemmas.Manifold.ArcDoubleCover
import Canon.Other.Proofs.Lemmas.Manifold.CutComplement
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceGluing.EdgeCount

/-!
# Boundary edges of the pieces over a cut

When a gluing is compatible with triangulations, a boundary edge of a piece that meets a cut lies
over the whole cut, and no two of its points lie over one point: the edge would cover the cut
twice.
-/

noncomputable section

open Set
open scoped Manifold

namespace Canon

variable {S : MarkedSurface} {T : IdealTriangulation S} {G : SurfaceGluing S}
  {Tp : ∀ k, IdealTriangulation (G.piece k)} {π : ∀ k, Fin (Tp k).numEdges → Fin T.numEdges}

/-- Two points on one boundary edge of a piece that lie over one point of a cut are equal. -/
theorem SurfaceGluing.IsCompatible.eq_of_sameBoundaryEdge (h : G.IsCompatible T Tp π)
    {k : Fin G.numPieces} {x y : (G.piece k).punctured} (hs : Skein.SameBoundaryEdge x y)
    (hp : G.proj k x = G.proj k y) (hcut : G.proj k x ∉ G.offCut) : x = y := by
  classical
  obtain ⟨himg, -, hedges⟩ := h
  set B := (𝓡∂ 2).boundary (G.piece k).punctured
  set C := connectedComponentIn B x
  have hxB : x ∈ B := connectedComponentIn_nonempty_iff.1 ⟨y, hs⟩
  have hon : ∀ (j : Fin G.numPieces) (z : (G.piece j).punctured), (𝓡∂ 2).IsBoundaryPoint z →
      ∃ e, (z : (G.piece j).carrier) ∈ ((Tp j).edge e).inner := fun j z hz => by
    rcases (Tp j).cover z.1 with hm | he | ⟨f, v, hv, hvz⟩
    · exact absurd hm z.2
    · exact he
    · exact absurd ((𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.1 hz)
        (Set.disjoint_left.1 (𝓡∂ 2).disjoint_interior_boundary
          (hvz ▸ (Tp j).face_mem_interior f hv))
  obtain ⟨e, hxe⟩ := hon k x hxB
  have hC : ∀ z ∈ C, (z : (G.piece k).carrier) ∈ ((Tp k).edge e).inner := by
    intro z hz
    by_contra hne
    obtain ⟨w, -, hw, hw'⟩ := isPreconnected_closed_iff.1
      (isPreconnected_connectedComponentIn (F := B) (x := x))
      (Subtype.val ⁻¹' ((Tp k).edge e).inner)
      (⋃ j : {j // j ≠ e}, Subtype.val ⁻¹' ((Tp k).edge j).inner)
      ((Tp k).edge e).isClosed_preimage_inner
      (isClosed_iUnion_of_finite fun j => ((Tp k).edge j.1).isClosed_preimage_inner)
      (fun w hw => by
        obtain ⟨j, hj⟩ := hon k w (connectedComponentIn_subset B x hw)
        rcases eq_or_ne j e with rfl | hje
        exacts [.inl hj, .inr (mem_iUnion.2 ⟨⟨j, hje⟩, hj⟩)])
      ⟨x, mem_connectedComponentIn hxB, hxe⟩
      ⟨z, hz, by
        obtain ⟨j, hj⟩ := hon k z (connectedComponentIn_subset B x hz)
        exact mem_iUnion.2 ⟨⟨j, fun he => hne (he ▸ hj)⟩, hj⟩⟩
    obtain ⟨⟨j, hj⟩, hwj⟩ := mem_iUnion.1 hw'
    exact ((Tp k).edge_disjoint hj).notMem_of_mem_left hwj hw
  by_contra hxy
  have hye : (y : (G.piece k).carrier) ∈ ((Tp k).edge e).inner := hC y hs
  obtain ⟨c, hc⟩ : ∃ c, (G.proj k x : S.carrier) ∈ (G.cutArc c).inner := by
    simpa [SurfaceGluing.offCut] using hcut
  obtain ⟨i, hi⟩ := hedges c
  have hπ : π k e = i := by
    by_contra hne
    exact (T.edge_disjoint hne).notMem_of_mem_left ((himg k e).subset ⟨x, hxe, rfl⟩) (hi ▸ hc)
  -- over each point of the edge both points lie on the edge `e`
  have hall : ∀ y' (hm : y' ∉ S.marked), y' ∈ (T.edge i).inner →
      ∀ p : Σ j, (G.piece j).punctured, G.proj p.1 p.2 = ⟨y', hm⟩ →
      ∃ w : (G.piece k).punctured, p = ⟨k, w⟩ ∧
        (w : (G.piece k).carrier) ∈ ((Tp k).edge e).inner := by
    intro y' hm hy' ⟨j, z⟩ hz
    obtain ⟨e', hze⟩ := hon j z ((𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.2
      ((G.fibre_cut ⟨y', hm⟩ ⟨c, hi.symm.subset hy'⟩).2 ⟨j, z⟩ hz))
    by_cases he : (⟨j, e'⟩ : Σ j, Fin (Tp j).numEdges) = ⟨k, e⟩
    · obtain ⟨rfl, he'⟩ := Sigma.mk.inj he
      exact ⟨z, rfl, eq_of_heq he' ▸ hze⟩
    exfalso
    have hπ' : π j e' = i := by
      by_contra hne
      exact (T.edge_disjoint hne).notMem_of_mem_left
        ((himg j e').subset ⟨z, hze, congrArg Subtype.val hz⟩) hy'
    obtain ⟨v, hv, hvx⟩ := (himg j e').symm.subset
      (show (G.proj k x : S.carrier) ∈ (T.edge (π j e')).inner from hπ'.symm ▸ hi ▸ hc)
    -- three points over one point of the cut
    have hmem : ∀ {q : Σ j, (G.piece j).punctured}, G.proj q.1 q.2 = G.proj k x →
        q = ⟨k, x⟩ ∨ q = ⟨k, y⟩ := by
      intro q hq
      obtain ⟨a, b, -, hab⟩ := Set.ncard_eq_two.1 (G.fibre_cut _ ⟨c, hc⟩).1
      have hxm := hab.subset (show (⟨k, x⟩ : Σ j, (G.piece j).punctured) ∈
        {p : Σ j, (G.piece j).punctured | G.proj p.1 p.2 = G.proj k x} from rfl)
      have hym := hab.subset (show (⟨k, y⟩ : Σ j, (G.piece j).punctured) ∈
        {p : Σ j, (G.piece j).punctured | G.proj p.1 p.2 = G.proj k x} from hp.symm)
      have hne : (⟨k, x⟩ : Σ j, (G.piece j).punctured) ≠ ⟨k, y⟩ := fun he =>
        hxy (eq_of_heq (Sigma.mk.inj he).2)
      rcases hab.subset (show q ∈ {p : Σ j, (G.piece j).punctured | G.proj p.1 p.2 = G.proj k x}
          from hq) with h1 | h1 <;>
        rcases hxm with h2 | h2 <;> rcases hym with h3 | h3 <;>
        first
        | exact .inl (h1.trans h2.symm)
        | exact .inr (h1.trans h3.symm)
        | exact absurd (h2.trans h3.symm) hne
    have hvk : j = k := by
      rcases hmem (q := ⟨j, v⟩) (Subtype.ext hvx) with h | h <;> exact congrArg Sigma.fst h
    subst hvk
    have hne' : e' ≠ e := fun h => he (by rw [h])
    rcases hmem (q := ⟨j, v⟩) (Subtype.ext hvx) with h | h <;>
      obtain rfl := eq_of_heq (Sigma.mk.inj h).2
    · exact ((Tp j).edge_disjoint hne').notMem_of_mem_left hv hxe
    · exact ((Tp j).edge_disjoint hne').notMem_of_mem_left hv hye
  let a : ℝ → (G.piece k).carrier := ((Tp k).edge e).toFun
  let g : ℝ → S.carrier := fun t =>
    if h : a t ∈ (G.piece k).punctured then (G.proj k ⟨a t, h⟩ : S.carrier) else G.proj k x
  have hm : ∀ t ∈ Ioo (0 : ℝ) 1, a t ∈ (G.piece k).punctured := ((Tp k).edge e).notMem_marked
  have hgv : ∀ t (ht : t ∈ Ioo (0 : ℝ) 1), g t = (G.proj k ⟨a t, hm t ht⟩ : S.carrier) :=
    fun t ht => dif_pos (hm t ht)
  have hgm : MapsTo g (Ioo 0 1) (T.edge i).inner := fun t ht => by
    rw [hgv t ht, ← hπ]
    exact (himg k e).subset ⟨⟨a t, hm t ht⟩, mem_image_of_mem _ ht, rfl⟩
  have hgc : ContinuousOn g (Ioo 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine ((continuous_subtype_val.comp (G.proj_contMDiff k).continuous).comp
      ((continuousOn_iff_continuous_domRestrict.1
        (((Tp k).edge e).continuousOn.mono Ioo_subset_Icc_self)).subtype_mk
          fun t => hm t.1 t.2)).congr fun t => (hgv t.1 t.2).symm
  refine (T.edge i).not_twoToOne_inner hgc hgm fun y' hy' => ?_
  have hm' : y' ∉ S.marked := by
    obtain ⟨t, ht, rfl⟩ := hy'
    exact (T.edge i).notMem_marked t ht
  rw [← (G.fibre_cut ⟨y', hm'⟩ ⟨c, hi.symm.subset hy'⟩).1]
  refine Set.ncard_congr (fun t ht => ⟨k, ⟨a t, hm t ht.1⟩⟩)
    (fun t ht => Subtype.ext ((hgv t ht.1).symm.trans ht.2)) (fun s t hs ht h => ?_) fun p hp' => ?_
  · exact ((Tp k).edge e).injOn hs.1 ht.1 (by simpa using h)
  · obtain ⟨w, rfl, t, ht, htw⟩ := hall y' hm' hy' p hp'
    have hw : (⟨a t, hm t ht⟩ : (G.piece k).punctured) = w := Subtype.ext htw
    refine ⟨t, ⟨ht, (hgv t ht).trans ?_⟩, congrArg (Sigma.mk k) hw⟩
    rw [hw]
    exact congrArg Subtype.val hp'

/-- A boundary edge of a piece that meets a cut lies over the whole cut. -/
theorem SurfaceGluing.IsCompatible.exists_sameBoundaryEdge_over (h : G.IsCompatible T Tp π)
    {k : Fin G.numPieces} {x : (G.piece k).punctured} (hx : (𝓡∂ 2).IsBoundaryPoint x)
    {c : Fin G.numCuts} (hxc : (G.proj k x : S.carrier) ∈ (G.cutArc c).inner) {y : S.punctured}
    (hy : (y : S.carrier) ∈ (G.cutArc c).inner) :
    ∃ x', Skein.SameBoundaryEdge x x' ∧ G.proj k x' = y := by
  obtain ⟨himg, -, hedges⟩ := h
  obtain ⟨i, hi⟩ := hedges c
  have hxS := (𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.1 hx
  obtain ⟨e, he⟩ : ∃ e, (x : (G.piece k).carrier) ∈ ((Tp k).edge e).inner := by
    rcases (Tp k).cover x.1 with hm | he | ⟨f, v, hv, hvz⟩
    · exact absurd hm x.2
    · exact he
    · exact absurd hxS (Set.disjoint_left.1 (𝓡∂ 2).disjoint_interior_boundary
        (hvz ▸ (Tp k).face_mem_interior f hv))
  have hπ : π k e = i := by
    by_contra hne
    exact (T.edge_disjoint hne).notMem_of_mem_left ((himg k e).subset ⟨x, he, rfl⟩) (hi ▸ hxc)
  obtain ⟨x', hx', hxy⟩ := (himg k e).symm.subset
    (show (y : S.carrier) ∈ (T.edge (π k e)).inner from hπ.symm ▸ hi ▸ hy)
  refine ⟨x', ?_, Subtype.ext hxy⟩
  have hb : ((Tp k).edge e).IsBoundary := ((Tp k).edge e).isInterior_or_isBoundary.resolve_left
    fun hint => Set.disjoint_left.1 (𝓡∂ 2).disjoint_interior_boundary (hint he) hxS
  have hpc : IsPreconnected
      ((Subtype.val : (G.piece k).punctured → (G.piece k).carrier) ⁻¹'
        ((Tp k).edge e).inner) := by
    refine Topology.IsInducing.subtypeVal.isPreconnected_image.1 ?_
    have he' : (Subtype.val : (G.piece k).punctured → (G.piece k).carrier) ''
        ((Subtype.val : (G.piece k).punctured → (G.piece k).carrier) ⁻¹' ((Tp k).edge e).inner) =
        ((Tp k).edge e).inner := by
      refine Subset.antisymm (image_preimage_subset _ _) ?_
      rintro _ ⟨t, ht, rfl⟩
      exact ⟨⟨_, ((Tp k).edge e).notMem_marked t ht⟩, mem_image_of_mem _ ht, rfl⟩
    exact he'.symm ▸ isPreconnected_Ioo.image _
      (((Tp k).edge e).continuousOn.mono Ioo_subset_Icc_self)
  exact hpc.subset_connectedComponentIn (F := (𝓡∂ 2).boundary (G.piece k).punctured)
    (show x ∈ _ from he) (fun z hz => (𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.2 (hb hz)) hx'

end Canon

end
