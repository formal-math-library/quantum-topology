import Canon.Other.Proofs.Lemmas.Manifold.ArcDoubleCover
import Canon.Other.Proofs.Lemmas.Manifold.DiscTriangulation.Face
import Canon.Other.Proofs.Manifold.Surface.Cutting

/-!
# The edges of a surface cut along one arc

The open faces of a triangulation are interior, so when a surface is cut along an edge exactly two
edges of the pieces lie over that edge and one over each other edge.
-/

noncomputable section

open Set
open scoped Manifold

namespace Canon

variable {S : MarkedSurface}

/-- Open faces lie in the interior of the surface. -/
lemma IdealTriangulation.face_mem_interior (T : IdealTriangulation S) (f : Fin T.numFaces)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ stdTriangleInterior) :
    T.face f z ∈ S.interior := by
  obtain ⟨g, -, -, hg⟩ := T.face_positive f z hz
  set L := mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) (T.face f) z
  set v : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) → EuclideanSpace ℝ (Fin 2) := fun i =>
    (![L (EuclideanSpace.single 0 1), L (EuclideanSpace.single 1 1)] :
      Fin 2 → EuclideanSpace ℝ (Fin 2)) (Fin.cast finrank_euclideanSpace_fin i)
  have hli : LinearIndependent ℝ v := by
    by_contra h
    exact hg.ne' (g.map_linearDependent _ h)
  have hL : Function.Surjective L.toLinearMap := by
    refine LinearMap.range_eq_top.1 (eq_top_iff.2 ((hli.span_eq_top_of_card_eq_finrank'
      (Fintype.card_fin _)).symm.le.trans (Submodule.span_le.2 ?_)))
    rintro _ ⟨i, rfl⟩
    show (![_, _] : Fin 2 → EuclideanSpace ℝ (Fin 2)) (Fin.cast finrank_euclideanSpace_fin i) ∈ _
    generalize Fin.cast finrank_euclideanSpace_fin i = j
    fin_cases j <;> exact ⟨_, rfl⟩
  exact (((T.face_contMDiffOn f).contMDiffAt
    (SmoothDisc.isOpen_stdTriangleInterior.mem_nhds hz)).mdifferentiableAt
      (by simp)).isInteriorPoint_of_surjective_mfderiv hL BoundarylessManifold.isInteriorPoint

/-- Cutting along one arc adds one edge: the cut edge lies under two edges of the pieces, every
other edge under one. -/
lemma SurfaceGluing.IsCompatible.sum_numEdges_eq {T : IdealTriangulation S} {G : SurfaceGluing S}
    {Tp : ∀ k, IdealTriangulation (G.piece k)} {ρ : ∀ k, Fin (Tp k).numEdges → Fin T.numEdges}
    (hc : G.numCuts = 1) (h : G.IsCompatible T Tp ρ) :
    ∑ k, (Tp k).numEdges = T.numEdges + 1 := by
  classical
  obtain ⟨himg, hsurj, hcut⟩ := h
  let c₀ : Fin G.numCuts := ⟨0, hc ▸ Nat.one_pos⟩
  obtain ⟨i₀, hi₀⟩ := hcut c₀
  have hc₀ : ∀ c, c = c₀ := fun c => Fin.ext (by have := c.isLt; show c.val = 0; omega)
  -- an edge over the edge `i` passes through a given point over a point of the edge `i`
  let over : (Σ k, Fin (Tp k).numEdges) → S.carrier → Set (Σ k, (G.piece k).punctured) :=
    fun a y => {x | ∃ z : (G.piece a.1).punctured, x = ⟨a.1, z⟩ ∧
      (z : (G.piece a.1).carrier) ∈ ((Tp a.1).edge a.2).inner ∧ (G.proj a.1 z : S.carrier) = y}
  have hex : ∀ a y, y ∈ (T.edge (ρ a.1 a.2)).inner → (over a y).Nonempty := fun a y hy => by
    obtain ⟨z, hz, e⟩ := (himg a.1 a.2).symm.subset hy
    exact ⟨_, z, rfl, hz, e⟩
  have huniq : ∀ a b y x, x ∈ over a y → x ∈ over b y → a = b := by
    rintro ⟨k, e⟩ ⟨l, e'⟩ y x ⟨z, rfl, hz, -⟩ ⟨w, hzw, hw, -⟩
    obtain rfl : k = l := congrArg Sigma.fst hzw
    obtain rfl : z = w := by simpa using hzw
    by_contra hne
    exact Set.disjoint_left.1 ((Tp k).edge_disjoint fun h => hne (congrArg (Sigma.mk k) h)) hz hw
  -- each point over the cut edge lies on an edge over it
  have hedge : ∀ y (hm : y ∉ S.marked), y ∈ (T.edge i₀).inner →
      ∀ x : Σ k, (G.piece k).punctured, G.proj x.1 x.2 = ⟨y, hm⟩ →
      ∃ a : Σ k, Fin (Tp k).numEdges, ρ a.1 a.2 = i₀ ∧ x ∈ over a y := by
    rintro y hm hy ⟨k, z⟩ hz
    rcases (Tp k).cover z.1 with hmk | ⟨e, hze⟩ | ⟨f, v, hv, hvz⟩
    · exact absurd hmk z.2
    · refine ⟨⟨k, e⟩, ?_, z, rfl, hze, congrArg Subtype.val hz⟩
      by_contra hne'
      exact Set.disjoint_left.1 (T.edge_disjoint hne')
        ((himg k e).subset ⟨z, hze, congrArg Subtype.val hz⟩) hy
    · exact absurd ((G.fibre_cut ⟨y, hm⟩ ⟨c₀, hi₀.symm.subset hy⟩).2 ⟨k, z⟩ hz)
        (Set.disjoint_left.1 (𝓡∂ 2).disjoint_interior_boundary (hvz ▸
          (Tp k).face_mem_interior f hv))
  have hfib : ∀ i, (Finset.univ.filter fun a : Σ k, Fin (Tp k).numEdges => ρ a.1 a.2 = i).card =
      if i = i₀ then 2 else 1 := fun i => by
    obtain ⟨y, hy⟩ := (T.edge i).inner_nonempty
    by_cases hi : i = i₀
    · subst hi
      rw [if_pos rfl]
      have hm : y ∉ S.marked := by
        obtain ⟨t, ht, rfl⟩ := hy
        exact (T.edge i).notMem_marked t ht
      obtain ⟨x, x', hne, he⟩ :=
        Set.ncard_eq_two.1 (G.fibre_cut ⟨y, hm⟩ ⟨c₀, hi₀.symm.subset hy⟩).1
      have hxm := he.symm.subset (Set.mem_insert x {x'})
      have hxm' := he.symm.subset (Set.mem_insert_of_mem x (Set.mem_singleton x'))
      obtain ⟨a, ha, hxa⟩ := hedge y hm hy x hxm
      obtain ⟨a', ha', hxa'⟩ := hedge y hm hy x' hxm'
      refine Finset.card_eq_two.2 ⟨a, a', fun e => ?_, Finset.ext fun b => ?_⟩
      · subst e
        -- otherwise this edge alone would cover the cut edge twice
        have hall : ∀ b, ρ b.1 b.2 = i → b = a := fun b hb => by
          obtain ⟨w, hw⟩ := hex b y (hb ▸ hy)
          obtain ⟨z, rfl, -, e⟩ := id hw
          rcases he.subset (show (⟨b.1, z⟩ : Σ k, (G.piece k).punctured) ∈
              {x | G.proj x.1 x.2 = ⟨y, hm⟩} from Subtype.ext e) with h | h
          · exact huniq _ _ _ _ hw (h ▸ hxa)
          · exact huniq _ _ _ _ hw (h ▸ hxa')
        obtain ⟨k, e⟩ := a
        let a : ℝ → (G.piece k).carrier := ((Tp k).edge e).toFun
        let g : ℝ → S.carrier := fun t =>
          if h : a t ∈ (G.piece k).punctured then (G.proj k ⟨a t, h⟩ : S.carrier) else y
        have hp : ∀ t ∈ Ioo (0 : ℝ) 1, a t ∈ (G.piece k).punctured :=
          ((Tp k).edge e).notMem_marked
        have hgv : ∀ t (ht : t ∈ Ioo (0 : ℝ) 1), g t = (G.proj k ⟨a t, hp t ht⟩ : S.carrier) :=
          fun t ht => dif_pos (hp t ht)
        have hgm : MapsTo g (Ioo 0 1) (T.edge i).inner := fun t ht => by
          rw [hgv t ht, ← ha]
          exact (himg k e).subset ⟨⟨a t, hp t ht⟩, mem_image_of_mem _ ht, rfl⟩
        have hgc : ContinuousOn g (Ioo 0 1) := by
          rw [continuousOn_iff_continuous_domRestrict]
          refine ((continuous_subtype_val.comp (G.proj_contMDiff k).continuous).comp
            ((continuousOn_iff_continuous_domRestrict.1
              (((Tp k).edge e).continuousOn.mono Ioo_subset_Icc_self)).subtype_mk
                fun t => hp t.1 t.2)).congr fun t => (hgv t.1 t.2).symm
        refine (T.edge i).not_twoToOne_inner hgc hgm fun y' hy' => ?_
        have hm' : y' ∉ S.marked := by
          obtain ⟨t, ht, rfl⟩ := hy'
          exact (T.edge i).notMem_marked t ht
        rw [← (G.fibre_cut ⟨y', hm'⟩ ⟨c₀, hi₀.symm.subset hy'⟩).1]
        refine Set.ncard_congr (fun t ht => ⟨k, ⟨a t, hp t ht.1⟩⟩)
          (fun t ht => Subtype.ext ((hgv t ht.1).symm.trans ht.2)) (fun s t hs ht h => ?_)
          fun x hx => ?_
        · exact ((Tp k).edge e).injOn hs.1 ht.1 (by simpa using h)
        · obtain ⟨b, hb, z, rfl, ⟨t, ht, hzt⟩, -⟩ := hedge y' hm' hy' x hx
          obtain rfl := hall b hb
          have hz : (⟨a t, hp t ht⟩ : (G.piece k).punctured) = z := Subtype.ext hzt
          refine ⟨t, ⟨ht, (hgv t ht).trans ?_⟩, congrArg (Sigma.mk k) hz⟩
          rw [hz]
          exact congrArg Subtype.val hx
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        refine ⟨fun hb => ?_, fun h => h.elim (fun h => h ▸ ha) fun h => h ▸ ha'⟩
        obtain ⟨w, hw⟩ := hex b y (hb ▸ hy)
        obtain ⟨z, rfl, -, e⟩ := id hw
        rcases he.subset (show (⟨b.1, z⟩ : Σ k, (G.piece k).punctured) ∈
            {x | G.proj x.1 x.2 = ⟨y, hm⟩} from Subtype.ext e) with h | h
        · exact .inl (huniq _ _ _ _ hw (h ▸ hxa))
        · exact .inr (huniq _ _ _ _ hw (h ▸ hxa'))
    · rw [if_neg hi]
      obtain ⟨k, e, rfl⟩ := hsurj i
      refine Finset.card_eq_one.2 ⟨⟨k, e⟩, Finset.ext fun b => ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨fun hb => ?_, fun hb => by subst hb; rfl⟩
      obtain ⟨x, hx⟩ := hex b y (hb ▸ hy)
      obtain ⟨x', hx'⟩ := hex ⟨k, e⟩ y hy
      obtain ⟨z, rfl, -, ez⟩ := id hx
      obtain ⟨z', rfl, -, ez'⟩ := id hx'
      have := G.injective_off_cut ⟨b.1, z⟩ ⟨k, z'⟩ (Subtype.ext (ez.trans ez'.symm)) fun c hcm => by
        rw [hc₀ c, hi₀] at hcm
        exact Set.disjoint_left.1 (T.edge_disjoint hi) hy (ez ▸ hcm)
      exact huniq _ _ _ _ hx (this ▸ hx')
  calc ∑ k, (Tp k).numEdges = Fintype.card (Σ k, Fin (Tp k).numEdges) := by simp
    _ = ∑ i, if i = i₀ then 2 else 1 := by
      rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (t := Finset.univ)
        (f := fun a => ρ a.1 a.2) fun _ _ => Finset.mem_univ _]
      exact Finset.sum_congr rfl fun i _ => hfib i
    _ = ∑ i : Fin T.numEdges, (1 + if i = i₀ then 1 else 0) :=
      Finset.sum_congr rfl fun i _ => by split_ifs <;> rfl
    _ = T.numEdges + 1 := by simp [Finset.sum_add_distrib]

end Canon

end
