/-
Every coloured banded graph has a state for every choice of diagrams.
-/
import Canon.Lemmas.Skein.StripGraph.CellArcs
import Canon.Lemmas.Skein.StripGraph.EndChart
import Canon.Lemmas.Skein.StripGraph.Matching
import Canon.Lemmas.Skein.StripGraph.SmoothLoops

/-!
# States of coloured banded graphs exist

For a colouring which is even and satisfies the triangle inequalities at every vertex, and a
planar diagram on every edge, there is a state, and it is the projection of a framed link.

In every strip the points of the cables are joined by arcs as the diagram pairs them; in every
disc by arcs as a noncrossing matching between different half-edges pairs them.  At a point of a
cable the two arcs are the two halves of one axis of the coordinates of the end, so their union
is everywhere a regular arc and carries a framed link.

## Main results

* `Skein.StripGraph.exists_vertex_arcs`, `Skein.StripGraph.exists_edge_arcs`: the arcs of a cell.
* `Skein.StripGraph.exists_isState_framedLink`: a state with a framed link over it.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter

noncomputable section

namespace Skein.StripGraph

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [T2Space F] {nV nE : ℕ} (G : StripGraph F nV nE) (colour : Fin nE → ℕ)

omit [T2Space F] in
/-- The open strip does not meet the discs. -/
theorem notMem_disc_of_mem_openStrip {e : Fin nE} {x : F}
    (hx : x ∈ G.strip e '' (Ioo 0 1 ×ˢ Ioo (-1) 1)) (v : Fin nV) : x ∉ G.disc v := by
  obtain ⟨q, hq, rfl⟩ := hx
  intro h
  obtain ⟨b, -, hb⟩ := G.exists_end_of_strip_mem_disc
    (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self hq) h
  have h1 := hq.1
  rw [hb] at h1
  cases b <;> simp at h1

omit [T2Space F] in
/-- The points of the cables are not in the open strips. -/
theorem endPoint_notMem_openStrip (e' e : Fin nE) (b : Bool) (k : Fin (colour e)) :
    G.endPoint colour e b k ∉ G.strip e' '' (Ioo 0 1 ×ˢ Ioo (-1) 1) := fun h =>
  G.notMem_disc_of_mem_openStrip h (G.ends e b)
    (G.strip_end_mem_disc e b (Ioo_subset_Icc_self (cableCentre_mem_Ioo k)))

variable [IsManifold (𝓡 2) ∞ F]

/-- The arcs of a planar diagram in the strip of an edge. -/
theorem exists_edge_arcs (e : Fin nE) (D : TemperleyLiebB.Diagram (colour e) (colour e))
    {E : Fin (colour e) ⊕ Fin (colour e) → OpenPartialHomeomorph F ℂ}
    (hE : ∀ i, ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ (E i) (E i).source)
    (hE' : ∀ i, ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ (E i).symm (E i).target)
    (h0 : ∀ i, (0 : ℂ) ∈ (E i).target)
    (hEp : ∀ i, (E i).symm 0 = G.diagramPoint colour e i)
    (hside : ∀ i, ∀ z ∈ (E i).target,
      (E i).symm z ∈ G.strip e '' (Ioo 0 1 ×ˢ Ioo (-1) 1) ↔ z.re < 0) :
    ∃ A : Fin (colour e) ⊕ Fin (colour e) → Set F,
      (∀ i, IsCompact (A i) ∧ IsPreconnected (A i)) ∧
      (∀ i, G.diagramPoint colour e i ∈ A i ∧ G.diagramPoint colour e (D.1 i) ∈ A i ∧
        A i ⊆ G.strip e '' (Ioo 0 1 ×ˢ Ioo (-1) 1) ∪
          {G.diagramPoint colour e i, G.diagramPoint colour e (D.1 i)}) ∧
      (∀ i j, A i = A j ∨ Disjoint (A i) (A j)) ∧
      (∀ y ∈ ⋃ i, A i, y ∈ G.strip e '' (Ioo 0 1 ×ˢ Ioo (-1) 1) →
        IsLocalArc (𝓡 2) (⋃ i, A i) y) ∧
      ∃ δ > 0, ∀ i, ball (0 : ℂ) δ ⊆ (E i).target ∧
        (⋃ j, A j) ∩ (E i).symm '' ball 0 δ =
          (E i).symm '' ((fun x : ℝ => (x : ℂ)) '' Ioc (-δ) 0) := by
  obtain ⟨φ, hφ, hinj, him, him'⟩ := G.exists_strip_param e
  have h := exists_cell_arcs hφ hinj (p := G.diagramPoint colour e)
    (fun i => by rw [him]; rcases i with k | k <;> exact G.endPoint_mem_strip colour e _ k)
    (fun i => by rw [him']; rcases i with k | k <;> exact G.endPoint_notMem_openStrip colour e e _ k)
    (G.diagramPoint_injective colour e) D.2.1 D.2.2.1 norm_one (fun _ => rfl)
    (fun i j hji hjfi => G.diagram_unlinked colour e D hφ hinj him him' (fun _ => rfl) hji hjfi)
    hE hE' h0 hEp (fun i z hz => by rw [him']; exact hside i z hz)
  rwa [him'] at h

/-- The arcs of a noncrossing matching in the disc of a vertex. -/
theorem exists_vertex_arcs (v : Fin nV)
    (hadm : ∀ h ∈ G.halfEdges v, 2 * colour h.1 ≤ ∑ h2 ∈ G.halfEdges v, colour h2.1)
    (heven : Even (∑ h ∈ G.halfEdges v, colour h.1)) {φ : ℂ → F}
    (hφ : ContinuousOn φ (closedBall 0 1)) (hinj : InjOn φ (closedBall 0 1))
    (him : φ '' closedBall 0 1 = G.disc v)
    (hd : ∀ e, Disjoint (φ '' ball 0 1) (G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1)))
    {E : (Σ h : G.halfEdges v, Fin (colour h.1.1)) → OpenPartialHomeomorph F ℂ}
    (hE : ∀ i, ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ (E i) (E i).source)
    (hE' : ∀ i, ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ (E i).symm (E i).target)
    (h0 : ∀ i, (0 : ℂ) ∈ (E i).target)
    (hEp : ∀ i, (E i).symm 0 = G.endPoint colour i.1.1.1 i.1.1.2 i.2)
    (hside : ∀ i, ∀ z ∈ (E i).target, (E i).symm z ∈ φ '' ball 0 1 ↔ z.re < 0) :
    ∃ (A : (Σ h : G.halfEdges v, Fin (colour h.1.1)) → Set F)
      (f : (Σ h : G.halfEdges v, Fin (colour h.1.1)) → Σ h : G.halfEdges v, Fin (colour h.1.1)),
      (∀ i, (f i).1 ≠ i.1) ∧
      (∀ i, IsCompact (A i) ∧ IsPreconnected (A i)) ∧
      (∀ i, G.endPoint colour i.1.1.1 i.1.1.2 i.2 ∈ A i ∧
        G.endPoint colour (f i).1.1.1 (f i).1.1.2 (f i).2 ∈ A i ∧
        A i ⊆ φ '' ball 0 1 ∪ {G.endPoint colour i.1.1.1 i.1.1.2 i.2,
          G.endPoint colour (f i).1.1.1 (f i).1.1.2 (f i).2}) ∧
      (∀ i j, A i = A j ∨ Disjoint (A i) (A j)) ∧
      (∀ y ∈ ⋃ i, A i, y ∈ φ '' ball 0 1 → IsLocalArc (𝓡 2) (⋃ i, A i) y) ∧
      ∃ δ > 0, ∀ i, ball (0 : ℂ) δ ⊆ (E i).target ∧
        (⋃ j, A j) ∩ (E i).symm '' ball 0 δ =
          (E i).symm '' ((fun x : ℝ => (x : ℂ)) '' Ioc (-δ) 0) := by
  classical
  obtain ⟨u, hu, hkinj, -⟩ := G.exists_vertex_key colour hφ hinj him hd
  have hcard : (Finset.univ : Finset (Σ h : G.halfEdges v, Fin (colour h.1.1))).card =
      ∑ h ∈ G.halfEdges v, colour h.1 := by
    simp [Fintype.card_sigma, Finset.sum_attach (G.halfEdges v) fun h => colour h.1]
  have hbal : ∀ h : G.halfEdges v,
      2 * ((Finset.univ : Finset (Σ h : G.halfEdges v, Fin (colour h.1.1))).filter
        fun x => x.1 = h).card ≤
        (Finset.univ : Finset (Σ h : G.halfEdges v, Fin (colour h.1.1))).card := by
    intro h
    have h1 : ((Finset.univ : Finset (Σ h : G.halfEdges v, Fin (colour h.1.1))).filter
        fun x => x.1 = h) = Finset.univ.map (Function.Embedding.sigmaMk h) := by
      ext ⟨h', k⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Function.Embedding.sigmaMk_apply]
      exact ⟨fun he => by subst he; exact ⟨k, rfl⟩, fun ⟨_, he⟩ => (congrArg Sigma.fst he).symm⟩
    rw [h1, Finset.card_map, Finset.card_univ, Fintype.card_fin, hcard]
    exact hadm h.1 h.2
  obtain ⟨f, hf, hnc⟩ := exists_noncrossing_matching hkinj Finset.univ (hcard ▸ heven) hbal
  have hin : ∀ i : Σ h : G.halfEdges v, Fin (colour h.1.1),
      G.endPoint colour i.1.1.1 i.1.1.2 i.2 ∈ φ '' closedBall 0 1 := fun i => by
    rw [him]
    have h2 := (Finset.mem_filter.1 i.1.2).2
    have h3 := G.strip_end_mem_disc i.1.1.1 i.1.1.2 (Ioo_subset_Icc_self (cableCentre_mem_Ioo i.2))
    rwa [h2] at h3
  have hpinj : Function.Injective fun i : Σ h : G.halfEdges v, Fin (colour h.1.1) =>
      G.endPoint colour i.1.1.1 i.1.1.2 i.2 := fun i j h =>
    hkinj (congrArg (fun x => (u * Function.invFunOn φ (closedBall 0 1) x).arg) h)
  obtain ⟨A, hA1, hA2, hA3, hA4, hA5⟩ := exists_cell_arcs hφ hinj hin
    (fun i => fun h => Set.disjoint_left.1 (hd i.1.1.1) h (G.endPoint_mem_strip colour _ _ i.2))
    hpinj (fun i => (hf i (Finset.mem_univ i)).2.1)
    (fun i h => (hf i (Finset.mem_univ i)).2.2 (congrArg Sigma.fst h)) hu (fun _ => rfl)
    (fun i j h1 h2 => hnc i (Finset.mem_univ i) j (Finset.mem_univ j) h1 h2) hE hE' h0 hEp hside
  exact ⟨A, f, fun i => (hf i (Finset.mem_univ i)).2.2, hA1, hA2, hA3, hA4, hA5⟩

variable {colour}

/-- **States exist.**  An admissible colouring has a state for every choice of diagrams, over
which a framed link lies. -/
theorem exists_isState_framedLink
    (hadm : ∀ v, ∀ h ∈ G.halfEdges v, 2 * colour h.1 ≤ ∑ h2 ∈ G.halfEdges v, colour h2.1)
    (heven : ∀ v, Even (∑ h ∈ G.halfEdges v, colour h.1))
    (D : ∀ e, TemperleyLiebB.Diagram (colour e) (colour e)) :
    ∃ C : Set F, G.IsState colour D C ∧
      ∃ L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ),
        (L : Set (F × ℝ)) = C ×ˢ Icc (-1 : ℝ) 1 := by
  choose φ hφ hinj him hd using G.exists_disc_param
  let P := Σ h : Fin nE × Bool, Fin (colour h.1)
  let pt : P → F := fun i => G.endPoint colour i.1.1 i.1.2 i.2
  have hchart : ∀ i : P, ∃ E : OpenPartialHomeomorph F ℂ,
      ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ E E.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ E.symm E.target ∧ (0 : ℂ) ∈ E.target ∧ E.symm 0 = pt i ∧
      ∀ z ∈ E.target, (E.symm z ∈ G.strip i.1.1 '' (Ioo 0 1 ×ˢ Ioo (-1) 1) ↔ z.re < 0) ∧
        (E.symm z ∈ φ (G.ends i.1.1 i.1.2) '' ball 0 1 ↔ 0 < z.re) := fun i =>
    G.exists_endChart i.1.1 i.1.2 (hφ _) (hinj _) (him _) (hd _) (cableCentre_mem_Ioo i.2)
  choose E hEs hEs' hE0 hEp hEside using hchart
  -- the arcs of the strips
  let ES : ∀ e, Fin (colour e) ⊕ Fin (colour e) → OpenPartialHomeomorph F ℂ := fun e =>
    Sum.elim (fun k => E ⟨(e, false), k⟩) fun k => E ⟨(e, true), k⟩
  have hS := fun e => G.exists_edge_arcs colour e (D e) (E := ES e)
    (by rintro (k | k) <;> exact hEs _) (by rintro (k | k) <;> exact hEs' _)
    (by rintro (k | k) <;> exact hE0 _) (by rintro (k | k) <;> exact hEp _)
    (by rintro (k | k) z hz <;> exact (hEside _ z hz).1)
  choose AS hASc hASp hASd hASl δS hδS hASE using hS
  -- the arcs of the discs
  let ED : ∀ v, (Σ h : G.halfEdges v, Fin (colour h.1.1)) → OpenPartialHomeomorph F ℂ :=
    fun v i => (E ⟨i.1.1, i.2⟩).transHomeomorph (Homeomorph.neg ℂ)
  have hEDsymm : ∀ v i z, (ED v i).symm z = (E ⟨i.1.1, i.2⟩).symm (-z) := fun v i z => rfl
  have hEDt : ∀ v i z, z ∈ (ED v i).target ↔ -z ∈ (E ⟨i.1.1, i.2⟩).target := fun v i z => Iff.rfl
  have hD := fun v => G.exists_vertex_arcs colour v (hadm v) (heven v) (hφ v) (hinj v) (him v)
    (hd v) (E := ED v)
    (fun i => contDiff_neg.contMDiff.comp_contMDiffOn (hEs ⟨i.1.1, i.2⟩))
    (fun i => ((hEs' ⟨i.1.1, i.2⟩).comp contDiff_neg.contMDiff.contMDiffOn
      fun z hz => (hEDt v i z).1 hz).congr fun z _ => hEDsymm v i z)
    (fun i => (hEDt v i 0).2 (by simpa using hE0 ⟨i.1.1, i.2⟩))
    (fun i => by rw [hEDsymm, neg_zero]; exact hEp ⟨i.1.1, i.2⟩)
    (fun i z hz => by
      rw [hEDsymm]
      have h := (hEside ⟨i.1.1, i.2⟩ _ ((hEDt v i z).1 hz)).2
      have h2 : G.ends i.1.1.1 i.1.1.2 = v := (Finset.mem_filter.1 i.1.2).2
      rw [h2] at h
      simpa using h)
  choose AD fD hfD hADc hADp hADd hADl δD hδD hADE using hD
  set Ko := fun e => G.strip e '' (Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1)
  set K := fun e => G.strip e '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
  have hKoK : ∀ e, Ko e ⊆ K e := fun e =>
    image_mono (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  set Do := fun v => φ v '' ball 0 1
  have hDoD : ∀ v, Do v ⊆ G.disc v := fun v =>
    (image_mono ball_subset_closedBall).trans (him v).subset
  have hdiag : ∀ e i, ∃ b k, G.diagramPoint colour e i = G.endPoint colour e b k := by
    rintro e (k | k) <;> exact ⟨_, k, rfl⟩
  set C : Set F := (⋃ e, ⋃ i, AS e i) ∪ ⋃ v, ⋃ i, AD v i
  have hASK : ∀ e i, AS e i ⊆ K e := fun e i => (hASp e i).2.2.trans (union_subset (hKoK e) (by
    rintro x (rfl | rfl)
    · obtain ⟨b, k, hb⟩ := hdiag e i; rw [hb]; exact G.endPoint_mem_strip colour e b k
    · obtain ⟨b, k, hb⟩ := hdiag e ((D e).1 i); rw [hb]; exact G.endPoint_mem_strip colour e b k))
  have hvp : ∀ v (i : Σ h : G.halfEdges v, Fin (colour h.1.1)),
      G.endPoint colour i.1.1.1 i.1.1.2 i.2 ∈ G.disc v := fun v i => by
    have h2 := (Finset.mem_filter.1 i.1.2).2
    have h3 := G.strip_end_mem_disc i.1.1.1 i.1.1.2 (Ioo_subset_Icc_self (cableCentre_mem_Ioo i.2))
    rwa [h2] at h3
  have hADdisc : ∀ v i, AD v i ⊆ G.disc v := fun v i => (hADp v i).2.2.trans
    (union_subset (hDoD v) (by rintro x (rfl | rfl) <;> exact hvp v _))
  have hptS : ∀ i : P, pt i ∈ ⋃ j, AS i.1.1 j := by
    rintro ⟨⟨e, b⟩, k⟩
    cases b
    · exact mem_iUnion.2 ⟨Sum.inl k, (hASp e _).1⟩
    · exact mem_iUnion.2 ⟨Sum.inr k, (hASp e _).1⟩
  have hptD : ∀ i : P, pt i ∈ ⋃ j, AD (G.ends i.1.1 i.1.2) j := fun i =>
    mem_iUnion.2 ⟨⟨⟨i.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩, i.2⟩, (hADp _ _).1⟩
  -- a point of the curves is inner to a cell or an end
  have hclass : ∀ x ∈ C, (∃ e, x ∈ Ko e) ∨ (∃ v, x ∈ Do v) ∨ ∃ i : P, x = pt i := by
    rintro x (hx | hx)
    · obtain ⟨e, j, hj⟩ : ∃ e j, x ∈ AS e j := by simpa using hx
      rcases (hASp e j).2.2 hj with h | rfl | rfl
      · exact Or.inl ⟨e, h⟩
      · obtain ⟨b, k, hb⟩ := hdiag e j
        exact Or.inr (Or.inr ⟨⟨(e, b), k⟩, hb⟩)
      · obtain ⟨b, k, hb⟩ := hdiag e ((D e).1 j)
        exact Or.inr (Or.inr ⟨⟨(e, b), k⟩, hb⟩)
    · obtain ⟨v, j, hj⟩ : ∃ v j, x ∈ AD v j := mem_iUnion.1 hx |>.imp fun v h => mem_iUnion.1 h
      rcases (hADp v j).2.2 hj with h | h | h
      · exact Or.inr (Or.inl ⟨v, h⟩)
      · exact Or.inr (Or.inr ⟨⟨j.1.1, j.2⟩, h⟩)
      · exact Or.inr (Or.inr ⟨⟨(fD v j).1.1, (fD v j).2⟩, h⟩)
  have hKdisj : ∀ e e' x, x ∈ K e → x ∈ K e' → e = e' := by
    rintro e e' x ⟨q, hq, rfl⟩ ⟨q', hq', he⟩
    exact ((G.strip_injective e' e q' hq' q hq he).1).symm
  have hCK : ∀ e, C ∩ K e = ⋃ i, AS e i := by
    intro e
    refine Subset.antisymm ?_ (iUnion_subset fun i x hx =>
      ⟨Or.inl (mem_iUnion₂.2 ⟨e, i, hx⟩), hASK e i hx⟩)
    rintro x ⟨hxC, hxK⟩
    rcases hclass x hxC with ⟨e', h⟩ | ⟨v, h⟩ | ⟨i, rfl⟩
    · obtain rfl := hKdisj e e' x hxK (hKoK e' h)
      rcases hxC with hx | hx
      · obtain ⟨e', j, hj⟩ : ∃ e' j, x ∈ AS e' j := by simpa using hx
        obtain rfl := hKdisj e e' x hxK (hASK e' j hj)
        exact mem_iUnion.2 ⟨j, hj⟩
      · obtain ⟨v, j, hj⟩ : ∃ v j, x ∈ AD v j := mem_iUnion.1 hx |>.imp fun v h => mem_iUnion.1 h
        exact absurd (hADdisc v j hj) (G.notMem_disc_of_mem_openStrip h v)
    · exact absurd hxK (Set.disjoint_left.1 (hd v e) h)
    · obtain rfl := hKdisj e i.1.1 _ hxK (G.endPoint_mem_strip colour _ _ i.2)
      exact hptS i
  have hCD : ∀ v, C ∩ G.disc v = ⋃ i, AD v i := by
    intro v
    refine Subset.antisymm ?_ (iUnion_subset fun i x hx =>
      ⟨Or.inr (mem_iUnion₂.2 ⟨v, i, hx⟩), hADdisc v i hx⟩)
    rintro x ⟨hxC, hxD⟩
    have hdd : ∀ w, x ∈ G.disc w → w = v := fun w hw => by
      by_contra hne
      exact Set.disjoint_left.1 (G.disjoint_disc w v hne) hw hxD
    rcases hclass x hxC with ⟨e, h⟩ | ⟨w, h⟩ | ⟨i, rfl⟩
    · exact absurd hxD (G.notMem_disc_of_mem_openStrip h v)
    · rcases hxC with hx | hx
      · obtain ⟨e, j, hj⟩ : ∃ e j, x ∈ AS e j := by simpa using hx
        exact absurd (hASK e j hj) (Set.disjoint_left.1 (hd w e) h)
      · obtain ⟨w', j, hj⟩ : ∃ w j, x ∈ AD w j := mem_iUnion.1 hx |>.imp fun v h => mem_iUnion.1 h
        obtain rfl := hdd w' (hADdisc w' j hj)
        exact mem_iUnion.2 ⟨j, hj⟩
    · obtain rfl : G.ends i.1.1 i.1.2 = v :=
        hdd _ (G.strip_end_mem_disc _ _ (Ioo_subset_Icc_self (cableCentre_mem_Ioo i.2)))
      exact hptD i
  have hCcomp : IsCompact C :=
    (isCompact_iUnion fun e => isCompact_iUnion fun i => (hASc e i).1).union
      (isCompact_iUnion fun v => isCompact_iUnion fun i => (hADc v i).1)
  have hKoo : ∀ e, IsOpen (Ko e) := fun e => by
    obtain ⟨ψ, hψ, hψi, -, hψo⟩ := G.exists_strip_param e
    change IsOpen (G.strip e '' _)
    rw [← hψo]
    exact isOpen_image_ball hψ hψi
  have hDoo : ∀ v, IsOpen (Do v) := fun v => isOpen_image_ball (hφ v) (hinj v)
  have hopen : ∀ {O A : Set F}, IsOpen O → IsCompact A → C ∩ O ⊆ A → A ⊆ C →
      ∀ y ∈ A, y ∈ O → IsLocalArc (𝓡 2) A y → IsLocalArc (𝓡 2) C y := by
    intro O A hO hA hsub hAC y hy hyO harc
    have h : C = A ∪ C ∩ Oᶜ := by
      refine Subset.antisymm (fun x hx => ?_) (union_subset hAC inter_subset_left)
      by_cases hxO : x ∈ O
      · exact Or.inl (hsub ⟨hx, hxO⟩)
      · exact Or.inr ⟨hx, hxO⟩
    rw [h]
    exact harc.union hA.isClosed (hCcomp.isClosed.inter hO.isClosed_compl) hy fun h => h.2 hyO
  -- near an end the two halves form a straight arc
  have hend : ∀ i : P, IsLocalArc (𝓡 2) C (pt i) := by
    rintro ⟨⟨e, b⟩, k⟩
    set i : P := ⟨(e, b), k⟩
    set v := G.ends e b
    let jd : Σ h : G.halfEdges v, Fin (colour h.1.1) :=
      ⟨⟨(e, b), Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩, k⟩
    obtain ⟨d₁, hd₁, hSE⟩ : ∃ d > 0, ball (0 : ℂ) d ⊆ (E i).target ∧
        (⋃ j, AS e j) ∩ (E i).symm '' ball 0 d =
          (E i).symm '' ((fun x : ℝ => (x : ℂ)) '' Ioc (-d) 0) := by
      cases b
      · exact ⟨δS e, hδS e, hASE e (Sum.inl k)⟩
      · exact ⟨δS e, hδS e, hASE e (Sum.inr k)⟩
    obtain ⟨hd₂t, hDE⟩ := hADE v jd
    obtain ⟨ρ, hρ, hρO⟩ : ∃ ρ > 0, ∀ z ∈ ball (0 : ℂ) ρ, ∀ j : P, pt j ≠ pt i →
        (E i).symm z ≠ pt j := by
      have hfin : IsClosed (pt '' {j | pt j ≠ pt i}) := (Set.toFinite _).isClosed
      obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1
        (((E i).continuousAt_symm (hE0 i)).preimage_mem_nhds (hfin.isOpen_compl.mem_nhds (by
          rw [hEp]; rintro ⟨j, hj, he⟩; exact hj he)))
      exact ⟨ρ, hρ, fun z hz j hj he => hball hz ⟨j, hj, he.symm⟩⟩
    set d := min (min d₁ (δD v)) ρ
    have hd0 : 0 < d := lt_min (lt_min hd₁ (hδD v)) hρ
    have hdd₁ : d ≤ d₁ := (min_le_left _ _).trans (min_le_left _ _)
    have hdd₂ : d ≤ δD v := (min_le_left _ _).trans (min_le_right _ _)
    have hdρ : d ≤ ρ := min_le_right _ _
    have hbt : ball (0 : ℂ) d ⊆ (E i).target := (ball_subset_ball hdd₁).trans hSE.1
    have hreal : ∀ {t r : ℝ}, |t| < r → (t : ℂ) ∈ ball (0 : ℂ) r := fun {t r} ht => by
      rwa [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    have htrace : C ∩ (E i).symm '' ball 0 d =
        (E i).symm '' ((fun x : ℝ => (x : ℂ)) '' Ioo (-d) d) := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨hxC, z, hz, rfl⟩
        suffices h : z.im = 0 by
          rw [mem_ball_zero_iff] at hz
          refine ⟨z, ⟨z.re, ?_, Complex.ext (by simp) (by simp [h])⟩, rfl⟩
          exact abs_lt.1 ((Complex.abs_re_le_norm z).trans_lt hz)
        rcases lt_trichotomy z.re 0 with hre | hre | hre
        · have hx : (E i).symm z ∈ ⋃ j, AS e j :=
            hCK e ▸ ⟨hxC, hKoK e (((hEside i z (hbt hz)).1).2 hre)⟩
          obtain ⟨_, ⟨s, hs, rfl⟩, hsz⟩ :=
            hSE.2.subset ⟨hx, mem_image_of_mem _ (ball_subset_ball hdd₁ hz)⟩
          have := (E i).symm.injOn (hSE.1 (hreal (abs_lt.2 ⟨hs.1, by linarith [hs.2]⟩)))
            (hbt hz) hsz
          rw [← this]; simp
        · rcases hclass _ hxC with ⟨e', h⟩ | ⟨w, h⟩ | ⟨j, hj⟩
          · exfalso
            have hxK : (E i).symm z ∉ Ko e := fun h' => by
              linarith [((hEside i z (hbt hz)).1).1 h']
            have hxD : (E i).symm z ∉ Do v := fun h' => by
              linarith [((hEside i z (hbt hz)).2).1 h']
            have hne : e' ≠ e := fun he => hxK (he ▸ h)
            obtain ⟨z', hz', hz'e⟩ : ∃ z' ∈ ball (0 : ℂ) d, (E i).symm z' ∈ Ko e ∩ Ko e' := by
              obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1
                (inter_mem (isOpen_ball.mem_nhds hz) (((E i).continuousAt_symm (hbt hz)).preimage_mem_nhds
                  ((hKoo e').mem_nhds h)))
              have hz1 : z - ((r / 2 : ℝ) : ℂ) ∈ ball z r := by
                simp [abs_of_pos hr]; linarith
              refine ⟨_, (hsub hz1).1, ((hEside i _ (hbt (hsub hz1).1)).1).2 ?_, (hsub hz1).2⟩
              simp [hre]; linarith
            exact hne (hKdisj e' e _ (hKoK _ hz'e.2) (hKoK _ hz'e.1))
          · exfalso
            have hxD : (E i).symm z ∉ Do v := fun h' => by
              linarith [((hEside i z (hbt hz)).2).1 h']
            have hne : w ≠ v := fun he => hxD (he ▸ h)
            obtain ⟨z', hz', hz'e⟩ : ∃ z' ∈ ball (0 : ℂ) d, (E i).symm z' ∈ Do v ∩ Do w := by
              obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1
                (inter_mem (isOpen_ball.mem_nhds hz) (((E i).continuousAt_symm (hbt hz)).preimage_mem_nhds
                  ((hDoo w).mem_nhds h)))
              have hz1 : z + ((r / 2 : ℝ) : ℂ) ∈ ball z r := by
                simp [abs_of_pos hr]; linarith
              refine ⟨_, (hsub hz1).1, ((hEside i _ (hbt (hsub hz1).1)).2).2 ?_, (hsub hz1).2⟩
              simp [hre]; linarith
            exact Set.disjoint_left.1 (G.disjoint_disc w v hne) (hDoD w hz'e.2) (hDoD v hz'e.1)
          · have hji : pt j = pt i := by
              by_contra hne
              exact hρO z (ball_subset_ball hdρ hz) j hne hj
            rw [(E i).symm.injOn (hbt hz) (hbt (mem_ball_self hd0))
              (hj.trans (hji.trans (hEp i).symm))]
            simp
        · have hx : (E i).symm z ∈ ⋃ j, AD v j :=
            hCD v ▸ ⟨hxC, hDoD v (((hEside i z (hbt hz)).2).2 hre)⟩
          have hz' : -z ∈ ball (0 : ℂ) (δD v) := by
            rw [mem_ball_zero_iff, norm_neg]
            exact mem_ball_zero_iff.1 (ball_subset_ball hdd₂ hz)
          obtain ⟨_, ⟨s, hs, rfl⟩, hsz⟩ := hDE.subset ⟨hx, -z, hz', by
            rw [hEDsymm, neg_neg]⟩
          rw [hEDsymm] at hsz
          have hst := hd₂t (hreal (abs_lt.2 ⟨hs.1, by linarith [hs.2, hδD v]⟩))
          have := (E i).symm.injOn ((hEDt v jd _).1 hst) (hbt hz) hsz
          rw [← this]; simp
      · rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
        refine ⟨?_, _, hreal (abs_lt.2 hs), rfl⟩
        rcases le_total s 0 with h | h
        · have hx := (hSE.2.superset ⟨_, ⟨s, ⟨by linarith [hs.1], h⟩, rfl⟩, rfl⟩).1
          exact (hCK e).superset hx |>.1
        · have hx := (hDE.superset ⟨_, ⟨-s, ⟨by linarith [hs.2], neg_nonpos.2 h⟩, rfl⟩, rfl⟩).1
          simp only [hEDsymm, Complex.ofReal_neg, neg_neg] at hx
          exact (hCD v).superset hx |>.1
    let c : ℝ → F := fun t => (E i).symm (t : ℂ)
    have hcI : ∀ t ∈ Icc (0 - d / 2) (0 + d / 2), (t : ℂ) ∈ ball (0 : ℂ) d := fun t ht =>
      hreal (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    have hcm : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 2) ∞ c (Ioo (-d) d) :=
      (hEs' i).comp Complex.ofRealCLM.contDiff.contMDiff.contMDiffOn fun t ht =>
        hbt (hreal (abs_lt.2 ht))
    have hhalf : ball (0 : ℂ) (d / 2) ⊆ ball 0 d := ball_subset_ball (by linarith)
    rw [← hEp i, show (E i).symm 0 = c 0 by simp [c]]
    refine isLocalArc_of_union (half_pos hd0) (c := c) (R := C ∩ ((E i).symm '' ball 0 (d / 2))ᶜ)
      (hcm.continuousOn.mono (Icc_subset_Ioo (by linarith) (by linarith)))
      (hcm.mono (Ioo_subset_Ioo (by linarith) (by linarith))) (fun t ht h => ?_)
      (fun s hs t ht h => Complex.ofReal_injective
        ((E i).symm.injOn (hbt (hcI s hs)) (hbt (hcI t ht)) h))
      (hCcomp.isClosed.inter ((E i).symm.isOpen_image_of_subset_source isOpen_ball
        (hhalf.trans hbt)).isClosed_compl) ?_ ?_
    · have htd : t ∈ Ioo (-d) d := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hem : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) (E i) (c t) :=
        ((hEs i).contMDiffAt ((E i).open_source.mem_nhds
          ((E i).map_target (hbt (hreal (abs_lt.2 htd)))))).mdifferentiableAt (by simp)
      have hcd := (hcm.contMDiffAt (isOpen_Ioo.mem_nhds htd)).mdifferentiableAt (by simp)
      have heq : ((E i) ∘ c) =ᶠ[𝓝 t] fun s : ℝ => (s : ℂ) := by
        filter_upwards [isOpen_Ioo.mem_nhds htd] with s hs
        exact (E i).right_inv (hbt (hreal (abs_lt.2 hs)))
      have h1 := mfderiv_comp t hem hcd
      rw [h, heq.mfderiv_eq, mfderiv_eq_fderiv] at h1
      have h2 : HasFDerivAt (fun s : ℝ => (s : ℂ)) Complex.ofRealCLM t :=
        Complex.ofRealCLM.hasFDerivAt
      rw [h2.fderiv] at h1
      have h3 := DFunLike.congr_fun h1 (1 : ℝ)
      simp at h3
      have h4 : Complex.ofRealCLM (1 : ℝ) = (0 : ℂ) := h3
      simp at h4
    · rw [Set.disjoint_left]
      rintro _ ⟨t, ht, rfl⟩ ⟨-, h⟩
      exact h ⟨t, hreal (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩), rfl⟩
    · refine Subset.antisymm (fun x hx => ?_) (union_subset ?_ inter_subset_left)
      · by_cases hxb : x ∈ (E i).symm '' ball 0 (d / 2)
        · obtain ⟨z, hz, rfl⟩ := hxb
          obtain ⟨_, ⟨s, hs, rfl⟩, hsz⟩ :=
            htrace.subset ⟨hx, mem_image_of_mem _ (hhalf hz)⟩
          obtain rfl := (E i).symm.injOn (hbt (hreal (abs_lt.2 hs))) (hbt (hhalf hz)) hsz
          rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt] at hz
          exact Or.inl ⟨s, ⟨by linarith [hz.1], by linarith [hz.2]⟩, rfl⟩
        · exact Or.inr ⟨hx, hxb⟩
      · rintro _ ⟨t, ht, rfl⟩
        exact (htrace.superset ⟨_, ⟨t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, rfl⟩, rfl⟩).1
  have harc : ∀ y ∈ C, IsLocalArc (𝓡 2) C y := by
    intro y hy
    rcases hclass y hy with ⟨e, h⟩ | ⟨v, h⟩ | ⟨i, rfl⟩
    · have hyA : y ∈ ⋃ i, AS e i := hCK e ▸ ⟨hy, hKoK e h⟩
      exact hopen (hKoo e) (isCompact_iUnion fun i => (hASc e i).1)
        (fun x hx => hCK e ▸ ⟨hx.1, hKoK e hx.2⟩)
        (fun x hx => ((hCK e).superset hx).1) y hyA h (hASl e y hyA h)
    · have hyA : y ∈ ⋃ i, AD v i := hCD v ▸ ⟨hy, hDoD v h⟩
      exact hopen (hDoo v) (isCompact_iUnion fun i => (hADc v i).1)
        (fun x hx => hCD v ▸ ⟨hx.1, hDoD v hx.2⟩)
        (fun x hx => ((hCD v).superset hx).1) y hyA h (hADl v y hyA h)
    · exact hend i
  refine ⟨C, ⟨?_, fun e b => ?_, fun e x hx => ?_, fun v x hx => ?_⟩,
    exists_framedLink_of_isLocalArc hCcomp harc⟩
  · rintro x (hx | hx)
    · obtain ⟨e, j, hj⟩ : ∃ e j, x ∈ AS e j := by simpa using hx
      exact Or.inr (mem_iUnion.2 ⟨e, hASK e j hj⟩)
    · obtain ⟨v, j, hj⟩ : ∃ v j, x ∈ AD v j := mem_iUnion.1 hx |>.imp fun v h => mem_iUnion.1 h
      exact Or.inl (mem_iUnion.2 ⟨v, hADdisc v j hj⟩)
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨hxC, s, hs, rfl⟩
      rcases hclass _ hxC with ⟨e', h⟩ | ⟨v, h⟩ | ⟨⟨⟨e', b'⟩, k⟩, hi⟩
      · exact absurd (G.strip_end_mem_disc e b hs) (G.notMem_disc_of_mem_openStrip h _)
      · exact absurd (mem_image_of_mem (G.strip e)
          (show ((if b then 1 else 0 : ℝ), s) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 from
            ⟨by cases b <;> simp, hs⟩)) (Set.disjoint_left.1 (hd v e) h)
      · obtain ⟨rfl, hq⟩ := G.strip_injective e e' _ ⟨by cases b <;> simp, hs⟩ _
          ⟨by cases b' <;> simp, Ioo_subset_Icc_self (cableCentre_mem_Ioo k)⟩ hi
        obtain ⟨hb, rfl⟩ := Prod.ext_iff.1 hq
        obtain rfl : b = b' := by cases b <;> cases b' <;> simp at hb ⊢
        exact ⟨k, rfl⟩
    · rintro _ ⟨k, rfl⟩
      exact ⟨((hCK e).superset (hptS ⟨(e, b), k⟩)).1,
        cableCentre _ k, Ioo_subset_Icc_self (cableCentre_mem_Ioo k), rfl⟩
  · change x ∈ C ∩ K e at hx
    rw [hCK e] at hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    refine ⟨i, ?_⟩
    change connectedComponentIn (C ∩ K e) x ∩ _ = _
    rw [hCK e, connectedComponentIn_iUnion_eq (fun j => (hASc e j).1.isClosed)
      (fun j => (hASc e j).2) (hASd e) hi]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨hA, j, rfl⟩
      refine ((hASp e i).2.2 hA).resolve_left fun h => ?_
      obtain ⟨b, k, hb⟩ := hdiag e j
      rw [hb] at h
      exact G.endPoint_notMem_openStrip colour e e b k h
    · rintro _ (rfl | rfl)
      · exact ⟨(hASp e i).1, i, rfl⟩
      · exact ⟨(hASp e i).2.1, _, rfl⟩
  · rw [hCD v] at hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    refine ⟨i.1.1, i.1.2, (fD v i).1.1, (fD v i).1.2, fun he => hfD v i (Subtype.ext he.symm),
      i.2, (fD v i).2, ?_⟩
    rw [hCD v, connectedComponentIn_iUnion_eq (fun j => (hADc v j).1.isClosed)
      (fun j => (hADc v j).2) (hADd v) hi]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨hA, h, -, k, rfl⟩
      exact ((hADp v i).2.2 hA).resolve_left fun h' =>
        Set.disjoint_left.1 (hd v h.1) h' (G.endPoint_mem_strip colour _ _ k)
    · rintro _ (rfl | rfl)
      · exact ⟨(hADp v i).1, i.1.1, i.1.2, i.2, rfl⟩
      · exact ⟨(hADp v i).2.1, (fD v i).1.1, (fD v i).1.2, (fD v i).2, rfl⟩

end Skein.StripGraph
