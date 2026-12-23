/-
The component of a marked point and the star strata.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Maps.GraphCut.Existence
import Canon.Lemmas.StableMappingClass.Recon.Bridge.SmoothLocus
import Canon.Lemmas.StableMappingClass.Recon.Detection.Strata

/-!
# The geometry of the star strata

A curve lies in the stratum of a star graph at the leg `q` exactly when it has a cut along the
graph without inner nodes at the centre.  The centre is then the component through the mark `q`,
the edges are the nodes meeting it and the dimension of the centre is that of the component.  So
two star strata meet only when their graphs cut alike, and then they are equal.

## Main definitions

* `centralPairs`, `componentDim`: the nodes at the component of a mark and its dimension.

## Main results

* `exists_graphCut_of_glueGraph`: the cut of a value of the gluing map of a graph.
* `exists_equiv_starMap`: the strata as sets of curves with cuts.
* `exists_starGraph`: every curve with a component of large genus through `q` has a star graph.
* `range_inter`: a stratum meets the image of a graph of no larger centre only in itself.
-/

open Function Set Topology ModuliIntersectionData StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

variable {g n : ℕ} {Γ Γ' : StableGraph g n} {C : StableNodalCurve g n} {q : Fin n} {G : ℕ}

/-- The node pairs meeting the component of a marked point. -/
def centralPairs (C : StableNodalCurve g n) (q : Fin n) : Set (Sym2 C.carrier) :=
  {z ∈ C.nodePairs | ∃ x ∈ z, x ∈ connectedComponent (C.mark q)}

/-- The dimension of the moduli space of the component of a marked point. -/
def componentDim (C : StableNodalCurve g n) (q : Fin n) : ℕ :=
  3 * Surface.genus (connectedComponent (C.mark q)) +
    ((range C.mark ∪ C.branchSet) ∩ connectedComponent (C.mark q)).ncard - 3

/-- The component of the mark has at most the genus and dimension of the centre. -/
theorem componentDim_le (d : GraphCut Γ C) (q : Fin n) :
    Surface.genus (connectedComponent (C.mark q)) ≤ Γ.genus (Γ.legVertex q) ∧
      componentDim C q + (d.inner (Γ.legVertex q)).ncard ≤ starDim Γ q := by
  have h := d.component_le (C.mark q)
  have h3 := three_le_genus_add_ncard C (C.mark q)
  rw [d.vertex_mark] at h
  refine ⟨h.1, ?_⟩
  simp only [componentDim, starDim]
  omega

/-- A smooth centre is the component of the mark. -/
theorem component_eq_center (d : GraphCut Γ C) (h : d.inner (Γ.legVertex q) = ∅) :
    d.vertex ⁻¹' {Γ.legVertex q} = connectedComponent (C.mark q) ∧
      Surface.genus (connectedComponent (C.mark q)) = Γ.genus (Γ.legVertex q) ∧
      componentDim C q = starDim Γ q := by
  have h' := d.component_eq (x := C.mark q) (by rwa [d.vertex_mark])
  rw [d.vertex_mark] at h'
  refine ⟨h'.1, h'.2.1, ?_⟩
  rw [componentDim, h'.2.1, h'.2.2, starDim]

/-- For a star graph with smooth centre the edges are the nodes at the component of the mark. -/
theorem cutPairs_eq_centralPairs (hΓ : IsStarGraph Γ G q) (d : GraphCut Γ C)
    (h : d.inner (Γ.legVertex q) = ∅) : cutPairs d.point = centralPairs C q := by
  obtain ⟨hfib, -, -⟩ := component_eq_center d h
  refine Subset.antisymm (range_subset_iff.2 fun k => ⟨d.cut_subset (mem_range_self k), ?_⟩)
    fun z ⟨hz, x, hx, hxK⟩ => (d.inner_eq_empty_iff _).1 h z hz x hx (hfib.ge hxK)
  rcases hΓ.endVertex_eq k with he | he
  · exact ⟨_, Sym2.mem_mk_left _ _, hfib.le ((d.vertex_point _).trans he)⟩
  · exact ⟨_, Sym2.mem_mk_right _ _, hfib.le ((d.vertex_point _).trans he)⟩

/-- **The star graph of a curve** at a mark on a component of large genus. -/
theorem exists_starGraph (C : StableNodalCurve g n) (q : Fin n)
    (hG : G ≤ Surface.genus (connectedComponent (C.mark q))) :
    ∃ (Γ : StableGraph g n) (d : GraphCut Γ C),
      IsStarGraph Γ G q ∧ d.inner (Γ.legVertex q) = ∅ := by
  obtain ⟨Γ, d, hd⟩ := exists_graphCut C (S := centralPairs C q) fun z hz => hz.1
  have := ChartedSpace.locallyConnectedSpace ℂ C.carrier
  set K := connectedComponent (C.mark q)
  have hK : IsClopen K := ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
  have hK' : ∀ x, x ∈ K → d.vertex x = Γ.legVertex q := fun x hx =>
    (isPreconnected_connectedComponent.constant d.continuous_vertex.continuousOn hx
      mem_connectedComponent).trans (d.vertex_mark q)
  have hfib : ∀ x, d.vertex x = Γ.legVertex q → x ∈ K := fun x hx => by
    have h := d.connected K.boolIndicator ((continuous_boolIndicator_iff_isClopen K).2 hK)
      (fun z hz a ha b hb => ?_) (C.mark q) x ((d.vertex_mark q).trans hx.symm)
    · exact (mem_iff_boolIndicator _ _).2
        (h.symm.trans ((mem_iff_boolIndicator _ _).1 mem_connectedComponent))
    · have hout : ∀ c ∈ z, K.boolIndicator c = false := fun c hc =>
        (notMem_iff_boolIndicator _ _).1 fun hcK => hz.2 (hd ▸ ⟨hz.1, c, hc, hcK⟩)
      rw [hout a ha, hout b hb]
  have hin : d.inner (Γ.legVertex q) = ∅ := (d.inner_eq_empty_iff _).2 fun z hz x hx hxv =>
    hd ▸ ⟨hz, x, hx, hfib x hxv⟩
  refine ⟨Γ, d, ⟨hG.trans (component_eq_center d hin).2.1.le, fun k => ?_⟩, hin⟩
  obtain ⟨-, x, hx, hxK⟩ := hd.le (mem_range_self k)
  rcases Sym2.mem_iff.1 hx with rfl | rfl
  exacts [Or.inl ((d.vertex_point _).symm.trans (hK' _ hxK)),
    Or.inr ((d.vertex_point _).symm.trans (hK' _ hxK))]

variable {M : ModuliIntersectionData.{1}}

/-- **A value of the gluing map of a graph has a cut**, whose inner nodes at each vertex are as
many as the nodes of the curve glued there. -/
theorem exists_graphCut_of_glueGraph (e : ∀ g n, M.space g n ≃ₜ StableNodalCurve.Moduli g n)
    (hglue : ∀ (Cs : ∀ v, StableNodalCurve (Γ.genus v) (Γ.valence v)) (C : StableNodalCurve g n),
      C.IsGluing Cs (graphJoins Γ) (graphLeg Γ) →
        e g n (M.glueGraph Γ fun v => (e _ _).symm (.mk (Cs v))) = .mk C)
    {x : ∀ v, M.space (Γ.genus v) (Γ.valence v)} (hC : e g n (M.glueGraph Γ x) = .mk C) :
    ∃ (Cs : ∀ v, StableNodalCurve (Γ.genus v) (Γ.valence v)) (d : GraphCut Γ C),
      (∀ v, x v = (e _ _).symm (.mk (Cs v))) ∧ ∀ v, (d.inner v).ncard = (Cs v).nodes := by
  choose Cs hCs using fun v => exists_mk_eq (e _ _ (x v))
  obtain rfl : x = fun v => (e _ _).symm (StableNodalCurve.Moduli.mk (Cs v)) :=
    funext fun v => by rw [hCs, Homeomorph.symm_apply_apply]
  obtain ⟨C₀, hC₀⟩ := exists_isGluing (isGluingPattern_graph Γ) Cs
  rw [hglue Cs C₀ hC₀] at hC
  obtain ⟨d, hd⟩ := exists_graphCut_of_isGluing (isGluing_of_isomorphic hC₀ (mk_eq_mk_iff.1 hC))
  exact ⟨Cs, d, fun v => rfl, hd⟩

/-- **The strata as sets of curves with cuts.** -/
theorem exists_equiv_starMap (hM : M.IsDeligneMumford) :
    ∃ e : ∀ g n, M.space g n ≃ₜ StableNodalCurve.Moduli g n,
      ∀ (g n : ℕ) (Γ : StableGraph g n) (q : Fin n),
        (∀ x (C : StableNodalCurve g n), e g n (M.glueGraph Γ x) = .mk C →
          ∃ d : GraphCut Γ C, x ∈ starDomain M Γ q ↔ d.inner (Γ.legVertex q) = ∅) ∧
        ∀ C : StableNodalCurve g n, (e g n).symm (.mk C) ∈ range (starMap M Γ q) ↔
          ∃ d : GraphCut Γ C, d.inner (Γ.legVertex q) = ∅ := by
  obtain ⟨e, hrel, hsep, hnonsep, hglue, -⟩ := hM
  refine ⟨e, fun g n Γ q => ?_⟩
  have hdom : ∀ (Cs : ∀ v, StableNodalCurve (Γ.genus v) (Γ.valence v)),
      (fun v => (e _ _).symm (StableNodalCurve.Moduli.mk (Cs v))) ∈ starDomain M Γ q ↔
        (Cs (Γ.legVertex q)).nodes = 0 := fun Cs => by
    refine ⟨fun h => ?_, fun h hb => nodes_ne_zero_of_mem_boundary M e hrel hsep hnonsep hb h⟩
    by_contra h0
    exact h (mem_boundary_of_nodes_ne_zero M e hrel hsep hnonsep _ h0)
  have key : ∀ x (C : StableNodalCurve g n), e g n (M.glueGraph Γ x) = .mk C →
      ∃ d : GraphCut Γ C, x ∈ starDomain M Γ q ↔ d.inner (Γ.legVertex q) = ∅ := by
    intro x C hC
    obtain ⟨Cs, d, hx, hd⟩ :=
      exists_graphCut_of_glueGraph e (fun Cs C h => hglue g n Γ Cs C _ (slot_graphLeg Γ) h) hC
    obtain rfl : x = fun v => (e _ _).symm (StableNodalCurve.Moduli.mk (Cs v)) := funext hx
    refine ⟨d, (hdom Cs).trans ⟨fun h => ?_, fun h => ?_⟩⟩
    · exact (ncard_eq_zero ((finite_range _).subset fun z hz => hz.1.1)).1 ((hd _).trans h)
    · rw [← hd, h, ncard_empty]
  refine ⟨key, fun C => ⟨fun ⟨y, hy⟩ => ?_, fun ⟨d, hd⟩ => ?_⟩⟩
  · obtain ⟨d, hd⟩ := key y.1 C (by
      rw [← (e g n).apply_symm_apply (.mk C), ← hy]
      rfl)
    exact ⟨d, hd.1 y.2⟩
  · obtain ⟨Cs, i, he, -, -, -, hnode, hC⟩ := d.exists_pieces
    have h0 : (Cs (Γ.legVertex q)).nodes = 0 := by
      rw [← ncard_nodePairs, ← ncard_image_of_injective _ (Sym2.map.injective (he _).injective),
        hnode, hd, ncard_empty]
    refine ⟨⟨_, (hdom Cs).2 h0⟩, (e g n).eq_symm_apply.2 ?_⟩
    exact hglue g n Γ Cs C (graphLeg Γ) (slot_graphLeg Γ) hC

/-- Strata of graphs with the same edges on one curve are contained in each other. -/
theorem range_starMap_subset (hM : M.IsDeligneMumford) (d : GraphCut Γ C) (d' : GraphCut Γ' C)
    (hcut : cutPairs d'.point = cutPairs d.point) :
    range (starMap M Γ q) ⊆ range (starMap M Γ' q) := by
  obtain ⟨e, he⟩ := exists_equiv_starMap hM
  intro p hp
  obtain ⟨C₂, hC₂⟩ := exists_mk_eq (e g n p)
  rw [← (e g n).symm_apply_apply p, ← hC₂] at hp ⊢
  obtain ⟨d₂, hd₂⟩ := ((he g n Γ q).2 C₂).1 hp
  obtain ⟨d₂', hc, hv⟩ := GraphCut.exists_transfer d d' hcut d₂
  refine ((he g n Γ' q).2 C₂).2 ⟨d₂', (d₂'.inner_eq_empty_iff _).2 fun z hz x hx hxv => ?_⟩
  rw [← d₂'.vertex_mark q, hv, d₂.vertex_mark] at hxv
  exact hc ▸ (d₂.inner_eq_empty_iff _).1 hd₂ z hz x hx hxv

/-- **A stratum meets the image of a graph of no larger centre only in itself.** -/
theorem range_inter (hM : M.IsDeligneMumford) (hΓ : IsStarGraph Γ G q) (hΓ' : IsStarGraph Γ' G q)
    (hle : starDim Γ q ≤ starDim Γ' q) {x : ∀ v, M.space (Γ.genus v) (Γ.valence v)}
    {y : starDomain M Γ' q} (hxy : M.glueGraph Γ x = starMap M Γ' q y) :
    starDim Γ q = starDim Γ' q ∧ range (starMap M Γ q) = range (starMap M Γ' q) ∧
      x ∈ starDomain M Γ q := by
  obtain ⟨e, he⟩ := exists_equiv_starMap hM
  obtain ⟨C, hC⟩ := exists_mk_eq (e g n (M.glueGraph Γ x))
  obtain ⟨d, hd⟩ := (he g n Γ q).1 x C hC.symm
  obtain ⟨d', hd'⟩ := (he g n Γ' q).1 y.1 C (by rw [hC, hxy]; rfl)
  have h := (componentDim_le d q).2
  have hin' := hd'.1 y.2
  rw [(component_eq_center d' hin').2.2] at h
  have hin : d.inner (Γ.legVertex q) = ∅ :=
    (ncard_eq_zero ((finite_range _).subset fun z hz => hz.1.1)).1 (by omega)
  have hcut : cutPairs d'.point = cutPairs d.point :=
    (cutPairs_eq_centralPairs hΓ' d' hin').trans (cutPairs_eq_centralPairs hΓ d hin).symm
  exact ⟨by omega, (range_starMap_subset hM d d' hcut).antisymm
    (range_starMap_subset hM d' d hcut.symm), hd.2 hin⟩

end StableMappingClass.Recon
