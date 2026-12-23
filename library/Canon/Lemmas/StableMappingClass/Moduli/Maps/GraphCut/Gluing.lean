/-
Curves cut along a stable graph.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Maps.GraphCut.Basic
import Canon.Lemmas.StableMappingClass.Moduli.Maps.StableGraph
import Canon.Lemmas.StableMappingClass.Recon.GraphCut.Incidence

/-!
# Cuts of a curve along a stable graph

A curve is glued along a stable graph exactly when the components can be given to the vertices and
points to the legs and half-edges so that the edges become nodes, the other nodes stay at one
vertex and connect what lies there, and the genera and valences are those of the vertices.

## Main definitions

* `GraphCut Γ C`: such data on the curve `C`.

## Main results

* `GraphCut.exists_pieces`: the curve is a gluing along the graph.
* `exists_graphCut_of_isGluing`: a gluing along the graph has such data.
* `GraphCut.component_le`: a component has at most the genus and dimension of its vertex.
* `GraphCut.component_eq`: a vertex without inner nodes is one component.
-/

open Function Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

variable {g n : ℕ}

/-- The legs and half-edges at a vertex are as many as its valence. -/
theorem natCard_slotVertex (Γ : StableGraph g n) (v : Fin Γ.numVertices) :
    Nat.card {s : Γ.Slot // Γ.slotVertex s = v} = Γ.valence v := by
  classical
  rw [Recon.Cut.valence_eq_card, Nat.card_eq_fintype_card]

/-- **A cut of a curve along a stable graph.** -/
structure GraphCut (Γ : StableGraph g n) (C : StableNodalCurve g n) where
  /-- The vertex of a point. -/
  vertex : C.carrier → Fin Γ.numVertices
  /-- It is locally constant. -/
  continuous_vertex : Continuous vertex
  /-- The points of the legs and half-edges. -/
  point : Γ.Slot → C.carrier
  /-- They are different. -/
  injective_point : Injective point
  /-- The points of the legs are the marks. -/
  point_leg : ∀ j, point (Sum.inl j) = C.mark j
  /-- They lie at their vertices. -/
  vertex_point : ∀ s, vertex (point s) = Γ.slotVertex s
  /-- The edges are nodes. -/
  cut_subset : cutPairs point ⊆ C.nodePairs
  /-- The other nodes stay at one vertex. -/
  vertex_eq : ∀ z ∈ C.nodePairs \ cutPairs point, ∀ x ∈ z, ∀ y ∈ z, vertex x = vertex y
  /-- These nodes connect what is at one vertex. -/
  connected : ∀ F : C.carrier → Bool, Continuous F →
    (∀ z ∈ C.nodePairs \ cutPairs point, ∀ x ∈ z, ∀ y ∈ z, F x = F y) →
    ∀ x y, vertex x = vertex y → F x = F y
  /-- The genera and valences are those of the graph. -/
  fibreEuler_eq : ∀ v, fibreEuler C vertex v = 2 * (Γ.genus v : ℤ) - 2 + Γ.valence v

namespace GraphCut

variable {Γ : StableGraph g n} {C : StableNodalCurve g n} (d : GraphCut Γ C)

/-- The nodes that are left at a vertex. -/
abbrev inner (v : Fin Γ.numVertices) : Set (Sym2 C.carrier) :=
  innerPairs C (cutPairs d.point) d.vertex v

/-- The special points at a vertex. -/
theorem ncard_special_eq (v : Fin Γ.numVertices) :
    ((range C.mark ∪ C.branchSet) ∩ d.vertex ⁻¹' {v}).ncard =
      Γ.valence v + 2 * (d.inner v).ncard := by
  rw [ncard_special_fibre C d.injective_point d.point_leg d.cut_subset d.vertex_eq,
    ← natCard_slotVertex Γ v]
  simp only [d.vertex_point]

/-- Every vertex has a point. -/
theorem exists_vertex_eq (v : Fin Γ.numVertices) : ∃ x, d.vertex x = v := by
  by_contra h
  have hne : ∀ x, d.vertex x ≠ v := not_exists.1 h
  have h0 : Γ.valence v = 0 := by
    rw [← natCard_slotVertex]
    exact (Nat.card_eq_zero.2 (Or.inl ⟨fun s => hne _ ((d.vertex_point s.1).trans s.2)⟩))
  have he : d.vertex ⁻¹' {v} = ∅ := eq_empty_of_forall_notMem hne
  have hf := d.fibreEuler_eq v
  have := Γ.two_lt_valence v
  simp only [fibreEuler, genusDefect, he, image_empty, finsum_mem_empty, inter_empty,
    ncard_empty, h0] at hf
  omega

/-- **The pieces of a cut.** -/
theorem exists_pieces :
    ∃ (Cs : ∀ v, StableNodalCurve (Γ.genus v) (Γ.valence v))
      (i : ∀ v, (Cs v).carrier → C.carrier),
      (∀ v, IsOpenEmbedding (i v)) ∧ Bijective (fun p : Σ v, (Cs v).carrier => i p.1 p.2) ∧
      (∀ v x, d.vertex (i v x) = v) ∧
      (∀ v a, i v ((Cs v).mark a) = d.point (Γ.slot v a)) ∧
      (∀ v, Sym2.map (i v) '' (Cs v).nodePairs = d.inner v) ∧
      C.IsGluing Cs (graphJoins Γ) (graphLeg Γ) := by
  classical
  have := C.compactSpace
  let U : Fin Γ.numVertices → TopologicalSpace.Opens C.carrier :=
    fibreOpen C d.continuous_vertex
  let j : ∀ v, U v → C.carrier := fun v => Subtype.val
  have : ∀ v, CompactSpace (U v) := compactSpace_fibreOpen C d.continuous_vertex
  have : ∀ v, Nonempty (U v) := fun v => (d.exists_vertex_eq v).elim fun x hx => ⟨⟨x, hx⟩⟩
  have : ∀ v, Finite (ConnectedComponents (U v)) :=
    finite_connectedComponents_fibreOpen C d.continuous_vertex
  have he : ∀ v, IsOpenEmbedding (j v) := fun v => (U v).isOpen.isOpenEmbedding_subtypeVal
  have hb : Bijective fun p : Σ v, U v => j p.1 p.2 := bijective_fibreOpen C d.continuous_vertex
  let P : ∀ v, Set (Sym2 (U v)) := fun v => Sym2.map (j v) ⁻¹' d.inner v
  have hinj : ∀ v, Injective (Sym2.map (j v)) := fun v => Sym2.map.injective Subtype.val_injective
  have hPim : ∀ v, Sym2.map (j v) '' P v = d.inner v := fun v =>
    image_innerPairs C d.continuous_vertex _ v
  have hPfin : ∀ v, (P v).Finite := fun v =>
    ((finite_range _).subset fun z hz => hz.1.1).preimage (hinj v).injOn
  let m : ∀ v, Fin (Γ.valence v) → U v := fun v a =>
    ⟨d.point (Γ.slot v a), (d.vertex_point _).trans (slotVertex_slot Γ v a)⟩
  have hmi : ∀ v, Injective (m v) := fun v a b h => by
    have h' := (bijective_slot Γ).1 (a₁ := ⟨v, a⟩) (a₂ := ⟨v, b⟩)
      (d.injective_point (congrArg Subtype.val h))
    exact eq_of_heq (Sigma.mk.inj_iff.1 h').2
  have hmP : ∀ v a, ∀ z ∈ P v, m v a ∉ z := by
    intro v a z hz hmz
    have hmz' : d.point (Γ.slot v a) ∈ Sym2.map (j v) z := Sym2.mem_map.2 ⟨_, hmz, rfl⟩
    generalize Γ.slot v a = s at hmz'
    rcases s with l | ⟨k, b⟩
    · exact mark_notMem_branchSet C l
        (d.point_leg l ▸ mem_branchSet_iff.2 ⟨_, hz.1.1, hmz'⟩)
    · obtain ⟨z', hz', hzm⟩ := exists_mem_cutPairs d.point k b
      exact hz.1.2 (eq_of_mem_nodePairs hz.1.1 (d.cut_subset hz') hmz' hzm ▸ hz')
  have hconn : ∀ v, ∀ F : U v → Bool, Continuous F →
      (∀ z ∈ P v, ∀ x ∈ z, ∀ y ∈ z, F x = F y) → ∀ x y, F x = F y := fun v _ hF hFP =>
    constant_on_fibre C d.continuous_vertex d.vertex_eq d.connected v hF hFP
  have hgenus : ∀ v, (∑ᶠ K : ConnectedComponents (U v),
      Surface.genus {x // ConnectedComponents.mk x = K}) + (P v).ncard + 1 =
      Γ.genus v + Nat.card (ConnectedComponents (U v)) := fun v => by
    have h := d.fibreEuler_eq v
    rw [fibreEuler, d.ncard_special_eq, genusDefect_eq_of_partition he hb (fun w x => x.2)] at h
    have hP : (P v).ncard = (d.inner v).ncard := by
      rw [← hPim, ncard_image_of_injective _ (hinj v)]
    rw [hP]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at h
    omega
  have hstable : ∀ v (x : U v), 3 ≤ 2 * Surface.genus (connectedComponent x) +
      ((range (m v) ∪ {y | ∃ z ∈ P v, y ∈ z}) ∩ connectedComponent x).ncard := fun v x => by
    rw [← genus_connectedComponent_apply he hb v x,
      ← ncard_image_of_injective _ (he v).injective, image_inter (he v).injective,
      ← connectedComponent_apply he hb]
    refine (three_le_genus_add_ncard C (j v x)).trans (Nat.add_le_add_left (ncard_le_ncard ?_
      (((finite_range _).union ((finite_branchSet C).preimage
        (he v).injective.injOn |>.subset ?_)).image _ |>.inter_of_left _)) _)
    · rintro y ⟨hy, hyx⟩
      refine ⟨?_, hyx⟩
      have hyv : d.vertex y = v := by
        rw [connectedComponent_apply he hb] at hyx
        obtain ⟨u, -, rfl⟩ := hyx
        exact u.2
      have hleg : ∀ s, d.point s = y → y ∈ j v '' range (m v) := fun s hs => by
        obtain ⟨⟨w, a⟩, rfl⟩ := (bijective_slot Γ).2 s
        obtain rfl : w = v := by
          rw [← hs, d.vertex_point] at hyv
          exact (slotVertex_slot Γ w a).symm.trans hyv
        exact ⟨m w a, mem_range_self a, hs⟩
      rcases hy with ⟨l, rfl⟩ | hy
      · exact image_mono subset_union_left (hleg _ (d.point_leg l))
      · obtain ⟨z, hz, hyz⟩ := mem_branchSet_iff.1 hy
        by_cases hzc : z ∈ cutPairs d.point
        · obtain ⟨k, rfl⟩ := hzc
          rcases Sym2.mem_iff.1 hyz with rfl | rfl <;>
            exact image_mono subset_union_left (hleg _ rfl)
        · obtain ⟨w, hw, rfl⟩ := (hPim v).ge
            ⟨⟨hz, hzc⟩, fun c hc => (d.vertex_eq z ⟨hz, hzc⟩ c hc y hyz).trans hyv⟩
          obtain ⟨u, hu, rfl⟩ := Sym2.mem_map.1 hyz
          exact ⟨u, Or.inr ⟨w, hw, hu⟩, rfl⟩
    · rintro y ⟨z, hz, hy⟩
      exact mem_branchSet_iff.2 ⟨_, hz.1.1, Sym2.mem_map.2 ⟨y, hy, rfl⟩⟩
  choose Cs e hPe hm using fun v => exists_stableNodalCurve (Γ.genus v) (P v) (hPfin v)
    (fun z hz => fun hd => not_isDiag_of_mem_nodePairs hz.1.1 (hd.map))
    (fun z hz z' hz' x hx hx' => hinj v (eq_of_mem_nodePairs hz.1.1 hz'.1.1
      (Sym2.mem_map.2 ⟨x, hx, rfl⟩) (Sym2.mem_map.2 ⟨x, hx', rfl⟩)))
    (m v) (hmi v) (hmP v) (hconn v) (hgenus v) (hstable v)
  let i : ∀ v, (Cs v).carrier → C.carrier := fun v => j v ∘ (e v).toEquiv.symm
  have hie : ∀ v, IsOpenEmbedding (i v) := fun v =>
    (he v).comp (biholHomeomorph (e v)).symm.isOpenEmbedding
  have hib : Bijective fun p : Σ v, (Cs v).carrier => i p.1 p.2 :=
    hb.comp (Equiv.sigmaCongrRight fun v => (e v).toEquiv.symm).bijective
  have himark : ∀ v a, i v ((Cs v).mark a) = d.point (Γ.slot v a) := fun v a => by
    simp [i, j, m, hm]
  have hinode : ∀ v, Sym2.map (i v) '' (Cs v).nodePairs = d.inner v := fun v => by
    rw [← hPe v, ← image_comp, ← hPim v]
    simp [i, Sym2.map_map, comp_def]
  refine ⟨Cs, i, hie, hib, fun v x => ((e v).toEquiv.symm x).2, himark, hinode,
    (isGluingPattern_graph Γ).covers, i, fun v => ⟨(contMDiff_subtype_val (n := ω)).mdifferentiable
      (by simp) |>.comp (e v).mdifferentiable_invFun, hie v⟩, hib, ?_, fun l => ?_⟩
  · ext z
    simp only [mem_union, mem_iUnion, hinode, mem_image]
    constructor
    · intro hz
      by_cases hzc : z ∈ cutPairs d.point
      · obtain ⟨k, rfl⟩ := hzc
        obtain ⟨a, ha⟩ := (bijective_slot Γ).2 (Sum.inr (k, false))
        obtain ⟨b, hb'⟩ := (bijective_slot Γ).2 (Sum.inr (k, true))
        exact Or.inr ⟨_, ⟨k, a, b, ha, hb', rfl⟩, by simp [himark, show Γ.slot a.1 a.2 = _ from ha,
          show Γ.slot b.1 b.2 = _ from hb']⟩
      · induction z using Sym2.ind with
        | h x y =>
          exact Or.inl ⟨d.vertex x, ⟨hz, hzc⟩, fun c hc =>
            d.vertex_eq _ ⟨hz, hzc⟩ c hc x (Sym2.mem_mk_left x y)⟩
    · rintro (⟨v, hz⟩ | ⟨_, ⟨k, a, b, ha, hb', rfl⟩, rfl⟩)
      · exact hz.1.1
      · refine d.cut_subset ⟨k, ?_⟩
        simp [himark, ha, hb']
  · rw [himark, slot_graphLeg, d.point_leg]

/-- **A component has at most the genus and dimension of its vertex.** -/
theorem component_le (x : C.carrier) :
    Surface.genus (connectedComponent x) ≤ Γ.genus (d.vertex x) ∧
      3 * Surface.genus (connectedComponent x) +
        ((range C.mark ∪ C.branchSet) ∩ connectedComponent x).ncard +
          (d.inner (d.vertex x)).ncard ≤
        3 * Γ.genus (d.vertex x) + Γ.valence (d.vertex x) := by
  obtain ⟨Cs, i, he, hb, hiv, hmark, hnode, hglue⟩ := d.exists_pieces
  obtain ⟨⟨v, y⟩, rfl⟩ := hb.2 x
  simp only [hiv]
  have hcc := connectedComponent_apply he hb v y
  have hgen := genus_connectedComponent_apply he hb v y
  rw [hgen, hcc, ← hnode v, ncard_image_of_injective _ (Sym2.map.injective (he v).injective),
    ncard_nodePairs]
  refine ⟨genus_component_le (Cs v) y, le_of_eq_of_le ?_ (dim_component_add_nodes_le (Cs v) y)⟩
  congr 2
  rw [← ncard_image_of_injective _ (he v).injective, image_inter (he v).injective]
  refine congrArg ncard (ext fun z => and_congr_left fun hz => ?_)
  obtain ⟨u, -, rfl⟩ := hz
  constructor
  · rintro (⟨l, hl⟩ | hu)
    · refine ⟨u, Or.inl ?_, rfl⟩
      obtain ⟨a, ha⟩ := (bijective_slot Γ).2 (Sum.inl l)
      have h : i a.1 ((Cs a.1).mark a.2) = i v u := by
        rw [hmark, show Γ.slot a.1 a.2 = _ from ha, d.point_leg, hl]
      obtain ⟨rfl, h'⟩ :=
        Sigma.mk.inj_iff.1 (hb.1 (a₁ := ⟨a.1, (Cs a.1).mark a.2⟩) (a₂ := ⟨v, u⟩) h)
      exact ⟨a.2, eq_of_heq h'⟩
    · obtain ⟨z, hz, huz⟩ := mem_branchSet_iff.1 hu
      by_cases hzc : z ∈ cutPairs d.point
      · obtain ⟨k, rfl⟩ := hzc
        obtain ⟨s, hs⟩ : ∃ s, i v u = d.point s :=
          (Sym2.mem_iff.1 huz).elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩
        obtain ⟨⟨w, a⟩, rfl⟩ := (bijective_slot Γ).2 s
        obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.1 (hb.1 (a₁ := ⟨w, (Cs w).mark a⟩) (a₂ := ⟨v, u⟩)
          ((hmark w a).trans hs.symm))
        exact ⟨u, Or.inl ⟨a, eq_of_heq h'⟩, rfl⟩
      · obtain ⟨w, hw, rfl⟩ := (hnode v).ge
          ⟨⟨hz, hzc⟩, fun c hc => (d.vertex_eq z ⟨hz, hzc⟩ c hc _ huz).trans (hiv v u)⟩
        obtain ⟨u', hu', huu⟩ := Sym2.mem_map.1 huz
        exact ⟨u, Or.inr (mem_branchSet_iff.2 ⟨w, hw, (he v).injective huu ▸ hu'⟩), rfl⟩
  · rintro ⟨u', ⟨a, rfl⟩ | hu', he'⟩
    · rw [← he', hmark]
      generalize Γ.slot v a = s
      rcases s with l | ⟨k, b⟩
      · exact Or.inl ⟨l, (d.point_leg l).symm⟩
      · obtain ⟨z, hz, hzm⟩ := exists_mem_cutPairs d.point k b
        exact Or.inr (mem_branchSet_iff.2 ⟨z, d.cut_subset hz, hzm⟩)
    · obtain ⟨w, hw, hu'w⟩ := mem_branchSet_iff.1 hu'
      rw [← he']
      exact Or.inr (mem_branchSet_iff.2
        ⟨_, ((hnode v).le ⟨w, hw, rfl⟩).1.1, Sym2.mem_map.2 ⟨u', hu'w, rfl⟩⟩)

/-- **A vertex without inner nodes is one component**, of its genus and valence. -/
theorem component_eq {x : C.carrier} (h : d.inner (d.vertex x) = ∅) :
    d.vertex ⁻¹' {d.vertex x} = connectedComponent x ∧
      Surface.genus (connectedComponent x) = Γ.genus (d.vertex x) ∧
      ((range C.mark ∪ C.branchSet) ∩ connectedComponent x).ncard = Γ.valence (d.vertex x) := by
  obtain ⟨Cs, i, he, hb, hiv, -, hnode, -⟩ := d.exists_pieces
  obtain ⟨⟨v, y⟩, rfl⟩ := hb.2 x
  simp only [hiv] at h ⊢
  have h0 : (Cs v).nodes = 0 := by
    rw [← ncard_nodePairs, ← ncard_image_of_injective _ (Sym2.map.injective (he v).injective),
      hnode, h, ncard_empty]
  obtain ⟨huniv, hgy⟩ := genus_connectedComponent_eq h0 y
  have hfib : d.vertex ⁻¹' {v} = connectedComponent (i v y) := by
    rw [connectedComponent_apply he hb, huniv, image_univ]
    ext z
    refine ⟨fun hz => ?_, fun ⟨u, hu⟩ => hu ▸ hiv v u⟩
    obtain ⟨⟨w, u⟩, rfl⟩ := hb.2 z
    obtain rfl : w = v := (hiv w u).symm.trans hz
    exact ⟨u, rfl⟩
  refine ⟨hfib, (genus_connectedComponent_apply he hb v y).trans hgy, ?_⟩
  rw [← hfib, d.ncard_special_eq, h, ncard_empty, mul_zero, add_zero]

end GraphCut

/-- **A gluing along a stable graph has a cut**, whose inner nodes are those of the curves
glued. -/
theorem exists_graphCut_of_isGluing {Γ : StableGraph g n} {C : StableNodalCurve g n}
    {Cs : ∀ v, StableNodalCurve (Γ.genus v) (Γ.valence v)}
    (h : C.IsGluing Cs (graphJoins Γ) (graphLeg Γ)) :
    ∃ d : GraphCut Γ C, ∀ v, (d.inner v).ncard = (Cs v).nodes := by
  classical
  obtain ⟨-, i, hi, hb, hn, hm⟩ := h
  have he : ∀ v, IsOpenEmbedding (i v) := fun v => (hi v).2
  let E := Equiv.ofBijective _ hb
  let V : C.carrier → Fin Γ.numVertices := fun x => (E.symm x).1
  have hV : ∀ v x, V (i v x) = v := fun v x => congrArg Sigma.fst (E.symm_apply_apply ⟨v, x⟩)
  have hfib : ∀ v, V ⁻¹' {v} = range (i v) := fun v => by
    ext y
    obtain ⟨⟨w, x⟩, rfl⟩ := hb.2 y
    refine ⟨fun hy => ?_, fun ⟨u, hu⟩ => ?_⟩
    · obtain rfl : w = v := (hV w x).symm.trans hy
      exact mem_range_self x
    · rw [← hu]
      exact hV v u
  let es := Equiv.ofBijective _ (bijective_slot Γ)
  let pt : Γ.Slot → C.carrier := fun s => i (es.symm s).1 ((Cs (es.symm s).1).mark (es.symm s).2)
  have hpi : Injective pt := fun s t hst => es.symm.injective
    (injective_markOf Cs (hb.1 (a₁ := markOf Cs (es.symm s)) (a₂ := markOf Cs (es.symm t)) hst))
  have hpslot : ∀ p : Σ v, Fin (Γ.valence v),
      pt (Γ.slot p.1 p.2) = i p.1 ((Cs p.1).mark p.2) := fun p => by
    have : es.symm (Γ.slot p.1 p.2) = p := es.symm_apply_apply p
    simp only [pt]
    rw [this]
  have hcut : cutPairs pt =
      Sym2.map (fun p : Σ v, Fin (Γ.valence v) => i p.1 ((Cs p.1).mark p.2)) '' graphJoins Γ := by
    ext z
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨_, ⟨k, _, _, es.apply_symm_apply _, es.apply_symm_apply _, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨k, a, b, ha, hb', rfl⟩, rfl⟩
      refine ⟨k, ?_⟩
      simp only [← ha, ← hb', hpslot, Sym2.map_mk]
  have hleg : ∀ l, pt (Sum.inl l) = C.mark l := fun l => by
    rw [hm l, ← hpslot, slot_graphLeg]
  have hnp : ∀ v, ∀ w ∈ (Cs v).nodePairs,
      Sym2.map (i v) w ∈ C.nodePairs \ cutPairs pt := fun v w hw => by
    refine ⟨hn.ge (Or.inl (mem_iUnion.2 ⟨v, w, hw, rfl⟩)), fun hc => ?_⟩
    obtain ⟨u, hu, hu'⟩ := hcut.le hc
    induction w using Sym2.ind with
    | h a b =>
      obtain ⟨p, -, hp⟩ := Sym2.mem_map.1
        (hu'.symm ▸ Sym2.mem_map.2 ⟨a, Sym2.mem_mk_left a b, rfl⟩)
      obtain ⟨c, -, hc'⟩ := eq_markOf_of_apply_eq hb.1 hp
      exact mark_notMem_branchSet _ c
        (hc'.symm ▸ mem_branchSet_iff.2 ⟨_, hw, Sym2.mem_mk_left a b⟩)
  have hinv : ∀ z ∈ C.nodePairs \ cutPairs pt, ∃ v, z ∈ Sym2.map (i v) '' (Cs v).nodePairs :=
    fun z ⟨hz, hzc⟩ => by
      rw [hn] at hz
      exact mem_iUnion.1 (hz.resolve_right fun h => hzc (hcut ▸ h))
  have hinner : ∀ v, innerPairs C (cutPairs pt) V v = Sym2.map (i v) '' (Cs v).nodePairs := by
    intro v
    ext z
    constructor
    · rintro ⟨hz, hzv⟩
      obtain ⟨w, u, hu, rfl⟩ := hinv z hz
      induction u using Sym2.ind with
      | h a b =>
        obtain rfl : w = v :=
          (hV w a).symm.trans (hzv _ (Sym2.mem_map.2 ⟨a, Sym2.mem_mk_left a b, rfl⟩))
        exact ⟨_, hu, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      refine ⟨hnp v u hu, fun y hy => ?_⟩
      obtain ⟨a, -, rfl⟩ := Sym2.mem_map.1 hy
      exact hV v a
  have hveq : ∀ z ∈ C.nodePairs \ cutPairs pt, ∀ x ∈ z, ∀ y ∈ z, V x = V y :=
      fun z hz x hx y hy => by
    obtain ⟨v, u, -, rfl⟩ := hinv z hz
    obtain ⟨a, -, rfl⟩ := Sym2.mem_map.1 hx
    obtain ⟨b, -, rfl⟩ := Sym2.mem_map.1 hy
    rw [hV, hV]
  have hvp : ∀ s, V (pt s) = Γ.slotVertex s := fun s => by
    obtain ⟨p, rfl⟩ := es.surjective s
    change V (pt (Γ.slot p.1 p.2)) = _
    rw [hpslot, hV]
    exact (slotVertex_slot Γ p.1 p.2).symm
  refine ⟨{ vertex := V, continuous_vertex := continuous_discrete_rng.2 fun v =>
              hfib v ▸ (he v).isOpen_range,
            point := pt, injective_point := hpi, point_leg := hleg, vertex_point := hvp,
            cut_subset := hcut ▸ fun z hz => hn.ge (Or.inr hz), vertex_eq := hveq,
            connected := fun F hF hFP x y hxy => ?_, fibreEuler_eq := fun v => ?_ }, fun v => ?_⟩
  · obtain ⟨⟨v, a⟩, rfl⟩ := hb.2 x
    obtain ⟨⟨w, b⟩, rfl⟩ := hb.2 y
    obtain rfl : v = w := (hV v a).symm.trans (hxy.trans (hV w b))
    exact constant_of_eq_on_nodePairs (Cs v) (F := fun u => F (i v u))
      (hF.comp (he v).continuous) (fun u hu c hc c' hc' => hFP _ (hnp v u hu) _
        (Sym2.mem_map.2 ⟨c, hc, rfl⟩) _ (Sym2.mem_map.2 ⟨c', hc', rfl⟩)) a b
  · have := fun u => finite_connectedComponents_carrier (Cs u)
    have hg := (Cs v).genus_eq
    rw [fibreEuler, genusDefect_eq_of_partition he hb hV,
      ncard_special_fibre C hpi hleg (hcut ▸ fun z hz => hn.ge (Or.inr hz)) hveq, hinner,
      ncard_image_of_injective _ (Sym2.map.injective (he v).injective), ncard_nodePairs]
    simp only [hvp, natCard_slotVertex, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    omega
  · change (innerPairs C (cutPairs pt) V v).ncard = _
    rw [hinner, ncard_image_of_injective _ (Sym2.map.injective (he v).injective), ncard_nodePairs]

end StableMappingClass.Moduli
