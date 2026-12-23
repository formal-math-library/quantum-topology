import Canon.Lemmas.FurtherTheorems.AnnularNets.Join
import Canon.Lemmas.Published5.StringNet.Strands

/-!
# Pieces of strands

The graph of a list of strands occurs in that of another list when every piece of a strand of the
first list is one of a strand of the second list, at other times.

## Main results

* `Published5.StringNet.strands_occursOutside_of_eqOn`: strands at other times.
-/

open CategoryTheory MonoidalCategory Set
open BordismPresentation.StringNet BordismPresentation.StringNets
open FurtherTheorems.AnnularNets
open scoped Manifold

universe s v u

namespace Published5.StringNet

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s}

/-- The ends of a strand as vertices, the start for `true`. -/
def strandEnd (L : List ((ℝ → S) × C)) (i : Fin L.length) : Bool → Fin (strands L).numVertices
  | true => Fin.castAdd L.length i
  | false => Fin.natAdd L.length i

theorem vertex_strandEnd (L : List ((ℝ → S) × C)) (i : Fin L.length) (b : Bool) :
    (strands L).vertex (strandEnd L i b) = L[i].1 (cond b 0 1) := by
  cases b
  · change (Fin.addCases (fun i => L[i].1 0) (fun i => L[i].1 1) (Fin.natAdd L.length i) : S) = _
    rw [Fin.addCases_right]
    rfl
  · change (Fin.addCases (fun i => L[i].1 0) (fun i => L[i].1 1) (Fin.castAdd L.length i) : S) = _
    rw [Fin.addCases_left]
    rfl

theorem halfEdges_strandEnd (L : List ((ℝ → S) × C)) (i : Fin L.length) (b : Bool) :
    (strands L).halfEdges (strandEnd L i b) = [(i, b)] := by
  cases b
  · change (Fin.addCases (fun i => [(i, true)]) (fun i => [(i, false)]) (Fin.natAdd L.length i) :
      List (Fin L.length × Bool)) = _
    rw [Fin.addCases_right]
  · change (Fin.addCases (fun i => [(i, true)]) (fun i => [(i, false)]) (Fin.castAdd L.length i) :
      List (Fin L.length × Bool)) = _
    rw [Fin.addCases_left]

/-- Every vertex is an end of one strand. -/
theorem exists_strandEnd (L : List ((ℝ → S) × C)) (v : Fin (strands L).numVertices) :
    ∃ i b, v = strandEnd L i b := by
  induction v using Fin.addCases with
  | left i => exact ⟨i, true, rfl⟩
  | right i => exact ⟨i, false, rfl⟩

/-- The points of a graph of strands. -/
theorem exists_of_mem_support_strands {L : List ((ℝ → S) × C)} {x : S}
    (hx : x ∈ (strands L).support) : ∃ p ∈ L, ∃ t ∈ Icc (0 : ℝ) 1, p.1 t = x := by
  rcases hx with ⟨v, rfl⟩ | hx
  · obtain ⟨i, b, rfl⟩ := exists_strandEnd L v
    exact ⟨_, L.getElem_mem i.2, cond b 0 1, by cases b <;> simp, (vertex_strandEnd L i b).symm⟩
  · obtain ⟨e, t, ht, rfl⟩ := mem_iUnion.1 hx
    exact ⟨_, L.getElem_mem e.2, t, ht, rfl⟩

/-- **Strands occur outside a set in a list** if every piece of them outside the set is a piece of a
strand of the list, with the same ends if it has ends. -/
theorem strands_occursOutside_of_eqOn {L L' : List ((ℝ → S) × C)} {K : Set S}
    (h : ∀ p ∈ L, ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → (∀ t ∈ Icc a b, p.1 t ∉ K) →
      ∃ p' ∈ L', p'.2 = p.2 ∧ ∃ ψ : ℝ ≃o ℝ, EqOn (p'.1 ∘ ψ) p.1 (Icc 0 1) ∧ 0 ≤ ψ a ∧ ψ b ≤ 1 ∧
        (a = 0 → ψ 0 = 0) ∧ (b = 1 → ψ 1 = 1)) :
    (strands L).OccursOutside (strands L') K := by
  constructor
  · intro i a ha b hb hab hn
    obtain ⟨p', hp', hc, ψ, he, h0, h1, -⟩ :=
      h L[i] (List.getElem_mem i.2) a b ha.1 hab.le hb.2 hn
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp'
    exact ⟨⟨j, hj⟩, ψ, hc, ψ.strictMono.strictMonoOn _, ψ.continuous.continuousOn,
      fun t ht => ⟨h0.trans (ψ.monotone ht.1), (ψ.monotone ht.2).trans h1⟩,
      fun t ht => he ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩⟩
  · intro v hv
    obtain ⟨i, b, rfl⟩ := exists_strandEnd L v
    rw [vertex_strandEnd] at hv
    have hb : (cond b 0 1 : ℝ) ∈ Icc (0 : ℝ) 1 := by cases b <;> simp
    obtain ⟨p', hp', hc, ψ, he, -, -, h0, h1⟩ :=
      h L[i] (List.getElem_mem i.2) (cond b 0 1) (cond b 0 1) hb.1 le_rfl hb.2
        fun t ht => by rwa [le_antisymm ht.2 ht.1]
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp'
    have hends : (strands L).ends (strandEnd L i b) =
        (strands L').ends (strandEnd L' ⟨j, hj⟩ b) := by
      rw [GraphData.ends, GraphData.ends, halfEdges_strandEnd, halfEdges_strandEnd]
      exact congrArg (fun X => [(X, b)]) hc.symm
    refine ⟨strandEnd L' ⟨j, hj⟩ b, ?_, hends, Limits.zero_comp, fun n a ha => ?_⟩
    · rw [vertex_strandEnd, vertex_strandEnd]
      cases b
      · have := he hb
        rwa [Function.comp_apply, cond_false, h1 rfl] at this
      · have := he hb
        rwa [Function.comp_apply, cond_true, h0 rfl] at this
    · rw [halfEdges_strandEnd] at ha
      obtain ⟨rfl, rfl⟩ : n = 0 ∧ (i, b) = a := by
        rcases n with _ | n
        exacts [⟨rfl, Option.some.inj ha⟩, nomatch ha]
      refine ⟨(⟨j, hj⟩, b), by rw [halfEdges_strandEnd]; rfl, ?_⟩
      cases b
      · have e0 : ψ.symm 0 < 1 := ψ.symm_apply_lt.2 ((h1 rfl).symm ▸ one_pos)
        refine ⟨min 1 (1 - ψ.symm 0), ⟨lt_min one_pos (by linarith), min_le_left _ _⟩,
          fun t => 1 - ψ (1 - t), by simp [h1 rfl], fun t _ t' _ htt => ?_, ?_,
          fun t ht => ⟨?_, ?_⟩, fun t ht => ?_⟩
        · exact sub_lt_sub_left (ψ.strictMono (sub_lt_sub_left htt 1)) 1
        · have := ψ.continuous
          fun_prop
        · have := (ψ.monotone (show 1 - t ≤ 1 by linarith [ht.1])).trans_eq (h1 rfl)
          linarith
        · have := ψ.symm_apply_le.1
            (show ψ.symm 0 ≤ 1 - t by linarith [ht.2.trans (min_le_right _ _)])
          linarith
        · change L'[j].1 (1 - (1 - ψ (1 - t))) = L[i].1 (1 - t)
          rw [sub_sub_cancel]
          exact he ⟨by linarith [ht.2.trans (min_le_left _ _)], by linarith [ht.1]⟩
      · have e1 : 0 < ψ.symm 1 := ψ.lt_symm_apply.2 ((h0 rfl).symm ▸ one_pos)
        refine ⟨min 1 (ψ.symm 1), ⟨lt_min one_pos e1, min_le_left _ _⟩, ψ, h0 rfl,
          ψ.strictMono.strictMonoOn _, ψ.continuous.continuousOn,
          fun t ht => ⟨?_, ψ.le_symm_apply.1 (ht.2.trans (min_le_right _ _))⟩,
          fun t ht => he ⟨ht.1, ht.2.trans (min_le_left _ _)⟩⟩
        exact (h0 rfl).symm.trans_le (ψ.monotone ht.1)

/-- Strands occur in a list with a change of time for all times. -/
theorem strands_occursOutside {L L' : List ((ℝ → S) × C)} {K : Set S}
    (h : ∀ p ∈ L, ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → (∀ t ∈ Icc a b, p.1 t ∉ K) →
      ∃ p' ∈ L', p'.2 = p.2 ∧ ∃ ψ : ℝ ≃o ℝ, (∀ t, p'.1 (ψ t) = p.1 t) ∧ 0 ≤ ψ a ∧ ψ b ≤ 1 ∧
        (a = 0 → ψ 0 = 0) ∧ (b = 1 → ψ 1 = 1)) :
    (strands L).OccursOutside (strands L') K :=
  strands_occursOutside_of_eqOn fun p hp a b ha hab hb hn =>
    let ⟨p', hp', hc, ψ, he, h'⟩ := h p hp a b ha hab hb hn
    ⟨p', hp', hc, ψ, fun t _ => he t, h'⟩

/-- Strands occur in every longer list. -/
theorem strands_occursOutside_of_subset {L L' : List ((ℝ → S) × C)} (h : L ⊆ L') (K : Set S) :
    (strands L).OccursOutside (strands L') K :=
  strands_occursOutside fun p hp _ _ ha _ hb _ => ⟨p, h hp, rfl, .refl ℝ, fun _ => rfl, ha, hb,
    fun _ => rfl, fun _ => rfl⟩

/-- A list of strands occurs in a graph if every strand is in a list that does. -/
theorem strands_occursOutside_of_forall {L : List ((ℝ → S) × C)} {G : GraphData C S} {K : Set S}
    (h : ∀ p ∈ L, ∃ L', p ∈ L' ∧ (strands L').OccursOutside G K) :
    (strands L).OccursOutside G K := by
  refine ⟨fun i a ha b hb hab hn => ?_, fun v hv => ?_⟩
  · obtain ⟨L', hp, ho⟩ := h L[i] (List.getElem_mem i.2)
    obtain ⟨j, hj, e⟩ := List.getElem_of_mem hp
    have e₁ : (strands L').edge ⟨j, hj⟩ = (strands L).edge i := congrArg Prod.fst e
    have e₂ : (strands L').colour ⟨j, hj⟩ = (strands L).colour i := congrArg Prod.snd e
    rw [← e₁, ← e₂]
    exact ho.1 ⟨j, hj⟩ a ha b hb hab fun t ht => e₁ ▸ hn t ht
  · obtain ⟨i, b, rfl⟩ := exists_strandEnd L v
    obtain ⟨L', hp, ho⟩ := h L[i] (List.getElem_mem i.2)
    obtain ⟨j, hj, e⟩ := List.getElem_of_mem hp
    have e₁ : (strands L').edge ⟨j, hj⟩ = (strands L).edge i := congrArg Prod.fst e
    have hv' : (strands L').vertex (strandEnd L' ⟨j, hj⟩ b) =
        (strands L).vertex (strandEnd L i b) := by
      rw [vertex_strandEnd, vertex_strandEnd]
      exact congrFun e₁ _
    have hends : (strands L).ends (strandEnd L i b) =
        (strands L').ends (strandEnd L' ⟨j, hj⟩ b) := by
      rw [GraphData.ends, GraphData.ends, halfEdges_strandEnd, halfEdges_strandEnd]
      exact congrArg (fun q : (ℝ → S) × C => [(q.2, b)]) e.symm
    obtain ⟨w, hw, he, hc, hg⟩ := ho.2 (strandEnd L' ⟨j, hj⟩ b) (hv' ▸ hv)
    refine ⟨w, hw.trans hv', hends.trans he, ?_, fun n a ha => ?_⟩
    · rw [← hc]
      exact Limits.zero_comp.trans Limits.zero_comp.symm
    · rw [halfEdges_strandEnd] at ha
      obtain ⟨rfl, rfl⟩ : n = 0 ∧ (i, b) = a := by
        rcases n with _ | n
        exacts [⟨rfl, Option.some.inj ha⟩, nomatch ha]
      obtain ⟨a', ha', ε, hε, ψ, h0, h1, h2, h3, h4⟩ := hg 0 (⟨j, hj⟩, b)
        (by rw [halfEdges_strandEnd]; rfl)
      exact ⟨a', ha', ε, hε, ψ, h0, h1, h2, h3, fun t ht => (h4 t ht).trans (congrFun e₁ _)⟩

variable [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {U : Set S}

omit [Preadditive C] in
/-- The points of a graph outside a closed set are on every graph in which it occurs there. -/
theorem mem_support_of_occurs (G : ColouredGraph C σ U) {G' : GraphData C S} {K : Set S}
    (hK : IsClosed K) (ho : G.OccursOutside G' K) {x : S} (hx : x ∈ G.support) (hxK : x ∉ K) :
    x ∈ G'.support := by
  rcases hx with ⟨v, rfl⟩ | hx
  · obtain ⟨v', hv', -⟩ := ho.2 v hxK
    exact .inl ⟨v', hv'⟩
  obtain ⟨e, τ, hτ, rfl⟩ := mem_iUnion.1 hx
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1
    ((continuousOn_graph_edge G e τ hτ).preimage_mem_nhdsWithin (hK.isOpen_compl.mem_nhds hxK))
  have h0 := hτ.1
  have h1 := hτ.2
  obtain ⟨a, b, ha, hb, hab, hI, hδ'⟩ : ∃ a b : ℝ, 0 ≤ a ∧ b ≤ 1 ∧ a < b ∧ τ ∈ Icc a b ∧
      ∀ t ∈ Icc a b, |t - τ| < δ :=
    ⟨max 0 (τ - δ / 2), min 1 (τ + δ / 2), le_max_left _ _, min_le_left _ _,
      max_lt (lt_min one_pos (by linarith)) (lt_min (by linarith) (by linarith)),
      ⟨max_le h0 (by linarith), le_min h1 (by linarith)⟩, fun t ht => abs_lt.2
        ⟨by linarith [(le_max_right _ _).trans ht.1], by linarith [ht.2.trans (min_le_right _ _)]⟩⟩
  obtain ⟨e', ψ, -, -, -, hmaps, heq⟩ := ho.1 e a ⟨ha, by linarith⟩ b ⟨by linarith, hb⟩ hab
    fun t ht => hball ⟨hδ' t ht, ha.trans ht.1, ht.2.trans hb⟩
  exact .inr (mem_iUnion.2 ⟨e', ψ τ, hmaps hI, heq τ hI⟩)

/-- An end of a strand in a graph in which the strands occur. -/
theorem exists_end_of_strands (G : ColouredGraph C σ U) {L : List ((ℝ → S) × C)} {K : Set S}
    (ho : (strands L).OccursOutside G.toGraphData K) {p : (ℝ → S) × C} (hp : p ∈ L) (b : Bool)
    (hK : p.1 (cond b 0 1) ∉ K) :
    ∃ e, G.colour e = p.2 ∧ G.halfEdges (endVertex G.toGraphData e b) = [(e, b)] ∧
      G.edge e (cond b 0 1) = p.1 (cond b 0 1) := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
  obtain ⟨v, hv, he, -, -⟩ := ho.2 (strandEnd L ⟨i, hi⟩ b) (by rwa [vertex_strandEnd])
  rw [GraphData.ends, halfEdges_strandEnd] at he
  obtain ⟨⟨e, b'⟩, h1, h2⟩ := List.map_eq_singleton_iff.1
    (show G.ends v = [(L[i].2, b)] from he.symm)
  obtain ⟨hc, rfl⟩ := Prod.mk.inj h2
  have hve : endVertex G.toGraphData e b' = v := by
    have := (G.mem_halfEdges v (e, b')).1 (h1 ▸ List.mem_singleton_self _)
    cases b' <;> exact this
  refine ⟨e, hc, by rw [hve, h1], Eq.trans ?_ (hv.trans (vertex_strandEnd L ⟨i, hi⟩ b'))⟩
  rw [← hve]
  cases b'
  exacts [G.edge_one e, G.edge_zero e]

end Published5.StringNet
