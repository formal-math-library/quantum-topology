/-
The winding functions of the components at the node of a Y-graph, with their supports.
-/
import Canon.Lemmas.Clasper.NodeWinding
import Canon.Lemmas.Clasper.SurgeryHomology

/-!
# The winding functions at the node of a Y-graph

In a Y-graph each of the three edges at the node ends at a leaf, so the chart of the node is
injective.  For each slot there is a circle-valued function on the manifold which winds once round
the core at this slot and is `1` outside a compact part of the chart of the node.

## Main results

* `StatementNotions.NullType.exists_isLeafSlots`: the leaves at the slots of the node.
* `StatementNotions.NullType.exists_nodeFunction`: the winding function of a slot, with its values
  on the solid tori and its support.
-/

open Set Clasper
open scoped Manifold ContDiff

noncomputable section

namespace StatementNotions.NullType

variable {nl nd nn ne : ℕ} {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool}
  {v : Fin nn} {l : Fin 3 → Fin nl}

/-- The edge at the slot `k` of the node `v` has its other end at the leaf `l k`. -/
def IsLeafSlots (ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool) (v : Fin nn)
    (l : Fin 3 → Fin nl) : Prop :=
  ∀ k, ends (Sum.inl (l k)) =
    ((ends (Sum.inr (Sum.inr (v, k)))).1, !(ends (Sum.inr (Sum.inr (v, k)))).2)

/-- In a connected clasper with one node, three leaves and no disk-leaf the edges at the node end
at the leaves. -/
theorem exists_isLeafSlots (hcon : (incidenceGraph ends).Connected) (hd : nd = 0) (hn : nn = 1)
    (hl : nl = 3) : ∃ (v : Fin nn) (l : Fin 3 → Fin nl),
      IsLeafSlots ends v l ∧ Function.Surjective l ∧ ∀ v', v' = v := by
  set v₀ : Fin nn := ⟨0, by omega⟩
  have hv : ∀ v : Fin nn, v = v₀ := fun v => Fin.ext (by have := v.2; omega)
  have hslot : ∀ a : Fin nl, ∃ k, ends (Sum.inr (Sum.inr (v₀, k))) =
      ((ends (Sum.inl a)).1, !(ends (Sum.inl a)).2) := fun a => by
    obtain ⟨v, k, e⟩ := exists_node_of_connected_incidenceGraph hcon hd (by omega) a
      (y := ends.symm ((ends (Sum.inl a)).1, !(ends (Sum.inl a)).2)) (by simp) fun h => by
        have := congrArg (fun y => (ends y).2) h
        simp at this
    exact ⟨k, by rw [← hv v, ← e, ends.apply_symm_apply]⟩
  choose slot hslot using hslot
  have hinj : Function.Injective slot := fun a b e => by
    have h := (hslot a).symm.trans (e ▸ hslot b)
    have h2 : (!(ends (Sum.inl a)).2) = !(ends (Sum.inl b)).2 := congrArg Prod.snd h
    exact Sum.inl_injective (ends.injective (Prod.ext (by simpa using congrArg Prod.fst h)
      (Bool.not_inj h2)))
  let π : Fin nl ≃ Fin 3 := Equiv.ofBijective slot
    ((Fintype.bijective_iff_injective_and_card slot).2 ⟨hinj, by simp [hl]⟩)
  refine ⟨v₀, π.symm, fun k => ?_, π.symm.surjective, hv⟩
  have h := hslot (π.symm k)
  rw [show slot (π.symm k) = k from π.apply_symm_apply k] at h
  rw [h, Bool.not_not]

/-- The other end of the edge at a slot of the node. -/
theorem IsLeafSlots.eq_leaf (hl : IsLeafSlots ends v l) {k : Fin 3}
    {y : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3} (hne : y ≠ Sum.inr (Sum.inr (v, k)))
    (he : (ends y).1 = (ends (Sum.inr (Sum.inr (v, k)))).1) : y = Sum.inl (l k) :=
  ends.injective (((ne_and_edge_eq_iff ends y _).1 ⟨hne, he⟩).trans (hl k).symm)

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {γ : Set M}
  {leaf : Fin nl → Set M} {diskLeaf : Fin nd → Set M} {node : Fin nn → Set M}
  {edge : Fin ne → Set M} {twist : Fin ne → Bool} {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M}
  (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ) (hl : IsLeafSlots ends v l)

omit [T2Space M] in
include h hl in
/-- The chart of the node is injective. -/
theorem injOn_node : InjOn (χ (Sum.inr (Sum.inr v))) nodeDomain := by
  intro p hp p' hp' e
  rcases (h.2.2.2.2.2.2.1 _ _ _ _ hp hp').1 e with ⟨-, e⟩ | ⟨x, y, hxy, hedge, hx, hy, -⟩
  · exact e
  · rcases x with a | d | ⟨v', k⟩
    · simp [endConstituent] at hx
    · simp [endConstituent] at hx
    · obtain rfl : v' = v := by simpa [endConstituent] using hx
      rw [hl.eq_leaf hxy.symm hedge.symm] at hy
      simp [endConstituent] at hy

omit [T2Space M] in
include h hl in
/-- A point of the chart of the node which lies in the chart of a leaf at one of its slots lies in
the box round the band there. -/
theorem exists_of_node_eq_leaf {k : Fin 3} {p q : ℝ × ℂ} (hp : p ∈ nodeDomain)
    (hq : q ∈ leafDomain) (e₀ : χ (Sum.inr (Sum.inr v)) p = χ (Sum.inl (l k)) q) :
    q ∈ stdOverlap ∧ p = slotRot k (stdFlip (twist (ends (Sum.inr (Sum.inr (v, k)))).1) q) := by
  rcases (h.2.2.2.2.2.2.1 _ _ _ _ hp hq).1 e₀ with ⟨e, -⟩ | ⟨x, y, hxy, hedge, hx, hy, r, hr, e, e'⟩
  · exact absurd e (by simp)
  · rcases x with a | d | ⟨v', i⟩
    · simp [endConstituent] at hx
    · simp [endConstituent] at hx
    · obtain rfl : v' = v := by simpa [endConstituent] using hx
      obtain rfl := hl.eq_leaf hxy.symm hedge.symm
      have hli : l i = l k := by simpa [endConstituent] using hy
      have hik : i = k := by
        have h1 := (hl i).symm.trans ((congrArg (fun a => ends (Sum.inl a)) hli).trans (hl k))
        have h2 : (!(ends (Sum.inr (Sum.inr (v', i)))).2) =
          !(ends (Sum.inr (Sum.inr (v', k)))).2 := congrArg Prod.snd h1
        have h3 := ends.injective (Prod.ext (by simpa using congrArg Prod.fst h1)
          (Bool.not_inj h2))
        simpa using h3
      subst hik
      have e2 : q = stdFlip (twist (ends (Sum.inr (Sum.inr (v', i)))).1) r :=
        e'.trans (slotRot_zero_apply _)
      subst e2
      exact ⟨stdOverlap_stdFlip_mem _ hr, by rw [stdFlip_stdFlip]; exact e⟩

omit [T2Space M] in
include h hl in
/-- In the box round the band at a slot the charts of the node and of the leaf agree. -/
theorem leaf_eq_node {k : Fin 3} {q : ℝ × ℂ} (hq : q ∈ stdOverlap) :
    χ (Sum.inl (l k)) q = χ (Sum.inr (Sum.inr v))
      (slotRot k (stdFlip (twist (ends (Sum.inr (Sum.inr (v, k)))).1) q)) := by
  set b := twist (ends (Sum.inr (Sum.inr (v, k)))).1 with hb
  have hq' := stdOverlap_stdFlip_mem b hq
  have hp : slotRot k (stdFlip b q) ∈
      chartDomain (Sum.inr (Sum.inr v) : Fin nl ⊕ Fin nd ⊕ Fin nn) :=
    Or.inr (mem_iUnion.2 ⟨k, mem_image_of_mem _
      ⟨hq'.1, by linarith [hq'.2.1], hq'.2.2.1, hq'.2.2.2⟩⟩)
  have hq0 : q ∈ chartDomain (Sum.inl (l k) : Fin nl ⊕ Fin nd ⊕ Fin nn) := by
    refine ⟨Or.inr ⟨hq.1, by linarith [hq.2.1], hq.2.2.1, hq.2.2.2⟩, ?_⟩
    exact lt_of_lt_of_le (by linarith [hq.2.1]) (Complex.re_le_norm q.2)
  refine ((h.2.2.2.2.2.2.1 _ _ _ _ hp hq0).2 (Or.inr ⟨Sum.inr (Sum.inr (v, k)), Sum.inl (l k),
    by simp, by rw [hl k], rfl, rfl, _, hq', rfl, ?_⟩)).symm
  rw [← hb, stdFlip_stdFlip]
  exact (slotRot_zero_apply q).symm

include h hl in
/-- **The winding function of a slot of the node.** -/
theorem exists_nodeFunction (k : Fin 3) : ∃ Φ : M → Circle,
    ContinuousOn Φ
      (range fun t : ℝ => χ (Sum.inr (Sum.inr v)) (slotRot k (stdTube (t, 0))))ᶜ ∧
    (∀ i t w, ‖w‖ ≤ 1 → Φ (χ (Sum.inr (Sum.inr v)) (slotRot i (stdTube (t, w)))) =
      coreWinding (slotRot (i - k) (stdTube (t, w)))) ∧
    (∀ i t w, ‖w‖ ≤ 1 → Φ (χ (Sum.inl (l i)) (stdTube (t, w))) =
      if i = k then coreWinding (stdFlip (twist (ends (Sum.inr (Sum.inr (v, k)))).1)
        (stdTube (t, w))) else 1) ∧
    ∀ y, y ∉ χ (Sum.inr (Sum.inr v)) '' (slotRot k '' windingSupport) → Φ y = 1 := by
  have hdom : ∀ p ∈ windingBox, slotRot k p ∈ nodeDomain := fun p hp =>
    slotRot_mem_nodeDomain_of_mem_windingBox k hp
  have hinj := injOn_node h hl
  obtain ⟨Φ, hΦc, hΦ, hΦ1⟩ := exists_extend_one (Z := range fun t : ℝ => stdTube (t, 0))
    isOpen_windingBox isCompact_windingSupport windingSupport_subset_windingBox
    ((h.1 (Sum.inr (Sum.inr v))).continuousOn.comp
      (contDiff_slotRot k).continuous.continuousOn hdom)
    (fun p hp p' hp' e => slotRot_injective k (hinj (hdom p hp) (hdom p' hp') e))
    (f := coreWinding) (continuousOn_coreWinding.mono fun p hp t e => hp.2 ⟨t, e.symm⟩)
    fun p hp => coreWinding_eq_one_of_notMem_windingSupport hp
  rw [image_comp] at hΦ1
  refine ⟨Φ, ?_, fun i t w hw => ?_, fun i t w hw => ?_, hΦ1⟩
  · refine hΦc.mono (compl_subset_compl.2 ?_)
    rintro _ ⟨_, ⟨-, t, rfl⟩, rfl⟩
    exact ⟨t, rfl⟩
  · have e : slotRot i (stdTube (t, w)) = slotRot k (slotRot (i - k) (stdTube (t, w))) := by
      rw [slotRot_slotRot, add_sub_cancel]
    by_cases hq : slotRot (i - k) (stdTube (t, w)) ∈ windingBox
    · rw [e]
      exact hΦ _ hq
    · rw [coreWinding_eq_one_of_notMem_windingBox hq]
      refine hΦ1 _ ?_
      rintro ⟨_, ⟨q, hq', rfl⟩, e'⟩
      have hm : slotRot i (stdTube (t, w)) ∈ nodeDomain :=
        slotRot_stdTube_mem_chartDomain_of_norm_le_two (nl := nl) (nd := nd)
          (Sum.inr (Sum.inr (v, i))) t (hw.trans one_le_two)
      have h1 := hinj (hdom q (windingSupport_subset_windingBox hq')) hm e'
      exact hq (slotRot_injective k (h1.trans e) ▸ windingSupport_subset_windingBox hq')
  · have hm := (stdTube_mem_leafDomain_of_norm_le_two t (hw.trans one_le_two)).1
    by_cases hP : χ (Sum.inl (l i)) (stdTube (t, w)) ∈
        χ (Sum.inr (Sum.inr v)) '' (slotRot k '' windingSupport)
    · obtain ⟨_, ⟨q, hq, rfl⟩, e⟩ := hP
      have hq' := windingSupport_subset_windingBox hq
      obtain ⟨hov, e'⟩ := exists_of_node_eq_leaf h hl (hdom q hq') hm e
      obtain rfl := eq_of_slotRot_eq hq' (stdOverlap_stdFlip_mem _ hov) e'
      rw [if_pos rfl, ← e, ← slotRot_injective _ e']
      exact hΦ q hq'
    · rw [hΦ1 _ hP]
      split_ifs with hik
      · subst hik
        refine (coreWinding_eq_one fun hcon => hP ?_).symm
        rw [leaf_eq_node h hl (stdTube_mem_stdOverlap_of_stdFlip hw hcon.1)]
        exact ⟨_, mem_image_of_mem _ ⟨hcon.2.le, hcon.1.le⟩, rfl⟩
      · rfl

end StatementNotions.NullType

end
