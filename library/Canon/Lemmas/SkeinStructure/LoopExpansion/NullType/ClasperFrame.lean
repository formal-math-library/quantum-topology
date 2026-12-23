/-
The charts of a Y-clasper: a node and three leaves.
-/
import Canon.Clasper.NullMove
import Canon.Lemmas.Clasper.IncidenceGraph
import Canon.Lemmas.Clasper.LeafPartner
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.ClasperLinking
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.Layers
import Canon.Lemmas.SkeinStructure.Interface.NullClasper

/-!
# The frame of a Y-clasper

A connected clasper with one node, three leaves and no disk-leaves has a chart of the node and,
for every slot, the chart of the leaf at the other end of the edge that leaves there.  In them the
six components of the framed link are the standard solid tori, and in the trivial state those at
the node are replaced by the layered ones.

## Main definitions

* `SkeinStructure.NullType.IsYFrame`: the charts.
* `SkeinStructure.NullType.stateTube`: the six solid tori of a state.

## Main results

* `SkeinStructure.NullType.exists_isYFrame`: every null clasper with a system of solid tori has a
  frame with these solid tori, whose leaves do not link the knot.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace SkeinStructure.NullType

open Clasper

/-- The standard orientation of the model. -/
private abbrev stdO : Manifold.Orientation 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ) :=
  Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}

/-- The charts of the node and of the leaves at its slots, off the set `γ`: the node meets the
leaf at a slot exactly in the box round the band there. -/
structure IsYFrame (o : Manifold.Orientation I M) (γ : Set M) (node : ℝ × ℂ → M)
    (leaf : Fin 3 → ℝ × ℂ → M) (twist : Fin 3 → Bool) : Prop where
  /-- The chart of the node is smooth. -/
  smooth_node : ContMDiffOn 𝓘(ℝ, ℝ × ℂ) I ∞ node nodeDomain
  /-- The charts of the leaves are smooth. -/
  smooth_leaf : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℂ) I ∞ (leaf k) leafDomain
  /-- The chart of the node goes into the interior and preserves orientation. -/
  preserves_node : ∀ p ∈ nodeDomain, node p ∈ I.interior M ∧ stdO.PreservesAt o node p
  /-- The charts of the leaves go into the interior and preserve orientation. -/
  preserves_leaf : ∀ k, ∀ p ∈ leafDomain,
    leaf k p ∈ I.interior M ∧ stdO.PreservesAt o (leaf k) p
  /-- The chart of the node is injective. -/
  injOn_node : InjOn node nodeDomain
  /-- The charts of the leaves are injective, and their images disjoint. -/
  eq_of_leaf : ∀ k k', ∀ p ∈ leafDomain, ∀ p' ∈ leafDomain,
    leaf k p = leaf k' p' → k = k' ∧ p = p'
  /-- The node meets a leaf in the box round their band. -/
  meet : ∀ k, ∀ p ∈ nodeDomain, ∀ q ∈ leafDomain,
    (node p = leaf k q ↔ ∃ r ∈ stdOverlap, p = slotRot k r ∧ q = stdFlip (twist k) r)
  /-- The chart of the node avoids the set. -/
  notMem_node : ∀ p ∈ nodeDomain, node p ∉ γ
  /-- The charts of the leaves avoid the set. -/
  notMem_leaf : ∀ k, ∀ p ∈ leafDomain, leaf k p ∉ γ

/-- The six solid tori of a state: at the node (`false`) the standard ones, or the layered ones in
the trivial state, and the standard ones at the leaves (`true`). -/
def stateTube (node : ℝ × ℂ → M) (leaf : Fin 3 → ℝ × ℂ → M) (on : Bool) (z : Fin 3 × Bool)
    (q : ℝ × ℂ) : M :=
  bif z.2 then leaf z.1 (stdTube q)
  else node (bif on then slotRot z.1 (stdTube q) else layeredTube z.1 q)

/-- **Every null clasper has a frame**, in which the solid tori of a given system are those of the
Borromean state; the cores at the leaves do not link the knot. -/
theorem exists_isYFrame {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {G : GraphClasper (Manifold.sphereOrientation 3) K.carrier} (hG : G.IsYGraph ∧ G.IsNullClasper K)
    {U : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {κ : Fin G.numEdges × Bool → ℝ × ℂ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hκ : G.IsSurgeryTube U κ) :
    ∃ node leaf twist, IsYFrame (Manifold.sphereOrientation 3) K.carrier node leaf twist ∧
      node '' nodeDomain ⊆ U ∧ (∀ k, leaf k '' leafDomain ⊆ U) ∧
      (∀ (k : Fin 3) (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2),
        (∀ t, L 0 t = K 0 t) → (∀ t, L 1 t = leaf k (stdTube (t, 0))) →
          L.sphereLinkingNumber 0 1 = 0) ∧
      ∃ e : Fin 3 × Bool ≃ Fin G.numEdges × Bool, ∀ z t w, ‖w‖ ≤ 1 →
        κ (e z) (t, w) = stateTube node leaf true z (t, w) := by
  have hconn := isConnected_of_isNullClasper hG
  obtain ⟨hn, hl, hd⟩ := counts_of_isNullClasper hG
  obtain ⟨ends, twist, χ, hA, rfl, hκ⟩ := hκ
  have hc := hA.connected_incidenceGraph hconn
  -- the node and its slots
  set v₀ : Fin G.numNodes := ⟨0, by omega⟩
  have hv : ∀ v : Fin G.numNodes, v = v₀ := fun v => Fin.ext (by have := v.2; omega)
  let place : Fin 3 → Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3 :=
    fun k => Sum.inr (Sum.inr (v₀, k))
  have hplace : Function.Injective place := fun a b e => by simpa [place] using e
  -- the other end of an edge
  let other : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3 →
      Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3 :=
    fun x => ends.symm ((ends x).1, !(ends x).2)
  have hother : ∀ x, other (other x) = x := fun x => by simp [other]
  have hone : ∀ x, other x ≠ x := fun x e => by
    have := congrArg (fun y => (ends y).2) e
    simp [other] at this
  have hedge : ∀ x y, x ≠ y → (ends x).1 = (ends y).1 → y = other x := fun x y hxy h => by
    rcases eq_or_eq_of_ends_fst_eq (hone x).symm (by simp [other]) h.symm with e | e
    exacts [absurd e hxy.symm, e]
  have hslot : ∀ l, ∃ k, other (Sum.inl l) = place k := fun l => by
    obtain ⟨v, k, e⟩ := exists_node_of_connected_incidenceGraph hc hd (by omega) l
      (y := other (Sum.inl l)) (by simp [other]) (hone _)
    exact ⟨k, by rw [e, hv v]⟩
  choose slot hslot using hslot
  have hinj : Function.Injective slot := fun a b e => by
    have := congrArg other (e ▸ hslot a : other (Sum.inl a) = place (slot b))
    rw [hother, ← hslot b, hother] at this
    exact Sum.inl_injective this
  let π : Fin G.numLeaves ≃ Fin 3 := Equiv.ofBijective slot
    ((Fintype.bijective_iff_injective_and_card slot).2 ⟨hinj, by simp [hl]⟩)
  have hπ : ∀ k, other (place k) = Sum.inl (π.symm k) := fun k => by
    have h1 : slot (π.symm k) = k := π.apply_symm_apply k
    rw [← h1, ← hslot, hother]
    simp [h1]
  obtain ⟨hs, ho, -, -, -, -, hm, hγl, hγn, -⟩ := id hA
  let node := χ (Sum.inr (Sum.inr v₀))
  let leaf : Fin 3 → ℝ × ℂ → _ := fun k => χ (Sum.inl (π.symm k))
  let tw : Fin 3 → Bool := fun k => twist (ends (place k)).1
  have hinl : ∀ (a : Fin G.numLeaves) x,
      endConstituent (nd := G.numDiskLeaves) (nn := G.numNodes) x = Sum.inl a → x = Sum.inl a :=
    fun a x h => endConstituent_eq_inl_iff.1 h
  have hF : IsYFrame (Manifold.sphereOrientation 3) K.carrier node leaf tw := by
    refine ⟨hs (Sum.inr (Sum.inr v₀)), fun k => hs (Sum.inl (π.symm k)), ho (Sum.inr (Sum.inr v₀)),
      fun k => ho (Sum.inl (π.symm k)), fun p hp p' hp' e => ?_,
      fun k k' p hp p' hp' e => ?_, fun k p hp q hq => ?_, hγn v₀, fun k => hγl _⟩
    · rcases (hm (Sum.inr (Sum.inr v₀)) (Sum.inr (Sum.inr v₀)) p p' hp hp').1 e with
        ⟨-, h⟩ | ⟨x, y, hxy, hxy', hx, hy, -⟩
      · exact h
      · exfalso
        rcases x with l | d | ⟨v, a⟩
        · simp [endConstituent] at hx
        · simp [endConstituent] at hx
        · have hy' : y = other (Sum.inr (Sum.inr (v, a))) := hedge _ _ hxy hxy'
          rw [hv v] at hy'
          rw [show other (Sum.inr (Sum.inr (v₀, a))) = other (place a) from rfl, hπ] at hy'
          subst hy'
          simp [endConstituent] at hy
    · rcases (hm (Sum.inl (π.symm k)) (Sum.inl (π.symm k')) p p' hp hp').1 e with
        ⟨h1, h⟩ | ⟨x, y, hxy, hxy', hx, hy, -⟩
      · exact ⟨π.symm.injective (Sum.inl_injective h1), h⟩
      · exfalso
        obtain rfl := hinl _ x hx
        obtain rfl := hinl _ y hy
        have h2 := hedge _ _ hxy hxy'
        rw [hslot] at h2
        simp [place] at h2
    · refine ⟨fun e => ?_, ?_⟩
      · rcases (hm (Sum.inr (Sum.inr v₀)) (Sum.inl (π.symm k)) p q hp hq).1 e with
          ⟨h1, -⟩ | ⟨x, y, hxy, hxy', hx, hy, r, hr, e1, e2⟩
        · exact absurd h1 (by simp)
        · obtain rfl := hinl _ y hy
          have h2 := hedge _ _ hxy.symm hxy'.symm
          rw [hslot, show slot (π.symm k) = k from π.apply_symm_apply k] at h2
          subst h2
          exact ⟨r, hr, e1, by
            rw [e2]
            exact slotRot_zero _⟩
      · rintro ⟨r, hr, rfl, rfl⟩
        refine (hm (Sum.inr (Sum.inr v₀)) (Sum.inl (π.symm k)) _ _ hp hq).2
          (Or.inr ⟨place k, Sum.inl (π.symm k), by simp [place], ?_,
          rfl, rfl, r, hr, rfl, (slotRot_zero _).symm⟩)
        rw [← hπ]
        simp [other]
  refine ⟨node, leaf, tw, hF, ?_, fun k => ?_,
    fun k => sphereLinkingNumber_leafCore_knot hG hA (π.symm k), ?_⟩
  · exact subset_iUnion_of_subset (Sum.inr (Sum.inr v₀)) subset_rfl
  · exact subset_iUnion_of_subset (Sum.inl (π.symm k)) subset_rfl
  let e : Fin 3 × Bool → Fin G.numEdges × Bool :=
    fun z => ends (bif z.2 then Sum.inl (π.symm z.1) else place z.1)
  have he : Function.Bijective e := by
    refine ends.bijective.comp ⟨?_, ?_⟩
    · rintro ⟨a, _ | _⟩ ⟨b, _ | _⟩ h <;> simp [place] at h ⊢ <;> exact h
    · rintro (l | d | ⟨v, a⟩)
      · exact ⟨(π l, true), by simp⟩
      · exact (Fin.cast hd d).elim0
      · exact ⟨(a, false), by simp [place, hv v]⟩
  refine ⟨Equiv.ofBijective e he, fun z t w hw => ?_⟩
  obtain ⟨k, b⟩ := z
  show κ (ends _) (t, w) = _
  rw [hκ _ t w hw]
  cases b
  · rfl
  · show χ _ (slotRot 0 (stdTube (t, w))) = _
    rw [slotRot_zero]
    rfl

end SkeinStructure.NullType

end
