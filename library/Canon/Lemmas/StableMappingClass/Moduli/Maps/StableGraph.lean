/-
The gluing map of a stable graph.
-/
import Canon.AlgebraicGeometry.Moduli.StableGraph
import Canon.Lemmas.StableMappingClass.Moduli.Maps.GluingContinuity

/-!
# Gluing along a stable graph

The legs and half-edges of a stable graph are in bijection with the marked points of its
vertices, so the edges and legs form a gluing pattern.

## Main definitions

* `glueGraphMap`: the gluing map of a stable graph.

## Main results

* `bijective_slot`, `glueGraphMap_eq`.
-/

open Function Set Topology Filter
open scoped Manifold

noncomputable section

namespace StableMappingClass.Moduli

variable {g n : ℕ} (Γ : StableGraph g n)

/-- The legs and half-edges are listed once each, each at its vertex. -/
theorem bijective_slot :
    Bijective fun p : Σ v, Fin (Γ.valence v) => Γ.slot p.1 p.2 := by
  refine (Fintype.bijective_iff_surjective_and_card _).2 ⟨fun s => ?_, ?_⟩
  · have hs : s ∈ Γ.slots (Γ.slotVertex s) := by
      rcases s with l | ⟨e, b⟩
      · simp [StableGraph.slots, StableGraph.slotVertex]
      · cases b <;> simp [StableGraph.slots, StableGraph.slotVertex]
    obtain ⟨i, hi⟩ := List.get_of_mem hs
    exact ⟨⟨_, i⟩, hi⟩
  · simp [Γ.sum_valence, mul_comm]

/-- A slot is listed at its own vertex. -/
theorem slotVertex_slot (v : Fin Γ.numVertices) (i : Fin (Γ.valence v)) :
    Γ.slotVertex (Γ.slot v i) = v := by
  have h : Γ.slot v i ∈ Γ.slots v := List.get_mem _ _
  generalize Γ.slot v i = s at h
  rcases s with l | ⟨e, b⟩
  · simpa [StableGraph.slots, StableGraph.slotVertex] using h
  · cases b <;> simpa [StableGraph.slots, StableGraph.slotVertex] using h

/-- The pairs of marked points joined by the edges. -/
abbrev graphJoins : Set (Sym2 (Σ v, Fin (Γ.valence v))) :=
  {z | ∃ k a b, Γ.slot a.1 a.2 = Sum.inr (k, false) ∧ Γ.slot b.1 b.2 = Sum.inr (k, true) ∧
    z = s(a, b)}

/-- The marked points of the legs. -/
def graphLeg (j : Fin n) : Σ v, Fin (Γ.valence v) :=
  (Equiv.ofBijective _ (bijective_slot Γ)).symm (Sum.inl j)

/-- The marked point of a leg has that leg as slot. -/
theorem slot_graphLeg (j : Fin n) : Γ.slot (graphLeg Γ j).1 (graphLeg Γ j).2 = Sum.inl j :=
  (Equiv.ofBijective _ (bijective_slot Γ)).apply_symm_apply _

/-- The legs and edges of a stable graph form a gluing pattern. -/
theorem isGluingPattern_graph :
    IsGluingPattern Γ.genus Γ.valence g n (graphJoins Γ) (graphLeg Γ) where
  nonempty := ⟨⟨0, Γ.numVertices_pos⟩⟩
  injective_leg i j h := by
    have := slot_graphLeg Γ i
    rw [h, slot_graphLeg] at this
    exact (Sum.inl_injective this).symm
  not_isDiag := by
    rintro _ ⟨k, a, b, ha, hb, rfl⟩
    rw [Sym2.mk_isDiag_iff]
    rintro rfl
    simpa using ha.symm.trans hb
  disjoint := by
    rintro _ ⟨k, a, b, ha, hb, rfl⟩ _ ⟨k', a', b', ha', hb', rfl⟩ p hp hp'
    have hi := (bijective_slot Γ).1
    obtain rfl : k = k' := by
      rcases Sym2.mem_iff.1 hp with rfl | rfl <;> rcases Sym2.mem_iff.1 hp' with rfl | rfl
      exacts [(Prod.mk.inj (Sum.inr_injective (ha.symm.trans ha'))).1,
        (Prod.mk.inj (Sum.inr_injective (ha.symm.trans hb'))).1,
        (Prod.mk.inj (Sum.inr_injective (hb.symm.trans ha'))).1,
        (Prod.mk.inj (Sum.inr_injective (hb.symm.trans hb'))).1]
    rw [hi (ha.trans ha'.symm), hi (hb.trans hb'.symm)]
  leg_notMem := by
    rintro j _ ⟨k, a, b, ha, hb, rfl⟩ hj
    rcases Sym2.mem_iff.1 hj with rfl | rfl
    · simp [slot_graphLeg] at ha
    · simp [slot_graphLeg] at hb
  covers p := by
    rcases hp : Γ.slot p.1 p.2 with j | ⟨k, b⟩
    · exact Or.inl ⟨j, (bijective_slot Γ).1 ((slot_graphLeg Γ j).trans hp.symm)⟩
    · obtain ⟨q, hq⟩ := (bijective_slot Γ).2 (Sum.inr (k, !b))
      cases b
      · exact Or.inr ⟨_, ⟨k, p, q, hp, hq, rfl⟩, Sym2.mem_mk_left _ _⟩
      · exact Or.inr ⟨_, ⟨k, q, p, hq, hp, rfl⟩, Sym2.mem_mk_right _ _⟩
  connected v w := by
    refine Relation.EqvGen.mono ?_ _ _ (Γ.connected v w)
    rintro v w ⟨k, rfl, rfl⟩
    obtain ⟨a, ha⟩ := (bijective_slot Γ).2 (Sum.inr (k, false))
    obtain ⟨b, hb⟩ := (bijective_slot Γ).2 (Sum.inr (k, true))
    refine ⟨_, ⟨k, a, b, ha, hb, rfl⟩, a, Sym2.mem_mk_left _ _, b, Sym2.mem_mk_right _ _, ?_, ?_⟩
    · rw [← slotVertex_slot Γ a.1 a.2, show Γ.slot a.1 a.2 = _ from ha]
      rfl
    · rw [← slotVertex_slot Γ b.1 b.2, show Γ.slot b.1 b.2 = _ from hb]
      rfl
  genus_eq := by
    let e := Equiv.ofBijective _ (bijective_slot Γ)
    have hJ : graphJoins Γ =
        range fun k => s(e.symm (Sum.inr (k, false)), e.symm (Sum.inr (k, true))) := by
      ext z
      constructor
      · rintro ⟨k, a, b, ha, hb, rfl⟩
        exact ⟨k, by rw [← e.symm_apply_eq.2 ha.symm, ← e.symm_apply_eq.2 hb.symm]⟩
      · rintro ⟨k, rfl⟩
        exact ⟨k, _, _, e.apply_symm_apply _, e.apply_symm_apply _, rfl⟩
    have hinj : Injective fun k =>
        s(e.symm (Sum.inr (k, false)), e.symm (Sum.inr (k, true))) := by
      intro k l h
      rcases Sym2.eq_iff.1 h with ⟨h, -⟩ | ⟨h, -⟩ <;>
        exact (Prod.mk.inj (Sum.inr_injective (e.symm.injective h))).1
    rw [hJ, ← Nat.card_coe_set_eq, Nat.card_range_of_injective hinj, Nat.card_fin, Fintype.card_fin]
    exact Γ.genus_eq

/-- **The gluing map of a stable graph.** -/
def glueGraphMap : C(∀ v, StableNodalCurve.Moduli (Γ.genus v) (Γ.valence v),
    StableNodalCurve.Moduli g n) :=
  glueMap (isGluingPattern_graph Γ)

variable {Γ}

/-- The gluing map of a stable graph glues curves, whatever the names of the legs' points. -/
theorem glueGraphMap_eq {Cs : ∀ v, StableNodalCurve (Γ.genus v) (Γ.valence v)}
    {C : StableNodalCurve g n} {leg : Fin n → Σ v, Fin (Γ.valence v)}
    (hleg : ∀ j, Γ.slot (leg j).1 (leg j).2 = Sum.inl j) (hC : C.IsGluing Cs (graphJoins Γ) leg) :
    glueGraphMap Γ (fun v => .mk (Cs v)) = .mk C := by
  obtain rfl : leg = graphLeg Γ :=
    funext fun j => (bijective_slot Γ).1 ((hleg j).trans (slot_graphLeg Γ j).symm)
  exact glueMap_eq (isGluingPattern_graph Γ) hC

end StableMappingClass.Moduli
