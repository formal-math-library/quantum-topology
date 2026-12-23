/-
The vertex spaces of a part of a stable graph.
-/
import Canon.AlgebraicGeometry.Moduli.IntersectionData
import Canon.Lemmas.StableMappingClass.Moduli.Maps.StableGraph
import Canon.Lemmas.StableMappingClass.Recon.GraphCut.Basic

/-!
# The vertices of a part

When a part of a stable graph has all legs and half-edges of its vertices, each of its vertices
carries the space of the corresponding vertex of the graph, with the points in another order.

## Main definitions

* `Part.IsFull`: the part has all slots of its vertices.
* `Part.slotPerm`: the place in the graph of a slot of the part.
* `Part.vertexMap`: from the space of a vertex of the graph to that of the part.

## Main results

* `Part.slot_slotPerm`: the defining property of the place.
* `Part.pullback_vertexMap_psiClass`: cotangent classes go to those at the places, given that
  relabelling permutes them.
* `Part.pullback_vertexMap_family`: the same for any family compatible with relabelling.
* `SepCut.isFull_fst`, `SepCut.isFull_snd`, `LoopCut.isFull`: parts left by a cut are full.
-/

open Function AlgebraicTopology ModuliIntersectionData

universe u

noncomputable section

namespace StableMappingClass.Recon.Cut

variable {g n : ℕ}

/-- The part has all legs and half-edges at its vertices. -/
structure Part.IsFull {Γ : StableGraph g n} {h m : ℕ} {L : StableGraph h m} (q : Part Γ L) :
    Prop where
  /-- Different slots have different places. -/
  injective_slot : Injective q.slot
  /-- The valences agree. -/
  valence_eq : ∀ v, Γ.valence (q.vertex v) = L.valence v

namespace Part

variable {Γ : StableGraph g n} {h m : ℕ} {L : StableGraph h m} {q : Part Γ L}

/-- The slots at a vertex of a part are slots at its vertex in the graph. -/
theorem exists_slot_eq (q : Part Γ L) (v : Fin L.numVertices) (i : Fin (L.valence v)) :
    ∃ k : Fin (Γ.valence (q.vertex v)), Γ.slot (q.vertex v) k = q.slot (L.slot v i) := by
  obtain ⟨⟨w, k⟩, hk⟩ := (Moduli.bijective_slot Γ).2 (q.slot (L.slot v i))
  dsimp only at hk
  have hw := q.slotVertex_slot (L.slot v i)
  rw [← hk, Moduli.slotVertex_slot, Moduli.slotVertex_slot] at hw
  subst hw
  exact ⟨k, hk⟩

/-- Different slots at a vertex of a full part have different places. -/
theorem injective_place (hq : q.IsFull) (v : Fin L.numVertices) :
    Injective fun i => (q.exists_slot_eq v i).choose := fun i j h => by
  have hi := (q.exists_slot_eq v i).choose_spec
  have hj := (q.exists_slot_eq v j).choose_spec
  simp only at h
  rw [h, hj] at hi
  have := (Moduli.bijective_slot L).1 (a₁ := ⟨v, j⟩) (a₂ := ⟨v, i⟩) (hq.injective_slot hi)
  exact (eq_of_heq (Sigma.mk.inj_iff.1 this).2).symm

/-- The place in the graph of a slot at a vertex of a full part. -/
def slotPerm (hq : q.IsFull) (v : Fin L.numVertices) :
    Fin (L.valence v) ≃ Fin (Γ.valence (q.vertex v)) :=
  Equiv.ofBijective (fun i => (q.exists_slot_eq v i).choose)
    ((Fintype.bijective_iff_injective_and_card _).2
      ⟨q.injective_place hq v, by simp [hq.valence_eq v]⟩)

/-- The slot at the place is the slot of the part. -/
theorem slot_slotPerm (hq : q.IsFull) (v : Fin L.numVertices) (i : Fin (L.valence v)) :
    Γ.slot (q.vertex v) (slotPerm hq v i) = q.slot (L.slot v i) :=
  (q.exists_slot_eq v i).choose_spec

variable (M : ModuliIntersectionData.{u})

/-- Spaces of equal types are the same. -/
def castMap {g g' n n' : ℕ} (hg : g = g') (hn : n = n') : C(M.space g n, M.space g' n') :=
  ⟨fun x => cast (congrArg₂ (fun a b => (M.space a b : Type u)) hg hn) x, by
    subst hg hn
    exact continuous_id⟩

/-- Classes `ψ` under a change to equal genus and number of points. -/
theorem pullback_castMap_psiClass {g g' n n' : ℕ} (hg : g = g') (hn : n = n') (i : Fin n') :
    ComplexCohomology.pullback (castMap M hg hn) (M.psiClass i) =
      M.psiClass (Fin.cast hn.symm i) := by
  subst hg hn
  exact DFunLike.congr_fun (singularCohomologyRingMap_id ℂ) _

/-- The permutation of the points at a vertex of a full part. -/
def vertexPerm (hq : q.IsFull) (v : Fin L.numVertices) : Equiv.Perm (Fin (L.valence v)) :=
  (finCongr (hq.valence_eq v).symm).trans (slotPerm hq v).symm

/-- **The space of a vertex of the graph as that of the vertex of a full part**: the point at the
place of a slot gets the number of the slot in the part. -/
def vertexMap (hq : q.IsFull) (v : Fin L.numVertices) :
    C(M.space (Γ.genus (q.vertex v)) (Γ.valence (q.vertex v)), M.space (L.genus v) (L.valence v)) :=
  (M.relabel (vertexPerm hq v)).hom.comp (castMap M (q.genus_vertex v) (hq.valence_eq v))

/-- **Cotangent classes go to the classes at the places.** -/
theorem pullback_vertexMap_psiClass
    (hrel : ∀ (g n : ℕ), 2 < 2 * g + n → ∀ (σ : Equiv.Perm (Fin n)) (i : Fin n),
      ComplexCohomology.pullback (M.relabel (g := g) σ).hom (M.psiClass i) = M.psiClass (σ.symm i))
    (hq : q.IsFull) (v : Fin L.numVertices) (i : Fin (L.valence v)) :
    ComplexCohomology.pullback (vertexMap M hq v) (M.psiClass i) =
      M.psiClass (slotPerm hq v i) := by
  rw [vertexMap, ← singularCohomologyRingMap_map, hrel _ _ (L.two_lt_valence v),
    pullback_castMap_psiClass]
  exact congrArg M.psiClass (Fin.ext rfl)

/-- Any family of classes under a change to equal genus and number of points. -/
theorem pullback_castMap_family {C : Type*}
    (Φ : ∀ g n, (Fin n → C) → ComplexCohomology (M.space g n)) {g g' n n' : ℕ} (hg : g = g')
    (hn : n = n') (c : Fin n' → C) :
    ComplexCohomology.pullback (castMap M hg hn) (Φ g' n' c) = Φ g n (c ∘ Fin.cast hn) := by
  subst hg hn
  exact DFunLike.congr_fun (singularCohomologyRingMap_id ℂ) _

/-- **A family of classes compatible with relabelling goes to its values at the places**: the
colours of the slots of the part are those of their slots in the graph. -/
theorem pullback_vertexMap_family {C : Type*}
    (Φ : ∀ g n, (Fin n → C) → ComplexCohomology (M.space g n)) (hq : q.IsFull)
    (v : Fin L.numVertices)
    (hΦ : ∀ (σ : Equiv.Perm (Fin (L.valence v))) (c : Fin (L.valence v) → C),
      ComplexCohomology.pullback (M.relabel (g := L.genus v) σ).hom (Φ (L.genus v) _ c) =
        Φ (L.genus v) _ (c ∘ σ))
    (f : Γ.Slot → C) :
    ComplexCohomology.pullback (vertexMap M hq v)
        (Φ (L.genus v) (L.valence v) (f ∘ q.slot ∘ L.slot v)) =
      Φ (Γ.genus (q.vertex v)) (Γ.valence (q.vertex v)) (f ∘ Γ.slot (q.vertex v)) := by
  rw [vertexMap, ← singularCohomologyRingMap_map, hΦ, pullback_castMap_family]
  refine congrArg _ (funext fun i => ?_)
  simp only [comp_apply, ← slot_slotPerm hq]
  exact congrArg f (congrArg _ (by simp [vertexPerm]))

end Part

/-- The first side of a separating cut is full. -/
theorem SepCut.isFull_fst {Γ : StableGraph g n} {e : Fin Γ.numEdges} {s : Split g n}
    {L : StableGraph s.genusFst (s.legs.card + 1)} {R : StableGraph s.genusSnd (s.legsᶜ.card + 1)}
    (d : SepCut Γ e s L R) : d.fst.IsFull :=
  ⟨fun _ _ h => Sum.inl.inj (d.bijective_slot.1 h), d.valence_fst⟩

/-- The valence at a vertex of the second side. -/
theorem SepCut.valence_snd {Γ : StableGraph g n} {e : Fin Γ.numEdges} {s : Split g n}
    {L : StableGraph s.genusFst (s.legs.card + 1)} {R : StableGraph s.genusSnd (s.legsᶜ.card + 1)}
    (d : SepCut Γ e s L R) (v : Fin R.numVertices) :
    Γ.valence (d.snd.vertex v) = R.valence v := by
  rw [valence_eq_card, valence_eq_card]
  refine Eq.trans ?_ (Fintype.card_congr (Equiv.subtypeSum
    (p := fun a : L.Slot ⊕ R.Slot => Sum.map L.slotVertex R.slotVertex a = .inr v)) |>.trans ?_)
  · refine (card_fibre_eq d.bijective_slot d.bijective_vertex.1 ?_ (.inr v)).symm
    rintro (a | a)
    · exact d.fst.slotVertex_slot a
    · exact d.snd.slotVertex_slot a
  · simp [Fintype.card_subtype]

/-- The second side of a separating cut is full. -/
theorem SepCut.isFull_snd {Γ : StableGraph g n} {e : Fin Γ.numEdges} {s : Split g n}
    {L : StableGraph s.genusFst (s.legs.card + 1)} {R : StableGraph s.genusSnd (s.legsᶜ.card + 1)}
    (d : SepCut Γ e s L R) : d.snd.IsFull :=
  ⟨fun _ _ h => Sum.inr.inj (d.bijective_slot.1 h), d.valence_snd⟩

/-- The part left by a non-separating cut is full. -/
theorem LoopCut.isFull {Γ : StableGraph g n} {e : Fin Γ.numEdges}
    {x : {g' : Fin g // (g' : ℕ) + 1 = g}} {L : StableGraph (x.1 : ℕ) (n + 2)}
    (d : LoopCut Γ e x L) : d.part.IsFull :=
  ⟨d.bijective_slot.1, d.valence_part⟩

end StableMappingClass.Recon.Cut
