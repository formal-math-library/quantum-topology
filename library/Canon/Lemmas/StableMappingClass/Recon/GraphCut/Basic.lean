/-
Stable graphs cut at one edge.
-/
import Canon.Lemmas.StableMappingClass.Recon.GraphCut.Incidence
import Canon.Lemmas.StableMappingClass.Recon.GraphCut.Splits

/-!
# Cutting a stable graph at an edge

An edge of a stable graph either separates it, leaving two stable graphs with one more leg each,
or leaves one stable graph of genus one less with two more legs.  A cut is recorded with the
positions of the vertices and edges of the parts, which are arbitrary.

## Main definitions

* `Linked`, `IsSeparating`: connection avoiding an edge.
* `SepCut`, `LoopCut`: the two kinds of cut.

## Main results

* `SepCut.bijective_slot`, `LoopCut.bijective_slot`: the legs and half-edges of the parts are
  those of the graph.
* `SepCut.isSeparating`, `LoopCut.not_isSeparating`.
-/

noncomputable section

namespace StableMappingClass.Recon.Cut

open Function Finset

variable {g n : ℕ}

/-- Two vertices are connected without use of the edge `e`. -/
def Linked (Γ : StableGraph g n) (e : Fin Γ.numEdges) :
    Fin Γ.numVertices → Fin Γ.numVertices → Prop :=
  Relation.EqvGen (Adjacent fun i : {i // i ≠ e} => Γ.endVertex i.1)

/-- The edge disconnects its two ends. -/
def IsSeparating (Γ : StableGraph g n) (e : Fin Γ.numEdges) : Prop :=
  ¬ Linked Γ e (Γ.endVertex e false) (Γ.endVertex e true)

/-- Every vertex is linked to one of the ends of an edge. -/
theorem linked_or_linked (Γ : StableGraph g n) (e : Fin Γ.numEdges) (v : Fin Γ.numVertices) :
    Linked Γ e (Γ.endVertex e false) v ∨ Linked Γ e (Γ.endVertex e true) v := by
  suffices h : ∀ a b, Relation.EqvGen (Adjacent Γ.endVertex) a b →
      ((Linked Γ e (Γ.endVertex e false) a ∨ Linked Γ e (Γ.endVertex e true) a) ↔
        (Linked Γ e (Γ.endVertex e false) b ∨ Linked Γ e (Γ.endVertex e true) b)) from
    (h _ _ (Γ.connected (Γ.endVertex e false) v)).1 (Or.inl (Relation.EqvGen.refl _))
  intro a b hab
  induction hab with
  | rel a b hab =>
    obtain ⟨i, rfl, rfl⟩ := hab
    by_cases hi : i = e
    · subst hi
      exact iff_of_true (Or.inl (Relation.EqvGen.refl _)) (Or.inr (Relation.EqvGen.refl _))
    · have hl : Linked Γ e (Γ.endVertex i false) (Γ.endVertex i true) :=
        Relation.EqvGen.rel _ _ ⟨⟨i, hi⟩, rfl, rfl⟩
      exact ⟨fun h => h.imp (fun h => h.trans _ _ _ hl) fun h => h.trans _ _ _ hl,
        fun h => h.imp (fun h => h.trans _ _ _ hl.symm) fun h => h.trans _ _ _ hl.symm⟩
  | refl a => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- Fibres over corresponding points of two compatible maps have as many elements. -/
theorem card_fibre_eq {A B V W : Type*} [Fintype A] [Fintype B] [DecidableEq V] [DecidableEq W]
    {f : A → B} (hf : Bijective f) {pA : A → V} {pB : B → W} {ι : V → W} (hι : Injective ι)
    (h : ∀ a, pB (f a) = ι (pA a)) (v : V) :
    Fintype.card {a // pA a = v} = Fintype.card {b // pB b = ι v} :=
  Fintype.card_congr ((Equiv.ofBijective f hf).subtypeEquiv fun a => by
    simp [h a, hι.eq_iff])

/-- The fibre of a sum of maps over a point on the left is that of the left map. -/
theorem card_fibre_inl {A B V W : Type*} [Fintype A] [Fintype B] [DecidableEq V] [DecidableEq W]
    (p : A → V) (q : B → W) (v : V) :
    Fintype.card {x : A ⊕ B // Sum.map p q x = .inl v} = Fintype.card {a // p a = v} := by
  rw [Fintype.card_congr (Equiv.subtypeSum (p := fun x : A ⊕ B => Sum.map p q x = .inl v))]
  simp [Fintype.card_subtype]

/-- The fibre of a sum of maps over a point on the right is that of the right map. -/
theorem card_fibre_inr {A B V W : Type*} [Fintype A] [Fintype B] [DecidableEq V] [DecidableEq W]
    (p : A → V) (q : B → W) (w : W) :
    Fintype.card {x : A ⊕ B // Sum.map p q x = .inr w} = Fintype.card {b // q b = w} := by
  rw [Fintype.card_congr (Equiv.subtypeSum (p := fun x : A ⊕ B => Sum.map p q x = .inr w))]
  simp [Fintype.card_subtype]

/-- The slots of the two parts of a graph cut at the edge `c (inr ())`. -/
theorem bijective_sepSlot {E E₁ E₂ n₁ n₂ : ℕ} {lab : Fin n₁ ⊕ Fin n₂ → Fin n} (hlab : Bijective lab)
    {c : (Fin E₁ ⊕ Fin E₂) ⊕ Unit → Fin E} (hc : Bijective c) :
    Bijective (Sum.elim
      (Sum.elim (Fin.lastCases (Sum.inr (c (.inr ()), false)) fun i => Sum.inl (lab (.inl i)))
        fun x => Sum.inr (c (.inl (.inl x.1)), x.2))
      (Sum.elim (Fin.lastCases (Sum.inr (c (.inr ()), true)) fun i => Sum.inl (lab (.inr i)))
        fun x => Sum.inr (c (.inl (.inr x.1)), x.2)) :
      (Fin (n₁ + 1) ⊕ Fin E₁ × Bool) ⊕ (Fin (n₂ + 1) ⊕ Fin E₂ × Bool) →
        Fin n ⊕ Fin E × Bool) := by
  refine (Fintype.bijective_iff_surjective_and_card _).2 ⟨fun s => ?_, ?_⟩
  · rcases s with j | ⟨i, b⟩
    · obtain ⟨k | k, rfl⟩ := hlab.2 j
      · exact ⟨.inl (.inl k.castSucc), by simp⟩
      · exact ⟨.inr (.inl k.castSucc), by simp⟩
    · obtain ⟨(k | k) | u, rfl⟩ := hc.2 i
      · exact ⟨.inl (.inr (k, b)), rfl⟩
      · exact ⟨.inr (.inr (k, b)), rfl⟩
      · cases b
        · exact ⟨.inl (.inl (Fin.last _)), by simp⟩
        · exact ⟨.inr (.inl (Fin.last _)), by simp⟩
  · have h1 := Fintype.card_of_bijective hlab
    have h2 := Fintype.card_of_bijective hc
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
      Fintype.card_unit] at h1 h2 ⊢
    omega

/-- The slots of the part of a graph cut at a non-separating edge `c (inr ())`. -/
theorem bijective_loopSlot {E E₁ : ℕ} {c : Fin E₁ ⊕ Unit → Fin E} (hc : Bijective c) :
    Bijective (Sum.elim (Fin.lastCases (Sum.inr (c (.inr ()), true))
        (Fin.lastCases (Sum.inr (c (.inr ()), false)) Sum.inl))
      fun x => Sum.inr (c (.inl x.1), x.2) :
      Fin (n + 2) ⊕ Fin E₁ × Bool → Fin n ⊕ Fin E × Bool) := by
  refine (Fintype.bijective_iff_surjective_and_card _).2 ⟨fun s => ?_, ?_⟩
  · rcases s with j | ⟨i, b⟩
    · exact ⟨.inl j.castSucc.castSucc, by simp⟩
    · obtain ⟨k | u, rfl⟩ := hc.2 i
      · exact ⟨.inr (k, b), rfl⟩
      · cases b
        · exact ⟨.inl (Fin.last n).castSucc, by simp⟩
        · exact ⟨.inl (Fin.last (n + 1)), by simp⟩
  · have h2 := Fintype.card_of_bijective hc
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
      Fintype.card_unit] at h2 ⊢
    omega

/-- A **separating cut** of `Γ` at the edge `e`: the graph `L` on the side of the first end and the
graph `R` on the other side, the half-edges of `e` being their last legs. -/
structure SepCut (Γ : StableGraph g n) (e : Fin Γ.numEdges) (s : Split g n)
    (L : StableGraph s.genusFst (s.legs.card + 1))
    (R : StableGraph s.genusSnd (s.legsᶜ.card + 1)) where
  /-- The side of the first end. -/
  fst : Part Γ L
  /-- The side of the second end. -/
  snd : Part Γ R
  bijective_vertex : Bijective (Sum.elim fst.vertex snd.vertex)
  bijective_edge : Bijective (Sum.elim (Sum.elim fst.edge snd.edge) fun _ : Unit => e)
  leg_fst : fst.leg = Fin.lastCases (Sum.inr (e, false))
    fun i => Sum.inl (s.label (.inl i))
  leg_snd : snd.leg = Fin.lastCases (Sum.inr (e, true))
    fun i => Sum.inl (s.label (.inr i))

/-- A **non-separating cut** of `Γ` at the edge `e`: the half-edges of `e` become the last two
legs, the first end first. -/
structure LoopCut (Γ : StableGraph g n) (e : Fin Γ.numEdges)
    (x : {g' : Fin g // (g' : ℕ) + 1 = g}) (L : StableGraph (x.1 : ℕ) (n + 2)) where
  /-- The graph that is left. -/
  part : Part Γ L
  bijective_vertex : Bijective part.vertex
  bijective_edge : Bijective (Sum.elim part.edge fun _ : Unit => e)
  leg_eq : part.leg = Fin.lastCases (Sum.inr (e, true)) (Fin.lastCases (Sum.inr (e, false)) Sum.inl)

namespace SepCut

variable {Γ : StableGraph g n} {e : Fin Γ.numEdges} {s : Split g n}
  {L : StableGraph s.genusFst (s.legs.card + 1)} {R : StableGraph s.genusSnd (s.legsᶜ.card + 1)}
  (d : SepCut Γ e s L R)

instance finite : Finite (SepCut Γ e s L R) :=
  Finite.of_injective (fun d => (d.fst, d.snd)) fun d d' h => by
    cases d
    cases d'
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl

/-- The legs and half-edges of the two sides are those of the graph. -/
theorem bijective_slot : Bijective (Sum.elim d.fst.slot d.snd.slot) := by
  simpa [Part.slot, d.leg_fst, d.leg_snd] using
    bijective_sepSlot s.bijective_label d.bijective_edge

/-- The valence at a vertex of the first side. -/
theorem valence_fst (v : Fin L.numVertices) : Γ.valence (d.fst.vertex v) = L.valence v := by
  rw [valence_eq_card, valence_eq_card]
  rw [← card_fibre_inl L.slotVertex R.slotVertex v]
  refine (card_fibre_eq d.bijective_slot d.bijective_vertex.1 ?_ (.inl v)).symm
  rintro (a | a)
  · exact d.fst.slotVertex_slot a
  · exact d.snd.slotVertex_slot a

/-- The ends of the cut edge. -/
theorem endVertex_false : Γ.endVertex e false = d.fst.vertex (L.legVertex (Fin.last _)) := by
  have h := d.fst.slotVertex_leg (Fin.last _)
  simpa [d.leg_fst, StableGraph.slotVertex] using h

/-- The second end of the cut edge is the node of the second part. -/
theorem endVertex_true : Γ.endVertex e true = d.snd.vertex (R.legVertex (Fin.last _)) := by
  have h := d.snd.slotVertex_leg (Fin.last _)
  simpa [d.leg_snd, StableGraph.slotVertex] using h

/-- Links stay on one side. -/
theorem mem_range_iff {a b : Fin Γ.numVertices} (h : Linked Γ e a b) :
    a ∈ Set.range d.fst.vertex ↔ b ∈ Set.range d.fst.vertex := by
  induction h with
  | rel a b hab =>
    obtain ⟨⟨i, hi⟩, rfl, rfl⟩ := hab
    obtain ⟨(k | k) | u, hk⟩ := d.bijective_edge.2 i
    · simp only [Sum.elim_inl] at hk
      subst hk
      exact iff_of_true ⟨_, (d.fst.endVertex_edge k false).symm⟩
        ⟨_, (d.fst.endVertex_edge k true).symm⟩
    · simp only [Sum.elim_inl, Sum.elim_inr] at hk
      subst hk
      refine iff_of_false ?_ ?_ <;> rintro ⟨w, hw⟩
      all_goals
        dsimp only at hw
        rw [d.snd.endVertex_edge] at hw
        exact Sum.inl_ne_inr (d.bijective_vertex.1
          (a₁ := .inl w) (a₂ := .inr _) hw)
    · exact absurd hk.symm hi
  | refl a => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- The first side is what is linked to the first end. -/
theorem linked_iff (v : Fin Γ.numVertices) :
    Linked Γ e (Γ.endVertex e false) v ↔ v ∈ Set.range d.fst.vertex := by
  refine ⟨fun h => (d.mem_range_iff h).1 ⟨_, d.endVertex_false.symm⟩, ?_⟩
  rintro ⟨w, rfl⟩
  rw [d.endVertex_false]
  refine eqvGen_map d.fst.vertex ?_ (L.connected _ w)
  rintro a b ⟨i, rfl, rfl⟩
  exact Relation.EqvGen.rel _ _ ⟨⟨d.fst.edge i, fun h =>
    Sum.inl_ne_inr (d.bijective_edge.1 (a₁ := .inl (.inl i)) (a₂ := .inr ()) h)⟩,
    d.fst.endVertex_edge i false, d.fst.endVertex_edge i true⟩

include d in
/-- An edge at which a graph is cut in two separates it. -/
theorem isSeparating : IsSeparating Γ e := fun h => by
  rw [d.linked_iff, d.endVertex_true] at h
  obtain ⟨w, hw⟩ := h
  exact Sum.inl_ne_inr (d.bijective_vertex.1 (a₁ := .inl w) (a₂ := .inr _) hw)

end SepCut

namespace LoopCut

variable {Γ : StableGraph g n} {e : Fin Γ.numEdges} {x : {g' : Fin g // (g' : ℕ) + 1 = g}}
  {L : StableGraph (x.1 : ℕ) (n + 2)} (d : LoopCut Γ e x L)

instance finite : Finite (LoopCut Γ e x L) :=
  Finite.of_injective (fun d => d.part) fun d d' h => by
    cases d
    cases d'
    subst h
    rfl

/-- The legs and half-edges of the part are those of the graph. -/
theorem bijective_slot : Bijective d.part.slot := by
  simpa [Part.slot, d.leg_eq] using bijective_loopSlot d.bijective_edge

/-- The vertices of the part keep their valences. -/
theorem valence_part (v : Fin L.numVertices) : Γ.valence (d.part.vertex v) = L.valence v := by
  rw [valence_eq_card, valence_eq_card]
  exact (card_fibre_eq d.bijective_slot d.bijective_vertex.1 d.part.slotVertex_slot v).symm

include d in
/-- An edge at which a graph is cut into one part does not separate it. -/
theorem not_isSeparating : ¬ IsSeparating Γ e := fun hs => by
  refine hs ?_
  have hf := d.part.slotVertex_leg (Fin.last n).castSucc
  have ht := d.part.slotVertex_leg (Fin.last (n + 1))
  simp [d.leg_eq, StableGraph.slotVertex] at hf ht
  rw [hf, ht]
  refine eqvGen_map d.part.vertex ?_ (L.connected _ _)
  rintro a b ⟨i, rfl, rfl⟩
  exact Relation.EqvGen.rel _ _ ⟨⟨d.part.edge i, fun h =>
    Sum.inl_ne_inr (d.bijective_edge.1 (a₁ := .inl i) (a₂ := .inr ()) h)⟩,
    d.part.endVertex_edge i false, d.part.endVertex_edge i true⟩

end LoopCut

end StableMappingClass.Recon.Cut
