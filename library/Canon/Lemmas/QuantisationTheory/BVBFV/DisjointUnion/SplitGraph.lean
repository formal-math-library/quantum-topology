/-
A graph on two groups of vertices and variables that are not joined.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.DisjointUnion.SubGraph
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.BoundaryFaces.SplitSign
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.Gluing.GraphSeamSign

/-!
# Two graphs side by side

For a splitting of a list of variables and of the bulk vertices, a graph on each part gives a
graph on all.  Its integrand is the sign of ordering the vertices by parts times the product of
the factors of both graphs.

## Main definitions

* `QuantisationTheory.BVBFV.Union.splitGraph`: the two graphs side by side.
* `QuantisationTheory.BVBFV.Union.slotEquiv`: the slots of all are those of the parts.

## Main results

* `QuantisationTheory.BVBFV.Union.isGraph_splitGraph`, `exists_eq_splitGraph`
* `QuantisationTheory.BVBFV.Union.edgeCount_splitGraph`
* `QuantisationTheory.BVBFV.Union.graphIntegrand_splitGraph`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open Function
open _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.Union

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} {V : Interaction n M ι} {G : GaugeData n M N}
  {S R l : List (G.variables ι).Point} (L : ListSplit S R l) {a o K : ℕ}
  (e : Fin a ⊕ Fin o ≃ Fin K) {τ : Fin K → V.Monomial}

section Graph

variable (Q₁ : L.OuterEdge e τ → L.OuterEdge e τ ⊕ Fin R.length)
  (Q₂ : L.InnerEdge e τ → L.InnerEdge e τ ⊕ Fin S.length)

/-- **The two graphs side by side.** -/
def splitGraph (h : HalfEdge V G τ l) : HalfEdge V G τ l ⊕ Fin l.length :=
  ((L.insertionEquiv e).symm h).elim
    (fun g => (Q₂ g).map (L.innerInsertion e) L.inner.position)
    fun g => (Q₁ g).map (L.outerInsertion e) L.outer.position

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- It is the second graph on its part. -/
theorem isSubgraph_inner :
    IsSubgraph L.inner (e ∘ Sum.inl) (splitGraph L e Q₁ Q₂) Q₂ := fun g => by
  show Sum.elim _ _ ((L.insertionEquiv e).symm (L.innerInsertion e g)) = _
  rw [ListSplit.symm_innerInsertion]
  rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- It is the first graph on its part. -/
theorem isSubgraph_outer :
    IsSubgraph L.outer (e ∘ Sum.inr) (splitGraph L e Q₁ Q₂) Q₁ := fun g => by
  show Sum.elim _ _ ((L.insertionEquiv e).symm (L.outerInsertion e g)) = _
  rw [ListSplit.symm_outerInsertion]
  rfl

include L e in
omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- An insertion is one of a part. -/
theorem forall_insertion {p : HalfEdge V G τ l → Prop} :
    (∀ h, p h) ↔ (∀ g, p (L.innerInsertion e g)) ∧ ∀ g, p (L.outerInsertion e g) := by
  refine ⟨fun h => ⟨fun g => h _, fun g => h _⟩, fun h z => ?_⟩
  obtain ⟨g | g, rfl⟩ := (L.insertionEquiv e).surjective z
  · exact h.1 g
  · exact h.2 g

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The positions are those of the parts. -/
theorem position_inner_ne_outer (i : Fin S.length) (j : Fin R.length) :
    L.inner.position i ≠ L.outer.position j := fun h =>
  Sum.inl_ne_inr (L.bijective.1 (a₁ := Sum.inl i) (a₂ := Sum.inr j) h)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **Graphs side by side form a graph.** -/
theorem isGraph_splitGraph :
    IsGraph V G τ l (splitGraph L e Q₁ Q₂) ↔ IsGraph V G _ R Q₁ ∧ IsGraph V G _ S Q₂ := by
  have hi := isSubgraph_inner L e Q₁ Q₂
  have ho := isSubgraph_outer L e Q₁ Q₂
  have hji := L.inner.canJoin_insertion (V := V) (τ := τ) (e.injective.comp Sum.inl_injective)
  have hjo := L.outer.canJoin_insertion (V := V) (τ := τ) (e.injective.comp Sum.inr_injective)
  have hii := L.inner.injective_insertion (V := V) (τ := τ) (e.injective.comp Sum.inl_injective)
  have hio := L.outer.injective_insertion (V := V) (τ := τ) (e.injective.comp Sum.inr_injective)
  have hl : ∀ {X : List (G.variables ι).Point} (f : VariableEmbedding X l) {b : ℕ}
      (ev : Fin b → Fin K) (g : HalfEdge V G (fun i => τ (ev i)) X) (i : Fin X.length),
      (f.insertion ev g).CanBeLeaf (f.position i) ↔ g.CanBeLeaf i := fun f b ev g i => by
    simp only [HalfEdge.CanBeLeaf, f.field_insertion, f.get_position]
  have part : ∀ {X : List (G.variables ι).Point} (f : VariableEmbedding X l) {b : ℕ}
      (ev : Fin b → Fin K) (_ : Injective (f.insertion (V := V) (τ := τ) ev))
      (_ : ∀ g g' : HalfEdge V G (fun i => τ (ev i)) X,
        (f.insertion ev g).CanJoin (f.insertion ev g') ↔ g.CanJoin g')
      (Q : HalfEdge V G (fun i => τ (ev i)) X → HalfEdge V G (fun i => τ (ev i)) X ⊕ Fin X.length)
      (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) (_ : IsSubgraph f ev P Q),
      (∀ g h', P (f.insertion ev g) = Sum.inl h' →
          P h' = Sum.inl (f.insertion ev g) ∧ (f.insertion ev g).CanJoin h') →
        (∀ g i, P (f.insertion ev g) = Sum.inr i → (f.insertion ev g).CanBeLeaf i) →
        (∀ i, CompositeIndex.block? (X.get i).1 = none →
          ∃! g, P (f.insertion ev g) = Sum.inr (f.position i)) →
        IsGraph V G _ X Q := by
    intro X f b ev hinj hj Q P h h₁ h₂ h₃
    refine ⟨fun g g' e' => ?_, fun g i e' => ?_, fun i hb => ?_⟩
    · obtain ⟨h4, h5⟩ := h₁ g (f.insertion ev g') (by rw [h g, e']; rfl)
      rw [h g'] at h4
      rcases hu : Q g' with u | u <;> rw [hu] at h4
      · exact ⟨congrArg Sum.inl (hinj (Sum.inl_injective h4)), (hj g g').1 h5⟩
      · cases h4
    · exact (hl f ev g i).1 (h₂ g _ (by rw [h g, e']; rfl))
    · obtain ⟨g, hg, hu⟩ := h₃ i hb
      have aux : ∀ g, P (f.insertion ev g) = Sum.inr (f.position i) ↔ Q g = Sum.inr i := fun g => by
        rw [h g]
        rcases Q g with u | u
        · simp
        · simp [f.strictMono.injective.eq_iff]
      exact ⟨g, (aux g).1 hg, fun g' hg' => hu g' ((aux g').2 hg')⟩
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨part L.outer _ hio hjo Q₁ _ ho (fun g => h₁ _) (fun g => h₂ _) fun i hb => ?_,
      part L.inner _ hii hji Q₂ _ hi (fun g => h₁ _) (fun g => h₂ _) fun i hb => ?_⟩
    · obtain ⟨z, hz, hu⟩ := h₃ (L.outer.position i) (by rw [L.outer.get_position]; exact hb)
      obtain ⟨g | g, rfl⟩ := (L.insertionEquiv e).surjective z
      · rw [show L.insertionEquiv e (Sum.inl g) = L.innerInsertion e g from rfl, hi g] at hz
        rcases hq : Q₂ g with u | u <;> rw [hq] at hz
        · cases hz
        · exact absurd (Sum.inr_injective hz) (position_inner_ne_outer L u i)
      · exact ⟨g, hz, fun g' hg' => hio (hu _ hg')⟩
    · obtain ⟨z, hz, hu⟩ := h₃ (L.inner.position i) (by rw [L.inner.get_position]; exact hb)
      obtain ⟨g | g, rfl⟩ := (L.insertionEquiv e).surjective z
      · exact ⟨g, hz, fun g' hg' => hii (hu _ hg')⟩
      · rw [show L.insertionEquiv e (Sum.inr g) = L.outerInsertion e g from rfl, ho g] at hz
        rcases hq : Q₁ g with u | u <;> rw [hq] at hz
        · cases hz
        · exact absurd (Sum.inr_injective hz).symm (position_inner_ne_outer L i u)
  · rintro ⟨g₁, g₂⟩
    refine ⟨(forall_insertion L e).2 ⟨fun g h' e' => ?_, fun g h' e' => ?_⟩,
      (forall_insertion L e).2 ⟨fun g i e' => ?_, fun g i e' => ?_⟩, fun i hb => ?_⟩
    · rw [hi g] at e'
      rcases hu : Q₂ g with u | u <;> rw [hu] at e'
      · obtain rfl : L.innerInsertion e u = h' := Sum.inl_injective e'
        exact ⟨by rw [hi u, (g₂.1 g u hu).1]; rfl, (hji g u).2 (g₂.1 g u hu).2⟩
      · cases e'
    · rw [ho g] at e'
      rcases hu : Q₁ g with u | u <;> rw [hu] at e'
      · obtain rfl : L.outerInsertion e u = h' := Sum.inl_injective e'
        exact ⟨by rw [ho u, (g₁.1 g u hu).1]; rfl, (hjo g u).2 (g₁.1 g u hu).2⟩
      · cases e'
    · rw [hi g] at e'
      rcases hu : Q₂ g with u | u <;> rw [hu] at e'
      · cases e'
      · exact Sum.inr_injective e' ▸ (hl L.inner _ g u).2 (g₂.2.1 g u hu)
    · rw [ho g] at e'
      rcases hu : Q₁ g with u | u <;> rw [hu] at e'
      · cases e'
      · exact Sum.inr_injective e' ▸ (hl L.outer _ g u).2 (g₁.2.1 g u hu)
    · obtain ⟨j | j, rfl⟩ := L.bijective.2 i
      · simp only [Sum.elim_inl, L.inner.get_position] at hb ⊢
        obtain ⟨g, hg, hu⟩ := g₂.2.2 j hb
        refine ⟨L.innerInsertion e g, by dsimp only; rw [hi g, hg]; rfl,
          (forall_insertion L e).2 ⟨fun g' hg' => ?_, fun g' hg' => ?_⟩⟩
        · dsimp only at hg'
          rw [hi g'] at hg'
          rcases hq : Q₂ g' with u | u <;> rw [hq] at hg'
          · cases hg'
          · rw [hu g' (hq.trans (congrArg Sum.inr (L.inner.strictMono.injective (Sum.inr_injective hg'))))]
        · dsimp only at hg'
          rw [ho g'] at hg'
          rcases hq : Q₁ g' with u | u <;> rw [hq] at hg'
          · cases hg'
          · exact absurd (Sum.inr_injective hg').symm (position_inner_ne_outer L j u)
      · simp only [Sum.elim_inr, L.outer.get_position] at hb ⊢
        obtain ⟨g, hg, hu⟩ := g₁.2.2 j hb
        refine ⟨L.outerInsertion e g, by dsimp only; rw [ho g, hg]; rfl,
          (forall_insertion L e).2 ⟨fun g' hg' => ?_, fun g' hg' => ?_⟩⟩
        · dsimp only at hg'
          rw [hi g'] at hg'
          rcases hq : Q₂ g' with u | u <;> rw [hq] at hg'
          · cases hg'
          · exact absurd (Sum.inr_injective hg') (position_inner_ne_outer L u j)
        · dsimp only at hg'
          rw [ho g'] at hg'
          rcases hq : Q₁ g' with u | u <;> rw [hq] at hg'
          · cases hg'
          · rw [hu g' (hq.trans (congrArg Sum.inr (L.outer.strictMono.injective (Sum.inr_injective hg'))))]

end Graph

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Graphs side by side determine both. -/
theorem splitGraph_injective {Q₁ Q₁' : L.OuterEdge e τ → L.OuterEdge e τ ⊕ Fin R.length}
    {Q₂ Q₂' : L.InnerEdge e τ → L.InnerEdge e τ ⊕ Fin S.length}
    (h : splitGraph L e Q₁ Q₂ = splitGraph L e Q₁' Q₂') : Q₁ = Q₁' ∧ Q₂ = Q₂' := by
  refine ⟨funext fun g => ?_, funext fun g => ?_⟩
  · have h' := congrFun h (L.outerInsertion e g)
    rw [isSubgraph_outer L e Q₁ Q₂ g, isSubgraph_outer L e Q₁' Q₂' g] at h'
    exact (L.outer.injective_insertion (e.injective.comp Sum.inr_injective)).sumMap
      L.outer.strictMono.injective h'
  · have h' := congrFun h (L.innerInsertion e g)
    rw [isSubgraph_inner L e Q₁ Q₂ g, isSubgraph_inner L e Q₁' Q₂' g] at h'
    exact (L.inner.injective_insertion (e.injective.comp Sum.inl_injective)).sumMap
      L.inner.strictMono.injective h'

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **A graph without crossing edges and leaves is two graphs side by side.** -/
theorem exists_eq_splitGraph {P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length}
    (hP : IsGraph V G τ l P)
    (hedge : ∀ g g', P (L.innerInsertion e g) ≠ Sum.inl (L.outerInsertion e g'))
    (hinner : ∀ g i, P (L.innerInsertion e g) ≠ Sum.inr (L.outer.position i))
    (houter : ∀ g i, P (L.outerInsertion e g) ≠ Sum.inr (L.inner.position i)) :
    ∃ Q₁ Q₂, P = splitGraph L e Q₁ Q₂ := by
  have hi : ∀ g, ∃ q, P (L.innerInsertion e g) = Sum.map (L.innerInsertion e) L.inner.position q :=
    fun g => by
    rcases hu : P (L.innerInsertion e g) with z | i
    · obtain ⟨g' | g', rfl⟩ := (L.insertionEquiv e).surjective z
      · exact ⟨Sum.inl g', rfl⟩
      · exact absurd hu (hedge g g')
    · obtain ⟨j | j, rfl⟩ := L.bijective.2 i
      · exact ⟨Sum.inr j, rfl⟩
      · exact absurd hu (hinner g j)
  have ho : ∀ g, ∃ q, P (L.outerInsertion e g) = Sum.map (L.outerInsertion e) L.outer.position q :=
    fun g => by
    rcases hu : P (L.outerInsertion e g) with z | i
    · obtain ⟨g' | g', rfl⟩ := (L.insertionEquiv e).surjective z
      · exact absurd (hP.1 _ _ hu).1 (hedge g' g)
      · exact ⟨Sum.inl g', rfl⟩
    · obtain ⟨j | j, rfl⟩ := L.bijective.2 i
      · exact absurd hu (houter g j)
      · exact ⟨Sum.inr j, rfl⟩
  choose Q₂ h₂ using hi
  choose Q₁ h₁ using ho
  refine ⟨Q₁, Q₂, funext ((forall_insertion L e).2 ⟨fun g => ?_, fun g => ?_⟩)⟩
  · rw [isSubgraph_inner L e Q₁ Q₂ g, h₂]
  · rw [isSubgraph_outer L e Q₁ Q₂ g, h₁]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The insertions on edges come in pairs. -/
theorem two_dvd_card_edges {P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length}
    (hP : IsGraph V G τ l P) : 2 ∣ (Finset.univ.filter fun h => (P h).isLeft).card := by
  classical
  rw [← ZMod.natCast_eq_zero_iff, Finset.card_eq_sum_ones, Nat.cast_sum]
  refine Finset.sum_involution (fun g _ => (P g).elim id fun _ => g) (fun g _ => by decide)
    (fun g hg _ he => ?_) (fun g hg => ?_) fun g hg => ?_
  all_goals obtain ⟨g', hg'⟩ := Sum.isLeft_iff.1 (Finset.mem_filter.1 hg).2
  · rw [hg'] at he
    obtain rfl : g' = g := he
    rcases (hP.1 _ _ hg').2.1 with ⟨i, h1, h2⟩ | ⟨i, h1, h2⟩ <;> rw [h1] at h2 <;> simp at h2
  · simp [hg', (hP.1 g g' hg').1]
  · simp [hg', (hP.1 g g' hg').1]

variable {Q₁ : L.OuterEdge e τ → L.OuterEdge e τ ⊕ Fin R.length}
  {Q₂ : L.InnerEdge e τ → L.InnerEdge e τ ⊕ Fin S.length}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The edges are those of the two graphs.** -/
theorem edgeCount_splitGraph (h₁ : IsGraph V G _ R Q₁) :
    edgeCount V G τ l (splitGraph L e Q₁ Q₂) =
      edgeCount V G _ R Q₁ + edgeCount V G _ S Q₂ := by
  classical
  rw [edgeCount, edgeCount, edgeCount, ← Nat.add_div_of_dvd_right (two_dvd_card_edges h₁)]
  congr 1
  rw [add_comm, Finset.card_filter, Finset.card_filter, Finset.card_filter,
    ← (L.insertionEquiv e).sum_comp, Fintype.sum_sum_type]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun g _ => ?_)
    (Finset.sum_congr rfl fun g _ => ?_)
  · rw [show L.insertionEquiv e (Sum.inl g) = L.innerInsertion e g from rfl,
      isSubgraph_inner L e Q₁ Q₂ g]
    rcases Q₂ g with u | u <;> rfl
  · rw [show L.insertionEquiv e (Sum.inr g) = L.outerInsertion e g from rfl,
      isSubgraph_outer L e Q₁ Q₂ g]
    rcases Q₁ g with u | u <;> rfl

section Slots

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Every slot is one of a part, in one way. -/
theorem bijective_placeMaps :
    Bijective (Sum.elim (placeMap L.inner (e ∘ Sum.inl) (τ := τ))
      (placeMap L.outer (e ∘ Sum.inr) (τ := τ))) := by
  refine ⟨(injective_placeMap _ _ (e.injective.comp Sum.inl_injective)).sumElim
    (injective_placeMap _ _ (e.injective.comp Sum.inr_injective)) ?_, ?_⟩
  · rintro ((v | b) | g) ((v' | b') | g') h <;>
      simp only [placeMap, Sum.map_inl, Sum.map_inr, reduceCtorEq, Sum.inl.injEq,
        Sum.inr.injEq] at h
    · exact Sum.inl_ne_inr (e.injective h)
    · exact Sum.inl_ne_inr (L.bijective_vertex.1 (a₁ := Sum.inl b) (a₂ := Sum.inr b') h)
    · exact Sum.inl_ne_inr ((L.bijective_insertion e).1 (a₁ := Sum.inl g) (a₂ := Sum.inr g') h)
  · rintro ((v | b) | h)
    · obtain ⟨i | i, rfl⟩ := e.surjective v
      · exact ⟨Sum.inl (Sum.inl (Sum.inl i)), rfl⟩
      · exact ⟨Sum.inr (Sum.inl (Sum.inl i)), rfl⟩
    · obtain ⟨c | c, rfl⟩ := L.bijective_vertex.2 b
      · exact ⟨Sum.inl (Sum.inl (Sum.inr c)), rfl⟩
      · exact ⟨Sum.inr (Sum.inl (Sum.inr c)), rfl⟩
    · obtain ⟨g | g, rfl⟩ := (L.bijective_insertion e).2 h
      · exact ⟨Sum.inl (Sum.inr g), rfl⟩
      · exact ⟨Sum.inr (Sum.inr g), rfl⟩

/-- The slots of all are those of the parts. -/
def slotEquiv :
    GraphSlot V G (fun i => τ ((e ∘ Sum.inl) i)) S ⊕ GraphSlot V G (fun i => τ ((e ∘ Sum.inr) i)) R ≃
      GraphSlot V G τ l :=
  Equiv.ofBijective _ (bijective_placeMaps L e)

/-- The order of the factors, those of the first graph first. -/
def splitKey (Q₁ : L.OuterEdge e τ → L.OuterEdge e τ ⊕ Fin R.length)
    (Q₂ : L.InnerEdge e τ → L.InnerEdge e τ ⊕ Fin S.length) (z : GraphSlot V G τ l) : ℕ ⊕ₗ ℕ :=
  ((slotEquiv L e).symm z).elim (fun s => toLex (Sum.inr (slotKey (HalfEdge.rank Q₂) s)))
    fun s => toLex (Sum.inl (slotKey (HalfEdge.rank Q₁) s))

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The order on the second part. -/
theorem splitKey_inner (s : GraphSlot V G (fun i => τ ((e ∘ Sum.inl) i)) S) :
    splitKey L e Q₁ Q₂ (placeMap L.inner (e ∘ Sum.inl) s) =
      toLex (Sum.inr (slotKey (HalfEdge.rank Q₂) s)) := by
  show Sum.elim _ _ ((slotEquiv L e).symm (slotEquiv L e (Sum.inl s))) = _
  rw [Equiv.symm_apply_apply]
  rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The order on the first part. -/
theorem splitKey_outer (s : GraphSlot V G (fun i => τ ((e ∘ Sum.inr) i)) R) :
    splitKey L e Q₁ Q₂ (placeMap L.outer (e ∘ Sum.inr) s) =
      toLex (Sum.inl (slotKey (HalfEdge.rank Q₁) s)) := by
  show Sum.elim _ _ ((slotEquiv L e).symm (slotEquiv L e (Sum.inr s))) = _
  rw [Equiv.symm_apply_apply]
  rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The factors are those of the two graphs. -/
theorem perm_graphSlots_splitGraph :
    ((graphSlots V G _ R Q₁).map (placeMap L.outer (e ∘ Sum.inr)) ++
        (graphSlots V G _ S Q₂).map (placeMap L.inner (e ∘ Sum.inl))).Perm
      (graphSlots V G τ l (splitGraph L e Q₁ Q₂)) := by
  refine (List.perm_ext_iff_of_nodup ?_ (nodup_graphSlots _)).2 fun z => ?_
  · refine List.Nodup.append
      ((nodup_graphSlots _).map (injective_placeMap _ _ (e.injective.comp Sum.inr_injective)))
      ((nodup_graphSlots _).map (injective_placeMap _ _ (e.injective.comp Sum.inl_injective))) ?_
    intro u hu hu'
    obtain ⟨s, -, rfl⟩ := List.mem_map.1 hu
    obtain ⟨s', -, h⟩ := List.mem_map.1 hu'
    exact Sum.inl_ne_inr ((bijective_placeMaps L e).1 (a₁ := Sum.inl s') (a₂ := Sum.inr s) h)
  obtain ⟨s | s, rfl⟩ := (slotEquiv L e).surjective z
  · rw [show slotEquiv L e (Sum.inl s) = placeMap L.inner (e ∘ Sum.inl) s from rfl,
      (isSubgraph_inner L e Q₁ Q₂).placeMap_mem_graphSlots, List.mem_append,
      List.mem_map_of_injective (injective_placeMap _ _ (e.injective.comp Sum.inl_injective))]
    refine or_iff_right fun h => ?_
    obtain ⟨s', -, h⟩ := List.mem_map.1 h
    exact Sum.inl_ne_inr ((bijective_placeMaps L e).1 (a₁ := Sum.inl s) (a₂ := Sum.inr s') h.symm)
  · rw [show slotEquiv L e (Sum.inr s) = placeMap L.outer (e ∘ Sum.inr) s from rfl,
      (isSubgraph_outer L e Q₁ Q₂).placeMap_mem_graphSlots, List.mem_append,
      List.mem_map_of_injective (injective_placeMap _ _ (e.injective.comp Sum.inr_injective))]
    refine or_iff_left fun h => ?_
    obtain ⟨s', -, h⟩ := List.mem_map.1 h
    exact Sum.inl_ne_inr ((bijective_placeMaps L e).1 (a₁ := Sum.inl s') (a₂ := Sum.inr s) h)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Their items stand by the order. -/
theorem pairwise_splitKey (h₁ : IsGraph V G _ R Q₁) (h₂ : IsGraph V G _ S Q₂) :
    (((graphSlots V G _ R Q₁).map (placeMap L.outer (e ∘ Sum.inr)) ++
        (graphSlots V G _ S Q₂).map (placeMap L.inner (e ∘ Sum.inl))).flatMap
      (slotBlock (splitGraph L e Q₁ Q₂))).Pairwise
        fun z z' => splitKey L e Q₁ Q₂ z < splitKey L e Q₁ Q₂ z' := by
  simp only [List.flatMap_append, List.flatMap_map, (isSubgraph_inner L e Q₁ Q₂).slotBlock_placeMap,
    (isSubgraph_outer L e Q₁ Q₂).slotBlock_placeMap, ← List.map_flatMap, List.pairwise_append,
    List.pairwise_map, List.mem_map]
  refine ⟨(pairwise_slotKey_rank h₁).imp fun h => ?_, (pairwise_slotKey_rank h₂).imp fun h => ?_,
    ?_⟩
  · rw [splitKey_outer, splitKey_outer, Sum.Lex.inl_lt_inl_iff]
    exact h
  · rw [splitKey_inner, splitKey_inner, Sum.Lex.inr_lt_inr_iff]
    exact h
  · rintro _ ⟨s, -, rfl⟩ _ ⟨s', -, rfl⟩
    rw [splitKey_outer, splitKey_inner]
    exact Sum.Lex.inl_lt_inr _ _

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The items of the action keyed by that order: the sign of ordering the vertices by parts times
those of the two graphs. -/
theorem sortingSign_splitKey (h₁ : IsGraph V G _ R Q₁) (h₂ : IsGraph V G _ S Q₂) :
    sortingSign (keyed slotItemDegree (splitKey L e Q₁ Q₂) (actionSlots V G τ l)) =
      L.unitsSign e * (sortingSign (actionOrder V G _ R (HalfEdge.rank Q₁)) *
        sortingSign (actionOrder V G _ S (HalfEdge.rank Q₂))) := by
  classical
  have hB : (L.outerUnits e ++ L.clusterUnits e).flatMap (unitBlock (τ := τ)) =
      (actionSlots V G _ R).map (placeMap L.outer (e ∘ Sum.inr)) ++
        (actionSlots V G _ S).map (placeMap L.inner (e ∘ Sum.inl)) := by
    rw [← flatMap_unitBlock_map, ← flatMap_unitBlock_map, ← List.flatMap_append]
    simp [ListSplit.outerUnits, ListSplit.clusterUnits, actionUnits, comp_def]
  have hA : ((L.outerUnits e ++ L.clusterUnits e).flatMap (unitBlock (τ := τ))).Perm
      (actionSlots V G τ l) := by
    rw [actionSlots_eq_flatMap]
    exact ((L.actionUnits_perm e).flatMap_right _).symm
  have hnd : (((L.outerUnits e ++ L.clusterUnits e).flatMap (unitBlock (τ := τ))).map
      (splitKey L e Q₁ Q₂)).Nodup := by
    have hk : ∀ {k' : ℕ} {τ' : Fin k' → V.Monomial} {X : List (G.variables ι).Point}
        (P : HalfEdge V G τ' X → HalfEdge V G τ' X ⊕ Fin X.length), IsGraph V G τ' X P →
        ((actionSlots V G τ' X).map (slotKey (HalfEdge.rank P))).Nodup := fun P hP =>
      ((flatMap_slotBlock_perm hP).map _).nodup_iff.1
        (List.pairwise_map.2 ((pairwise_slotKey_rank hP).imp ne_of_lt))
    rw [hB, List.map_append, List.map_map, List.map_map,
      show splitKey L e Q₁ Q₂ ∘ placeMap L.outer (e ∘ Sum.inr) =
        (fun m => toLex (Sum.inl m)) ∘ slotKey (HalfEdge.rank Q₁) from funext (splitKey_outer L e),
      show splitKey L e Q₁ Q₂ ∘ placeMap L.inner (e ∘ Sum.inl) =
        (fun m => toLex (Sum.inr m)) ∘ slotKey (HalfEdge.rank Q₂) from funext (splitKey_inner L e),
      ← List.map_map, ← List.map_map]
    exact List.Nodup.append ((hk _ ‹_›).map (toLex.injective.comp Sum.inl_injective))
      ((hk _ ‹_›).map (toLex.injective.comp Sum.inr_injective)) fun u hu hu' => by
        obtain ⟨p, -, rfl⟩ := List.mem_map.1 hu
        obtain ⟨q, -, h⟩ := List.mem_map.1 hu'
        exact Sum.inr_ne_inl (toLex.injective h)
  rw [actionSlots_eq_flatMap, sortingSign_flatMap_perm slotItemDegree (splitKey L e Q₁ Q₂)
    (L.unitKey e) (unitBlock (τ := τ)) (L.actionUnits_perm e) (L.pairwise_unitKey e)
    (hA.nodup_iff.2 nodup_actionSlots) hnd, ListSplit.unitsSign]
  congr 1
  · simp only [sum_unitBlock]
  · rw [hB, keyed, List.map_append, sortingSign_append, crossParity_eq_zero, actionOrder_eq_keyed,
      actionOrder_eq_keyed]
    · simp only [Int.negOnePow_zero, mul_one, List.map_map]
      refine congrArg₂ (· * ·) ?_ ?_
      · rw [show ((fun z => (slotItemDegree z, splitKey L e Q₁ Q₂ z)) ∘
          placeMap L.outer (e ∘ Sum.inr)) =
            fun s => (slotItemDegree s, toLex (Sum.inl (slotKey (HalfEdge.rank Q₁) s))) from
          funext fun s => Prod.ext (slotItemDegree_placeMap _ _ s) (splitKey_outer L e s)]
        exact sortingSign_congr_key _ _ fun p _ q _ => Sum.Lex.inl_lt_inl_iff
      · rw [show ((fun z => (slotItemDegree z, splitKey L e Q₁ Q₂ z)) ∘
          placeMap L.inner (e ∘ Sum.inl)) =
            fun s => (slotItemDegree s, toLex (Sum.inr (slotKey (HalfEdge.rank Q₂) s))) from
          funext fun s => Prod.ext (slotItemDegree_placeMap _ _ s) (splitKey_inner L e s)]
        exact sortingSign_congr_key _ _ fun p _ q _ => Sum.Lex.inr_lt_inr_iff
    · simp only [List.mem_map]
      rintro _ ⟨_, ⟨s, -, rfl⟩, rfl⟩ _ ⟨_, ⟨s', -, rfl⟩, rfl⟩
      dsimp only
      rw [splitKey_outer, splitKey_inner]
      exact (Sum.Lex.inl_lt_inr _ _).le

end Slots

end QuantisationTheory.BVBFV.Union
