/-
Sets whose components join given points in pairs.
-/
import Canon.Lemmas.Topology.ComponentUnion
import Canon.Lemmas.Topology.SuperlevelComponent

/-!
# Sets that join points in pairs

A system of arcs joins its ends in pairs.  When arcs are added at some of the ends, each with its
other end elsewhere, the union joins the new ends as the system joined the old ones.

## Main definitions and results

* `Topology.JoinsEnds`: every component of a set contains exactly two of the given points, partners
  under a given map.
* `Topology.JoinsEnds.union`: arcs added at the ends.
-/

open Set Function

namespace Topology

variable {X Y ι κ : Type*} [TopologicalSpace X] [TopologicalSpace Y] {S A B : Set X} {m w : ι → X}
  {δ : ι → ι}

/-- Every component of the set `S` contains exactly two of the points `m i`, partners under `δ`. -/
def JoinsEnds (S : Set X) (m : ι → X) (δ : ι → ι) : Prop :=
  ∀ x ∈ S, ∃ a, connectedComponentIn S x ∩ range m = {m a, m (δ a)}

namespace JoinsEnds

/-- The component of an end contains its partner. -/
theorem component_eq (h : JoinsEnds S m δ) (hm : Injective m) (hδ : Involutive δ) {i : ι}
    (hi : m i ∈ S) : connectedComponentIn S (m i) ∩ range m = {m i, m (δ i)} := by
  obtain ⟨a, ha⟩ := h _ hi
  have h1 : m i ∈ ({m a, m (δ a)} : Set X) := ha ▸ ⟨mem_connectedComponentIn hi, mem_range_self i⟩
  rcases h1 with h1 | h1
  · rw [ha, hm h1]
  · rw [ha, hm h1, hδ, pair_comm]

/-- Every component contains two different ends if no end is its own partner. -/
theorem exists_pair (h : JoinsEnds S m δ) (hm : Injective m) (hδ : ∀ i, δ i ≠ i) {x : X}
    (hx : x ∈ S) : ∃ a b, a ≠ b ∧ connectedComponentIn S x ∩ range m = {a, b} := by
  obtain ⟨a, ha⟩ := h x hx
  exact ⟨_, _, fun he => hδ a (hm he).symm, ha⟩

/-- Two sets join their ends in the same way if they do so for the same map. -/
theorem image_component_eq {S' : Set Y} {m' : ι → Y} (h : JoinsEnds S m δ) (h' : JoinsEnds S' m' δ)
    (hm : Injective m) (hm' : Injective m') (hδ : Involutive δ) {f : X → Y}
    (hf : ∀ i, f (m i) = m' i) {i : ι} (hi : m i ∈ S) (hi' : m' i ∈ S') :
    f '' (connectedComponentIn S (m i) ∩ range m) =
      connectedComponentIn S' (m' i) ∩ range m' := by
  rw [h.component_eq hm hδ hi, h'.component_eq hm' hδ hi', image_pair, hf, hf]

/-- The ends may be numbered anew. -/
theorem comp_equiv (h : JoinsEnds S m δ) (e : κ ≃ ι) {δ' : κ → κ} (hδ : ∀ k, δ (e k) = e (δ' k)) :
    JoinsEnds S (m ∘ e) δ' := fun x hx => by
  obtain ⟨a, ha⟩ := h x hx
  refine ⟨e.symm a, ?_⟩
  rw [e.surjective.range_comp, ha, comp_apply, comp_apply, ← hδ, e.apply_symm_apply]

/-- An embedding carries joined ends to joined ends. -/
theorem image (h : JoinsEnds S m δ) {f : X → Y} (hf : IsEmbedding f) :
    JoinsEnds (f '' S) (f ∘ m) δ := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨a, ha⟩ := h x hx
  refine ⟨a, ?_⟩
  rw [← hf.image_connectedComponentIn_eq, range_comp, ← image_inter hf.injective, ha, image_pair]
  rfl

/-- **Arcs added at ends.**  The components of `B` join some of the ends `m i` of the system `A` to
points `w i` off `A`; for the other ends let `w i = m i`.  Then `A ∪ B` joins the points `w i` as
`A` joins the points `m i`. -/
theorem union [Finite ι] (h : JoinsEnds A m δ) (hA : IsClosed A) (hB : IsClosed B)
    (hm : Injective m) (hmA : ∀ i, m i ∈ A)
    (hw : ∀ x ∈ B, ∃ i, m i ∈ B ∧ connectedComponentIn B x ∩ (range m ∪ range w) = {m i, w i})
    (hwm : ∀ i, m i ∉ B → w i = m i) (hwA : ∀ i, m i ∈ B → w i ∉ A) (hAB : A ∩ B ⊆ range m) :
    JoinsEnds (A ∪ B) w δ := by
  have hM : (range m ∪ range w).Finite := (finite_range m).union (finite_range w)
  have hAM : ∀ x ∈ A, (connectedComponentIn A x ∩ (range m ∪ range w)).Nonempty := fun x hx => by
    obtain ⟨a, ha⟩ := h x hx
    have h1 : m a ∈ connectedComponentIn A x ∩ range m := ha ▸ mem_insert _ _
    exact ⟨m a, h1.1, Or.inl h1.2⟩
  have hBM : ∀ x ∈ B, (connectedComponentIn B x ∩ (range m ∪ range w)).Nonempty := fun x hx => by
    obtain ⟨i, -, hi⟩ := hw x hx
    exact ⟨m i, hi ▸ mem_insert _ _⟩
  -- a component of `B` meets `A` in one end
  have hone : ∀ {x i}, m i ∈ B → connectedComponentIn B x ∩ (range m ∪ range w) = {m i, w i} →
      connectedComponentIn B x ∩ A = {m i} := fun {x i} hi hx => by
    refine Subset.antisymm (fun y hy => ?_) (singleton_subset_iff.2
      ⟨(hx ▸ mem_insert _ _ : m i ∈ connectedComponentIn B x ∩ (range m ∪ range w)).1, hmA i⟩)
    have h1 : y ∈ ({m i, w i} : Set X) :=
      hx ▸ ⟨hy.1, Or.inl (hAB ⟨hy.2, connectedComponentIn_subset _ _ hy.1⟩)⟩
    exact h1.resolve_right fun h2 => hwA i hi (h2 ▸ hy.2)
  have hcomp : ∀ {i}, m i ∈ B →
      connectedComponentIn B (m i) ∩ (range m ∪ range w) = {m i, w i} := fun {i} hi => by
    obtain ⟨j, hj, hj'⟩ := hw _ hi
    have h1 : m i ∈ ({m j} : Set X) := hone hj hj' ▸ ⟨mem_connectedComponentIn hi, hmA i⟩
    rw [hj', hm h1]
  have hsub : ∀ x ∈ B, (connectedComponentIn B x ∩ A).Subsingleton := fun x hx => by
    obtain ⟨i, hi, hi'⟩ := hw x hx
    rw [hone hi hi']
    exact subsingleton_singleton
  have key : ∀ x ∈ A, ∃ a, connectedComponentIn (A ∪ B) x ∩ range w = {w a, w (δ a)} := by
    intro x hx
    obtain ⟨a, ha⟩ := h x hx
    refine ⟨a, ?_⟩
    have h1 : ∀ i, w i ∈ connectedComponentIn (A ∪ B) x ↔ m i ∈ connectedComponentIn A x := by
      intro i
      rw [connectedComponentIn_union hA hB hM hAM hBM hsub hx]
      by_cases hi : m i ∈ B
      · have h2 := hcomp hi
        have h3 : w i ∈ connectedComponentIn B (m i) :=
          (h2 ▸ mem_insert_of_mem _ rfl :
            w i ∈ connectedComponentIn B (m i) ∩ (range m ∪ range w)).1
        constructor
        · rintro (h4 | ⟨-, y, hy, hyA⟩)
          · exact (hwA i hi (connectedComponentIn_subset _ _ h4)).elim
          · rw [← connectedComponentIn_eq h3] at hy
            have h5 : y ∈ ({m i} : Set X) :=
              hone hi h2 ▸ ⟨hy, connectedComponentIn_subset _ _ hyA⟩
            rwa [← mem_singleton_iff.1 h5]
        · refine fun h4 => Or.inr ⟨connectedComponentIn_subset _ _ h3, m i, ?_, h4⟩
          rw [← connectedComponentIn_eq h3]
          exact mem_connectedComponentIn hi
      · rw [hwm i hi]
        exact ⟨fun h2 => h2.resolve_right fun h3 => hi h3.1, Or.inl⟩
    have h2 : ∀ i, m i ∈ connectedComponentIn A x ↔ i = a ∨ i = δ a := fun i => by
      have h3 : m i ∈ connectedComponentIn A x ∩ range m ↔ m i ∈ ({m a, m (δ a)} : Set X) := by
        rw [ha]
      simpa [hm.eq_iff] using h3
    ext y
    constructor
    · rintro ⟨hy, i, rfl⟩
      exact ((h2 i).1 ((h1 i).1 hy)).imp (congrArg w) (congrArg w)
    · rintro (rfl | rfl)
      · exact ⟨(h1 a).2 ((h2 a).2 (Or.inl rfl)), mem_range_self a⟩
      · exact ⟨(h1 _).2 ((h2 _).2 (Or.inr rfl)), mem_range_self _⟩
  rintro x (hx | hx)
  · exact key x hx
  · obtain ⟨i, hi, hi'⟩ := hw x hx
    have h1 : m i ∈ connectedComponentIn (A ∪ B) x := connectedComponentIn_mono x subset_union_right
      (hi' ▸ mem_insert _ _ : m i ∈ connectedComponentIn B x ∩ (range m ∪ range w)).1
    rw [connectedComponentIn_eq h1]
    exact key _ (hmA i)

end JoinsEnds

end Topology
