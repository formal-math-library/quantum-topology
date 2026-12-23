import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.LabelledMap.WebDescent
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.LabelledMap.Lifting.Count
import Mathlib.Algebra.Ring.Periodic

/-!
# Webs of one graph from failing types of the other

Two labelled graphs on the same edges: the positions around the vertices of the first carry the
vertices of the second as labels, possibly several times around each vertex, the signs of these
being the parities. A failing constant type gives a web in the second graph, and so does a failing
type whose up switches have one parity and few exits.

## Main definitions

* `Canon.LabelledGraph.Paired`: two graphs on the same edges.

## Main results

* `Canon.LabelledGraph.Paired.exists_web_of_constant`
* `Canon.LabelledGraph.Paired.isWeb_image`
-/

open Finset Function

namespace Canon

namespace LabelledGraph

variable {V W : Type*} {m n : ℕ}

/-- Two graphs on the same edges: `dart` matches their endpoints, `label` gives the vertex of the
second graph at each position of the first, whose parity is its sign, and the positions with one
label are the translates of each other by multiples of `shift`. -/
structure Paired (Γ : LabelledGraph V m) (Γ' : LabelledGraph W n) where
  /-- An endpoint of the first graph as one of the second. -/
  dart : GraphDart V m ≃ GraphDart W n
  dart_edge : ∀ d, dart (Γ.edge d) = Γ'.edge (dart d)
  /-- The vertex of the second graph at a position of the first. -/
  label : ZMod m → W
  dart_fst : ∀ d, (dart d).1 = label d.2
  sign_label : ∀ i, Γ'.sign (label i) = Γ.parity i
  /-- The distance after which the labels repeat. -/
  shift : ZMod m
  periodic_label : Periodic label shift
  eq_add_of_label_eq : ∀ i j, label i = label j → ∃ k : ℕ, j = i + k • shift

namespace Paired

variable {Γ : LabelledGraph V m} {Γ' : LabelledGraph W n} (P : Paired Γ Γ')

/-- A periodic function of the positions is a function of the labels. -/
theorem factorsThrough_label {α : Type*} {f : ZMod m → α} (hf : Periodic f P.shift) :
    f.FactorsThrough P.label := fun i j h => by
  obtain ⟨k, rfl⟩ := P.eq_add_of_label_eq i j h
  exact (hf.nsmul k i).symm

variable [NeZero m]

open scoped Classical in
/-- The positions carrying the labels in a set of vertices. -/
noncomputable def positions (S : Set W) : Finset (ZMod m) := {i | P.label i ∈ S}

@[simp] theorem mem_positions {S : Set W} {i : ZMod m} : i ∈ P.positions S ↔ P.label i ∈ S := by
  simp [positions]

/-- Every endpoint touches the positions of all labels. -/
theorem touching_positions_univ [Fintype V] : Γ.touching (P.positions Set.univ) = univ := by
  ext d
  simp

open scoped Classical in
/-- The exits of a set of vertices are the exits of its positions. -/
theorem ncard_exits [Fintype V] (S : Set W) :
    {d : GraphDart W n | d.1 ∈ S ∧ (Γ'.edge d).1 ∉ S}.ncard = (Γ.exits (P.positions S)).card := by
  rw [← Set.ncard_coe_finset]
  refine (Set.ncard_congr' (P.dart.subtypeEquiv fun d => ?_)).symm
  simp [← P.dart_fst, ← P.dart_edge]

variable [Fintype V] {G : Type*} [Fintype G] {τ : ZMod m → Bool}

/-- **A failing constant type gives a web.** If the exits of a set of vertices all end at one sign
and a constant type fails on its positions, its vertices of the other sign form a web, and the
type still fails on every part. -/
theorem exists_web_of_constant (hn : Fintype.card V ≤ n) {N : Set W} {s : Bool}
    (hs : ∀ d : GraphDart W n, d.1 ∈ N → (Γ'.edge d).1 ∉ N → Γ'.sign (Γ'.edge d).1 = s)
    (hne : ∃ v ∈ N, Γ'.sign v ≠ s) (h : Γ.Fails G τ (P.positions N))
    (hconst : ∀ i, ¬ Switches τ i) :
    ∃ L ⊆ N, Γ'.IsWeb L ∧ ∀ M ⊆ N, Γ.Fails G τ (P.positions M) := by
  refine ⟨{v | v ∈ N ∧ Γ'.sign v ≠ s}, fun v hv => hv.1, ⟨hne, ?_, ?_⟩, fun M hM =>
    h.mono_of_forall_not_switches hconst fun i hi => P.mem_positions.2 (hM (P.mem_positions.1 hi))⟩
  · intro v hv w hw
    cases h₁ : Γ'.sign v <;> cases h₂ : Γ'.sign w <;> cases s <;> simp_all
  · have hle := h.exits_parity_add_two_le hconst (s := s) fun d hd hd' => by
      have := hs (P.dart d) (by simpa [P.dart_fst] using hd)
        (by simpa [← P.dart_edge, P.dart_fst] using hd')
      rwa [← P.dart_edge, P.dart_fst, P.sign_label] at this
    rw [P.ncard_exits, show P.positions {v | v ∈ N ∧ Γ'.sign v ≠ s} =
      (P.positions N).filter fun i => Γ.parity i ≠ s by ext i; simp [P.sign_label]]
    omega

omit [Fintype V] in
/-- A periodic set of positions is the positions of its labels. -/
theorem positions_image {U : Finset (ZMod m)} (hU : ∀ i, i + P.shift ∈ U ↔ i ∈ U) :
    P.positions (P.label '' (U : Set (ZMod m))) = U := by
  ext i
  have hper : Periodic (fun j => j ∈ U) P.shift := fun j => propext (hU j)
  rw [P.mem_positions]
  exact ⟨fun ⟨j, hj, h⟩ => (P.factorsThrough_label hper h).mp hj, fun hi => ⟨i, hi, rfl⟩⟩

/-- **Few exits give a web.** A periodic set of positions of one parity with fewer exits than the
second graph has positions around a vertex gives a web of that graph. -/
theorem isWeb_image {U : Finset (ZMod m)} (hU : ∀ i, i + P.shift ∈ U ↔ i ∈ U) (hne : U.Nonempty)
    {p : Bool} (hp : ∀ i ∈ U, Γ.parity i = p)
    (hexit : (Γ.exits U).card < n) :
    Γ'.IsWeb (P.label '' (U : Set (ZMod m))) := by
  refine ⟨⟨_, hne.choose, hne.choose_spec, rfl⟩, ?_, ?_⟩
  · rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
    rw [P.sign_label, P.sign_label, hp i hi, hp j hj]
  · rw [P.ncard_exits, P.positions_image hU]
    exact hexit

end Paired

end LabelledGraph

end Canon
