/-
Weights on signed Gauss codes when the crossings of a list are removed.
-/
import Canon.Lemmas.Reidemeister.Weighted.Moves
import Mathlib.Data.List.Dedup

/-!
# Weights after the removal of a list of crossings

The weights and the weights left behind (`Reidemeister.GaussCode.killListWeight`,
`Reidemeister.GaussCode.killListLoopWeight`) when the crossings of a list are removed from a
signed Gauss code do not depend on the order of the list and are carried along by maps of
crossings that respect the successors.
-/

namespace Reidemeister

namespace GaussCode

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B] {C C₀ : Type*} [DecidableEq C]
  [DecidableEq C₀]

/-- The weights on the code with the crossings of the list `cs` removed, the last entry of the
list first. -/
def killListWeight (G : GaussCode C) (ω : C × Bool → A) (cs : List C) : C × Bool → A :=
  skipListWeight G.nxt ω (passagesOf cs)

/-- The weights of the components that close up when the crossings of the list `cs` are
removed. -/
def killListLoopWeight (G : GaussCode C) (ω : C × Bool → A) (cs : List C) : Multiset A :=
  skipListLoopWeight G.nxt ω (passagesOf cs)

omit [AddCommGroup A] [AddCommGroup B] [DecidableEq C₀] [DecidableEq C] in
/-- The passages of the crossings of a concatenation. -/
theorem passagesOf_append (cs ds : List C) :
    passagesOf (cs ++ ds) = passagesOf cs ++ passagesOf ds :=
  List.flatMap_append

omit [AddCommGroup A] [AddCommGroup B] [DecidableEq C₀] [DecidableEq C] in
/-- The passages of different crossings are different. -/
theorem nodup_passagesOf {cs : List C} (hnd : cs.Nodup) : (passagesOf cs).Nodup := by
  unfold passagesOf
  rw [List.nodup_flatMap]
  refine ⟨fun c _ => by simp, hnd.imp fun {a b} hab => ?_⟩
  simp [Function.onFun, Ne.symm hab]

omit [AddCommGroup A] [AddCommGroup B] [DecidableEq C₀] [DecidableEq C] in
/-- A passage of the crossings of a list. -/
theorem mem_passagesOf {cs : List C} {q : C × Bool} : q ∈ passagesOf cs ↔ q.1 ∈ cs := by
  obtain ⟨c, b⟩ := q
  cases b <;> simp [passagesOf]

/-- Removing no crossing changes no weight. -/
@[simp] theorem killListWeight_nil (G : GaussCode C) (ω : C × Bool → A) :
    G.killListWeight ω [] = ω := rfl

/-- Removing no crossing leaves no weight behind. -/
@[simp] theorem killListLoopWeight_nil (G : GaussCode C) (ω : C × Bool → A) :
    G.killListLoopWeight ω [] = 0 := rfl

/-- The weights after the removal of one more crossing. -/
theorem killListWeight_cons (G : GaussCode C) (ω : C × Bool → A) (c : C) (cs : List C) :
    G.killListWeight ω (c :: cs) = (G.killList cs).killWeight (G.killListWeight ω cs) c := by
  rw [killWeight, killList_nxt]
  rfl

/-- The weights left behind by the removal of one more crossing. -/
theorem killListLoopWeight_cons (G : GaussCode C) (ω : C × Bool → A) (c : C) (cs : List C) :
    G.killListLoopWeight ω (c :: cs) =
      G.killListLoopWeight ω cs + (G.killList cs).killLoopWeight (G.killListWeight ω cs) c := by
  rw [killLoopWeight, killList_nxt, ← add_assoc]
  rfl

/-- Crossings removed in two rounds: the code. -/
theorem killList_append (G : GaussCode C) (cs ds : List C) :
    G.killList (cs ++ ds) = (G.killList ds).killList cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih => rw [List.cons_append, killList_cons, killList_cons, ih]

/-- Crossings removed in two rounds: the weights. -/
theorem killListWeight_append (G : GaussCode C) (ω : C × Bool → A) (cs ds : List C) :
    G.killListWeight ω (cs ++ ds) =
      (G.killList ds).killListWeight (G.killListWeight ω ds) cs := by
  unfold killListWeight
  rw [passagesOf_append, skipListWeight_append, killList_nxt]

/-- Crossings removed in two rounds: the weights left behind. -/
theorem killListLoopWeight_append (G : GaussCode C) (ω : C × Bool → A) (cs ds : List C) :
    G.killListLoopWeight ω (cs ++ ds) = G.killListLoopWeight ω ds +
      (G.killList ds).killListLoopWeight (G.killListWeight ω ds) cs := by
  unfold killListLoopWeight killListWeight
  rw [passagesOf_append, skipListLoopWeight_append, killList_nxt]

/-- The weights after the removal of a list of different crossings do not depend on its order. -/
theorem killListWeight_perm (G : GaussCode C) (ω : C × Bool → A) {cs cs' : List C}
    (h : cs.Perm cs') (hnd : cs.Nodup) :
    G.killListWeight ω cs = G.killListWeight ω cs' ∧
      G.killListLoopWeight ω cs = G.killListLoopWeight ω cs' :=
  have hp : (passagesOf cs).Perm (passagesOf cs') := List.Perm.flatMap_right _ h
  ⟨skipListWeight_perm _ ω hp (nodup_passagesOf hnd),
    skipListLoopWeight_perm _ ω hp (nodup_passagesOf hnd)⟩

/-- Every component that closes up leaves one weight behind. -/
theorem card_killListLoopWeight (G : GaussCode C) (ω : C × Bool → A) (cs : List C) :
    G.loops + (G.killListLoopWeight ω cs).card = (G.killList cs).loops := by
  rw [killList_loops, killListLoopWeight, card_skipListLoopWeight]

/-- The removal of crossings commutes with homomorphisms of the weights. -/
theorem killListWeight_map (φ : A →+ B) (G : GaussCode C) (ω : C × Bool → A) (cs : List C) :
    (G.killListWeight (fun x => φ (ω x)) cs = fun q => φ (G.killListWeight ω cs q)) ∧
      G.killListLoopWeight (fun x => φ (ω x)) cs = (G.killListLoopWeight ω cs).map φ :=
  ⟨skipListWeight_map φ _ _ _, skipListLoopWeight_map φ _ _ _⟩

/-- A map of crossings that respects the successors respects the removal of crossings, with the
weights. -/
theorem killList_comp {G₀ : GaussCode C₀} {G : GaussCode C} {f : C₀ → C}
    (hf : Function.Injective f)
    (hn : ∀ q, G.nxt (f q.1, q.2) = (f (G₀.nxt q).1, (G₀.nxt q).2)) (ω : C × Bool → A)
    (cs : List C₀) :
    (∀ q, (G.killList (cs.map f)).nxt (f q.1, q.2) =
      (f ((G₀.killList cs).nxt q).1, ((G₀.killList cs).nxt q).2)) ∧
    (∀ q, G.killListWeight ω (cs.map f) (f q.1, q.2) =
      G₀.killListWeight (fun r => ω (f r.1, r.2)) cs q) ∧
    G.killListLoopWeight ω (cs.map f) =
      G₀.killListLoopWeight (fun r => ω (f r.1, r.2)) cs := by
  have hg : Function.Injective fun q : C₀ × Bool => (f q.1, q.2) := fun q q' h =>
    Prod.ext (hf (congrArg Prod.fst h :)) (congrArg Prod.snd h :)
  have he : passagesOf (cs.map f) = (passagesOf cs).map fun q => (f q.1, q.2) := by
    simp [passagesOf, List.flatMap_map, List.map_flatMap]
  obtain ⟨h1, h2, h3⟩ := skipListWeight_comp (σ₀ := G₀.nxt) (σ := G.nxt) hg hn ω (passagesOf cs)
  unfold killListWeight killListLoopWeight
  rw [he]
  refine ⟨fun q => ?_, h2, h3⟩
  rw [killList_nxt, killList_nxt, he]
  exact h1 q

end GaussCode

end Reidemeister
