import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Words as closed paths in a graph

A word in the letters `α × Bool` is read as a polygon whose sides are glued along equal names.
A map `φ : α × Bool → V` places the head of the edge `a` at `φ (a, true)` and its tail at
`φ (a, false)`. The words have one vertex when every such map for which all of them are closed
paths is constant.

## Main definitions

* `Canon.SurfaceWord.IsWalk`: the word is a path between two vertices.
* `Canon.SurfaceWord.IsClosedWalk`: the word is a closed path.
* `Canon.SurfaceWord.OneVertex`: a family of words has a single vertex.
* `Canon.SurfaceWord.letterCount`: the number of times that a generator occurs in a family of words.
-/

namespace Canon.SurfaceWord

open FreeGroup

variable {α β ι V : Type*}

/-- The word `L` is a path from `p` to `q` when the letter `l` runs from `φ (l.1, !l.2)` to
`φ l`. -/
def IsWalk (φ : α × Bool → V) : V → List (α × Bool) → V → Prop
  | p, [], q => p = q
  | p, l :: L, q => φ (l.1, !l.2) = p ∧ IsWalk φ (φ l) L q

/-- The word `L` is a closed path for `φ`. -/
def IsClosedWalk (φ : α × Bool → V) (L : List (α × Bool)) : Prop :=
  ∃ p, IsWalk φ p L p

/-- A family of words has one vertex when the constant maps are the only ones for which all the
words are closed paths. -/
def OneVertex (w : ι → List (α × Bool)) : Prop :=
  ∀ φ : α × Bool → Bool, (∀ i, IsClosedWalk φ (w i)) → ∀ x y, φ x = φ y

/-- The number of occurrences, with either exponent, of the generator `a` in the words indexed by
`S`. -/
def letterCount [DecidableEq α] (w : ι → List (α × Bool)) (S : Finset ι) (a : α) : ℕ :=
  ∑ i ∈ S, (w i).countP fun l => l.1 = a

variable {φ ψ : α × Bool → V} {p q r : V} {L K : List (α × Bool)}

/-- The empty word is a path only from a vertex to itself. -/
@[simp]
theorem isWalk_nil : IsWalk φ p [] q ↔ p = q := Iff.rfl

/-- A path begins at the tail of its first letter. -/
@[simp]
theorem isWalk_cons {l : α × Bool} :
    IsWalk φ p (l :: L) q ↔ φ (l.1, !l.2) = p ∧ IsWalk φ (φ l) L q := Iff.rfl

/-- A concatenation is a path exactly when its two parts meet at some vertex. -/
theorem isWalk_append : IsWalk φ p (L ++ K) q ↔ ∃ r, IsWalk φ p L r ∧ IsWalk φ r K q := by
  induction L generalizing p with
  | nil => simp
  | cons l L ih =>
    simp only [List.cons_append, isWalk_cons, ih]
    grind

/-- Two paths that meet compose. -/
theorem IsWalk.append (h₁ : IsWalk φ p L r) (h₂ : IsWalk φ r K q) : IsWalk φ p (L ++ K) q :=
  isWalk_append.2 ⟨r, h₁, h₂⟩

/-- A path read backwards is a path. -/
theorem IsWalk.invRev (h : IsWalk φ p L q) : IsWalk φ q (invRev L) p := by
  induction L generalizing p with
  | nil => simpa [FreeGroup.invRev] using h.symm
  | cons l L ih =>
    rw [invRev_cons]
    refine (ih h.2).append ?_
    simp only [FreeGroup.invRev, List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil,
      List.nil_append, isWalk_cons, Bool.not_not, isWalk_nil]
    simpa using h.1

/-- Reading backwards exchanges the two ends of a path. -/
theorem isWalk_invRev : IsWalk φ p (FreeGroup.invRev L) q ↔ IsWalk φ q L p :=
  ⟨fun h => by simpa [invRev_invRev] using h.invRev, IsWalk.invRev⟩

/-- Being a path depends only on the ends of the letters that occur. -/
theorem isWalk_congr (h : ∀ l ∈ L, ∀ b, φ (l.1, b) = ψ (l.1, b)) :
    IsWalk φ p L q ↔ IsWalk ψ p L q := by
  induction L generalizing p with
  | nil => simp
  | cons l L ih =>
    have hl := h l List.mem_cons_self
    rw [isWalk_cons, isWalk_cons, ih fun m hm => h m (List.mem_cons_of_mem _ hm), hl (!l.2),
      hl l.2]

/-- Renaming generators pulls the vertex map back. -/
theorem isWalk_map {φ : β × Bool → V} (f : α → β) :
    IsWalk φ p (L.map fun l => (f l.1, l.2)) q ↔ IsWalk (fun l => φ (f l.1, l.2)) p L q := by
  induction L generalizing p with
  | nil => simp
  | cons l L ih => simp [ih]

/-- A word all of whose ends lie at one vertex is a loop there. -/
theorem isWalk_of_forall_eq (h : ∀ l ∈ L, ∀ b, φ (l.1, b) = p) : IsWalk φ p L p := by
  induction L with
  | nil => simp
  | cons l L ih =>
    have hl := h l List.mem_cons_self
    exact ⟨hl _, (hl l.2).symm ▸ ih fun m hm => h m (List.mem_cons_of_mem _ hm)⟩

/-- Being closed depends only on the ends of the letters that occur. -/
theorem isClosedWalk_congr (h : ∀ l ∈ L, ∀ b, φ (l.1, b) = ψ (l.1, b)) :
    IsClosedWalk φ L ↔ IsClosedWalk ψ L := by
  simp only [IsClosedWalk, isWalk_congr h]

/-- Renaming generators pulls the vertex map back along closed paths. -/
theorem isClosedWalk_map {φ : β × Bool → V} (f : α → β) :
    IsClosedWalk φ (L.map fun l => (f l.1, l.2)) ↔
      IsClosedWalk (fun l => φ (f l.1, l.2)) L := by
  simp only [IsClosedWalk, isWalk_map]

/-- A word that avoids a generator is the renaming of a word in the remaining generators. -/
theorem exists_map_val_eq {L : List (α × Bool)} {a : α} (h : ∀ l ∈ L, l.1 ≠ a) :
    ∃ L' : List ({x : α // x ≠ a} × Bool), L'.map (fun l => ((l.1 : α), l.2)) = L := by
  refine ⟨L.attach.map fun l => (⟨l.1.1, h l.1 l.2⟩, l.1.2), ?_⟩
  rw [List.map_map]
  exact List.attach_map_subtype_val L

end Canon.SurfaceWord
