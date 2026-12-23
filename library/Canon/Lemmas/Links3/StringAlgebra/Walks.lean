import Canon.Published3.FaceModel.Basic
import Canon.Published3.StringAlgebra.Basic

/-!
# String algebras of simple graphs

The graph with the vertices `V` in which the neighbours of `v` are the `w` with `adj v w` is turned
into a quiver with one arrow for every pair of neighbours.  The paths of this quiver are the walks
of the graph, given by their sequences of vertices, and the embedding of string algebras keeps an
entry of a matrix when both walks are prolonged by the same vertex.

* `Published3.StringAlgebra.GraphVertex adj`: the vertices as a quiver.
* `Published3.StringAlgebra.pathWalk`: paths and walks.
* `Published3.StringAlgebra.embed_walk`: the entries of the embedding.
-/

namespace Published3.StringAlgebra

open FaceModel

section Quiver

variable {V : Type*} [Quiver V] [Finite V] [∀ a b : V, Finite (a ⟶ b)] {a : V} {n : ℕ}

open Classical in
/-- The entry of the embedding at two paths with the same last edge is that of the given element at
the paths before it. -/
theorem embed_same (x : StringAlgebra a n) {c : V} (e : Σ b : V, b ⟶ c) (p q : StepPath a n e.1) :
    StringAlgebra.embed a n x c ((lastStep a n c).symm ⟨e, p⟩) ((lastStep a n c).symm ⟨e, q⟩) =
      x e.1 p q :=
  Matrix.blockDiagonal'_apply_eq (fun e : Σ b : V, b ⟶ c => x e.1) e p q

open Classical in
/-- The entries of the embedding at two paths with different last edges are zero. -/
theorem embed_of_ne (x : StringAlgebra a n) {c : V} {e f : Σ b : V, b ⟶ c} (h : e ≠ f)
    (p : StepPath a n e.1) (q : StepPath a n f.1) :
    StringAlgebra.embed a n x c ((lastStep a n c).symm ⟨e, p⟩) ((lastStep a n c).symm ⟨f, q⟩) = 0 :=
  Matrix.blockDiagonal'_apply_ne (fun e : Σ b : V, b ⟶ c => x e.1) p q h

end Quiver

variable {V : Type*}

/-- The vertices of the graph given by the relation `adj`, with one arrow for every pair of
neighbours. -/
structure GraphVertex (adj : V → V → Prop) where
  /-- The vertex. -/
  val : V

variable {adj : V → V → Prop}

instance : Quiver (GraphVertex adj) := ⟨fun a b => PLift (adj a.val b.val)⟩

instance [Finite V] : Finite (GraphVertex adj) :=
  Finite.of_injective GraphVertex.val fun ⟨_⟩ ⟨_⟩ h => congrArg _ h

instance (a b : GraphVertex adj) : Finite (a ⟶ b) :=
  inferInstanceAs (Finite (PLift (adj a.val b.val)))

/-- The walk without its last step. -/
def initWalk {n : ℕ} {a c : V} (p : Walk adj (n + 1) a c) :
    Walk adj n a (p.1 (Fin.last n).castSucc) :=
  ⟨fun j => p.1 j.castSucc, p.2.1, rfl, fun j => p.2.2.2 j.castSucc⟩

/-- The walk `p` with one more step to the vertex `c`. -/
def snocWalk {n : ℕ} {a b : V} (p : Walk adj n a b) {c : V} (h : adj b c) :
    Walk adj (n + 1) a c :=
  ⟨Fin.snoc (α := fun _ => V) p.1 c, (Fin.snoc_castSucc (α := fun _ => V) c p.1 0).trans p.2.1,
    Fin.snoc_last (α := fun _ => V) c p.1, fun j => by
    induction j using Fin.lastCases with
    | last =>
      rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc, p.2.2.1]
      exact h
    | cast j =>
      rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]
      exact p.2.2.2 j⟩

/-- A walk is determined by its sequence of vertices, whatever its last vertex is. -/
theorem sigma_walk_injective {n : ℕ} {a c : V} : Function.Injective
    fun q : Σ b : {b // adj b c}, Walk adj n a b => q.2.1 := by
  rintro ⟨⟨b, hb⟩, p, ha, hp, h⟩ ⟨⟨b', hb'⟩, p', ha', hp', h'⟩ (e : p = p')
  subst e
  obtain rfl : b = b' := hp.symm.trans hp'
  rfl

/-- A walk of `n + 1` steps is its last edge together with the walk of `n` steps before it. -/
def lastStepWalk (n : ℕ) (a : V) (c : V) :
    Walk adj (n + 1) a c ≃ Σ b : {b // adj b c}, Walk adj n a b where
  toFun p := ⟨⟨p.1 (Fin.last n).castSucc, by
    have h := p.2.2.2 (Fin.last n)
    rwa [Fin.succ_last, p.2.2.1] at h⟩, initWalk p⟩
  invFun q := snocWalk q.2 q.1.2
  left_inv p := Subtype.ext (funext fun j => by
    induction j using Fin.lastCases with
    | last => exact (Fin.snoc_last (α := fun _ => V) _ _).trans p.2.2.1.symm
    | cast j => exact Fin.snoc_castSucc (α := fun _ => V) _ _ _)
  right_inv q := sigma_walk_injective (funext fun j => Fin.snoc_castSucc (α := fun _ => V) _ _ _)

/-- The vertices with an arrow to `c` are the vertices of which `c` is a neighbour. -/
def arrowsTo (c : GraphVertex adj) : (Σ b : GraphVertex adj, b ⟶ c) ≃ {b // adj b c.val} where
  toFun e := ⟨e.1.val, e.2.down⟩
  invFun b := ⟨⟨b.1⟩, ⟨b.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The paths of `n` steps in the quiver are the walks of `n` steps on the graph. -/
def pathWalk (a : GraphVertex adj) :
    (n : ℕ) → (b : GraphVertex adj) → StepPath a n b ≃ Walk adj n a.val b.val
  | 0, b =>
    { toFun p := ⟨fun _ => a.val, rfl, congrArg GraphVertex.val (p.1.eq_of_length_zero p.2),
        fun j => j.elim0⟩
      invFun p := ⟨(congrArg (Quiver.Path a) (show a = b from
        congrArg GraphVertex.mk (p.2.1.symm.trans p.2.2.1))).mp .nil, by
          obtain ⟨a⟩ := a
          obtain ⟨b⟩ := b
          obtain rfl : a = b := p.2.1.symm.trans p.2.2.1
          rfl⟩
      left_inv := by
        rintro ⟨_ | _, h⟩
        · rfl
        · exact absurd h (Nat.succ_ne_zero _)
      right_inv p := Subtype.ext (funext fun j => by
        obtain rfl : j = 0 := Fin.ext (by omega)
        exact p.2.1.symm) }
  | n + 1, c =>
    (lastStep a n c).trans ((Equiv.sigmaCongr (arrowsTo c) fun e => pathWalk a n e.1).trans
      (lastStepWalk n a.val c.val).symm)

/-- The path of a prolonged walk is the prolonged path. -/
theorem pathWalk_symm_snocWalk (a : GraphVertex adj) (n : ℕ) {b c : GraphVertex adj}
    (h : adj b.val c.val) (p : Walk adj n a.val b.val) :
    (pathWalk a (n + 1) c).symm (snocWalk p h) =
      (lastStep a n c).symm ⟨⟨b, ⟨h⟩⟩, (pathWalk a n b).symm p⟩ := by
  rw [Equiv.symm_apply_eq]
  show _ = snocWalk (pathWalk a n b ((pathWalk a n b).symm p)) h
  rw [Equiv.apply_symm_apply]

variable [Finite V]

/-- The entry of the embedding at two walks with the same last edge is that of the given element at
the walks before it. -/
theorem embed_walk (a : GraphVertex adj) (n : ℕ) (x : StringAlgebra a n) {b c : GraphVertex adj}
    (h : adj b.val c.val) (p q : Walk adj n a.val b.val) :
    StringAlgebra.embed a n x c ((pathWalk a (n + 1) c).symm (snocWalk p h))
      ((pathWalk a (n + 1) c).symm (snocWalk q h)) =
      x b ((pathWalk a n b).symm p) ((pathWalk a n b).symm q) := by
  rw [pathWalk_symm_snocWalk, pathWalk_symm_snocWalk, embed_same]

/-- The entries of the embedding at two walks with different last edges are zero. -/
theorem embed_walk_of_ne (a : GraphVertex adj) (n : ℕ) (x : StringAlgebra a n)
    {b b' c : GraphVertex adj} (h : adj b.val c.val) (h' : adj b'.val c.val) (hb : b.val ≠ b'.val)
    (p : Walk adj n a.val b.val) (q : Walk adj n a.val b'.val) :
    StringAlgebra.embed a n x c ((pathWalk a (n + 1) c).symm (snocWalk p h))
      ((pathWalk a (n + 1) c).symm (snocWalk q h')) = 0 := by
  rw [pathWalk_symm_snocWalk, pathWalk_symm_snocWalk, embed_of_ne]
  exact fun e => hb (congrArg (fun e : Σ b : GraphVertex adj, b ⟶ c => e.1.val) e)

end Published3.StringAlgebra
