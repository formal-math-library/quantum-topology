import Canon.Lemmas.TopologicalTheories.Subfactor.HalfTurn.TopPart
import Canon.Lemmas.Links3.Proofs.Subfactor.WalkWord
import Canon.Published3.GraphAlgebra.StringProjection

/-!
# The projection of a vertex at a level is a central projection of a string algebra

The walks from the base of a graph are the paths of the quiver of the vertices with the numbers of
steps, `Published3.Links.WalkWord.Step`, along which the partial isometries of a frame are
multiplied.

## Main results

* `Published3.Links.WalkWord.endProj_eq_stringProjection`
-/

open Quiver FarTopology.Subfactor SmallIndexSubfactors LambdaLattice

namespace Published3.Links.WalkWord

variable {G : GradedShape}

/-- A path from the base has as many steps as its last vertex says. -/
theorem length_eq {y : Step G} (γ : Path (⟨G.base, 0⟩ : Step G) y) : γ.length = y.time := by
  induction γ with
  | nil => rfl
  | cons γ e ih => rw [Path.length_cons, ih, e.down.2]

/-- The list of the vertices of a path from the base is a walk. -/
theorem walk_mem_walks {y : Step G} (γ : Path (⟨G.base, 0⟩ : Step G) y) :
    walk γ ∈ walks G y.time y.vertex := by
  obtain ⟨r, hr, hl⟩ := exists_walk_eq rfl γ
  refine mem_walks_iff.2 ⟨head?_walk γ, by rw [hr, List.length_cons, hl], ?_⟩
  clear r hr hl
  induction γ with
  | nil => simp [walk, isWalk]
  | cons γ e ih =>
    obtain ⟨r, hr, -⟩ := exists_walk_eq rfl γ
    rw [hr] at ih
    rw [walk_cons, hr, isWalk, ih, Bool.and_true]
    exact decide_eq_true e.down.1

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  {L : LambdaLattice 𝔄} (F : RowFrame L 0 G)

/-- **The projection of a vertex.** The sum of the units of the walks of length `n` from the base to
a vertex is the minimal central projection of the vertex in the algebra of strings of length `n`. -/
theorem endProj_eq_stringProjection (n : ℕ) (v : G.V) :
    endProj F n v = stringProjection (fun {a b : Step G} _ => F.hop a.vertex b.vertex a.time)
      ⟨G.base, 0⟩ ⟨v, n⟩ n := by
  let f : {γ : Path (⟨G.base, 0⟩ : Step G) ⟨v, n⟩ // γ.length = n} → {p // p ∈ walks G n v} :=
    fun γ => ⟨walk γ.1, walk_mem_walks γ.1⟩
  have hf : Function.Bijective f :=
    ⟨fun γ γ' h => Subtype.ext (walk_injective (congrArg Subtype.val h)), fun p => by
      obtain ⟨γ, hγ⟩ := exists_walk_eq_of_mem p.2
      exact ⟨⟨γ, length_eq γ⟩, Subtype.ext hγ⟩⟩
  rw [endProj, ← Finset.sum_coe_sort, ← finsum_eq_sum_of_fintype, stringProjection]
  exact (finsum_eq_of_bijective f hf fun γ => by rw [word_walk F rfl]).symm

end Published3.Links.WalkWord
