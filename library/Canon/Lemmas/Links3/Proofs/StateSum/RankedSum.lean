import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.RankedStateSum

/-!
# The state sum of a triangulation with ordered vertices

The proof that the state sum of modified 6j-symbols does not depend on the triangulation orders the
vertices and writes the sum with scalar symbols. An order of the vertices directs every edge from
its higher end to its lower one. With these directions the states of the proof are the official
states, and its sum is the official state sum, whatever directions are chosen for the latter.

## Main definitions

* `Published3.Links.RankedSum.direction`: the directions of the edges given by an order.

## Main results

* `Published3.Links.RankedSum.mem_states_iff_mem_rankedStates`: the states agree.
* `Published3.Links.RankedSum.stateSum_eq_rankedSum`: the state sums agree.
-/

noncomputable section

open CategoryTheory MonoidalCategory TuraevViro SpineCalculus
open scoped Manifold Classical

universe w₁ w v u

namespace Published3.Links.RankedSum

variable {M : Type} [TopologicalSpace M] {L : Set M} (H : HTriangulation M L)
  (rk : cornerSet H ↪ ℕ)

/-- The directions of the edges from the vertex of higher rank to that of lower rank. -/
def direction : H.EdgeDirection where
  forward t a b := decide (rk (cornerVertex H t b) < rk (cornerVertex H t a))
  forward_self t a := by simp
  forward_swap t a b h := by
    have hne : rk (cornerVertex H t a) ≠ rk (cornerVertex H t b) := fun e =>
      h (cornerPoint_injective H.quasiRegular t (congrArg Subtype.val (rk.injective e)))
    rw [← decide_not, decide_eq_decide, not_lt]
    exact ⟨le_of_lt, fun h => h.lt_of_ne hne⟩
  forward_perm f a b ha hb := by
    have key : ∀ c, c ≠ (H.tri.side (f, false)).2 →
        cornerVertex H (H.tri.side (f, true)).1 (H.tri.perm f c) =
          cornerVertex H (H.tri.side (f, false)).1 c := fun c hc =>
      Subtype.ext (cornerPoint_perm H.quasiRegular f hc)
    rw [key a ha, key b hb]

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
  {o : Manifold.Orientation (𝓡 3) M} {π : H.tri.Tet → Equiv.Perm (Fin 4)}
  (hπ : H.tri.IsPositiveNumbering o π)

/-- The edges run from their ends of higher rank. -/
theorem tailVertex_direction (e : H.tri.Edge) :
    tailVertex H (direction H rk) e = (toTetComplex H hπ).topEnd rk e := by
  obtain ⟨t, a, b, hab, hf, he⟩ := exists_forward H (direction H rk) e
  rw [HTriangulation.edgeBetween, ← edgeOf_eq hab] at he
  subst he
  have h := forward_eq_decide H (direction H rk) (t := t) hab
  rw [hf, eq_comm, decide_eq_true_eq] at h
  rw [← h]
  exact ((toTetComplex H hπ).topEnd_eq rk
    ((vertexEnds_edgeOf H hab).trans Sym2.eq_swap) (of_decide_eq_true hf).le).symm

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {G : Type w₁} [AddCommGroup G]
  {𝒞 : G → ObjectProperty C} {X : Set G} {d b : C → k}
  (hC : RelativeModular.IsAmbidextrousSpherical k 𝒞 X d)
  (hb : RelativeModular.IsStateSumWeight k 𝒞 X b)

/-- **The states.** The states of the proof for an order of the vertices are the official states
for the directions of the edges from the higher vertex to the lower one. -/
theorem mem_states_iff_mem_rankedStates {Φ : H.Colouring G} (hΦ : Φ.IsAdmissible X)
    (A : RelativeModular.RepresentativeSystem k 𝒞 X) (c : H.tri.Edge → C) :
    c ∈ H.states Φ (direction H rk) A ↔
      c ∈ (toTetComplex H hπ).rankedStates rk (symbolSystem hC hb A) (toColouring H Φ hπ) := by
  rw [mem_states_iff H (direction H rk) hπ A hΦ c, TetComplex.rankedStates, Fintype.mem_piFinset]
  simp only [tailVertex_direction H rk hπ]
  rfl

/-- **The state sum.** The scalar state sum of the proof is the official state sum, for every order
of the vertices, all directions of the edges, representatives and dual bases. -/
theorem stateSum_eq_rankedSum {Φ : H.Colouring G} (hΦ : Φ.IsAdmissible X) (ε : H.EdgeDirection)
    (A A' : RelativeModular.RepresentativeSystem k 𝒞 X)
    (B : ∀ c ∈ H.states Φ ε A, H.FaceBases k 𝒞 X d c ε π) :
    H.stateSum o d b Φ hΦ ε π hπ A B hC.1 hb =
      (toTetComplex H hπ).rankedSum rk (symbolSystem hC hb A') (toColouring H Φ hπ) :=
  SpineCalculus.stateSum_eq_rankedSum hC hb H Φ hΦ ε hπ A A' B rk

end Published3.Links.RankedSum
