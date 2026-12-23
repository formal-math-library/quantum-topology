import Canon.Other.Proofs.Lemmas.Manifold.Torsion.EdgePathField
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CoresTorsion
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.GluedEulerChain
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.Chains

/-!
# The halves at the tails of a cut along circles

The halves of the edges of the circles at the tails form a chain that completes an Euler chain of
a cut spider to the signed arcs of the cells off the circles.

## Main results

* `Canon.EulerSpider.CircleCut.exists_circleCut_arc_mem`
* `Canon.EulerSpider.CircleCut.exists_eulerChain`
-/

noncomputable section

open Metric Set Topology Function
open scoped Manifold Real

namespace Canon.EulerSpider.CircleCut

section

variable {X : Type} [TopologicalSpace X] [CWComplex (univ : Set X)]
  [RelCWComplex.Finite (univ : Set X)] [T2Space X] {x : X} {s : EulerSpider X x} {m : ℕ}
  {δ : Fin m → C(Circle, X)} (C : s.CircleCut δ)

/-- The edge of a circle with a given index. -/
abbrev coreEdge (e : Fin (C.circlePart.rank 1)) : Cell X 1 :=
  C.complex.order 1 ((C.split 1).symm (.inl e))

/-- The halves of the edges of the circles at their tails. -/
abbrev tailHalves : Set X :=
  ⋃ e, range (halfEdge (C.coreEdge e) (-C.direction e))

/-- A cell that lies in none of the circles. -/
abbrev OffCircles (δ : Fin m → C(Circle, X)) (a : Σ n, Cell X n) : Prop :=
  ∀ k, ¬ RelCWComplex.openCell (C := (univ : Set X)) a.1 a.2 ⊆ range (δ k)

/-- A cell in a circle is the tail of an edge of the cut or such an edge. -/
theorem exists_tail_or_coreEdge {a : Σ n, Cell X n} {k : Fin m}
    (ha : RelCWComplex.openCell (C := (univ : Set X)) a.1 a.2 ⊆ range (δ k)) :
    (∃ e, a = ⟨0, C.complex.order 0 ((C.split 0).symm (.inl (C.tail e)))⟩) ∨
      ∃ e, a = ⟨1, C.coreEdge e⟩ := by
  obtain ⟨i, b⟩ := a
  obtain ⟨j, rfl⟩ := (C.complex.order i).surjective b
  obtain ⟨l, hl⟩ := Sum.isLeft_iff.1 ((C.isLeft_split_iff i j).2 ⟨k, ha⟩)
  have hj : j = (C.split i).symm (.inl l) := by rw [← hl, Equiv.symm_apply_apply]
  subst hj
  rcases i with _ | _ | i
  · exact Or.inl ⟨C.tail.symm l, by rw [Equiv.apply_symm_apply]⟩
  · exact Or.inr ⟨l, rfl⟩
  · exact absurd l.isLt (by simp [C.circlePart_rank (i + 2) (by omega)])

omit C in
/-- A spider cut along circles can be chosen with the arcs of the cells off the circles in a
path-connected set that holds the base point and their centres. -/
theorem exists_circleCut_arc_mem [ConnectedSpace X] (hdim : ∀ n, 3 < n → IsEmpty (Cell X n))
    (hδ : ∀ k, Injective (δ k))
    (hdisj : Pairwise fun k l => Disjoint (range (δ k)) (range (δ l)))
    (hsub : ∀ k (a : Σ n, Cell X n),
      (RelCWComplex.openCell (C := (univ : Set X)) a.1 a.2 ∩ range (δ k)).Nonempty →
        RelCWComplex.openCell (C := (univ : Set X)) a.1 a.2 ⊆ range (δ k))
    (s₀ : EulerSpider X x) {U : Set X} (hU : IsPathConnected U) (hx : x ∈ U)
    (hcentre : ∀ a, OffCircles δ a → cellCenter a.1 a.2 ∈ U) :
    ∃ s' : EulerSpider X x, Nonempty (s'.CircleCut δ) ∧ ∀ a, OffCircles δ a →
      ∃ γ : Path x (cellCenter a.1 a.2),
        Path.Homotopic.Quotient.mk γ = s'.arc a ∧ ∀ t, γ t ∈ U := by
  obtain ⟨s₁, h₁⟩ := s₀.exists_arc_mem hU hx
  obtain ⟨s', hagree, hcut⟩ := exists_circleCut hdim δ hδ hdisj hsub s₁
  refine ⟨s', hcut, fun a ha => ?_⟩
  obtain ⟨γ, hγ, hγU⟩ := h₁ a (hcentre a ha)
  exact ⟨γ, hγ.trans (hagree a fun _ => ha).symm, hγU⟩

/-- The signed arcs of the cells off the circles form a chain bounded by their centres, and less
the halves of the edges at the tails it is an Euler chain of the structure of the spider. -/
theorem exists_eulerChain [Fintype (Subtype (OffCircles δ))]
    (q : ∀ a : Subtype (OffCircles δ),
      Path x (cellCenter a.1.1 a.1.2))
    (hq : ∀ a, Path.Homotopic.Quotient.mk (q a) = s.arc a.1) :
    ∑ a : Subtype (OffCircles δ), cellSign a.1 = 0 ∧
    singularBoundary X 0 (∑ a, cellSign a.1 • Hurewicz.chain (Hurewicz.pathSimplex (q a))) =
      ∑ a : Subtype (OffCircles δ), cellSign a.1 •
        Hurewicz.pointChain (cellCenter a.1.1 a.1.2) ∧
    ∃ E₀ : EulerChain X, ∃ t ∈ chainsWithin C.tailHalves 1,
      EulerStructure.mk E₀ = s.eulerStructure ∧ (∀ a, E₀.point a = cellCenter a.1 a.2) ∧
        E₀.chain + t = ∑ a, cellSign a.1 • Hurewicz.chain (Hurewicz.pathSimplex (q a)) := by
  have he : Injective C.coreEdge := fun e e' h =>
    Sum.inl_injective ((C.split 1).symm.injective ((C.complex.order 1).injective h))
  have ht : Injective fun e => C.complex.order 0 ((C.split 0).symm (.inl (C.tail e))) :=
    fun e e' h => C.tail.injective
      (Sum.inl_injective ((C.split 0).symm.injective ((C.complex.order 0).injective h)))
  have hp : ∀ a : Σ n, Cell X n,
      ¬ OffCircles δ a ↔
        ∃ e, a = ⟨0, C.complex.order 0 ((C.split 0).symm (.inl (C.tail e)))⟩ ∨
          a = ⟨1, C.coreEdge e⟩ := fun a => by
    rw [not_forall_not, exists_or]
    refine ⟨fun ⟨k, hk⟩ => C.exists_tail_or_coreEdge hk, ?_⟩
    rintro (⟨e, rfl⟩ | ⟨e, rfl⟩) <;> exact (C.isLeft_split_iff _ _).1 (by simp)
  obtain ⟨hξ, E₀, hmk, hpt, hchain⟩ := s.exists_eulerChain_of_isGlued he ht
    (fun e => -C.direction e) C.isGlued_tail hp q hq
  exact ⟨s.sum_cellSign_eq_zero_of_tails he ht hp, hξ, E₀, _, sum_mem fun e _ =>
    toChain_mem_chainsOf (by
      rintro _ ⟨z, rfl⟩
      exact mem_iUnion.2 ⟨e, _, rfl⟩), hmk, hpt, hchain⟩

end

section

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) 1 M] [Nonempty M] [T2Space M] [CWComplex (univ : Set M)]
  [RelCWComplex.Finite (univ : Set M)] {T : SmoothTriangulation n M} {x : M}
  {s : EulerSpider M x} {m : ℕ} {δ : Fin m → C(Circle, M)} (C : s.CircleCut δ)

end

end Canon.EulerSpider.CircleCut

end
