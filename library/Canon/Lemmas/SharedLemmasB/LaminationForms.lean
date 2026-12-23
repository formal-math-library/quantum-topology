/-
Integer laminations as families of smooth diagrams and as weighted sets of points.
-/
import Canon.Lemmas.SharedLemmasB.CrossinglessIsotopy
import Canon.Lemmas.SharedLemmasB.IrreducibleSupport
import Canon.MarkedSurface.Lamination

/-!
# The two forms of an integer lamination

The library has integer laminations twice. An `IntegerLamination` is a finite set of pairs of a
positive integer and a connected irreducible diagram, a parametrised smooth curve;
`MarkedSurface.IsIntegerLamination` speaks of a finitely supported function from sets of points to
`ℕ`. A finite set of pairs is an integer lamination exactly when the sum of its weighted sets of
points is.

## Main statements

* `SharedLemmasB.exists_integerLamination_iff`: the comparison.
-/

open Set MarkedSurface CurveDiagram
open scoped Manifold ContDiff

namespace SharedLemmasB

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)] {P : Finset S}

/-- The curves of a sum of weighted diagrams are the sets of points of the diagrams. -/
theorem mem_support_sum_single {Q : Finset (ℕ+ × CurveDiagram (𝓡∂ 2) S P)} {C : Set S} :
    C ∈ (∑ p ∈ Q, Finsupp.single p.2.support (p.1 : ℕ)).support ↔ ∃ p ∈ Q, p.2.support = C := by
  classical
  simp [Finsupp.finsetSum_apply, Finsupp.single_apply]

variable [T2Space S]

/-- The unmarked points of a connected diagram without crossings are connected. -/
theorem isConnected_support_diff {D : CurveDiagram (𝓡∂ 2) S P} (h : D.cross = ∅)
    (hD : D.Connected) : IsConnected (D.support \ P) := by
  obtain ⟨c, hc⟩ := Fintype.card_eq_one_iff.1 (show Fintype.card (Fin D.nA ⊕ Fin D.nL) = 1 by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    exact hD)
  have hs : D.support = D.path c '' dom c := by
    refine Subset.antisymm (iUnion_subset fun d => ?_)
      (subset_iUnion (fun c => D.path c '' dom c) c)
    rw [hc d]
  obtain ⟨s, hs'⟩ := nonempty_openDom c
  have heq := connectedComponentIn_support h hs'
  rw [image_openDom, ← hs] at heq
  rw [← heq]
  refine ⟨⟨D.path c s, ?_⟩, isPreconnected_connectedComponentIn⟩
  rw [heq, hs, ← image_openDom]
  exact mem_image_of_mem _ hs'

/-- **The two forms of an integer lamination agree.** -/
theorem exists_integerLamination_iff [SecondCountableTopology S] [IsManifold (𝓡∂ 2) ∞ S]
    {Q : Finset (ℕ+ × CurveDiagram (𝓡∂ 2) S P)} :
    (∃ L : IntegerLamination (𝓡∂ 2) S P, L.pairs = Q) ↔
      (∀ p ∈ Q, p.2.Connected) ∧
        InjOn (fun p => p.2.support) (Q : Set (ℕ+ × CurveDiagram (𝓡∂ 2) S P)) ∧
        IsIntegerLamination ↑P (∑ p ∈ Q, Finsupp.single p.2.support (p.1 : ℕ)) := by
  constructor
  · rintro ⟨L, rfl⟩
    have hcross : ∀ p ∈ L.pairs, p.2.cross = ∅ := fun p hp =>
      (isIrreducible_iff_cross_eq_empty.1 (L.isIrreducible p hp)).1
    have hconn : ∀ p ∈ L.pairs, IsConnected (p.2.support \ P) := fun p hp =>
      isConnected_support_diff (hcross p hp) (L.connected p hp)
    refine ⟨L.connected, fun p hp q hq hpq => ?_, fun C hC => ?_, fun C hC C' hC' hne => ?_⟩
    · by_contra hne
      obtain ⟨x, hx, hxP⟩ := (hconn p hp).nonempty
      exact hxP (L.disjoint hp hq hne ⟨hx, hpq.subset hx⟩)
    · obtain ⟨p, hp, rfl⟩ := mem_support_sum_single.1 hC
      exact ⟨isIrreducible_iff_support.1 (L.isIrreducible p hp), hconn p hp⟩
    · obtain ⟨p, hp, rfl⟩ := mem_support_sum_single.1 hC
      obtain ⟨q, hq, rfl⟩ := mem_support_sum_single.1 hC'
      have hpq : p ≠ q := fun h => hne (h ▸ rfl)
      exact ⟨L.disjoint hp hq hpq, fun h => L.not_ambientIsotopic hp hq hpq
        ((ambientIsotopic_iff_support (hcross p hp)).2 h)⟩
  · rintro ⟨hconn, hinj, hirr, hpair⟩
    have hmem : ∀ p ∈ Q, p.2.support ∈
        (∑ p ∈ Q, Finsupp.single p.2.support (p.1 : ℕ)).support := fun p hp =>
      mem_support_sum_single.2 ⟨p, hp, rfl⟩
    have hQ : ∀ p ∈ Q, p.2.IsIrreducible := fun p hp =>
      isIrreducible_iff_support.2 (hirr _ (hmem p hp)).1
    refine ⟨⟨Q, hconn, hQ, fun p hp q hq hpq => ?_, fun p hp q hq hpq h => ?_⟩, rfl⟩
    · exact (hpair _ (hmem p hp) _ (hmem q hq) (hinj.ne hp hq hpq)).1
    · exact (hpair _ (hmem p hp) _ (hmem q hq) (hinj.ne hp hq hpq)).2
        ((ambientIsotopic_iff_support (isIrreducible_iff_cross_eq_empty.1 (hQ p hp)).1).1 h)

end SharedLemmasB
