/-
The class of the bracelet of an integer lamination.
-/
import Canon.Lemmas.SharedLemmasB.LaminationForms
import Canon.Lemmas.FurtherNotions.Bracelet.LoopHolonomy
import Canon.Lemmas.FurtherNotions.Bracelet.Reversed
import Canon.Lemmas.FurtherNotions.Proofs.TautBracelet
import Canon.FurtherNotions.Agreement.TautBracelet

/-!
# The class of a bracelet

The bracelets of `MarkedSurface.bracelet` are those of the source: the class of a taut loop whose
holonomy is the `k`-th power of that of a simple loop `L` is the Chebyshev polynomial `T_k` of the
class of `L`.

* `Links5.mk_eq_bracelet_of_isTautBracelet`: the class of one bracelet.
* `Links5.eq_bracelet_of_isLaminationBracelet`: the class of the bracelet of a lamination.
-/

open Set MarkedSurface FurtherNotions FurtherNotions.Bracelet
open scoped Manifold ContDiff

namespace Links5

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)] {P : Finset S}

/-- The bracelet of a lamination is the product of the bracelets of its curves. -/
theorem bracelet_sum_single {Q : Finset (ℕ+ × CurveDiagram (𝓡∂ 2) S P)}
    (hQ : InjOn (fun p => p.2.support) (Q : Set (ℕ+ × CurveDiagram (𝓡∂ 2) S P))) :
    bracelet (P : Set S) (∑ p ∈ Q, Finsupp.single p.2.support (p.1 : ℕ)) =
      ∏ p ∈ Q, bracelet (P : Set S) (Finsupp.single p.2.support (p.1 : ℕ)) := by
  classical
  induction Q using Finset.induction_on with
  | empty => simp [bracelet]
  | insert p Q hp ih =>
    rw [Finset.sum_insert hp, Finset.prod_insert hp, ← ih (hQ.mono (by simp))]
    refine Finsupp.prod_add_index_of_disjoint (Finset.disjoint_left.2 fun C hC hC' => ?_) _
    obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hC)
    obtain ⟨q, hq, h⟩ := SharedLemmasB.mem_support_sum_single.1 hC'
    exact hp (hQ (by simp [hq]) (by simp) h ▸ hq)

/-- The bracelet of an arc is the power of its class. -/
theorem bracelet_single_of_isArc {C : CurveDiagram (𝓡∂ 2) S P} (hC : C.IsArc) {a : ℕ} (ha : 0 < a) :
    bracelet (P : Set S) (Finsupp.single C.support a) =
      SkeinAlgebra.mk (P : Set S) C.support ^ a := by
  have h : C.support ∩ (P : Set S) ≠ ∅ := by
    let i : Fin C.nA := ⟨0, by rw [hC.1]; exact one_pos⟩
    exact nonempty_iff_ne_empty.1 ⟨C.path (.inl i) 0,
      mem_iUnion.2 ⟨.inl i, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩, (C.end_mem i).1⟩
  rw [bracelet, Finsupp.prod, Finsupp.support_single _ ha.ne', Finset.prod_singleton,
    Finsupp.single_eq_same, if_neg h]

variable [T2Space S] [SecondCountableTopology S] [IsManifold (𝓡∂ 2) ∞ S]

/-- **The class of a bracelet** of a simple loop is the bracelet in the skein algebra. -/
theorem mk_eq_bracelet_of_isTautBracelet [CompactSpace S] (o : Manifold.Orientation (𝓡∂ 2) S)
    {L D : CurveDiagram (𝓡∂ 2) S P} {k : ℕ} (h : IsTautBracelet L k D) :
    SkeinAlgebra.mk (P : Set S) D.support =
      bracelet (P : Set S) (Finsupp.single L.support k) := by
  obtain ⟨hk, hL, hs, hD, ⟨hT, hT'⟩, i, j, x, δ, ε, h⟩ := h
  have hT : D.IsTaut :=
    ⟨fun D' h => not_lt.1 fun h1 => hT ⟨D', h, h1⟩, fun c hc => hT' ⟨c, hc⟩⟩
  rcases h with h | h
  · exact mk_eq_bracelet_of_isTaut o hD hT hs hk ((isPowerPath_iff hL).2 ⟨i, x, δ, ε, h⟩)
  · obtain ⟨R, hR, hRs, hRL, hRp⟩ := exists_reversed hL hs i
    let i' : Fin R.nL := ⟨0, by rw [hR.2]; exact one_pos⟩
    obtain ⟨δ', hδ⟩ := exists_loopHolonomy_eq_inv (hRp i') δ
    rw [← hRL]
    exact mk_eq_bracelet_of_isTaut o hD hT hRs hk ((isPowerPath_iff hR).2 ⟨i', x, δ', ε, by
      rw [hδ, inv_pow, ← h, inv_inv]⟩)

/-- **The bracelet of an integer lamination** is the product of Chebyshev polynomials in the classes
of its loops and of powers of the classes of its arcs. -/
theorem eq_bracelet_of_isLaminationBracelet [CompactSpace S] (o : Manifold.Orientation (𝓡∂ 2) S)
    {μ : IntegerLamination (𝓡∂ 2) S P} {x : SkeinAlgebra (P : Set S)}
    (h : IsLaminationBracelet μ x) :
    x = bracelet (P : Set S) (∑ p ∈ μ.pairs, Finsupp.single p.2.support (p.1 : ℕ)) := by
  obtain ⟨y, hy, rfl⟩ := h
  rw [bracelet_sum_single (SharedLemmasB.exists_integerLamination_iff.1 ⟨μ, rfl⟩).2.1]
  refine Finset.prod_congr rfl fun p hp => ?_
  obtain ⟨D, hD, h⟩ | ⟨hp, h⟩ := hy p hp
  · exact h.trans (mk_eq_bracelet_of_isTautBracelet o hD)
  · exact h.trans (bracelet_single_of_isArc hp p.1.pos).symm

end Links5
