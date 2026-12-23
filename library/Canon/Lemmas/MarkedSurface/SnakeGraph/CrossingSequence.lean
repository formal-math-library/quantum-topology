/-
Crossing sequences of the arcs outside a triangulation.
-/
import Canon.Lemmas.MarkedSurface.SnakeGraph.ItineraryPath
import Canon.Lemmas.MarkedSurface.SnakeGraph.MinimalItinerary
import Canon.Lemmas.MarkedSurface.SnakeGraph.PathItinerary

/-!
# Crossing sequences

An arc outside the triangulation has a crossing sequence, each of its crossing sequences has a
crossing, and none of the pieces of the itinerary of a crossing sequence returns: the arc starts
and ends at the corners opposite the first and the last crossed side.

## Main results

* `MarkedSurface.exists_isCrossingSequence`: the existence.
* `MarkedSurface.CrossingPath.IsCrossingSequence.exists_itinerary`: the itinerary.
-/

open Set Metric Topology Surface Surface.TriangleDisc
open scoped Manifold

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) 1 S]
  {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {ι : Type*}
  {T : ι → Arc (𝓡∂ 2) M} {R : Realisation o T} {γ : Arc (𝓡∂ 2) M}

/-- An itinerary of an arc outside the triangulation has a crossing. -/
theorem Itinerary.n_ne_zero_of_notMem (hγ : γ ∉ range T)
    {Q : Itinerary (M := (↑M : Set S)) R.triangulation} (hQ : γ.IsRepresentative Q.carrier) :
    Q.n ≠ 0 := fun hn => by
  obtain ⟨e, he, hrep⟩ := Itinerary.exists_edge_of_n_eq_zero hQ hn
  obtain ⟨i, rfl⟩ : ∃ i, e = Sum.inl i := by
    rcases e with i | b
    · exact ⟨i, rfl⟩
    · exact absurd ((R.isBoundaryEdge_iff _).2 rfl) he
  obtain ⟨_, h1⟩ := hrep
  obtain ⟨_, h2⟩ := R.isRepresentative i
  exact hγ ⟨i, h2.symm.trans h1⟩

/-- Some itinerary of the arc has the fewest crossings, and it has a path which a representative
runs along. -/
theorem exists_follows_minimal [Finite ι] (hγ : γ ∉ range T) :
    ∃ (d : ℕ) (c : CrossingPath R.triangulation.side d), c.Follows γ ∧
      ∀ Q : Itinerary
          (R.triangulation : Surface.IdealTriangulation {x : S // x ∉ (↑M : Set S)} _ _),
        γ.IsRepresentative Q.carrier → d ≤ Q.n := by
  classical
  obtain ⟨Q₀, hQ₀⟩ := γ.exists_itinerary (T₀ := (R.triangulation :
    Surface.IdealTriangulation {x : S // x ∉ (↑M : Set S)} _ _))
  have hex : ∃ n, ∃ Q : Itinerary (M := (↑M : Set S)) R.triangulation,
      γ.IsRepresentative Q.carrier ∧ Q.n = n := ⟨_, Q₀, hQ₀, rfl⟩
  obtain ⟨Q, hQ, hQn⟩ := Nat.find_spec hex
  have hmin : ∀ Q' : Itinerary (M := (↑M : Set S)) R.triangulation,
      γ.IsRepresentative Q'.carrier → Q.n ≤ Q'.n :=
    fun Q' h => hQn ▸ Nat.find_min' hex ⟨Q', h, rfl⟩
  have hn := Itinerary.n_ne_zero_of_notMem hγ hQ
  obtain ⟨c, hc⟩ := Q.exists_follows hQ hn fun j hj =>
    Itinerary.not_returns_of_minimal hQ hmin hn hj
  exact ⟨Q.n, c, hc, hmin⟩

/-- **An arc outside the triangulation has a crossing sequence.** -/
theorem exists_isCrossingSequence [Finite ι] (hγ : γ ∉ range T) :
    ∃ (d : ℕ) (c : CrossingPath R.triangulation.side d), c.IsCrossingSequence γ := by
  obtain ⟨d, c, hc, hmin⟩ := exists_follows_minimal (R := R) hγ
  refine ⟨d, c, hc, fun d' c' hc' => ?_⟩
  obtain ⟨Q, hQn, hQ, -⟩ := hc'.exists_itinerary
  exact hQn ▸ hmin Q hQ

namespace CrossingPath.IsCrossingSequence

variable {d : ℕ} {c : CrossingPath R.triangulation.side d}

/-- A crossing sequence of an arc outside the triangulation has a crossing. -/
theorem one_le (h : c.IsCrossingSequence γ) (hγ : γ ∉ range T) : 1 ≤ d := by
  obtain ⟨Q, hQn, hQ, -⟩ := h.1.exists_itinerary
  exact hQn ▸ Nat.one_le_iff_ne_zero.2 (Itinerary.n_ne_zero_of_notMem hγ hQ)

/-- **The itinerary of a crossing sequence has no returning piece.** -/
theorem exists_itinerary [Finite ι] (h : c.IsCrossingSequence γ) (hγ : γ ∉ range T) :
    ∃ Q : Itinerary (M := (↑M : Set S)) R.triangulation, Q.n = d ∧
      γ.IsRepresentative Q.carrier ∧ (∀ j ≤ d, ¬ Q.Returns j) ∧
      (∀ (i : ℕ) (hi : i < d + 1), Q.face i = c.face ⟨i, hi⟩) ∧
      ∀ (i : ℕ) (hi : i < d), ∃ u : ℝ, 0 < u ∧ u < 1 ∧
        Q.finish i = sideArc (c.exit ⟨i, hi⟩) u ∧
        Q.start (i + 1) = sideArc (c.entry ⟨i, hi⟩) (1 - u) := by
  obtain ⟨Q, hQn, hQ, hface, hlink⟩ := h.1.exists_itinerary
  obtain ⟨d₀, c₀, hc₀, hmin⟩ := exists_follows_minimal (R := R) hγ
  refine ⟨Q, hQn, hQ, fun j hj => ?_, hface, hlink⟩
  refine Itinerary.not_returns_of_minimal hQ (fun Q' hQ' => ?_)
    (hQn ▸ (Nat.one_le_iff_ne_zero.1 (h.one_le hγ))) (hQn ▸ hj)
  exact hQn ▸ (h.2 d₀ c₀ hc₀).trans (hmin Q' hQ')

end CrossingPath.IsCrossingSequence

end MarkedSurface
