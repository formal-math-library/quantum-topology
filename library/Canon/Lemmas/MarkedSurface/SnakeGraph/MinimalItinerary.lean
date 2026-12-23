/-
Itineraries of an arc with the fewest crossings.
-/
import Canon.Lemmas.MarkedSurface.ArcCurve.EndMoves
import Canon.Lemmas.MarkedSurface.ArcCurve.FromCurve
import Canon.Lemmas.MarkedSurface.TaggedArc.Homeomorph
import Canon.Lemmas.MarkedSurface.TaggedArc.Straighten

/-!
# Itineraries with the fewest crossings

Every arc has a representative which is the curve of an itinerary.  Among these one has the
fewest crossings; none of its pieces returns to the side it came from, and it has no crossing
only if the arc is the edge under its one piece.

## Main results

* `MarkedSurface.Arc.exists_itinerary`: the representative.
* `MarkedSurface.Itinerary.not_returns_of_minimal`: no piece of a shortest itinerary returns.
* `MarkedSurface.Itinerary.exists_edge_of_n_eq_zero`: an itinerary without crossings.
-/

open Set Metric Topology Surface Surface.TriangleDisc
open scoped Manifold unitInterval

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) 1 S] {M : Finset S}

variable {m : ℕ} {κ : Type*}
  {T₀ : Surface.IdealTriangulation {x : S // x ∉ (↑M : Set S)} (Fin m) κ}

/-- **Every arc is represented by the curve of an itinerary.** -/
theorem Arc.exists_itinerary [Finite κ] (γ : Arc (𝓡∂ 2) M) :
    ∃ Q : Itinerary T₀, γ.IsRepresentative Q.carrier := by
  obtain ⟨⟨X, hX⟩, rfl⟩ := Quot.exists_rep γ
  have hrep : Arc.IsRepresentative (Arc.mk X hX) X := ⟨hX, rfl⟩
  obtain ⟨g, hg, hr, h0, h1, hinj, hint⟩ := hX.1
  rcases exists_itinerary_or_isFaceLoop (T := T₀) M.finite_toSet hg h0 h1 hinj hint with
    ⟨Q, hQ⟩ | ⟨C, hC, hXC⟩
  · exact ⟨Q, hrep.of_ambientIsotopic (hr ▸ hQ)⟩
  · exact absurd (hC.cutsOutUnpuncturedPolygon.of_ambientIsotopic
      (exists_isotopy_symm (hr ▸ hXC))) hX.2

namespace Itinerary

/-- An itinerary of an arc with a returning piece has more crossings than some other. -/
theorem exists_lt_of_returns {γ : Arc (𝓡∂ 2) M} {P : Itinerary T₀}
    (hP : γ.IsRepresentative P.carrier) (hn : P.n ≠ 0) {j : ℕ} (hj : j ≤ P.n)
    (hret : P.Returns j) : ∃ Q : Itinerary T₀, γ.IsRepresentative Q.carrier ∧ Q.n < P.n := by
  classical
  have hM : (↑M : Set S).Finite := M.finite_toSet
  obtain ⟨Q, hQn, -, hQs, hQe, hst, hPQ⟩ := P.exists_isStraight hM
  have hQ := hP.of_ambientIsotopic hPQ
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image
    ((Finset.range (Q.n + 1)).filter Q.Returns) Q.width
    ⟨j, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega),
      by simpa [Itinerary.Returns, hQs, hQe] using hret⟩⟩
  obtain ⟨hi, hr⟩ := Finset.mem_filter.1 hi
  rw [Finset.mem_range] at hi
  have hmin' : ∀ j ≤ Q.n, Q.Returns j → Q.width i ≤ Q.width j := fun j hj h =>
    hmin j (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), h⟩)
  have hlt : ∀ R : Itinerary T₀, R.n < Q.n → AmbientIsotopic (↑M) Q.carrier R.carrier →
      ∃ R : Itinerary T₀, γ.IsRepresentative R.carrier ∧ R.n < P.n := fun R h h' =>
    ⟨R, hQ.of_ambientIsotopic h', hQn ▸ h⟩
  have hno : ∀ {Y : Set S}, AmbientIsotopic (↑M) Q.carrier Y →
      ¬ CutsOutUnpuncturedPolygon (𝓡∂ 2) M Y := fun h =>
    (hQ.of_ambientIsotopic h).1.2
  rcases eq_or_ne i 0 with rfl | hi0
  · rcases Q.exists_lt_or_isMonogon_of_first hM hst (by omega) hr hmin' with ⟨R, hR, hQR⟩ | h
    · exact hlt R hR hQR
    · exact absurd (Q.cutsOutUnpuncturedPolygon_of_isMonogon hst h)
        (hno (exists_isotopy_refl _ _))
  rcases eq_or_ne i Q.n with rfl | hin
  · have h0 : Q.reverse.Returns 0 := (Q.returns_reverse_iff 0).2 (by rwa [Nat.sub_zero])
    have hmr : ∀ j ≤ Q.reverse.n, Q.reverse.Returns j →
        Q.reverse.width 0 ≤ Q.reverse.width j := fun j hj h => by
      rw [width_reverse, width_reverse, Nat.sub_zero]
      exact hmin' _ (Nat.sub_le _ _) ((Q.returns_reverse_iff j).1 h)
    rcases Q.reverse.exists_lt_or_isMonogon_of_first hM (isStraight_reverse hst)
        (show 1 ≤ Q.n by omega) h0 hmr with ⟨R, hR, hQR⟩ | h
    · exact hlt R hR (Q.carrier_reverse ▸ hQR)
    · exact absurd (Q.reverse.cutsOutUnpuncturedPolygon_of_isMonogon (isStraight_reverse hst) h)
        (hno (Q.carrier_reverse.symm ▸ exists_isotopy_refl _ _))
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0
  rcases Q.exists_lt_or_isFaceLoop_of_middle hM hst (by omega : a + 2 ≤ Q.n) hr hmin' with
    ⟨R, hR, hQR⟩ | ⟨C, hC, hQC⟩
  · exact hlt R hR hQR
  · exact absurd hC.cutsOutUnpuncturedPolygon (hno hQC)

/-- **No piece of a shortest itinerary of an arc returns.** -/
theorem not_returns_of_minimal {γ : Arc (𝓡∂ 2) M} {P : Itinerary T₀}
    (hP : γ.IsRepresentative P.carrier)
    (hmin : ∀ Q : Itinerary T₀, γ.IsRepresentative Q.carrier → P.n ≤ Q.n) (hn : P.n ≠ 0) {j : ℕ}
    (hj : j ≤ P.n) : ¬ P.Returns j := fun h => by
  obtain ⟨Q, hQ, hlt⟩ := exists_lt_of_returns hP hn hj h
  exact hlt.not_ge (hmin Q hQ)

/-- **An itinerary without crossings of an arc runs along an interior edge**, which represents the
arc. -/
theorem exists_edge_of_n_eq_zero {γ : Arc (𝓡∂ 2) M} {P : Itinerary T₀}
    (hP : γ.IsRepresentative P.carrier) (hn : P.n = 0) :
    ∃ e, ¬ T₀.IsBoundaryEdge e ∧
      γ.IsRepresentative (closure (Subtype.val '' T₀.edgeSet e)) := by
  have hM : (↑M : Set S).Finite := M.finite_toSet
  obtain ⟨Q, hQn, -, -, -, hst, hPQ⟩ := P.exists_isStraight hM
  have hQ := hP.of_ambientIsotopic hPQ
  rw [hn] at hQn
  obtain ⟨iₛ, hs⟩ := Q.start_mem
  obtain ⟨iₑ, he⟩ := Q.finish_mem
  rw [hQn] at he
  have hne : iₛ ≠ iₑ := fun e => (Q.isArc 0 (Nat.zero_le _)).ne (by rw [← hs, ← he, e])
  obtain ⟨k, hk⟩ : ∃ k : Fin 3, iₛ = k ∧ iₑ = k + 1 ∨ iₛ = k + 1 ∧ iₑ = k := by
    fin_cases iₛ <;> fin_cases iₑ <;> first | exact absurd rfl hne | decide
  have hends : Q.start 0 = corner k ∧ Q.finish 0 = corner (k + 1) ∨
      Q.start 0 = corner (k + 1) ∧ Q.finish 0 = corner k := by
    rw [← hs, ← he]
    rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  by_cases hb : T₀.IsBoundaryEdge (T₀.side (Q.face 0) k)
  · exact absurd (Q.cutsOutUnpuncturedPolygon_of_isBoundaryEdge hst hQn hends hb) hQ.1.2
  · exact ⟨_, hb,
      hQ.of_ambientIsotopic (Q.ambientIsotopic_closure_edgeSet_of_n_eq_zero hM hst hQn hends hb)⟩

end Itinerary

end MarkedSurface
