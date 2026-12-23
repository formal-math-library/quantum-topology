/-
A curve is determined up to isotopy by its pair of cusps, if they are the ends of an edge.
-/
import Canon.Lemmas.MarkedSurface.ArcCurve.EndMoves
import Canon.Lemmas.MarkedSurface.ArcCurve.FromCurve
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.MarkedSurface.TaggedArc.ArcCusps

/-!
# Straightening curves with the cusps of an edge

Let a triangulation of a surface without its marked points lift to an ideal triangulation on a
Farey set, and let `X` be a simple curve between marked points.  The curve is ambient isotopic to
one which crosses the edges finitely often, and that one is reduced to a chord in one face, a
loop in one face or a monogon.  So if the pair of cusps of `X` is an inner edge, `X` is ambient
isotopic to the closed edge; if it is a single cusp or a boundary edge, `X` cuts out an
unpunctured monogon or digon.

## Main results

* `MarkedSurface.CutsOutUnpuncturedPolygon.of_ambientIsotopic`: isotopy invariance.
* `MarkedSurface.ambientIsotopic_closure_edgeSet`: inner edges.
* `MarkedSurface.cutsOutUnpuncturedPolygon_of_hasCuspPair`: single cusps and boundary edges.
-/

open Filter Topology Set Surface Surface.TriangleDisc
open scoped Manifold unitInterval

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {M : Finset S}

/-- An isotopy fixing the marked points carries a curve which cuts out an unpunctured monogon or
digon to such a curve. -/
theorem CutsOutUnpuncturedPolygon.of_ambientIsotopic {C C' : Set S}
    (h : CutsOutUnpuncturedPolygon (𝓡∂ 2) M C) (hC : AmbientIsotopic (↑M) C C') :
    CutsOutUnpuncturedPolygon (𝓡∂ 2) M C' := by
  obtain ⟨e, hec, hinj, hsub, hsup, hv⟩ := h
  obtain ⟨f, -, -, hfix, rfl⟩ := hC
  have hM : ∀ x, f 1 x ∈ M ↔ x ∈ M := fun x =>
    ⟨fun hx => (f 1).injective (hfix 1 _ hx) ▸ hx, fun hx => (hfix 1 x hx).symm ▸ hx⟩
  have hb : ∀ x ∈ (𝓡∂ 2).boundary S, f 1 x ∈ (𝓡∂ 2).boundary S := fun x hx => by
    rw [← TopManifold.boundary_eq_modelBoundary] at hx ⊢
    exact TopManifold.image_boundary (n := 2) (f 1) ▸ mem_image_of_mem _ hx
  refine ⟨f 1 ∘ e, (f 1).continuous.comp hec, fun z w hzw => ?_, ?_, ?_, fun z hz => ?_⟩
  · exact (hinj z w ((f 1).injective hzw)).imp_right fun h => ⟨(hM _).2 h.1, h.2⟩
  · rw [image_comp]
    exact image_mono hsub
  · rw [image_comp]
    rintro _ ⟨x, hx, rfl⟩
    exact (hsup hx).imp (mem_image_of_mem _) (hb x)
  · obtain ⟨h1, h2⟩ := hv z ((hM _).1 hz)
    exact ⟨h1, mem_image_of_mem _ h2⟩

variable [T2Space S] [CompactSpace S] [IsManifold (𝓡∂ 2) 1 S] {G C E ι : Type*}
  [Group G] [CircularOrder C] [MulAction G C] [TopologicalSpace E] [MulAction G E]
  [SimplyConnectedSpace E] {p : E → {x : S // x ∉ (↑M : Set S)}} {cusp : C → Filter E}
  (U : FareySet.IdealTriangulation G p cusp ι) {n : ℕ}
  {T₀ : Surface.IdealTriangulation {x : S // x ∉ (↑M : Set S)} (Fin n) ι}
  {π : C × C × C → Fin n × Fin 3}

include U

omit [IsManifold (𝓡∂ 2) 1 S] in
/-- A lifted arc over a curve isotopic to `X` has a translate of the pair of cusps of `X`. -/
theorem HasCuspPair.exists_smul_eq_of_ambientIsotopic {X Y : Set S} {s : Sym2 C}
    (hX : HasCuspPair p cusp X s) (hXY : AmbientIsotopic (↑M) X Y) {γ : I → S}
    {u : Ioo (0 : ℝ) 1 → E} {a b : C} (hγ : Continuous γ) (hr : range γ = Y) (h0 : γ 0 ∈ M)
    (h1 : γ 1 ∈ M)
    (hinj : ∀ x y, γ (FareySet.toUnitInterval x) = γ (FareySet.toUnitInterval y) → x = y)
    (hu : FareySet.IsLiftedArc p cusp γ u a b) :
    ∃ g : G, Sym2.map (fun c => g • c) s(a, b) = s := by
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) S
  obtain ⟨γ', hγ', hr', h0', h1', hinj', -, u', a', b', hu', rfl⟩ := hX
  obtain ⟨f, hf, hf0, hfix, hfXY⟩ := hXY
  obtain ⟨v, hv⟩ := U.exists_isLiftedArc_isotopy M.finite_toSet f hf hf0 hfix hu' 1
  obtain ⟨g, hg⟩ := U.exists_smul_eq_of_range_eq M.finite_toSet hγ
    ((f 1).continuous.comp hγ') h0 h1
    (by simpa [hfix 1 _ h0'] using h0') (by simpa [hfix 1 _ h1'] using h1') hinj
    (fun x y e => eq_of_apply_toUnitInterval_eq hinj' x y ((f 1).injective e))
    (by rw [hr, range_comp, hr', hfXY]) hu hv
  exact ⟨g, hg⟩

omit [IsManifold (𝓡∂ 2) 1 S] in
/-- A simple curve whose pair of cusps is a single cusp or an edge is isotopic to the closed edge
or cuts out an unpunctured monogon or digon. -/
theorem exists_straightened
    (hπ : FareySet.IdealTriangulation.IsCornerMap G U.label T₀.side π)
    (hL : FareySet.HasFaceLifts p cusp U.label T₀ π) {X : Set S} {s : Sym2 C}
    (hX : HasCuspPair p cusp X s) (hs : s.IsDiag ∨ ∃ i, U.label s = some i) :
    (s.IsDiag ∧ CutsOutUnpuncturedPolygon (𝓡∂ 2) M X) ∨
      ∃ i, U.label s = some i ∧
        (U.IsInnerEdge i → AmbientIsotopic (↑M) X (closure (Subtype.val '' T₀.edgeSet i))) ∧
        (¬ U.IsInnerEdge i → CutsOutUnpuncturedPolygon (𝓡∂ 2) M X) := by
  have hP : (↑M : Set S).Finite := M.finite_toSet
  have : Finite ι := Finite.of_surjective (fun q : Fin n × Fin 3 => T₀.side q.1 q.2) fun i => by
    obtain ⟨f, k, hfk⟩ := T₀.side_surjective i
    exact ⟨(f, k), hfk⟩
  have hreduce : (∃ Q : Itinerary T₀, Q.IsStraight ∧ (∀ j ≤ Q.n, Q.n ≠ 0 → ¬ Q.Returns j) ∧
      AmbientIsotopic (↑M) X Q.carrier) ∨
      (∃ A, IsFaceLoop T₀ A ∧ AmbientIsotopic (↑M) X A) ∨
      ∃ Q : Itinerary T₀, Q.IsStraight ∧ Q.IsMonogon ∧ AmbientIsotopic (↑M) X Q.carrier := by
    obtain ⟨γ, hγ, rfl, h0, h1, hinj, hint, -⟩ := hX
    rcases exists_itinerary_or_isFaceLoop (T := T₀) hP hγ h0 h1 hinj hint with ⟨P, hXP⟩ | h
    · rcases P.exists_reduced hP with ⟨Q, h, h', hPQ⟩ | ⟨A, h, hPA⟩ | ⟨Q, h, h', hPQ⟩
      · exact Or.inl ⟨Q, h, h', exists_isotopy_trans hXP hPQ⟩
      · exact Or.inr (Or.inl ⟨A, h, exists_isotopy_trans hXP hPA⟩)
      · exact Or.inr (Or.inr ⟨Q, h, h', exists_isotopy_trans hXP hPQ⟩)
    · exact Or.inr (Or.inl h)
  rcases hreduce with ⟨Q, hst, hret, hXQ⟩ | ⟨A, hA, hXA⟩ | ⟨Q, hst, hQ, hXQ⟩
  · obtain ⟨c, hc, hlink⟩ := Q.exists_liftedFaces hπ
    obtain ⟨iₛ, hiₛ⟩ := Q.start_mem
    obtain ⟨iₑ, hiₑ⟩ := Q.finish_mem
    obtain ⟨γ, u, hγ, hr, h0, h1, hinj, hu⟩ :=
      Q.exists_isLiftedArc hP hL hc hlink hiₛ.symm hiₑ.symm
    obtain ⟨g, rfl⟩ := hX.exists_smul_eq_of_ambientIsotopic U hXQ hγ hr h0 h1 hinj hu
    rcases eq_or_ne Q.n 0 with hn | hn
    swap
    · obtain ⟨hne, hnone⟩ := Q.label_eq_none_of_forall_not_returns hn (fun j hj => hret j hj hn)
        hc hlink hiₛ.symm hiₑ.symm
      rcases hs with hd | ⟨i, hi⟩
      · rw [Sym2.map_mk, Sym2.mk_isDiag_iff] at hd
        exact absurd (MulAction.injective g hd) hne
      · rw [U.label_smul, hnone] at hi
        exact absurd hi (Option.some_ne_none i).symm
    rw [hn] at hiₑ hu hs ⊢
    have hne : iₛ ≠ iₑ := fun e => (Q.isArc 0 (Nat.zero_le _)).ne (by rw [← hiₛ, ← hiₑ, e])
    obtain ⟨k, hk⟩ : ∃ k : Fin 3, iₛ = k ∧ iₑ = k + 1 ∨ iₛ = k + 1 ∧ iₑ = k := by
      fin_cases iₛ <;> fin_cases iₑ <;> first | exact absurd rfl hne | decide
    set f := Q.face 0
    have hlab : U.label s(c 0 iₛ, c 0 iₑ) = some (T₀.side f k) := by
      obtain ⟨hcor, hπk⟩ := hc 0 (Nat.zero_le _) k
      have h := hπ.label_eq _ _ _ hcor
      rw [hπk] at h
      rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h
      · rwa [Sym2.eq_swap]
    refine Or.inr ⟨T₀.side f k, by rw [U.label_smul, hlab], fun hi => ?_, fun hi => ?_⟩
    · exact exists_isotopy_trans hXQ (Q.ambientIsotopic_closure_edgeSet_of_n_eq_zero hP hst hn
        (k := k) (by rw [← hiₛ, ← hiₑ]; rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp)
        (by rw [isBoundaryEdge_iff_not_isInnerEdge U hπ, not_not]; exact hi))
    · exact (Q.cutsOutUnpuncturedPolygon_of_isBoundaryEdge hst hn (k := k)
        (by rw [← hiₛ, ← hiₑ]; rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp)
        ((isBoundaryEdge_iff_not_isInnerEdge U hπ _).2 hi)).of_ambientIsotopic
        (exists_isotopy_symm hXQ)
  · obtain ⟨γ, u, a, hγ, hr, h0, h1, hinj, hu⟩ := hA.exists_isLiftedArc hP hπ hL
    obtain ⟨g, rfl⟩ := hX.exists_smul_eq_of_ambientIsotopic U hXA hγ hr h0 h1 hinj hu
    exact Or.inl ⟨rfl, hA.cutsOutUnpuncturedPolygon.of_ambientIsotopic (exists_isotopy_symm hXA)⟩
  · obtain ⟨c, hc, hlink⟩ := Q.exists_liftedFaces hπ
    obtain ⟨iₛ, hiₛ⟩ := Q.start_mem
    obtain ⟨iₑ, hiₑ⟩ := Q.finish_mem
    have he := Q.eq_of_isMonogon hQ hlink hiₛ.symm hiₑ.symm
    obtain ⟨γ, u, hγ, hr, h0, h1, hinj, hu⟩ :=
      Q.exists_isLiftedArc hP hL hc hlink hiₛ.symm hiₑ.symm
    obtain ⟨g, rfl⟩ := hX.exists_smul_eq_of_ambientIsotopic U hXQ hγ hr h0 h1 hinj hu
    refine Or.inl ⟨?_, (Q.cutsOutUnpuncturedPolygon_of_isMonogon hst hQ).of_ambientIsotopic
      (exists_isotopy_symm hXQ)⟩
    rw [Sym2.map_mk, Sym2.mk_isDiag_iff, he]

omit [IsManifold (𝓡∂ 2) 1 S] in
/-- **A curve with the cusps of an inner edge is isotopic to the closed edge.** -/
theorem ambientIsotopic_closure_edgeSet
    (hπ : FareySet.IdealTriangulation.IsCornerMap G U.label T₀.side π)
    (hL : FareySet.HasFaceLifts p cusp U.label T₀ π) {X : Set S} {s : Sym2 C}
    (hX : HasCuspPair p cusp X s) {i : ι} (hs : U.label s = some i) (hi : U.IsInnerEdge i) :
    AmbientIsotopic (↑M) X (closure (Subtype.val '' T₀.edgeSet i)) := by
  rcases exists_straightened U hπ hL hX (Or.inr ⟨i, hs⟩) with ⟨hd, -⟩ | ⟨j, hj, hin, -⟩
  · rw [U.label_eq_none_of_isDiag s hd] at hs
    exact absurd hs (Option.some_ne_none i).symm
  · obtain rfl : i = j := Option.some.inj (hs.symm.trans hj)
    exact hin hi

omit [IsManifold (𝓡∂ 2) 1 S] in
/-- **A curve with a single cusp or with the cusps of a boundary edge cuts out an unpunctured
monogon or digon.** -/
theorem cutsOutUnpuncturedPolygon_of_hasCuspPair
    (hπ : FareySet.IdealTriangulation.IsCornerMap G U.label T₀.side π)
    (hL : FareySet.HasFaceLifts p cusp U.label T₀ π) {X : Set S} {s : Sym2 C}
    (hX : HasCuspPair p cusp X s)
    (hs : s.IsDiag ∨ ∃ i, U.label s = some i ∧ ¬ U.IsInnerEdge i) :
    CutsOutUnpuncturedPolygon (𝓡∂ 2) M X := by
  rcases exists_straightened U hπ hL hX (hs.imp id fun ⟨i, h, _⟩ => ⟨i, h⟩) with
    ⟨-, h⟩ | ⟨j, hj, -, hout⟩
  · exact h
  · rcases hs with hd | ⟨i, hi, hin⟩
    · rw [U.label_eq_none_of_isDiag s hd] at hj
      exact absurd hj (Option.some_ne_none j).symm
    · obtain rfl : i = j := Option.some.inj (hi.symm.trans hj)
      exact hout hin

end MarkedSurface
