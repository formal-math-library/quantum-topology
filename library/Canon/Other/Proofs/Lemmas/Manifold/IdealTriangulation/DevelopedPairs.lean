import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.ChordOrbit

/-!
# Developed cusp pairs

A cusp of the Farey covering is developed from a dart when its sheets are. Along a lift of an arc
the points and both end cusps are developed together, so the chords of the developed lifts of an arc
depend only on its cusp pairs, hence only on its isotopy class.

## Main definitions

* `Canon.IdealTriangulation.IsDevCusp`
* `Canon.IdealTriangulation.devPairs`

## Main results

* `Canon.IdealTriangulation.mem_devPairs_iff`
* `Canon.IdealTriangulation.devPairs_eq_of_isotopicToId`
-/

noncomputable section

open scoped Topology
open Set Filter

namespace Canon.IdealTriangulation

open ModularWord TriangleGluing

variable {S : MarkedSurface} (T : IdealTriangulation S) (d : Fin T.numFaces × Fin 3)

/-- A cusp is developed from the dart `d`: one, hence each, of its sheets is. -/
def IsDevCusp : T.Cusp T.fareyCocycle → Prop :=
  Quot.lift (fun p => T.IsNode d p.1.1 p.2) fun p q ⟨k, l, _, _, hs, _, hw⟩ => propext (by
    simp only [fareyCocycle_apply] at hw
    rw [T.isNode_iff_isStarNode d p.1.1 k, T.isNode_iff_isStarNode d q.1.1 l, hs, hw])

variable [TopologicalSpace ModularWord] [DiscreteTopology ModularWord]

variable {T d} in
/-- A point near a marked point is developed exactly when its cusp is. -/
lemma mem_devDomain_iff_of_hasCusp {e : T.CrossingSpace T.fareyCocycle}
    {c : T.Cusp T.fareyCocycle} (h : T.HasCusp T.fareyCocycle e c) :
    e ∈ devDomain (T.IsNode d) ↔ T.IsDevCusp d c := by
  obtain ⟨⟨⟨f, n⟩, a⟩, ⟨z, hz, -, hzs⟩, rfl⟩ := h
  have hp : InPiece e f z a := by
    rcases hzs with ⟨hi, ha⟩ | ⟨k, hk, ha⟩
    · exact ⟨stdTriangleInterior_subset hi, hz, .inl ⟨hi, ha⟩⟩
    · exact ⟨stdTriangleSide_subset k hk, hz, .inr ⟨k, hk, ha⟩⟩
  exact ⟨fun he => T.isNode_of_inPiece d he hp, fun hN => ⟨f, z, a, hp, hN⟩⟩

variable {T d} in
/-- Along a lift developed somewhere every point is developed. -/
lemma LiftJoins.mem_devDomain {γ : ℝ → S.carrier} {G : ℝ → T.CrossingSpace T.fareyCocycle}
    {c c' : T.Cusp T.fareyCocycle} (h : T.LiftJoins T.fareyCocycle γ G c c') {s t : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1) (hN : G s ∈ devDomain (T.IsNode d)) :
    G t ∈ devDomain (T.IsNode d) := by
  obtain ⟨f, y, b, hp, hNb⟩ := hN
  obtain ⟨p, hpar⟩ := T.exists_isUnfoldedNode d hNb
  obtain ⟨g, y', b', hq, hpar'⟩ := (T.isStraightTiling_fareyPos d p).mem_domain_of_isPreconnected
    isPreconnected_Ioo h.1 hs ht ⟨f, y, b, hp, hpar⟩
  exact ⟨g, y', b', hq, hpar'.isNode⟩

variable {T d} in
/-- A lift is developed exactly when the cusp at either end is. -/
lemma LiftJoins.mem_devDomain_iff {γ : ℝ → S.carrier} {G : ℝ → T.CrossingSpace T.fareyCocycle}
    {c c' : T.Cusp T.fareyCocycle} (h : T.LiftJoins T.fareyCocycle γ G c c') {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) :
    (G s ∈ devDomain (T.IsNode d) ↔ T.IsDevCusp d c) ∧
      (G s ∈ devDomain (T.IsNode d) ↔ T.IsDevCusp d c') := by
  obtain ⟨t, ht, ht'⟩ := (h.2.2.1.and (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
  obtain ⟨u, hu, hu'⟩ := (h.2.2.2.and (Ioo_mem_nhdsLT (zero_lt_one' ℝ))).exists
  exact ⟨⟨fun hN => (mem_devDomain_iff_of_hasCusp ht).1 (h.mem_devDomain hs ht' hN),
      fun hc => h.mem_devDomain ht' hs ((mem_devDomain_iff_of_hasCusp ht).2 hc)⟩,
    ⟨fun hN => (mem_devDomain_iff_of_hasCusp hu).1 (h.mem_devDomain hs hu' hN),
      fun hc => h.mem_devDomain hu' hs ((mem_devDomain_iff_of_hasCusp hu).2 hc)⟩⟩

/-- The chords of the lifts of an arc developed from a dart. -/
def devPairs (a : IdealArc S) : Set (Sym2 FareyCusp) :=
  {z | ∃ c c', s(c, c') ∈ T.cuspPairs T.fareyCocycle a ∧ T.IsDevCusp d c ∧
    z = s(T.cuspFarey c, T.cuspFarey c')}

/-- The chords are those of the developed lifts. -/
theorem mem_devPairs_iff {a : IdealArc S} {z : Sym2 FareyCusp} {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) :
    z ∈ T.devPairs d a ↔ ∃ G c c', T.LiftJoins T.fareyCocycle a G c c' ∧
      G s ∈ devDomain (T.IsNode d) ∧ z = s(T.cuspFarey c, T.cuspFarey c') := by
  constructor
  · rintro ⟨c, c', ⟨G, e, e', h, he⟩, hc, rfl⟩
    rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨G, _, _, h, (h.mem_devDomain_iff hs).1.2 hc, rfl⟩
    · exact ⟨G, _, _, h, (h.mem_devDomain_iff hs).2.2 hc, Sym2.eq_swap⟩
  · rintro ⟨G, c, c', h, hN, rfl⟩
    exact ⟨c, c', ⟨G, c, c', h, rfl⟩, (h.mem_devDomain_iff hs).1.1 hN, rfl⟩

/-- An isotopy of the surface relative to the marked points keeps the developed chords. -/
theorem devPairs_eq_of_isotopicToId {φ : S.carrier ≃ₜ S.carrier}
    (hφ : MarkedSurface.IsIsotopicToId φ) {a b : IdealArc S} (hab : φ '' a.inner = b.inner) :
    T.devPairs d a = T.devPairs d b := by
  simp only [devPairs, cuspPairs_eq_of_isotopicToId hφ hab]

end Canon.IdealTriangulation

end
