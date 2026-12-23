/-
The variable of the pair of cusps of an arc from one of its crossing sequences.
-/
import Canon.Lemmas.MarkedSurface.ArcCurve.Lift
import Canon.Lemmas.MarkedSurface.SnakeGraph.CrossingSequence
import Canon.Lemmas.MarkedSurface.SnakeGraph.StripDarts
import Canon.Lemmas.MarkedSurface.SnakeGraph.StripWords
import Canon.Lemmas.MarkedSurface.TaggedArc.ArcDictionary

/-!
# Crossing sequences and strips

The triangles of a crossing sequence lift to a chain of triangles of the universal cover.  The arc
lifts to a curve between the cusps opposite the first and the last crossed side, so its variable
is that of the ends of the strip of the crossing sequence.

## Main results

* `MarkedSurface.Itinerary.eq_add_two_of_not_returns`: the corners at the ends.
* `MarkedSurface.CrossingPath.IsCrossingSequence.exists_clusterVar_eq_strip`: the variable.
-/

open Set Surface Surface.TriangleDisc FareySet.IdealTriangulation
open scoped Manifold

namespace MarkedSurface

/-- A piece between a corner and an interior point of a side which does not return starts at the
opposite corner. -/
theorem Itinerary.eq_add_two_of_not_returns {K : Type*} [TopologicalSpace K] {P : Set K}
    {F E : Type*} {T : Surface.IdealTriangulation {x : K // x ∉ P} F E} {Q : Itinerary T}
    {j : ℕ} (h : ¬ Q.Returns j) {i k : Fin 3} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hs : Q.start j = corner i ∧ Q.finish j = sideArc k t ∨
      Q.finish j = corner i ∧ Q.start j = sideArc k t) : i = k + 2 := by
  have hmem : corner k ∈ sideArc k '' Icc (0 : ℝ) 1 ∧
      corner (k + 1) ∈ sideArc k '' Icc (0 : ℝ) 1 :=
    ⟨⟨0, left_mem_Icc.2 zero_le_one, sideArc_zero k⟩,
      ⟨1, right_mem_Icc.2 zero_le_one, sideArc_one k⟩⟩
  have hthree : ∀ i k : Fin 3, i ≠ k → i ≠ k + 1 → i = k + 2 := by decide
  refine hthree i k (fun e => ?_) fun e => ?_ <;> rw [e] at hs <;>
    rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact h ⟨k, h1 ▸ hmem.1, h2 ▸ ⟨t, ht, rfl⟩⟩
  · exact h ⟨k, h2 ▸ ⟨t, ht, rfl⟩, h1 ▸ hmem.1⟩
  · exact h ⟨k, h1 ▸ hmem.2, h2 ▸ ⟨t, ht, rfl⟩⟩
  · exact h ⟨k, h2 ▸ ⟨t, ht, rfl⟩, h1 ▸ hmem.2⟩

namespace CrossingPath.IsCrossingSequence

variable {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) 1 S]
  {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {ι : Type*}
  {T : ι → Arc (𝓡∂ 2) M} {R : Realisation o T} {γ : Arc (𝓡∂ 2) M} {d : ℕ} {c : CrossingPath R.triangulation.side d}
  {G C E : Type*} [Group G] [CircularOrder C] [MulAction G C] [TopologicalSpace E] [MulAction G E]
  [SimplyConnectedSpace E] {p : E → {x : S // x ∉ (↑M : Set S)}} {cusp : C → Filter E}
  {L : FareySet.IdealTriangulation G p cusp (ι ⊕ Fin R.segmentCount)}
  {π : C × C × C → Fin R.faceCount × Fin 3}
  {K : Type*} [Field K] {H : Cluster.Farey.Chart (Fin R.faceCount × Fin 3) K}
  (D : Cluster.Farey.CuspModel H G L.label π) {P F : Type*}
  [ClusterAlgebra.CoefficientSemifield P] [Field F] (Ev : H.Evaluation P F)

/-- **The variable of the arc of a crossing sequence is that of the ends of its strip.** -/
theorem exists_clusterVar_eq_strip [Finite ι] (h : c.IsCrossingSequence γ) (hγ : γ ∉ range T)
    (hd : 0 < d)
    (hπ : IsCornerMap G L.label
      (R.triangulation : Surface.IdealTriangulation {x : S // x ∉ (↑M : Set S)} _ _).side π)
    (hL : FareySet.HasFaceLifts p cusp L.label
      (R.triangulation : Surface.IdealTriangulation {x : S // x ∉ (↑M : Set S)} _ _) π) :
    ∃ a b : C, a ≠ b ∧ (arcOrbit L γ).1 = Quotient.mk _ s(a, b) ∧
      D.clusterVar Ev (a, false) (b, false) = Ev.clusterVar (c.exitDart ⟨0, hd⟩)
        ⟨[.rot], false⟩ ⟨[.glue] ++ Cluster.Farey.turns c.turnBits ++ [.rot], false⟩ := by
  obtain ⟨Q, hQn, hQ, hret, hface, hside⟩ := h.exists_itinerary hγ
  obtain ⟨cl, hcl, hlink⟩ := Q.exists_liftedFaces hπ
  obtain ⟨iₛ, hiₛ⟩ := Q.start_mem
  obtain ⟨iₑ, hiₑ⟩ := Q.finish_mem
  -- consecutive lifted triangles share the crossed side
  have hstep : ∀ (i : ℕ) (hi : i < d), cl (i + 1) (c.entry ⟨i, hi⟩) =
      cl i (c.exit ⟨i, hi⟩ + 1) ∧ cl (i + 1) (c.entry ⟨i, hi⟩ + 1) = cl i (c.exit ⟨i, hi⟩) :=
    fun i hi => by
      obtain ⟨u, hu0, hu1, hf, hs⟩ := hside i hi
      exact hlink i (hQn ▸ hi) _ _ u hu0 hu1 hf hs
  -- the lifted triangles over those of the path
  have hcor : ∀ (i : ℕ) (hi : i < d + 1) (k : Fin 3),
      IsCorner L.label (cl i k) (cl i (k + 1)) (cl i (k + 2)) ∧
        π (cl i k, cl i (k + 1), cl i (k + 2)) = (c.face ⟨i, hi⟩, k) := fun i hi k => by
    obtain ⟨h1, h2⟩ := hcl i (by omega) k
    exact ⟨h1, h2.trans (by rw [hface i hi])⟩
  -- the ends are the opposite corners
  have hs2 : iₛ = c.exit ⟨0, hd⟩ + 2 := by
    obtain ⟨u, hu0, hu1, hf, -⟩ := hside 0 hd
    exact Itinerary.eq_add_two_of_not_returns (hret 0 (Nat.zero_le _)) ⟨hu0.le, hu1.le⟩
      (Or.inl ⟨hiₛ.symm, hf⟩)
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  have he2 : iₑ = c.entry ⟨e, by omega⟩ + 2 := by
    obtain ⟨u, hu0, hu1, -, hs⟩ := hside e (by omega)
    refine Itinerary.eq_add_two_of_not_returns (hret (e + 1) le_rfl)
      (t := 1 - u) ⟨by linarith, by linarith⟩ (Or.inr ⟨?_, hs⟩)
    rw [← hQn]
    exact hiₑ.symm
  obtain ⟨hne, -⟩ := Q.label_eq_none_of_forall_not_returns (U := L) (π := π) (by omega)
    (fun j hj => hret j (hQn ▸ hj)) hcl hlink hiₛ.symm hiₑ.symm
  rw [hs2, he2, hQn] at hne
  refine ⟨_, _, hne, ?_, ?_⟩
  · -- the orbit of the arc
    obtain ⟨g, u, hg, hr, h0, h1, hinj, hu⟩ :=
      Q.exists_isLiftedArc M.finite_toSet hL hcl hlink hiₛ.symm hiₑ.symm
    obtain ⟨s, hsX, -, -⟩ := exists_hasCuspPair_of_isSimpleArcCurve L hQ.1
    obtain ⟨m, hm⟩ :=
      HasCuspPair.exists_smul_eq_of_ambientIsotopic L hsX (exists_isotopy_refl _ _) hg hr h0 h1
        hinj hu
    obtain ⟨_, _, horb⟩ := arcOrbit_eq_mk L hQ hsX
    rw [horb, ← hs2, ← he2, ← hQn]
    show Quotient.mk (FareySet.pairSetoid C G) s =
      Quotient.mk (FareySet.pairSetoid C G) s(cl 0 iₛ, cl Q.n iₑ)
    exact (Quotient.sound (s := FareySet.pairSetoid C G) ⟨m, hm⟩).symm
  · -- the strip
    let en : ℕ → Fin 3 := fun j => if hj : j < e + 1 then c.entry ⟨j, hj⟩ else 0
    have hen : ∀ (j : ℕ) (hj : j < e + 1), en j = c.entry ⟨j, hj⟩ := fun j hj => dif_pos hj
    have hlen : c.turnBits.length = e := by simp [CrossingPath.turnBits]
    have key := D.clusterVar_chain Ev (hcor 0 (by omega) (c.exit ⟨0, hd⟩)).1 c.turnBits
      (u := fun j => cl (j + 1) (en j)) (v := fun j => cl (j + 1) (en j + 1))
      (w := fun j => cl (j + 1) (en j + 2))
      ⟨by rw [hen 0 hd]; exact (hstep 0 hd).1, by rw [hen 0 hd]; exact (hstep 0 hd).2⟩
      (fun j hj => (hcor (j + 1) (by omega) (en j)).1) (fun j hj => ?_) ?_
    · rw [hlen, hen e (by omega), (hcor 0 (by omega) (c.exit ⟨0, hd⟩)).2] at key
      exact key
    · have hj' : j + 1 < e + 1 := by omega
      obtain ⟨h1, h2⟩ := hstep (j + 1) hj'
      simp only [hen j (by omega), hen (j + 1) hj', h1, h2]
      have hx := c.exit_succ_eq j hj'
      have hget : c.turnBits[j] = decide (c.exit ⟨j + 1, hj'⟩ ≠ c.entry ⟨j, by omega⟩ + 1) := by
        simp [CrossingPath.turnBits]
      rw [hget]
      have e1 : ∀ a : Fin 3, a + 1 + 1 = a + 2 := by decide
      have e2 : ∀ a : Fin 3, a + 2 + 1 = a := by decide
      generalize decide (c.exit ⟨j + 1, hj'⟩ ≠ c.entry ⟨j, by omega⟩ + 1) = b at hx ⊢
      rw [hx]
      cases b <;> simp [e1, e2]
    · rw [hlen, hen e (by omega)]
      exact hne

end CrossingPath.IsCrossingSequence

end MarkedSurface
