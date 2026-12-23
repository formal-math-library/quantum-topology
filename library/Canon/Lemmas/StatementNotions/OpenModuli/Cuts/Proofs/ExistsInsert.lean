/-
Joining two boundary points in a piece of a cut system.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Cuts.Proofs.ExistsStrip
import Canon.Lemmas.StatementNotions.OpenModuli.Cuts.Proofs.Insert
import Canon.Lemmas.Topology.PuncturedPreconnected

/-!
# Inserting an arc

## Main results

* `StatementNotions.OpenModuli.IsCutSystem.exists_insert`: two boundary points in the same piece of a
  cut system are joined there by an arc that can be added to the system.
-/

open Set Topology Manifold
open scoped ContDiff

namespace StatementNotions.OpenModuli

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [T2Space S]
  [IsManifold (𝓡∂ 2) ∞ S] {ι : Type*} [Finite ι]

/-- **Inserting an arc.** The arc starts at the first point and ends at one joined to the second in
the boundary, at the second itself if the points are different. -/
theorem IsCutSystem.exists_insert {κ : ι → Strip S} (h : IsCutSystem κ) {p q : S}
    (hp : p ∈ (𝓡∂ 2).boundary S) (hq : q ∈ (𝓡∂ 2).boundary S)
    (hpq : q ∈ connectedComponentIn (⋃ i, range (κ i).arc.1)ᶜ p) :
    ∃ c : Strip S, range c.toFun ⊆ connectedComponentIn (⋃ i, range (κ i).arc.1)ᶜ p ∧
      c.arc.1 0 = p ∧
      JoinedIn (connectedComponentIn (⋃ i, range (κ i).arc.1)ᶜ p ∩ (𝓡∂ 2).boundary S) q
        (c.arc.1 1) ∧
      (p ≠ q → c.arc.1 1 = q) ∧ IsCutSystem fun i : Option ι => i.elim c κ := by
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) S
  set R := connectedComponentIn (⋃ i, range (κ i).arc.1)ᶜ p
  have hR : IsOpen R := (isClosed_iUnion_of_finite fun i =>
    (κ i).isClosed_range_arc).isOpen_compl.connectedComponentIn
  have hpR : p ∈ R := mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨q, hpq⟩)
  obtain ⟨r, hpr, hqr, hr⟩ : ∃ r ≠ p, JoinedIn (R ∩ (𝓡∂ 2).boundary S) q r ∧ (p ≠ q → r = q) := by
    rcases eq_or_ne p q with rfl | hne
    · obtain ⟨s, h0, hs, hsi, hsR⟩ := exists_halfDisc_chart hp (hR.mem_nhds hpR)
      obtain ⟨v, hv, hv1⟩ : ∃ v : EuclideanSpace ℝ (Fin 2), v 0 = 0 ∧ ‖v‖ = 1 :=
        ⟨EuclideanSpace.single 1 1, by simp, by simp⟩
      have htv : ∀ t : ℝ, (t • v) 0 = 0 := fun t => by simp [hv]
      obtain ⟨γ, hγc, hγ⟩ : ∃ γ : ℝ → EuclideanHalfSpace 2, Continuous γ ∧
          ∀ t, (γ t).1 = t • v :=
        ⟨fun t => (𝓡∂ 2).symm (t • v),
          (𝓡∂ 2).continuous_symm.comp (by fun_prop : Continuous fun t : ℝ => t • v),
          fun t => (𝓡∂ 2).right_inv ⟨⟨t • v, (htv t).ge⟩, rfl⟩⟩
      have hγ0 : γ 0 = 0 := Subtype.ext ((hγ 0).trans (zero_smul ℝ v))
      have hn : ∀ t ∈ Icc (0 : ℝ) 1, ‖(γ t).1‖ < 2 := fun t ht => by
        rw [hγ, norm_smul, hv1, mul_one, Real.norm_of_nonneg ht.1]
        linarith [ht.2]
      have hs0 := (congrArg s hγ0).trans h0
      refine ⟨s (γ 1), fun h => ?_, JoinedIn.ofLine (f := s ∘ γ) (fun t ht => ?_) hs0 rfl ?_,
        fun h => absurd rfl h⟩
      · have e : γ 1 = γ 0 := hsi (hn 1 ⟨zero_le_one, le_rfl⟩) (hn 0 ⟨le_rfl, zero_le_one⟩)
          (h.trans hs0.symm)
        have hv0 : (1 : ℝ) • v = (0 : ℝ) • v := by rw [← hγ 1, ← hγ 0, e]
        rw [one_smul, zero_smul] at hv0
        simp [hv0] at hv1
      · exact ((hs _ (hn t ht)).contMDiffAt.continuousAt.comp
          hγc.continuousAt).continuousWithinAt
      · rintro _ ⟨t, ht, rfl⟩
        refine ⟨hsR (hn t ht), ?_⟩
        rw [← ModelWithCorners.compl_interior]
        intro h
        have hi : γ t ∈ (𝓡∂ 2).interior (EuclideanHalfSpace 2) :=
          ((hs _ (hn t ht)).isInteriorPoint_iff (by simp)).2 h
        have e : (γ t).1 0 = 0 := by
          rw [hγ]
          exact htv t
        exact (HalfSpace.mem_interior_iff.1 hi).ne' e
    · exact ⟨q, hne.symm, JoinedIn.refl ⟨hpq, hq⟩, fun _ => rfl⟩
  obtain ⟨c, h0, h1, hc⟩ := exists_strip_of_isPreconnected hR isPreconnected_connectedComponentIn
    hpR hqr.target_mem.1 hp hqr.target_mem.2 hpr.symm
  refine ⟨c, hc, h0, h1 ▸ hqr, fun h => h1.trans (hr h), h.insert c fun i => ?_⟩
  refine disjoint_left.2 ?_
  rintro _ ⟨t, rfl⟩ hi
  exact connectedComponentIn_subset _ _ (hc (mem_range_self _)) (mem_iUnion_of_mem i hi)

end StatementNotions.OpenModuli
