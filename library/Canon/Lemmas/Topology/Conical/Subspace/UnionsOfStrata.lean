import Canon.Lemmas.Topology.Conical.Subspace.Existence

/-!
# Closed unions of strata

A closed union of strata of a conically smooth stratified space is a stratified subspace.

## Main results

* `Topology.isStratifiedSubspace_of_isClosed`
-/

open Set
open scoped NNReal

noncomputable section

namespace Topology

/-- **A closed union of strata is a stratified subspace.** -/
theorem isStratifiedSubspace_of_isClosed {Y : ConicallySmoothStratifiedSpace} {A : Set Y.carrier}
    (hA : IsClosed A) (h : ∀ y ∈ A, ∀ y', Y.toStratifiedSpace.strat y' =
      Y.toStratifiedSpace.strat y → y' ∈ A) : IsStratifiedSubspace Y A := by
  rw [IsStratifiedSubspace]
  intro y hy
  obtain ⟨τ, hτ, p, hp⟩ := Y.str.exists_locus_chart y
  obtain ⟨ψ, hψ, hψp, -⟩ := Y.str.exists_chart_subset hτ p isOpen_univ (mem_univ _)
  obtain ⟨hψe, F, hF, -⟩ := Y.str.isStratifiedOpenEmbedding_map hψ
  have hst (z) : Y.toStratifiedSpace.strat (ψ.map z) = F.base (ψ.link.openConeStrat z.2) :=
    hF ▸ F.comm z
  have hmk (x : ψ.link.carrier) {t : ℝ≥0} (ht : t ≠ 0) (u) :
      ψ.map (u, OpenCone.mk t x) ∈ A ↔ ψ.map (0, OpenCone.mk 1 x) ∈ A := by
    have : Y.toStratifiedSpace.strat (ψ.map (u, OpenCone.mk t x)) =
        Y.toStratifiedSpace.strat (ψ.map (0, OpenCone.mk 1 x)) := by
      rw [hst, hst, StratifiedSpace.openConeStrat_mk _ ht,
        StratifiedSpace.openConeStrat_mk _ one_ne_zero]
    exact ⟨fun h' => h _ h' _ this.symm, fun h' => h _ h' _ this⟩
  have hZ : IsClosed {x | ψ.map (0, OpenCone.mk 1 x) ∈ A} :=
    hA.preimage (hψe.continuous.comp' (continuous_const.prodMk (OpenCone.continuous_mk.comp'
      (continuous_const.prodMk continuous_id))))
  refine ⟨ψ, hψ, ⊤, _, hψp.trans hp, hZ, ?_, isStratifiedSubspace_of_isClosed hZ ?_⟩
  · ext ⟨u, c⟩
    rcases OpenCone.eq_apex_or_eq_mk c with rfl | ⟨t, x, ht, rfl⟩
    · refine iff_of_true (h _ hy _ ?_) ⟨trivial, Or.inl rfl⟩
      rw [← hp, ← hψp, hst, hst]
    · exact (hmk x ht.ne' u).trans ((OpenCone.mk_mem_insert_image2_iff
        (s := {x | ψ.map (0, OpenCone.mk 1 x) ∈ A}) ht.ne').symm.trans (and_iff_right trivial).symm)
  · intro x hx x' hxx'
    refine h _ hx _ ?_
    rw [hst, hst, StratifiedSpace.openConeStrat_mk _ one_ne_zero,
      StratifiedSpace.openConeStrat_mk _ one_ne_zero]
    exact congrArg (fun q => F.base (WithUpper.toUpper (WithUpper.ofUpper q : ψ.link.poset))) hxx'
termination_by Y.str.1
decreasing_by exact conicallySmoothLevel.rank_link_lt Y.str ψ hψ

end Topology
