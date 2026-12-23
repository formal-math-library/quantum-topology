import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DehnTwist.Tube
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Small copies of the model space, and complements of finite sets

Every point of a manifold without boundary is the centre of copies of the model space inside any
of its neighbourhoods, and the complement of a finite set in a connected manifold of dimension at
least two is connected.

## Main results

* `exists_modelSpace_embedding_subset`
* `isPreconnected_compl_finite`
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- An open set about a point contains a copy of the whole model space centred at the point, whose
parametrisation is an open embedding and a local diffeomorphism. -/
theorem exists_modelSpace_embedding_subset {U : Set M} (hU : IsOpen U) {x : M} (hx : x ∈ U) :
    ∃ c : E → M, IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c ∧ IsOpenEmbedding c ∧ range c ⊆ U ∧
      c 0 = x := by
  obtain ⟨c, hc, hemb, hbij, h0⟩ := exists_modelSpace_embedding (E := E) x
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (hU.preimage hc.continuous) 0
    (show c 0 ∈ U by rwa [h0])
  set u := OpenPartialHomeomorph.univBall (0 : E) r
  have hu : ∀ q, u q ∈ Metric.ball (0 : E) r := fun q => by
    rw [← OpenPartialHomeomorph.univBall_target (0 : E) hr]
    exact OpenPartialHomeomorph.map_source _ (by simp)
  have hus : u.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have hud : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ u := fun q =>
    ⟨{ u.toPartialEquiv with
        open_source := u.open_source
        open_target := u.open_target
        contMDiffOn_toFun :=
          (OpenPartialHomeomorph.contDiff_univBall (n := (⊤ : ℕ∞))).contMDiff.contMDiffOn
        contMDiffOn_invFun := by
          change ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ u.symm u.target
          rw [OpenPartialHomeomorph.univBall_target _ hr]
          exact OpenPartialHomeomorph.contDiffOn_univBall_symm (n := (⊤ : ℕ∞)) |>.contMDiffOn },
      hus ▸ mem_univ q, fun _ _ => rfl⟩
  have hcd : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c := fun q =>
    isLocalDiffeomorphAt_of_injOn isOpen_univ hc.contMDiffOn hemb.injective.injOn
      (fun y _ => hbij y) (mem_univ q)
  refine ⟨c ∘ u, fun q => (hud q).comp (g := c) (hg := hcd (u q)),
    hemb.comp (u.isOpenEmbedding hus),
    range_subset_iff.2 fun q => hball (hu q), ?_⟩
  change c (u 0) = x
  rw [OpenPartialHomeomorph.univBall_apply_zero, h0]

/-- In a connected manifold of dimension at least two the complement of a finite set is
preconnected. -/
theorem isPreconnected_compl_finite [T2Space M] [ConnectedSpace M]
    (hE : 1 < Module.rank ℝ E) {S : Set M} (hS : S.Finite) : IsPreconnected Sᶜ := by
  intro u v hu hv hcov ⟨a, haS, hau⟩ ⟨b, hbS, hbv⟩
  by_contra hne
  set A := {p : M | ∃ N, IsOpen N ∧ p ∈ N ∧ Sᶜ ∩ N ⊆ u} with hA
  set B := {p : M | ∃ N, IsOpen N ∧ p ∈ N ∧ Sᶜ ∩ N ⊆ v} with hB
  have hAo : IsOpen A := isOpen_iff_forall_mem_open.2 fun p ⟨N, hN, hp, hsub⟩ =>
    ⟨N, fun q hq => ⟨N, hN, hq, hsub⟩, hN, hp⟩
  have hBo : IsOpen B := isOpen_iff_forall_mem_open.2 fun p ⟨N, hN, hp, hsub⟩ =>
    ⟨N, fun q hq => ⟨N, hN, hq, hsub⟩, hN, hp⟩
  have hAB : univ ⊆ A ∪ B := fun p _ => by
    obtain ⟨c, -, hemb, -, h0⟩ := exists_modelSpace_embedding_subset (E := E) isOpen_univ
      (mem_univ p)
    have hpre : IsPreconnected (c '' (c ⁻¹' S)ᶜ) :=
      ((hS.preimage hemb.injective.injOn).countable.isConnected_compl_of_one_lt_rank
        hE).isPreconnected.image c hemb.continuous.continuousOn
    have heq : c '' (c ⁻¹' S)ᶜ = Sᶜ ∩ range c := by
      rw [← preimage_compl, image_preimage_eq_inter_range]
    rw [heq] at hpre
    rcases (Sᶜ ∩ range c).eq_empty_or_nonempty with he | ⟨w, hw⟩
    · exact .inl ⟨range c, hemb.isOpen_range, ⟨0, h0⟩, by simp [he]⟩
    have huv : Sᶜ ∩ range c ⊆ u ∪ v := inter_subset_left.trans hcov
    by_cases hwu : ∀ z ∈ Sᶜ ∩ range c, z ∈ u
    · exact .inl ⟨range c, hemb.isOpen_range, ⟨0, h0⟩, hwu⟩
    · push Not at hwu
      obtain ⟨z, hz, hzu⟩ := hwu
      refine .inr ⟨range c, hemb.isOpen_range, ⟨0, h0⟩, fun z' hz' => ?_⟩
      by_contra hzv
      obtain ⟨q, hq, hq'⟩ := hpre u v hu hv huv ⟨z', hz', (huv hz').resolve_right hzv⟩
        ⟨z, hz, (huv hz).resolve_left hzu⟩
      exact hne ⟨q, hq.1, hq'⟩
  obtain ⟨p, -, ⟨N, hN, hpN, hNu⟩, ⟨N', hN', hpN', hNv⟩⟩ := isPreconnected_univ A B hAo hBo hAB
    ⟨a, mem_univ a, u ∩ univ, hu.inter isOpen_univ, ⟨hau, mem_univ a⟩,
      fun z hz => hz.2.1⟩
    ⟨b, mem_univ b, v ∩ univ, hv.inter isOpen_univ, ⟨hbv, mem_univ b⟩, fun z hz => hz.2.1⟩
  obtain ⟨c, -, hemb, hc, -⟩ := exists_modelSpace_embedding_subset (E := E) (hN.inter hN')
    (show p ∈ N ∩ N' from ⟨hpN, hpN'⟩)
  obtain ⟨q, hq⟩ := ((hS.preimage hemb.injective.injOn).countable.isConnected_compl_of_one_lt_rank
    hE).nonempty
  exact hne ⟨c q, hq, hNu ⟨hq, (hc ⟨q, rfl⟩).1⟩, hNv ⟨hq, (hc ⟨q, rfl⟩).2⟩⟩

end Canon
