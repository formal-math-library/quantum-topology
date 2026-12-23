/-
The cluster complex of a bordered surface is its tagged arc complex.
-/
import Canon.MarkedSurface.ClusterComplexIso.Proofs.BorderedAssembly
import Canon.MarkedSurface.ClusterComplexIso.Statements
import Canon.MarkedSurface.TaggedArc.Proofs.IdealTriangulationExists

/-!
# Bordered surfaces: the cluster complex

The proof of `MarkedSurface.clusterComplex_iso_taggedArcComplex`.
-/

open Set
open scoped Manifold ContDiff

namespace MarkedSurface

open ClusterAlgebra Cluster

universe u v

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]

/-- **The signed adjacency matrices fill their mutation class.** A matrix of the mutation class
of the matrix of an ideal triangulation is the matrix of one: mutations are tagged flips, and a
tagged triangulation has the matrix of its associated ideal triangulation. -/
theorem IsPositiveLift.exists_of_sameExchangeType {o : Manifold.Orientation (𝓡∂ 2) S}
    {M : Finset S} (hS : IsBordered o M) {G C E κ : Type*} [Group G] [CircularOrder C]
    [MulAction G C] [FareySet.IsFareyAction G C] [TopologicalSpace E] [MulAction G E]
    [SimplyConnectedSpace E] {p : E → {x : S // x ∉ (↑M : Set S)}} {cusp : C → Filter E}
    {L : FareySet.IdealTriangulation G p cusp κ} (hL : IsPositiveLift o L)
    (hι : L.HasEnoughEdges) {n : ℕ} {T : Fin n → Arc (𝓡∂ 2) M} (hinj : Function.Injective T)
    (hT : IsIdealTriangulation (range T)) {B : Matrix (Fin n) (Fin n) ℤ}
    (hB : IsSignedAdjacencyMatrix o T B) {m : ℕ} {D : Matrix (Fin m) (Fin m) ℤ}
    (h : SameExchangeType B D) :
    ∃ T' : Fin m → Arc (𝓡∂ 2) M, Function.Injective T' ∧ IsIdealTriangulation (range T') ∧
      IsSignedAdjacencyMatrix o T' D := by
  classical
  obtain ⟨e, hg⟩ := h
  suffices ∃ U : Fin m → TaggedArc (𝓡∂ 2) M, Function.Injective U ∧
      IsTaggedTriangulation (range U) ∧ IsTaggedSignedAdjacencyMatrix o U D by
    obtain ⟨U, hU, hUT, A₁, hA₁, hD⟩ := this
    obtain ⟨-, A, -, hA, hideal, huniq⟩ := hL.exists_associated hι hU hUT
    exact ⟨A, hA, hideal, huniq A₁ hA₁ ▸ hD⟩
  induction hg with
  | refl =>
    let Y : Fin m → FareySet.ArcOrbit C G := fun i => arcOrbit L (T (e.symm i))
    let j := Equiv.ofBijective _ (taggedOrbit_bijective L hι)
    let U : Fin m → TaggedArc (𝓡∂ 2) M := fun i => j.symm ((L.arcSystem hι).tag (Y i))
    have hrange : range (T ∘ e.symm) = range T := e.symm.surjective.range_comp T
    have hY : (L.arcSystem hι).IsTriangulation (range Y) := by
      have h := (isTriangulation_arcOrbit_iff L hι _).2 (hrange.symm ▸ hT)
      rwa [← range_comp] at h
    have hj : taggedOrbit L hι ∘ U = (L.arcSystem hι).tag ∘ Y :=
      funext fun i => j.apply_symm_apply _
    have hUtag : (L.arcSystem hι).IsTaggedTriangulation (range (taggedOrbit L hι ∘ U)) := by
      rw [hj, range_comp]
      exact ArcSystem.IsTriangulation.image_tag hY
    have hu : (L.arcSystem hι).unanimous (range (taggedOrbit L hι ∘ U)) = ∅ := by
      refine eq_empty_iff_forall_notMem.2 ?_
      rintro q ⟨⟨α, -, hqα⟩, hall⟩
      obtain ⟨hqe, hqP⟩ := α.notched_subset hqα
      obtain ⟨c, hc, hqc⟩ := (L.hasFlips_arcSystem hι).exists_mem_ends hY hqP hqe
      obtain ⟨i, rfl⟩ := hc
      exact ArcSystem.not_mem_notched_tag hqc (hall _ ⟨i, congrFun hj i⟩
        (ArcSystem.ends_subset_ends_tag _ hqc))
    have hass : IsAssociatedIdealTriangulation U (T ∘ e.symm) := by
      refine (isAssociatedIdealTriangulation_iff L hι U _).2
        ((ArcSystem.isAssociated_iff hUtag).2 fun i => ?_)
      rw [hu, ArcSystem.Tagged.toggle_empty]
      exact (congrFun hj i).symm
    refine ⟨U, j.symm.injective.comp (ArcSystem.tag_injective.comp
      ((arcOrbit_injective L).comp (hinj.comp e.symm.injective))), ?_, T ∘ e.symm, hass, ?_⟩
    · rw [← isTaggedTriangulation_taggedOrbit_iff L hι, ← range_comp]
      exact hUtag
    · obtain ⟨W, k, side, f, hl, ha, rfl⟩ := (hL.isSignedAdjacencyMatrix_iff hinj hT B).1 hB
      refine (hL.isSignedAdjacencyMatrix_iff (hinj.comp e.symm.injective) (hrange.symm ▸ hT) _).2
        ⟨W, k, side, e.symm.toEmbedding.trans f, hl,
          ⟨fun i s hs => ha.1 _ s hs, fun j hj => ?_⟩, ?_⟩
      · obtain ⟨i, rfl⟩ := ha.2 j hj
        exact ⟨e i, by simp⟩
      · ext a b
        simp
  | tail _ hstep ih =>
    obtain ⟨k, rfl⟩ := hstep
    obtain ⟨U, hU, hUT, hX⟩ := ih
    obtain ⟨-, -, ⟨γ, ⟨hγ, hγT⟩, -⟩, hflip⟩ :=
      taggedFlip_signedAdjacency_eq_matrixMutation_proved hS U hU hUT k
    have hU' := injective_update_of_isTaggedTriangulation hU hUT hγ hγT
    obtain ⟨-, ⟨X', hX', -⟩, -⟩ :=
      taggedFlip_signedAdjacency_eq_matrixMutation_proved hS _ hU' hγT k
    exact ⟨_, hU', hγT, hflip γ _ X' hγ hγT hX hX' ▸ hX'⟩

/-- **The cluster complex of a bordered surface is its tagged arc complex.**

Route: the published proof takes from its Theorem 7.9 and Proposition 7.10 that every tagged arc of
a tagged triangulation has one flip and that flips connect them, here `hasExchanges_taggedArc`, and
from its Lemma 9.7 that flips mutate the matrices, here
`taggedFlip_signedAdjacency_eq_matrixMutation_proved` (through
`IsPositiveLift.exists_of_sameExchangeType`).  Departures: it carries seeds along paths of flips, by
a proposition of Fomin and Zelevinsky and Theorem 9.17 on the cycles of flips, and tells the
variables apart by denominators and intersection numbers (Theorem 8.6).  Here the seeds come from
lengths in the universal cover, which do not depend on a path; a puncture is a cusp with a finite
period and a notch a second length at it.  Tagged arcs are tagged orbits of pairs of cusps
(`taggedOrbit_bijective`), tagged flips mutate seeds
(`Cluster.Farey.CuspModel.IsTaggedSeed.mutate`), different tagged arcs have different variables,
the integer length recognising an edge (`Cluster.Farey.exists_seedRule`), and
`Cluster.FlipSystem.SeedRule.exists_iso` turns this into the two isomorphisms. -/
theorem clusterComplex_iso_taggedArcComplex_proved {o : Manifold.Orientation (𝓡∂ 2) S}
    {M : Finset S} (hS : IsBordered o M) (hM : ¬ ((𝓡∂ 2).boundary S = ∅ ∧ M.card = 1)) :
    (∃ (n : ℕ) (T : Fin n → Arc (𝓡∂ 2) M), Function.Injective T ∧
      IsIdealTriangulation (Set.range T) ∧ ∃ B, IsSignedAdjacencyMatrix o T B) ∧
    ∀ {n : ℕ} (T : Fin n → Arc (𝓡∂ 2) M), Function.Injective T →
      IsIdealTriangulation (Set.range T) →
      (∀ U : Set (Arc (𝓡∂ 2) M), IsIdealTriangulation U → U.Finite ∧ U.ncard = n) ∧
      (∀ U : Set (TaggedArc (𝓡∂ 2) M), IsTaggedTriangulation U → U.Finite ∧ U.ncard = n) ∧
      (∃! B, IsSignedAdjacencyMatrix o T B) ∧
      (∀ B, IsSignedAdjacencyMatrix o T B → B.transpose = -B ∧
        ∀ (m : ℕ) (C : Matrix (Fin m) (Fin m) ℤ), SameExchangeType B C ↔
          ∃ T' : Fin m → Arc (𝓡∂ 2) M, Function.Injective T' ∧
            IsIdealTriangulation (Set.range T') ∧ IsSignedAdjacencyMatrix o T' C) ∧
      ∀ {P : Type u} [CoefficientSemifield P] {F : Type v} [Field F]
        [Algebra (MonoidAlgebra ℤ P) F] (S₀ A₁ : SemifieldSeed P F (Fin n)),
        S₀.Reachable A₁ → IsSignedAdjacencyMatrix o T A₁.B →
        ∃ (φ : {z : F // z ∈ S₀.clusterVariables} ≃ TaggedArc (𝓡∂ 2) M)
          (ψ : S₀.exchangeGraph ≃g taggedFlipGraph (𝓡∂ 2) M),
          (∀ s, s ∈ S₀.clusterComplex ↔ s.map φ.toEmbedding ∈ taggedArcComplex (𝓡∂ 2) M) ∧
            ∀ C, (ψ C).1 = φ '' SemifieldSeed.SeedClass.cluster C := by
  refine ⟨hS.exists_isIdealTriangulation, fun {n} T hinj hT => ?_⟩
  obtain ⟨G, C, _, _, _, E, _, _, _, p, cusp, κ, L, hL⟩ := hS.exists_isPositiveLift
  have := L.isFareyAction
  classical
  have hι := hS.hasEnoughEdges L
  refine ⟨fun U hU => ?_, fun U hU => ?_, hL.existsUnique_isSignedAdjacencyMatrix hinj hT,
    fun B hB => ⟨hB.transpose_eq_neg, fun m C => ⟨hL.exists_of_sameExchangeType hS hι hinj hT hB,
      fun ⟨T', hinj', hT', hC⟩ => hL.sameExchangeType hinj hT hinj' hT' hB hC⟩⟩,
    fun S₀ A₁ hA₁ hB => exists_iso_taggedArcComplex hS hM hι hinj hT hA₁
      ((hL.isSignedAdjacencyMatrix_iff hinj hT A₁.B).1 hB)⟩
  · obtain ⟨hfin, hcard⟩ := hL.finite_and_ncard_eq hU hT
    exact ⟨hfin, hcard.trans ((ncard_range_of_injective hinj).trans (Nat.card_fin n))⟩
  · obtain ⟨lab, hlab, rfl⟩ := (hasExchanges_taggedArc hS hM hι hinj hT).exists_labelling hU
    exact ⟨finite_range lab, (ncard_range_of_injective hlab).trans (Nat.card_fin n)⟩

end MarkedSurface
