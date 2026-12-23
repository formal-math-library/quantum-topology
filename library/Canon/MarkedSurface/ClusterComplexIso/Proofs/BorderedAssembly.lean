/-
The cluster complex of a bordered surface, on a universal cover.
-/
import Canon.Lemmas.Cluster.Farey.TaggedRule
import Canon.Lemmas.Cluster.SemifieldSeed.FlipSystemIso
import Canon.Lemmas.MarkedSurface.TaggedArc.Exchanges
import Canon.MarkedSurface.TaggedArc.Associated.Proofs
import Canon.MarkedSurface.TaggedArc.Complex

/-!
# The cluster complex of a bordered surface on a universal cover

The tagged arcs of a bordered surface form a system of exchanges as soon as no puncture is the only
marked point. The rule for seeds of tagged arcs then gives the bijection of the cluster variables
with the tagged arcs and the isomorphism of the exchange graph with the graph of tagged flips.

* `MarkedSurface.exists_iso_taggedArcComplex`: the bijection and the isomorphism.
-/

open scoped Manifold ContDiff
open Set Cluster Cluster.FlipSystem ClusterAlgebra

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]
  {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {G C E κ : Type*}
  [Group G] [CircularOrder C] [MulAction G C] [FareySet.IsFareyAction G C] [TopologicalSpace E]
  [MulAction G E] [SimplyConnectedSpace E] {p : E → {x : S // x ∉ (↑M : Set S)}}
  {cusp : C → Filter E} [DecidableEq κ] {L : FareySet.IdealTriangulation G p cusp κ}

/-- A seed whose matrix is that of an ideal triangulation gives the bijection with the tagged arcs
and the isomorphism with the graph of tagged flips. -/
theorem exists_iso_taggedArcComplex (hS : IsBordered o M)
    (hM : ¬ ((𝓡∂ 2).boundary S = ∅ ∧ M.card = 1))
    (hι : L.HasEnoughEdges) {n : ℕ} {T : Fin n → Arc (𝓡∂ 2) M} (hinj : Function.Injective T)
    (hT : IsIdealTriangulation (range T)) {P : Type*} [CoefficientSemifield P] {F : Type*}
    [Field F] [Algebra (MonoidAlgebra ℤ P) F] {S₀ A₁ : SemifieldSeed P F (Fin n)}
    (hA₁ : S₀.Reachable A₁)
    (hB : FareySet.IsArcMatrix κ p cusp (fun i => arcOrbit L (T i)) A₁.B) :
    ∃ (φ : {z : F // z ∈ S₀.clusterVariables} ≃ TaggedArc (𝓡∂ 2) M)
      (ψ : S₀.exchangeGraph ≃g taggedFlipGraph (𝓡∂ 2) M),
      (∀ s, s ∈ S₀.clusterComplex ↔ s.map φ.toEmbedding ∈ taggedArcComplex (𝓡∂ 2) M) ∧
      ∀ C, (ψ C).1 = φ '' SemifieldSeed.SeedClass.cluster C := by
  have hb := taggedOrbit_bijective L hι
  have hr := hasExchanges_taggedArc hS hM hι hinj hT
  let j := Equiv.ofBijective _ hb
  have htri : (L.arcSystem hι).IsTriangulation (range fun i => arcOrbit L (T i)) := by
    have h := (isTriangulation_arcOrbit_iff L hι _).2 hT
    rwa [← range_comp] at h
  have hinj' : Function.Injective fun i => arcOrbit L (T i) := (arcOrbit_injective L).comp hinj
  let lab : Fin n → TaggedArc (𝓡∂ 2) M := fun i => j.symm ((L.arcSystem hι).tag (arcOrbit L (T i)))
  have hj : ∀ i, taggedOrbit L hι (lab i) = (L.arcSystem hι).tag (arcOrbit L (T i)) := fun i =>
    j.apply_symm_apply _
  have hlab : IsLabelling TaggedArc.Compatible lab := by
    refine ⟨j.symm.injective.comp (ArcSystem.tag_injective.comp hinj'),
      (isTaggedTriangulation_taggedOrbit_iff L hι _).1 ?_⟩
    rw [← range_comp, show taggedOrbit L hι ∘ lab =
      (L.arcSystem hι).tag ∘ fun i => arcOrbit L (T i) from funext hj, range_comp]
    exact ArcSystem.IsTriangulation.image_tag htri
  obtain ⟨φ, IsSeed, hrule, h₁⟩ := Farey.exists_seedRule hr hb.1
    (fun Z hZ => (isTaggedTriangulation_taggedOrbit_iff L hι Z).2 hZ) hinj' htri hB hlab hj
  obtain ⟨e, ψ, hc, hψ, -⟩ := hrule.exists_iso hr h₁ hA₁ (p := IsTaggedTriangulation)
    (fun X => Iff.rfl) (taggedFlipGraph (𝓡∂ 2) M) fun X Y => Iff.rfl
  exact ⟨e, ψ, hc, hψ⟩

end MarkedSurface
