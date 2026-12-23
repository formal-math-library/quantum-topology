/-
The cluster complex of a closed surface with one marked point, on a universal cover.
-/
import Canon.Lemmas.Cluster.Farey.TaggedRule
import Canon.Lemmas.Cluster.SemifieldSeed.FlipSystemIso
import Canon.Lemmas.MarkedSurface.ClosedBordered
import Canon.MarkedSurface.TaggedArc.Complex
import Canon.MarkedSurface.TaggedArc.Proofs.OncePuncturedExchanges
import Canon.MarkedSurface.TaggedArc.Proofs.PositiveLift

/-!
# The cluster complex of a closed surface with one marked point

On a closed surface with one marked point no loop encloses an arc, so the arcs, as plain tagged
orbits of pairs of cusps, form a system of exchanges. The rule for seeds of tagged arcs then
gives the bijection of the cluster variables with the arcs and the isomorphism of the exchange
graph with the flip graph.

* `MarkedSurface.exists_iso_arcComplex`: the bijection and the isomorphism.
* `MarkedSurface.ncard_idealTriangulation_of_isOfType`: `6 g - 3` arcs in each ideal triangulation.
-/

open scoped Manifold
open Cluster Cluster.FlipSystem ClusterAlgebra

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) 1 S] [T2Space S] [CompactSpace S] {g : ℕ} {x₀ : S}
  {G C E ι : Type*} [Group G] [CircularOrder C] [MulAction G C] [TopologicalSpace E]
  [MulAction G E] [SimplyConnectedSpace E]
  {p : E → {x : S // x ∉ (↑({x₀} : Finset S) : Set S)}} {cusp : C → Filter E}
  (T : FareySet.IdealTriangulation G p cusp ι) [FareySet.IsFareyAction G C]

/-- The arcs as orbits of pairs of cusps. -/
noncomputable def arcOrbitEquiv : Arc (𝓡∂ 2) ({x₀} : Finset S) ≃ FareySet.ArcOrbit C G :=
  Equiv.ofBijective _ (arcOrbit_bijective T)

/-- A seed whose matrix is that of an ideal triangulation gives the bijection with the arcs and
the isomorphism with the flip graph. -/
theorem exists_iso_arcComplex (hS : Surface.IsOfType S g 0 0) [DecidableEq ι]
    {n : ℕ} {A : Fin n → Arc (𝓡∂ 2) ({x₀} : Finset S)} (hinj : Function.Injective A)
    (hA : IsIdealTriangulation (Set.range A)) {P : Type*} [CoefficientSemifield P] {F : Type*}
    [Field F] [Algebra (MonoidAlgebra ℤ P) F] {S₀ A₁ : SemifieldSeed P F (Fin n)}
    (hA₁ : S₀.Reachable A₁)
    (hB : FareySet.IsArcMatrix ι p cusp (fun i => arcOrbit T (A i)) A₁.B) :
    ∃ (e : {z : F // z ∈ S₀.clusterVariables} ≃ Arc (𝓡∂ 2) ({x₀} : Finset S))
      (ψ : S₀.exchangeGraph ≃g flipGraph (𝓡∂ 2) ({x₀} : Finset S)),
      (∀ s, s ∈ S₀.clusterComplex ↔
        s.map e.toEmbedding ∈ arcComplex (𝓡∂ 2) ({x₀} : Finset S)) ∧
      ∀ C, (ψ C).1 = e '' SemifieldSeed.SeedClass.cluster C := by
  obtain ⟨m, T₀, -⟩ := T.exists_liesOver
  have hfin : Finite ι := T₀.finite_edges
  have := T.subsingleton_cuspOrbit (by simp)
  have hι := T.hasEnoughEdges_of_subsingleton
  have he : ∀ a b, a.Compatible b ↔
      FareySet.ArcOrbit.Compatible (arcOrbitEquiv T a) (arcOrbitEquiv T b) := fun a b =>
    (compatible_arcOrbit_iff T a b).symm
  have hn : n = 6 * g - 3 := by
    have := ncard_isIdealTriangulation_of_oncePunctured T (arcOrbitEquiv T) hS he hfin hA
    rwa [Set.ncard_range_of_injective hinj, Nat.card_fin] at this
  subst hn
  have hr := hasExchanges_arc_of_oncePunctured T (arcOrbitEquiv T) hS he hfin
  have hj : Function.Injective fun a => (T.arcSystem hι).tag (arcOrbit T a) :=
    ArcSystem.tag_injective.comp (arcOrbit_injective T)
  obtain ⟨φ, IsSeed, hrule, h₁⟩ := Farey.exists_seedRule hr hj
    (fun X hX => by
      rw [← Set.image_image]
      exact ArcSystem.IsTriangulation.image_tag
        ((isIdealTriangulation_iff_image_arcOrbit T X).1 hX))
    (Y := fun i => arcOrbit T (A i)) ((arcOrbit_injective T).comp hinj)
    (by
      have h := (isIdealTriangulation_iff_image_arcOrbit T _).1 hA
      rwa [← Set.range_comp] at h)
    hB (lab₁ := A) ⟨hinj, hA⟩ fun _ => rfl
  obtain ⟨e, ψ, hc, hψ, -⟩ := hrule.exists_iso hr (A₁ := A₁) (T₁ := A) h₁ hA₁
    (p := IsIdealTriangulation) (fun X => Iff.rfl) (flipGraph (𝓡∂ 2) ({x₀} : Finset S))
    fun X Y => Iff.rfl
  exact ⟨e, ψ, hc, hψ⟩

section

open scoped ContDiff

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)] {g : ℕ}

/-- The ideal triangulations of a closed surface of genus `g` with one marked point have `6 g - 3`
arcs. -/
theorem ncard_idealTriangulation_of_isOfType (o : Manifold.Orientation (𝓡∂ 2) S) (hg : 1 ≤ g)
    (hS : Surface.IsOfType S g 0 0) (x₀ : S) {X : Set (Arc (𝓡∂ 2) ({x₀} : Finset S))}
    (hX : IsIdealTriangulation X) : X.ncard = 6 * g - 3 := by
  obtain ⟨G, C, _, _, _, E, _, _, _, p, cusp, ι, T, -⟩ :=
    (isBordered_of_isOfType o hg hS (Finset.singleton_nonempty x₀)).exists_isPositiveLift
  have := T.isFareyAction
  obtain ⟨m, T₀, -⟩ := T.exists_liesOver
  exact ncard_isIdealTriangulation_of_oncePunctured T (arcOrbitEquiv T) hS
    (fun a b => (compatible_arcOrbit_iff T a b).symm) T₀.finite_edges hX

end

end MarkedSurface
