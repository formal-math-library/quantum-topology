/-
The homotopy classes of diffeomorphisms of a punctured surface are the symmetries of its Farey set.
-/
import Canon.Bridge.Proofs.Surface.PuncturedHomeoComparison
import Canon.Lemmas.QuantumTeichmuller.Proofs.MappingClassSymmetry

/-!
# Homotopy classes of diffeomorphisms as symmetries of the Farey set

Chekhov and Fock (p. 2) define the mapping class group of a punctured surface as the group of the
homotopy classes of its orientation-preserving diffeomorphisms.  Sending a diffeomorphism to the
action of its lifts on the cusps of the universal cover is an isomorphism from this group onto the
symmetries of the Farey set modulo the deck transformations.

## Main result

* `FareySet.IdealTriangulation.exists_mulEquiv_homotopyClasses`: the isomorphism.
-/

open Surface
open scoped Manifold ContDiff

namespace FareySet.IdealTriangulation

variable {S E : Type*} [TopologicalSpace S] [TopologicalSpace E] {G C ι : Type*} [Group G]
  [CircularOrder C] [MulAction G C] [MulAction G E] [SimplyConnectedSpace E] {p : E → S}
  {cusp : C → Filter E} [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
  {o : Manifold.Orientation (𝓡 2) S}

/-- **The homotopy classes of diffeomorphisms of a punctured surface are the symmetries of its Farey
set modulo the deck transformations.**  Let the smooth surface `S` have an ideal triangulation.
Let `D` be the group of the diffeomorphisms of `S` that preserve orientation, and `N` the normal
subgroup of those homotopic to the identity.  Every lift of a member of `D` to the universal cover
acts on the cusps by a symmetry of the Farey set, and sending the diffeomorphism to this symmetry is
an isomorphism from the group `D ⧸ N` of the homotopy classes. -/
theorem exists_mulEquiv_homotopyClasses (T : IdealTriangulation G p cusp ι) :
    ∃ (D : Subgroup (S ≃ₜ S)) (N : Subgroup D) (_ : N.Normal)
      (Θ : D ⧸ N ≃* orderNormalizer G C ⧸ deckSymmetries G C),
      (∀ f, f ∈ D ↔ ∃ d : S ≃ₘ⟮𝓡 2, 𝓡 2⟯ S, d.toHomeomorph = f ∧ o.Preserves o f) ∧
      (∀ f : D, f ∈ N ↔ ((f : S ≃ₜ S) : C(S, S)).Homotopic (.id S)) ∧
      ∀ (f : D) (Ψ : E ≃ₜ E), (∀ e, p (Ψ e) = (f : S ≃ₜ S) (p e)) →
        ∃ Φ : orderNormalizer G C,
          (∀ c, Filter.map Ψ (cusp c) = cusp ((Φ : Equiv.Perm C) c)) ∧ Θ f = Φ := by
  obtain ⟨H, N, hN, Θ, hH, hN', hΘ⟩ := T.exists_mulEquiv_orderNormalizer (o := o)
  obtain ⟨n, T₀, -⟩ := T.exists_surface
  have : ConnectedSpace S := T.isQuotientCoveringMap.surjective.connectedSpace
    T.isQuotientCoveringMap.continuous
  obtain ⟨g, m, hS, hgm⟩ := T₀.exists_isOfType_of_isPlanarAt fun s =>
    ⟨chartAt _ s, mem_chart_source _ s⟩
  obtain rfl : H = homeoGroup o ∅ := Subgroup.ext fun φ => (hH φ).trans
    ⟨fun h => ⟨h, fun x hx => by
      rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
      exact hx.elim, Set.image_empty _⟩, fun h => h.1⟩
  obtain rfl : N = Homeomorph.isotopicToOne (homeoGroup o ∅) := Subgroup.ext fun φ => by
    rw [hN', Homeomorph.mem_isotopicToOne]
    refine ⟨fun ⟨F, hF, h0, h1⟩ => ?_, fun h => ?_⟩
    · exact HomeoMod.mk_eq_mk_iff.1 (exists_mem_homeoGroup_of_isotopic (ψ := 1) φ
        (Homeomorph.isotopicThrough_iff.2
          ⟨F, h0, h1, fun t => ⟨(hF t).homeomorph, trivial, fun _ => rfl⟩⟩)).2.symm
    · obtain ⟨F, h0, h1, hF⟩ := Homeomorph.isotopicThrough_iff.1 h
      exact ⟨F, fun t => (hF t).elim fun k hk => (funext hk.2 : ⇑k = _) ▸ k.isHomeomorph, h0, h1⟩
  refine ⟨diffeoGroup o ∅, smoothIsotopicToOne o ∅, inferInstance,
    (MulEquiv.ofBijective (Mod.toHomeoMod o ∅) (hS.bijective_toHomeoMod hgm)).trans Θ,
    fun f => ⟨fun h => ⟨⟨f.toEquiv, h.1.1.1, h.1.1.2.1⟩, Homeomorph.ext fun _ => rfl, h.1.1.2.2⟩,
      ?_⟩, fun f => ⟨fun h => ?_, hS.mem_smoothIsotopicToOne_of_homotopic hgm⟩, fun f Ψ hΨ => ?_⟩
  · rintro ⟨d, rfl, h⟩
    exact mem_diffeoGroup_empty d.contMDiff d.symm.contMDiff h
  · exact (SmoothIsotopicThrough.isotopicThrough h).homotopic
  · exact (hΘ ⟨f, diffeoGroup_le_homeoGroup ∅ f.2⟩).2 Ψ hΨ

end FareySet.IdealTriangulation
