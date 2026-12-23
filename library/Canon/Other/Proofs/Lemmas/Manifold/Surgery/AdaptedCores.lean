import Canon.Other.Proofs.Lemmas.Manifold.Link.CoresLinkingCocycle
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.AdaptedSetup

/-!
# The cores inside an adapted subdivision

When the cores and a further link are carried onto full subcomplexes of a subdivision, the cores
alone are carried onto a full subcomplex, and the complement of the surgery link maps onto the
complement of that subcomplex.

## Main results

* `Canon.Triangulation.simplex_biUnion_of_disjoint`
* `Canon.Link.IsSurgeryGluing.exists_coresComplementHomeomorph`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Canon

namespace Triangulation

variable {M : Type*} [TopologicalSpace M] (T : Triangulation M) {ι : Type*}
  {Q : ι → Finset (Fin T.numVertices)}

/-- A face contained in two vertex sets has a point in both of their subcomplexes. -/
theorem not_disjoint_simplex {t : Finset (Fin T.numVertices)} (ht : t ∈ T.complex.faces)
    {s s' : Finset (Fin T.numVertices)} {v : Fin T.numVertices} (hv : v ∈ t) (hs : v ∈ s)
    (hs' : v ∈ s') : ¬ Disjoint (T.simplex s) (T.simplex s') := by
  classical
  have hf : ({v} : Finset (Fin T.numVertices)) ∈ T.complex.faces :=
    (T.complex.isRelLowerSet_faces ht).2 (Finset.singleton_subset_iff.2 hv)
      (Finset.singleton_nonempty v)
  have hmem : ∀ r : Finset (Fin T.numVertices), v ∈ r → Pi.single v (1 : ℝ) ∈ closedSimplex r :=
    fun r hr => ⟨single_mem_stdSimplex ℝ v, fun w hw =>
      Pi.single_eq_of_ne (fun e : w = v => hw (e ▸ hr)) 1⟩
  let y : geometricRealization T.complex :=
    ⟨Pi.single v 1, mem_iUnion₂.2 ⟨_, hf, hmem _ (Finset.mem_singleton_self v)⟩⟩
  exact fun hd => disjoint_left.1 hd ⟨y, hmem s hs, rfl⟩ ⟨y, hmem s' hs', rfl⟩

/-- Part of a disjoint family of full subcomplexes spans a full subcomplex. -/
theorem simplex_biUnion_of_disjoint [Fintype ι]
    (hd : ∀ a b, a ≠ b → Disjoint (T.simplex (Q a)) (T.simplex (Q b)))
    (hface : ∀ t ∈ T.complex.faces, t ⊆ Finset.univ.biUnion Q → ∃ a, t ⊆ Q a) (S : Finset ι) :
    T.simplex (S.biUnion Q) = (⋃ a ∈ S, T.simplex (Q a)) ∧
      ∀ t ∈ T.complex.faces, t ⊆ S.biUnion Q → ∃ a ∈ S, t ⊆ Q a := by
  classical
  have hpart : ∀ t ∈ T.complex.faces, t ⊆ S.biUnion Q → ∃ a ∈ S, t ⊆ Q a := fun t ht hts => by
    obtain ⟨a, ha⟩ := hface t ht (hts.trans (Finset.biUnion_subset_biUnion_of_subset_left _
      (Finset.subset_univ S)))
    obtain ⟨v, hv⟩ := (T.complex.isRelLowerSet_faces ht).1
    obtain ⟨b, hb, hvb⟩ := Finset.mem_biUnion.1 (hts hv)
    obtain rfl : a = b := by
      by_contra hab
      exact T.not_disjoint_simplex ht hv (ha hv) hvb (hd a b hab)
    exact ⟨a, hb, ha⟩
  refine ⟨Subset.antisymm ?_ (iUnion₂_subset fun a ha => ?_), hpart⟩
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨t, ht, hyt⟩ := mem_iUnion₂.1 y.2
    have hne : (t ∩ S.biUnion Q).Nonempty := by
      by_contra hne
      refine one_ne_zero (α := ℝ) (hyt.1.2.symm.trans (Finset.sum_eq_zero fun v _ => ?_))
      by_cases hv : v ∈ t
      · exact hy.2 v fun h => hne ⟨v, Finset.mem_inter.2 ⟨hv, h⟩⟩
      · exact hyt.2 v hv
    obtain ⟨a, ha, hta⟩ := hpart _ ((T.complex.isRelLowerSet_faces ht).2
      Finset.inter_subset_left hne) Finset.inter_subset_right
    refine mem_iUnion₂.2 ⟨a, ha, y, ⟨hy.1, fun v hv => ?_⟩, rfl⟩
    by_cases hv' : v ∈ t
    · exact hy.2 v fun h => hv (hta (Finset.mem_inter.2 ⟨hv', h⟩))
    · exact hyt.2 v hv'
  · refine image_mono fun y hy => ⟨hy.1, fun v hv => hy.2 v fun h => hv ?_⟩
    exact Finset.mem_biUnion.2 ⟨a, ha, h⟩

end Triangulation

namespace Link

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M} {L : Link}
  {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : SphereThree → M}
  {σ : Fin L.numComponents → ℝ × ℂ → M}

/-- A homeomorphism carrying the new cores onto a set carries the complement of the link onto the
complement of that set. -/
theorem IsSurgeryGluing.exists_coresComplementHomeomorph (g : L.IsSurgeryGluing o τ ψ σ)
    (h : M ≃ₜ M) {C : Set M} (hC : h '' ⋃ i, range (fun t => σ i (t, 0)) = C) :
    ∃ e : ↥(L.sphereImage)ᶜ ≃ₜ ↥Cᶜ, ∀ q, (e q : M) = h (ψ q) := by
  obtain ⟨e, he⟩ := g.exists_exteriorHomeomorph
  have hC' : h '' (tubeCores σ)ᶜ = Cᶜ := by
    rw [image_compl_eq h.bijective, ← hC]
    rfl
  exact ⟨e.trans ((h.image _).trans (Homeomorph.setCongr hC')), fun q => congrArg h (he q)⟩

end Link

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] (T : SmoothTriangulation 3 M) {L U : Link}
  {δ : Fin L.numComponents → ℝ} {ψ : SphereThree → M}
  {σ : Fin L.numComponents → ℝ × ℂ → M}
  {τU : Fin U.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
  {Q : Fin L.numComponents ⊕ Fin U.numComponents → Finset (Fin T.numVertices)}

end Canon

end
