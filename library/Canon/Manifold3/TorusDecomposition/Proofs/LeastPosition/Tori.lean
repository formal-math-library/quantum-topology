import Canon.Bridge.Proofs.JSJ.Cut
import Canon.Lemmas.NormalSurfaces.TorusFamily.Basic
import Canon.Manifold3.TorusDecomposition.Proofs.Slope
import Canon.Other.Proofs.Lemmas.Manifold.Pi1Injective

/-!
# The union of the tori of a decomposition

* `NormalSurfaces.TorusUniqueness.isPi1Injective_sUnion_tori`: it is injective on fundamental
  groups.
* `NormalSurfaces.TorusUniqueness.isMulTorsionFree_sUnion_tori`: its groups have no torsion.
* `NormalSurfaces.TorusUniqueness.not_isSimplyConnected_torus`: none of its components is simply
  connected.
-/

open Set Topology Function
open Manifold3 (IsTorusDecomposition)

namespace NormalSurfaces.TorusUniqueness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  {𝒯 : Set (Set M)}

/-- The union of the tori of a decomposition is injective on fundamental groups. -/
theorem isPi1Injective_sUnion_tori (h : IsTorusDecomposition I 𝒯) :
    Canon.IsPi1Injective (⋃₀ 𝒯) :=
  Canon.isPi1Injective_sUnion (TorusFamily.finite h)
    (fun _ hS => (TorusFamily.isCompact (TorusFamily.isIncompressibleTorus_of_mem h hS)).isClosed)
    (TorusFamily.pairwiseDisjoint h)
    fun _ hS => TorusFamily.isPi1Injective (TorusFamily.isIncompressibleTorus_of_mem h hS)

/-- The group of a torus of a decomposition at a point is that of the union there. -/
theorem nonempty_mulEquiv_sUnion_tori (h : IsTorusDecomposition I 𝒯) (y : ↥(⋃₀ 𝒯)) :
    Nonempty (FundamentalGroup ↥(⋃₀ 𝒯) y ≃* Multiplicative (ℤ × ℤ)) := by
  obtain ⟨y, T, hT, hy⟩ := y
  have hTi := TorusFamily.isIncompressibleTorus_of_mem h hT
  have hb := Canon.bijective_map_inclusion_of_connectedComponentIn_subset
    (subset_sUnion_of_mem hT) hy (Canon.connectedComponentIn_sUnion_subset (TorusFamily.finite h)
      (fun _ hS => (TorusFamily.isCompact (TorusFamily.isIncompressibleTorus_of_mem h hS)).isClosed)
      (TorusFamily.pairwiseDisjoint h) hT hy)
  obtain ⟨e⟩ := TorusFamily.nonempty_homeomorph hTi
  have he := Canon.fundamentalGroup_map_bijective_of_homeomorph e.symm ⟨y, hy⟩
  obtain ⟨g⟩ := nonempty_mulEquiv_torus (e.symm ⟨y, hy⟩)
  exact ⟨(MulEquiv.ofBijective _ hb).symm.trans ((MulEquiv.ofBijective _ he).trans g)⟩

/-- The groups of the union of the tori of a decomposition have no torsion. -/
theorem isMulTorsionFree_sUnion_tori (h : IsTorusDecomposition I 𝒯) (y : ↥(⋃₀ 𝒯)) :
    IsMulTorsionFree (FundamentalGroup ↥(⋃₀ 𝒯) y) :=
  let ⟨g⟩ := nonempty_mulEquiv_sUnion_tori h y
  g.injective.isMulTorsionFree g.toMonoidHom

omit [T2Space M] in
/-- A set homeomorphic to the torus is not simply connected. -/
theorem not_isSimplyConnected_torus {N : Type*} [TopologicalSpace N] {K : Set N}
    (e : Circle × Circle ≃ₜ K) : ¬ IsSimplyConnected K := by
  intro hK
  have := hK.simplyConnectedSpace
  have : SimplyConnectedSpace (Circle × Circle) := e.toHomotopyEquiv.simplyConnectedSpace
  obtain ⟨g⟩ := nonempty_mulEquiv_torus ((1 : Circle), (1 : Circle))
  have := g.symm.toEquiv.subsingleton
  exact not_subsingleton (Multiplicative (ℤ × ℤ)) this

omit [T2Space M] in
/-- A subset of the range whose image is injective on fundamental groups is so in the source. -/
theorem isPi1Injective_preimage {N : Type*} [TopologicalSpace N] {ι : N → M} (hι : IsEmbedding ι)
    {A : Set M} (hA : A ⊆ range ι) (hinj : Canon.IsPi1Injective A) :
    Canon.IsPi1Injective (ι ⁻¹' A) :=
  Canon.IsPi1Injective.of_image hι (by rwa [image_preimage_eq_of_subset hA])

end NormalSurfaces.TorusUniqueness
