import Canon.Lemmas.Braid.ClosureSurgeryBasic
import Canon.Lemmas.Manifold.OpensDiffeomorph
import Canon.ReshetikhinTuraev.Invariant

/-!
# The Reshetikhin–Turaev invariant and orientation-preserving diffeomorphisms

A diffeomorphism of oriented three-manifolds, possibly modelled on different spaces, restricts to
orientation-preserving diffeomorphisms of the connected components, so it carries the
Reshetikhin–Turaev invariants of one manifold to those of the other.

## Main results

* `ReshetikhinTuraev.IsInvariant.map_diffeomorph`
* `ReshetikhinTuraev.isInvariant_overEuclidean_iff`: the change from the half-space model.
-/

universe w v u

open CategoryTheory MonoidalCategory Set
open scoped Manifold ContDiff

namespace ReshetikhinTuraev

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C} {D : k}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M'] {o' : Manifold.Orientation I' M'}

/-- An orientation-preserving diffeomorphism onto a three-manifold carries the invariants of the
source to invariants of the target. -/
theorem IsInvariant.map_diffeomorph (Φ : M ≃ₘ^∞⟮I, I'⟯ M') (hΦ : o.Preserves o' Φ)
    (hE : Module.finrank ℝ E' = 3) {z : k} (h : IsInvariant k θ D M o z) :
    IsInvariant k θ D M' o' z := by
  obtain ⟨hC, hD, -, hM, τ, hτ, rfl⟩ := h
  have hf : Continuous Φ := Φ.continuous
  have hg : Continuous Φ.symm := Φ.symm.continuous
  let e : ConnectedComponents M' ≃ ConnectedComponents M :=
    { toFun := hg.connectedComponentsMap
      invFun := hf.connectedComponentsMap
      left_inv := fun c => by
        obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c
        simp [Continuous.connectedComponentsMap_mk]
      right_inv := fun c => by
        obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
        simp [Continuous.connectedComponentsMap_mk] }
  refine ⟨hC, hD, hE, Φ.toHomeomorph.compactSpace, τ ∘ e, fun c => ?_,
    (finprod_comp_equiv e).symm⟩
  obtain ⟨U, hU, n, w, hw, hv⟩ := hτ (e c)
  let U' : TopologicalSpace.Opens M' :=
    ⟨Φ.symm ⁻¹' U, U.isOpen.preimage hg⟩
  have himg : Φ '' U = U' := Φ.toEquiv.image_eq_preimage_symm _
  obtain ⟨Ψ, hΨ⟩ := Manifold.exists_diffeomorph_opens (V := U) (U := U')
    (fun x _ => Φ.isLocalDiffeomorph x) Φ.injective.injOn himg
  refine ⟨U', ?_, n, w, hw.of_diffeomorphic ⟨Ψ, ?_⟩, hv⟩
  · ext y
    show Φ.symm y ∈ (U : Set M) ↔ _
    rw [hU]
    exact ⟨fun h => e.injective (by simpa [e, Continuous.connectedComponentsMap_mk] using h),
      fun h => by
        have h' : ConnectedComponents.mk y = c := h
        subst h'
        rfl⟩
  · exact Manifold.Orientation.preserves_restrictOpens_of_comp hΨ
      (fun v => Ψ.mdifferentiable (by simp) v) (fun x _ => Φ.mdifferentiable (by simp) x)
      fun x _ => hΦ x

/-- A three-manifold over the half-space has the invariants of the same manifold charted over
Euclidean space. -/
theorem isInvariant_overEuclidean_iff {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace 3) N] [BoundarylessManifold (𝓡∂ 3) N]
    [IsManifold (𝓡∂ 3) ∞ N] (p : Manifold.Orientation (𝓡∂ 3) N) (z : k) :
    IsInvariant k θ D (Manifold.OverEuclidean 3 N) (Manifold.OverEuclidean.orientation 3 p) z ↔
      IsInvariant k θ D N p z :=
  ⟨IsInvariant.map_diffeomorph (Manifold.OverEuclidean.diffeomorph 3 N ∞).symm
      (Manifold.ModelChange.preserves_equiv_symm (Manifold.contMDiffOn_halfSpaceInterior 3 1)
        (Manifold.contMDiffOn_halfSpaceInterior_symm 3 1) p) finrank_euclideanSpace_fin,
    IsInvariant.map_diffeomorph (Manifold.OverEuclidean.diffeomorph 3 N ∞)
      (Manifold.ModelChange.preserves_equiv (Manifold.contMDiffOn_halfSpaceInterior 3 1)
        (Manifold.contMDiffOn_halfSpaceInterior_symm 3 1) p) finrank_euclideanSpace_fin⟩

end ReshetikhinTuraev
