/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.Boundary.LeadingTensor
import Canon.Lemmas.QuantumTrace.Naturality.FlatModel
import Canon.Lemmas.Skein.Closure.Span

/-!
# The triangular decomposition stays injective with coefficients in a module

The triangular decomposition `ρ` of the stated skein algebra of a smoothly triangulated surface
is injective (`Skein.IsTriangularDecomposition.injective_of_forall_ofSide`,
`Skein.IsTriangularDecomposition.injective_ofSide`).  The proof by leading terms gives more: for
every module `L` over the ground ring the map `ρ ⊗ id_L` is injective.  This file proves it, in
the same two steps: for the glued space of the triangles of a labelling of sides, where the
plus normal tangles of the closures give a spanning family with pairwise different leading
terms, and then for every smoothly triangulated surface, which is diffeomorphic to such a glued
space by a diffeomorphism that carries faces to faces.

The splitting theorem uses this with `L` the stated skein module of the components of the
surface that do not meet the two glued edges: these components need not have a triangulation.

## Main statements

* `Skein.IsTriangularDecomposition.rTensor_injective_ofSide`: the glued spaces of triangles.
* `Skein.IsTriangularDecomposition.exists_linearEquiv_comp_eq_of_faceMap`: the commutative
  square of the triangular decompositions of two surfaces matched by a diffeomorphism that
  carries faces to faces.
* `Skein.IsTriangularDecomposition.rTensor_injective`: the triangular decomposition of a
  smoothly triangulated surface is injective after the tensor product with any module.
* `Skein.IsTriangularDecomposition.rTensor_injective_of_comp_eq`: so is every linear map
  through which a triangular decomposition factors.
-/

open Function
open scoped Manifold ContDiff TensorProduct

noncomputable section

universe u v t

namespace Skein

open Surface Surface.IdealTriangulation Surface.IdealRealization Surface.ClosurePattern

/-- **The triangular decomposition of a glued space of ideal triangles is injective with
coefficients in a module.**  Let `ρ₀` be the triangular decomposition of the stated skein
algebra of the glued space of a labelling of the sides of finitely many ideal triangles, for its
triangulation by its triangles, read on the model triangle.  Then `ρ₀ ⊗ id_L` is injective for
every module `L` over the ground ring: the members of the family which comes from the plus
normal tangles of the normal multicurves of the closures are plus normal of pairwise different
types, and their classes span the stated skein module. -/
theorem IsTriangularDecomposition.rTensor_injective_ofSide {ι : Type u} [Finite ι] {E : Type t}
    {side : ι → Fin 3 → E} [hs : Fact (SideLeTwo side)] {hsurj : ∀ e, ∃ i k, side i k = e}
    {R : Type*} [CommRing R] {r : Rˣ}
    {ρ₀ : StatedSkein (IdealRealization.orientation (side := side)) R r →ₐ[R]
      ⨂[R] _ : ι, StatedSkein ModelTriangle.orientation.{u} R r}
    (hρ₀ : IsTriangularDecomposition (IdealTriangulation.ofSide side hsurj hs.out)
      ModelTriangle.triangulation.{u} ρ₀) (L : Type*) [AddCommGroup L] [Module R L] :
    Injective (ρ₀.toLinearMap.rTensor L) := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨w, rfl⟩ : ∃ w : Rˣ, r = w⁻¹ := ⟨r⁻¹, (inv_inv r).symm⟩
  have hχ := IdealTriangulation.isFaceMapFamily_ofSide.{u} hsurj hs.out
  obtain ⟨ι', x, k, hk, hmem⟩ := exists_forall_mk_mem_span_isMember hsurj hχ R w⁻¹
  refine hρ₀.rTensor_injective_of_span_isPlusNormal hχ
    (ι := {p : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization side) × (E → ℕ × ℕ) //
      IsMember hsurj _ x k p.1 p.2})
    (fun p => p.1.1) (fun p => p.1.2)
    (fun p p' h => by
      have h' : p.1.2 = p'.1.2 := h
      exact Subtype.ext (Prod.ext (IsMember.eq hχ hk p.2 (h'.symm ▸ p'.2)) h'))
    (fun p => by
      obtain ⟨num, hev, c, -, -, -, hpn, -⟩ := p.2
      exact hpn) ?_ L
  rw [eq_top_iff, ← StatedSkein.span_range_mk orientation R w⁻¹]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨T, rfl⟩
  refine Submodule.span_mono ?_ (hmem T)
  rintro _ ⟨X, ν, hX, -, rfl⟩
  exact ⟨⟨(X, ν), hX⟩, rfl⟩

section Square

variable {R : Type*} [CommRing R] {r : Rˣ}
  {S₁ S₂ D₁ D₂ : Type u} [TopologicalSpace S₁] [ChartedSpace (EuclideanHalfSpace 2) S₁]
  [IsManifold (𝓡∂ 2) ∞ S₁] [TopologicalSpace S₂] [ChartedSpace (EuclideanHalfSpace 2) S₂]
  [IsManifold (𝓡∂ 2) ∞ S₂] [TopologicalSpace D₁] [ChartedSpace (EuclideanHalfSpace 2) D₁]
  [IsManifold (𝓡∂ 2) ∞ D₁] [TopologicalSpace D₂] [ChartedSpace (EuclideanHalfSpace 2) D₂]
  [IsManifold (𝓡∂ 2) ∞ D₂] {o₁ : Manifold.Orientation (𝓡∂ 2) S₁}
  {o₂ : Manifold.Orientation (𝓡∂ 2) S₂} {o₁' : Manifold.Orientation (𝓡∂ 2) D₁}
  {o₂' : Manifold.Orientation (𝓡∂ 2) D₂} {F₁ E₁ F₂ E₂ : Type*}
  {lam₁ : IdealTriangulation S₁ F₁ E₁} {lam₂ : IdealTriangulation S₂ F₂ E₂}
  {τ₁ : IdealTriangulation D₁ Unit (Fin 3)} {τ₂ : IdealTriangulation D₂ Unit (Fin 3)}
  {ρ₁ : StatedSkein o₁ R r →ₐ[R] ⨂[R] _ : F₁, StatedSkein o₁' R r}
  {ρ₂ : StatedSkein o₂ R r →ₐ[R] ⨂[R] _ : F₂, StatedSkein o₂' R r}
  {j : S₁ → S₂} {k : S₂ → S₁}

/-- **The square of two triangular decompositions matched by a diffeomorphism.**  Let `j` be an
orientation-preserving diffeomorphism, with inverse `k`, between two surfaces with the smooth
ideal triangulations `lam₁` and `lam₂`, which carries every face `f` of `lam₁` to the face `σ f`
of `lam₂`, the two faces being matched by a homeomorphism of the ideal triangle.  Then the
triangular decompositions `ρ₁` and `ρ₂` of the stated skein algebras, read on two ideal
triangles, fit into a commutative square `ρ₂ ∘ J = Λ ∘ ρ₁` with linear equivalences `J` of the
stated skein modules of the surfaces and `Λ` of the tensor products over the faces. -/
theorem IsTriangularDecomposition.exists_linearEquiv_comp_eq_of_faceMap
    (hρ₁ : IsTriangularDecomposition lam₁ τ₁ ρ₁) (hρ₂ : IsTriangularDecomposition lam₂ τ₂ ρ₂)
    (σ : F₁ ≃ F₂) (h1 : ∀ x, k (j x) = x) (h2 : ∀ y, j (k y) = y)
    (hj : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ j) (hk : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ k)
    (ho : o₁.Preserves o₂ j) (ho' : o₂.Preserves o₁ k)
    (hface : ∀ f, ∃ β : idealTriangle ≃ₜ idealTriangle,
      ∀ x, j (lam₁.faceMap f x) = lam₂.faceMap (σ f) (β x)) :
    ∃ (J : StatedSkein o₁ R r ≃ₗ[R] StatedSkein o₂ R r)
      (Λ : (⨂[R] _ : F₁, StatedSkein o₁' R r) ≃ₗ[R] ⨂[R] _ : F₂, StatedSkein o₂' R r),
      ρ₂.toLinearMap ∘ₗ J.toLinearMap = Λ.toLinearMap ∘ₗ ρ₁.toLinearMap := by
  choose β hβ using hface
  obtain ⟨-, -, B, -, -, hL⟩ :=
    hρ₁.exists_algEquiv_apply_mk_mapEmbedding hρ₂ σ h1 h2 hj hk ho ho' β hβ
  have hjm : IsMarkedEmbedding o₁ o₂ ((𝓡∂ 2).boundary S₁) ((𝓡∂ 2).boundary S₂) j :=
    .of_inverse h1 h2 hj hk ho ho'
  have hkm : IsMarkedEmbedding o₂ o₁ ((𝓡∂ 2).boundary S₂) ((𝓡∂ 2).boundary S₁) k :=
    .of_inverse h2 h1 hk hj ho' ho
  obtain ⟨J, hJ, -⟩ := StatedSkein.exists_algEquiv_mapEmbedding hjm hkm h1 h2 R r
  refine ⟨J.toLinearEquiv, (PiTensorProduct.congr fun f => (B f).toLinearEquiv).trans
    (PiTensorProduct.reindex R (fun _ : F₁ => StatedSkein o₂' R r) σ), ?_⟩
  refine LinearMap.ext_on_range (StatedSkein.span_range_mk o₁ R r) fun K => ?_
  change ρ₂ (J (StatedSkein.mk o₁ R r K)) = _
  rw [hJ]
  exact hL K

end Square

variable {R : Type*} [CommRing R] {r : Rˣ}
  {S D : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [TopologicalSpace D] [ChartedSpace (EuclideanHalfSpace 2) D]
  [IsManifold (𝓡∂ 2) ∞ D] {o : Manifold.Orientation (𝓡∂ 2) S}
  {o' : Manifold.Orientation (𝓡∂ 2) D} {F : Type v} {E : Type t}
  {lam : IdealTriangulation S F E} {τ : IdealTriangulation D Unit (Fin 3)}
  {ρ : StatedSkein o R r →ₐ[R] ⨂[R] _ : F, StatedSkein o' R r}

/-- **The triangular decomposition is injective with coefficients in a module.**  Let `ρ` be
the triangular decomposition of the stated skein algebra of a surface for a smooth ideal
triangulation, read on any smooth ideal triangle.  Then `ρ ⊗ id_L` is injective for every
module `L` over the ground ring. -/
theorem IsTriangularDecomposition.rTensor_injective (hρ : IsTriangularDecomposition lam τ ρ)
    (L : Type*) [AddCommGroup L] [Module R L] : Injective (ρ.toLinearMap.rTensor L) := by
  have hfin : Finite F := lam.finite_faces
  have : Fact (SideLeTwo lam.side) := ⟨lam.side_le_two⟩
  -- the faces re-indexed in the universe of the surface
  have : Small.{u} F := Countable.toSmall F
  let ε : Shrink.{u} F ≃ F := (equivShrink.{u} F).symm
  let side' : Shrink.{u} F → Fin 3 → E := fun i k => lam.side (ε i) k
  have hs' : Fact (SideLeTwo side') :=
    ⟨(show SideLeTwo lam.side from lam.side_le_two).comp_injective ε.injective⟩
  have hsurj' : ∀ e, ∃ i k, side' i k = e := fun e => by
    obtain ⟨f, k, h⟩ := lam.side_surjective e
    exact ⟨ε.symm f, k, by simpa [side'] using h⟩
  have hsm₁ : (ofSide side' hsurj' hs'.out).IsSmooth (𝓡∂ 2) IdealRealization.orientation :=
    ⟨finrank_euclideanSpace_fin, fun f =>
      ⟨IdealRealization.planeFace side' f,
        fun _ hp => IdealRealization.planeFace_of_mem f hp,
        IdealRealization.contMDiffOn_planeFace f,
        fun _ hp => IdealRealization.exists_basis_mfderivWithin_planeFace f hp⟩⟩
  have : Fintype (Shrink.{u} F) := Fintype.ofFinite _
  obtain ⟨ρ₁, hρ₁⟩ := exists_isTriangularDecomposition_of_isSmooth R r
    ModelTriangle.isSmooth_triangulation.{u} hsm₁
  -- the comparison of the glued space with the surface
  obtain ⟨Θ, hΘo, hΘf⟩ := hρ.1.exists_diffeomorph_idealRealization_faceMap
  let m : IdealRealization side' → IdealRealization lam.side :=
    IdealRealization.map ε ε.injective id fun _ _ => rfl
  let m' : IdealRealization lam.side → IdealRealization side' :=
    IdealRealization.map ε.symm ε.symm.injective id fun f k => by simp [side']
  have hmm' : ∀ z, m' (m z) = z := fun z => by
    obtain ⟨i, x, rfl⟩ := IdealRealization.exists_rep z
    simp [m, m']
  have hm'm : ∀ z, m (m' z) = z := fun z => by
    obtain ⟨f, x, rfl⟩ := IdealRealization.exists_rep z
    simp [m, m']
  have hms : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ m := IdealRealization.contMDiff_map _ _ _ _ _
  have hm's : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ m' := IdealRealization.contMDiff_map _ _ _ _ _
  have hmo : (IdealRealization.orientation (side := side')).Preserves
      (IdealRealization.orientation (side := lam.side)) m := IdealRealization.preserves_map _ _ _ _
  have hm'o : (IdealRealization.orientation (side := lam.side)).Preserves
      (IdealRealization.orientation (side := side')) m' := IdealRealization.preserves_map _ _ _ _
  obtain ⟨J, Λ, hJΛ⟩ := hρ₁.exists_linearEquiv_comp_eq_of_faceMap hρ ε
    (j := fun z => Θ (m z)) (k := fun s => m' (Θ.symm s))
    (fun z => by simp [hmm']) (fun s => by simp [hm'm]) (Θ.contMDiff.comp hms)
    (hm's.comp Θ.symm.contMDiff)
    (Manifold.Orientation.Preserves.comp hΘo hmo (Θ.contMDiff.mdifferentiable (by simp))
      (hms.mdifferentiable (by simp)))
    (Manifold.Orientation.Preserves.comp hm'o hΘo.diffeomorph_symm
      (hm's.mdifferentiable (by simp)) (Θ.symm.contMDiff.mdifferentiable (by simp)))
    (fun i => by
      obtain ⟨κ, hκ, -⟩ := hΘf (ε i)
      exact ⟨κ, fun x => hκ x⟩)
  exact LinearMap.rTensor_injective_of_comp_eq L J Λ hJΛ (hρ₁.rTensor_injective_ofSide L)

/-- **A map through which a triangular decomposition factors is injective with coefficients in
a module.**  Let `ρ` be the triangular decomposition of the stated skein algebra of a smoothly
triangulated surface.  If `ρ = ρ₁ ∘ θ` for linear maps `θ` and `ρ₁`, then `θ ⊗ id_L` is
injective for every module `L` over the ground ring.  For a triangulated surface cut along one
of its edges, `θ` is the splitting homomorphism and `ρ₁` the triangular decomposition of the
cut surface. -/
theorem IsTriangularDecomposition.rTensor_injective_of_comp_eq
    (hρ : IsTriangularDecomposition lam τ ρ) {M : Type*} [AddCommGroup M] [Module R M]
    {θ : StatedSkein o R r →ₗ[R] M} {ρ₁ : M →ₗ[R] ⨂[R] _ : F, StatedSkein o' R r}
    (h : ∀ z, ρ z = ρ₁ (θ z)) (L : Type*) [AddCommGroup L] [Module R L] :
    Injective (θ.rTensor L) := by
  have h1 : ρ.toLinearMap = ρ₁ ∘ₗ θ := LinearMap.ext h
  have h2 : ρ.toLinearMap.rTensor L = ρ₁.rTensor L ∘ₗ θ.rTensor L := by
    rw [h1, LinearMap.rTensor_comp]
  have h3 := hρ.rTensor_injective L
  rw [h2] at h3
  exact Injective.of_comp h3

end Skein
