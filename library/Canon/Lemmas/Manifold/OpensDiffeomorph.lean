/-
Injective local diffeomorphisms and the open submanifolds they identify.
-/
import Canon.Lemmas.Bordism.Cut

/-!
# Identifying open submanifolds

A map between manifolds which is injective on an open set `A`, and is a local diffeomorphism at
every point of `A`, identifies `A` with its image `B`, both taken as open submanifolds.  If the map
preserves orientation along `A`, then so does the resulting diffeomorphism `A → B`, for the
orientations restricted from the ambient manifolds.

## Main results

* `Manifold.exists_diffeomorph_opens`: the diffeomorphism `A → B` exists.
* `Manifold.Orientation.preserves_restrictOpens_of_comp`: restricting an orientation-preserving map
  to open subsets of source and target gives an orientation-preserving map.
-/

open TopologicalSpace Set Function
open scoped Topology ContDiff Manifold

namespace Manifold

section General

variable {𝕂 : Type*} [NontriviallyNormedField 𝕂] {E₁ : Type*}
  [NormedAddCommGroup E₁] [NormedSpace 𝕂 E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {I : ModelWithCorners 𝕂 E₁ H₁} {E₂ : Type*}
  [NormedAddCommGroup E₂] [NormedSpace 𝕂 E₂]
  {H₂ : Type*} [TopologicalSpace H₂] {J : ModelWithCorners 𝕂 E₂ H₂} {X : Type*}
  [TopologicalSpace X] [ChartedSpace H₁ X] {Y : Type*}
  [TopologicalSpace Y] [ChartedSpace H₂ Y]
  {n : WithTop ℕ∞} {j : X → Y} {V : Opens X} {U : Opens Y}

/-- **An injective local diffeomorphism identifies open subsets.**  If `j : X → Y` is injective on
the open set `V`, is a local diffeomorphism at all points of `V`, and has `j '' V` equal to the open
set `U`, then some diffeomorphism from `V` to `U` takes the same values as `j`. -/
theorem exists_diffeomorph_opens
    (hf : ∀ a ∈ V, IsLocalDiffeomorphAt I J n j a)
    (hfA : InjOn j V)
    (hAB : j '' V = U) :
    ∃ Ψ : V ≃ₘ^n⟮I, J⟯ U,
      ∀ a : V, (Ψ a : Y) = j a := by
  have hmem : ∀ y, y ∈ j '' (V : Set X) ↔ y ∈ (U : Set Y) := Set.ext_iff.1 hAB
  let φ : V → U := fun a => ⟨j a, (hmem (j a)).1 (mem_image_of_mem j a.2)⟩
  have hbij : Bijective φ := by
    refine ⟨fun a b hab => Subtype.ext (hfA a.2 b.2 (congrArg Subtype.val hab)), fun b => ?_⟩
    obtain ⟨a, ha, hab⟩ := (hmem (b : Y)).2 b.2
    exact ⟨⟨a, ha⟩, Subtype.ext hab⟩
  have hφ : IsLocalDiffeomorph I J n φ := by
    intro a
    -- Compose `j` with the inclusion of `V`; the result is also `φ` followed by that of `U`.
    have h₁ : IsLocalDiffeomorphAt I J n (j ∘ (Subtype.val : V → X)) a :=
      IsLocalDiffeomorphAt.comp J Y
        (isLocalDiffeomorph_subtype_val V a) (hf a.1 a.2)
    have h₂ : IsLocalDiffeomorphAt I J n ((Subtype.val : U → Y) ∘ φ) a := h₁
    refine isLocalDiffeomorphAt_of_comp_of_continuousAt
      (isLocalDiffeomorph_subtype_val U (φ a)) h₂ ?_
    exact Topology.IsInducing.subtypeVal.continuousAt_iff.2 h₂.contMDiffAt.continuousAt
  refine ⟨hφ.diffeomorphOfBijective hbij, fun a => rfl⟩

end General

section Orientation

variable {E₁ : Type*} [NormedAddCommGroup E₁]
  [NormedSpace ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {X : Type*} [TopologicalSpace X]
  [ChartedSpace H₁ X] [IsManifold I₁ 1 X]
  {E₂ : Type*} [NormedAddCommGroup E₂]
  [NormedSpace ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {Y : Type*} [TopologicalSpace Y]
  [ChartedSpace H₂ Y] [IsManifold I₂ 1 Y]

variable {oX : Orientation I₁ X} {o' : Orientation I₂ Y}
  {j : X → Y} {V : Opens X} {U : Opens Y} {Φ : V → U}

/-- Let `j : X → Y` be a map of oriented manifolds which, at every point of the open set `V`, is
differentiable and preserves orientation.  If a differentiable map `Φ` from `V` to an open subset
`U` of `Y` has the same values as `j`, then `Φ` preserves the restricted orientations. -/
theorem Orientation.preserves_restrictOpens_of_comp
    (hgf : ∀ a : V, (Φ a : Y) = j a)
    (hg : ∀ a : V, MDifferentiableAt I₁ I₂ Φ a)
    (hf : ∀ a ∈ V, MDifferentiableAt I₁ I₂ j a)
    (hfo : ∀ a ∈ V, oX.PreservesAt o' j a) :
    (oX.restrictOpens V).Preserves
      (o'.restrictOpens U) Φ := by
  intro a
  have hA : MDifferentiableAt I₁ I₁ (Subtype.val : V → X) a :=
    (isLocalDiffeomorph_subtype_val (n := 1) V a).mdifferentiableAt one_ne_zero
  have hB : MDifferentiableAt I₂ I₂ (Subtype.val : U → Y) (Φ a) :=
    (isLocalDiffeomorph_subtype_val (n := 1) U (Φ a)).mdifferentiableAt one_ne_zero
  -- Followed by the inclusion of `U`, the map `Φ` becomes the restriction of `j`.
  have hcomp : (oX.restrictOpens V).PreservesAt o' ((Subtype.val : U → Y) ∘ Φ) a := by
    rw [show (Subtype.val : U → Y) ∘ Φ = j ∘ (Subtype.val : V → X) from funext hgf]
    exact Orientation.PreservesAt.comp (hfo a.1 a.2)
      (oX.restrictOpens_preserves V a) (hf a.1 a.2) hA
  refine Orientation.PreservesAt.of_comp_left
    (o'.restrictOpens_preserves U (Φ a)) hcomp hB (hg a)

end Orientation

end Manifold
