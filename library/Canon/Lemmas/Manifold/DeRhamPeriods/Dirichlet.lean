/-
Relative de Rham cohomology is singular cohomology, by periods.
-/
import Canon.Lemmas.Manifold.DeRhamPeriods.Comparison
import Canon.Lemmas.Manifold.LocalCohomology.BoundaryPullback
import Canon.Manifold.OrientedBoundary

/-!
# Relative de Rham cohomology and singular cohomology

Let `j` embed a compact manifold `N` onto the boundary of a compact manifold `M` and let `s` be a
union of components of `N`.  The cohomology `Manifold.relativeDeRhamCohomology` of the forms with
Dirichlet conditions on `s` is isomorphic to `H^q(M, j(s); ℝ)` by periods.

## Main definitions

* `Manifold.DeRhamPeriods.IsBoundaryEmbedding k j`: `j` is an injective immersion onto the boundary.
* `Manifold.DeRhamPeriods.IsBoundaryEmbedding.deRhamEquiv`: the isomorphism.

## Main results

* `Manifold.DeRhamPeriods.IsBoundaryEmbedding.hasPeriods_deRhamEquiv`
* `Manifold.DeRhamPeriods.IsBoundaryEmbedding.deRhamEquiv_eq_iff`
-/

open Set Function AlgebraicTopology
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

universe u

noncomputable section

namespace Manifold.DeRhamPeriods

open LocalCohomology

variable {k : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin k)) N]
  {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (k + 1)) M]
  {j : N → M} {s : Set N} {q : ℕ}

variable (k) in
/-- The map `j` is an injective immersion onto the boundary. -/
structure IsBoundaryEmbedding (j : N → M) : Prop where
  /-- The map is smooth. -/
  contMDiff : ContMDiff (𝓡 k) (𝓡∂ (k + 1)) ∞ j
  /-- It is injective. -/
  injective : Injective j
  /-- It is an immersion. -/
  injective_mfderiv : ∀ y, Injective (mfderiv (𝓡 k) (𝓡∂ (k + 1)) j y)
  /-- It is onto the boundary. -/
  range_eq : range j = (𝓡∂ (k + 1)).boundary M

/-- The inclusion of an oriented boundary, when smooth, is a boundary embedding. -/
theorem IsBoundaryEmbedding.of_isBoundary [IsManifold (𝓡 k) 1 N] [IsManifold (𝓡∂ (k + 1)) 1 M]
    (hs : ContMDiff (𝓡 k) (𝓡∂ (k + 1)) ∞ j) {oN : Manifold.Orientation (𝓡 k) N}
    {oM : Manifold.Orientation (𝓡∂ (k + 1)) M} (h : oN.IsBoundary j oM) :
    IsBoundaryEmbedding k j :=
  ⟨hs, h.2.1.injective, h.2.2.2.1, h.2.2.1⟩

namespace IsBoundaryEmbedding

variable (hj : IsBoundaryEmbedding k j)
include hj

/-- The image lies in the boundary. -/
theorem image_subset (s : Set N) : j '' s ⊆ (𝓡∂ (k + 1)).boundary M :=
  hj.range_eq ▸ image_subset_range j s

/-- The image of a closed set is closed. -/
theorem isClosed_image [CompactSpace N] [T2Space M] (hs : IsClosed s) : IsClosed (j '' s) :=
  (hs.isCompact.image hj.contMDiff.continuous).isClosed

/-- The image of a clopen set is open in the boundary. -/
theorem eventually_mem_image [CompactSpace N] [T2Space M] (hs : IsClopen s) :
    ∀ x ∈ j '' s, ∀ᶠ y in 𝓝 x, y ∈ (𝓡∂ (k + 1)).boundary M → y ∈ j '' s := by
  rintro _ ⟨a, ha, rfl⟩
  have hx : j a ∉ j '' sᶜ := fun ⟨b, hb, e⟩ => hb (hj.injective e ▸ ha)
  filter_upwards [(hj.isClosed_image hs.compl.isClosed).isOpen_compl.mem_nhds hx] with y hy hyb
  obtain ⟨b, rfl⟩ : y ∈ range j := hj.range_eq.symm ▸ hyb
  exact ⟨b, by_contra fun hb => hy ⟨b, hb, rfl⟩, rfl⟩

variable [IsManifold (𝓡∂ (k + 1)) ∞ M]

/-- A closed form with vanishing pull-back on `s` is a cocycle of the forms tangentially zero on
`j(s)`. -/
theorem mem_cocyclesOn
    (η : LinearMap.ker (relativeExtDerivLinear (𝓡∂ (k + 1)) M (𝓡 k) j s q)) :
    (η.1.1 : (x : M) → TangentSpace (𝓡∂ (k + 1)) x [⋀^Fin q]→L[ℝ] ℝ) ∈
      cocyclesOn (I := 𝓡∂ (k + 1)) (tangentialZero (j '' s)) univ q :=
  ⟨(mem_relativeForms_iff hj.contMDiff hj.range_eq.subset hj.injective_mfderiv s).1 η.1.2,
    fun x _ => congrFun (LinearMap.mem_ker.1 η.2) x⟩

variable [CompactSpace M] [T2Space M] [CompactSpace N]

/-- The forms tangentially zero on `j(s)` determine `M` by periods. -/
theorem isPeriodDetermined (hs : IsClopen s) :
    IsPeriodDetermined (I := 𝓡∂ (k + 1)) (tangentialZero (j '' s)) (j '' s) (univ : Set M) :=
  isPeriodDetermined_univ (hj.isClosed_image hs.isClosed) (hj.image_subset s)
    (hj.eventually_mem_image hs)

/-- The class in singular cohomology with the periods of a closed form. -/
def deRhamMap (hs : IsClopen s) (q : ℕ) :
    LinearMap.ker (relativeExtDerivLinear (𝓡∂ (k + 1)) M (𝓡 k) j s q) →ₗ[ℝ]
      relativeCohomology ℝ M ℝ (j '' s) q :=
  (hj.isPeriodDetermined hs).periodClass
      (integralVanishesOn_tangentialZero (hj.image_subset s)) q ∘ₗ
    LinearMap.codRestrict _
      ((relativeForms (𝓡∂ (k + 1)) M (𝓡 k) j s q).subtype ∘ₗ Submodule.subtype _)
      hj.mem_cocyclesOn

/-- The class of a closed form has its periods. -/
theorem hasPeriods_deRhamMap (hs : IsClopen s)
    (η : LinearMap.ker (relativeExtDerivLinear (𝓡∂ (k + 1)) M (𝓡 k) j s q)) :
    HasPeriods (j '' s) (η.1.1 : (x : M) → TangentSpace (𝓡∂ (k + 1)) x [⋀^Fin q]→L[ℝ] ℝ)
      (hj.deRhamMap hs q η) :=
  (hj.isPeriodDetermined hs).hasPeriods_periodClass
    (integralVanishesOn_tangentialZero (hj.image_subset s)) ⟨_, hj.mem_cocyclesOn η⟩

/-- The forms with zero class are the relative exact ones. -/
theorem ker_deRhamMap (hs : IsClopen s) :
    LinearMap.ker (hj.deRhamMap hs q) =
      (relativeExactForms (𝓡∂ (k + 1)) M (𝓡 k) j s q).comap
        ((relativeForms (𝓡∂ (k + 1)) M (𝓡 k) j s q).subtype ∘ₗ
          (LinearMap.ker (relativeExtDerivLinear (𝓡∂ (k + 1)) M (𝓡 k) j s q)).subtype) := by
  ext η
  rw [Submodule.mem_comap, mem_relativeExactForms_iff hj.contMDiff hj.range_eq.subset
    hj.injective_mfderiv s, deRhamMap, LinearMap.ker_comp, IsPeriodDetermined.ker_periodClass]
  rfl

/-- Every class is that of a closed form. -/
theorem surjective_deRhamMap (hs : IsClopen s) : Surjective (hj.deRhamMap hs q) := fun ξ => by
  obtain ⟨η, hη, hξ⟩ := (hj.isPeriodDetermined hs).exists_cocycle_hasPeriods ξ
  refine ⟨⟨⟨η, (mem_relativeForms_iff hj.contMDiff hj.range_eq.subset hj.injective_mfderiv s).2
    hη.1⟩, LinearMap.mem_ker.2 (funext fun x => hη.2 x trivial)⟩, ?_⟩
  exact ((hj.isPeriodDetermined hs).existsUnique_hasPeriods
    (integralVanishesOn_tangentialZero (hj.image_subset s)) hη).unique
      (hj.hasPeriods_deRhamMap hs _) hξ

/-- **Relative de Rham cohomology is singular cohomology.** -/
def deRhamEquiv (hs : IsClopen s) (q : ℕ) :
    relativeDeRhamCohomology (𝓡∂ (k + 1)) M (𝓡 k) hj.contMDiff.toContMDiffMap ⟨s, hs.isOpen⟩ q ≃ₗ[ℝ]
      relativeCohomology ℝ M ℝ (j '' s) q :=
  (Submodule.quotEquivOfEq _ _ (hj.ker_deRhamMap hs).symm).trans
    ((hj.deRhamMap hs q).quotKerEquivOfSurjective (hj.surjective_deRhamMap hs))

/-- **The isomorphism is given by periods.** -/
theorem hasPeriods_deRhamEquiv (hs : IsClopen s)
    (η : LinearMap.ker (relativeExtDerivLinear (𝓡∂ (k + 1)) M (𝓡 k) j s q)) :
    HasPeriods (j '' s) (η.1.1 : (x : M) → TangentSpace (𝓡∂ (k + 1)) x [⋀^Fin q]→L[ℝ] ℝ)
      (hj.deRhamEquiv hs q (relativeClass _ _ _ _ _ q η)) :=
  hj.hasPeriods_deRhamMap hs η

/-- The isomorphism is the only map compatible with periods. -/
theorem deRhamEquiv_eq_iff (hs : IsClopen s)
    (η : LinearMap.ker (relativeExtDerivLinear (𝓡∂ (k + 1)) M (𝓡 k) j s q))
    (ξ : relativeCohomology ℝ M ℝ (j '' s) q) :
    hj.deRhamEquiv hs q (relativeClass _ _ _ _ _ q η) = ξ ↔
      HasPeriods (j '' s) (η.1.1 : (x : M) → TangentSpace (𝓡∂ (k + 1)) x [⋀^Fin q]→L[ℝ] ℝ) ξ :=
  ⟨fun h => h ▸ hj.hasPeriods_deRhamEquiv hs η, fun hξ =>
    ((hj.isPeriodDetermined hs).existsUnique_hasPeriods
      (integralVanishesOn_tangentialZero (hj.image_subset s)) (hj.mem_cocyclesOn η)).unique
        (hj.hasPeriods_deRhamEquiv hs η) hξ⟩

end IsBoundaryEmbedding

end Manifold.DeRhamPeriods
