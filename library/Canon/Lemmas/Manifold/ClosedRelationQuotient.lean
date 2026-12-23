/-
The quotient of a manifold by an equivalence relation with smooth transitions.
-/
import Canon.Lemmas.Manifold.LocalHomeomorph

/-!
# Quotients of manifolds with smooth transitions

Let `r` be a closed equivalence relation on a manifold whose classes are discrete, uniformly near
every point, and such that related points have neighbourhoods that a smooth map identifies.  Then
the quotient is a Hausdorff manifold and the projection is a local diffeomorphism.

## Main results

* `Manifold.exists_isManifold_quotient`
-/

open Set Filter Topology
open scoped Manifold ContDiff

universe u v

namespace Manifold

variable {𝕜 E H : Type u} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} {n : WithTop ℕ∞}
  {M : Type v} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I n M]

/-- The quotient of a manifold by a closed equivalence relation with smooth transitions is a
manifold when no two points near a given point are related. -/
theorem exists_isManifold_quotient {r : Setoid M} (hr : IsClosed {p : M × M | r p.1 p.2})
    (hinj : ∀ x, ∃ W ∈ 𝓝 x, ∀ y ∈ W, ∀ z ∈ W, r y z → y = z)
    (hφ : ∀ x y, r x y → ∃ φ : M → M, ContMDiffAt I I n φ x ∧ φ x = y ∧ ∀ᶠ z in 𝓝 x, r (φ z) z) :
    ∃ (_ : ChartedSpace H (Quotient r)) (_ : IsManifold I n (Quotient r)), T2Space (Quotient r) ∧
      IsLocalDiffeomorph I I n (Quotient.mk r) := by
  have hopen : IsOpenMap (Quotient.mk r) := fun V hV ↦ by
    refine isQuotientMap_quotient_mk'.isOpen_preimage.1 (isOpen_iff_mem_nhds.2 ?_)
    rintro x ⟨y, hy, hyx⟩
    obtain ⟨φ, h1, rfl, h2⟩ := hφ x y (Quotient.exact hyx.symm)
    filter_upwards [h1.continuousAt.preimage_mem_nhds (hV.mem_nhds hy), h2] with z hz hz'
    exact ⟨φ z, hz, Quotient.sound hz'⟩
  have hq : IsOpenQuotientMap (Quotient.mk r) :=
    ⟨Quotient.mk_surjective, continuous_quotient_mk', hopen⟩
  have hl : IsLocalHomeomorph (Quotient.mk r) := by
    refine isLocalHomeomorph_iff_isOpenEmbedding_restrict.2 fun x ↦ ?_
    obtain ⟨W, hW, h⟩ := hinj x
    refine ⟨interior W, interior_mem_nhds.2 hW, .of_continuous_injective_isOpenMap
      (hq.continuous.comp continuous_subtype_val) ?_ (hopen.domRestrict isOpen_interior)⟩
    exact fun y z hyz ↦ Subtype.ext (h y (interior_subset y.2) z (interior_subset z.2)
      (Quotient.exact hyz))
  have ht : HasContMDiffTransitions I n (Quotient.mk r) := fun x y hxy ↦
    (hφ x y (Quotient.exact hxy)).imp fun φ h ↦ ⟨h.1, h.2.1, h.2.2.mono fun _ ↦ Quotient.sound⟩
  refine ⟨hl.chartedSpace hq.surjective, isManifold_chartedSpace hl hq.surjective ht, ?_,
    isLocalDiffeomorph_chartedSpace hl hq.surjective ht⟩
  rw [t2Space_iff_of_isOpenQuotientMap hq]
  convert hr using 1
  ext p
  exact Quotient.eq

end Manifold
