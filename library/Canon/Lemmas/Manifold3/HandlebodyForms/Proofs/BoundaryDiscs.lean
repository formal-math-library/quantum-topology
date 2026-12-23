/-
Discs in the boundary of a three-manifold.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Position.NormalBigon
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.Reassembly.EndMove

/-!
# Discs in the boundary of a three-manifold

Any two discs in the boundary of a compact three-manifold are carried to each other by a
homeomorphism of the manifold, if the boundary is connected.  The parameters of the discs correspond
up to a reflection.

## Main result

* `Manifold3.exists_homeomorph_boundary_disc`
-/

noncomputable section

open Function Metric Set Topology
open scoped ComplexConjugate

namespace Manifold3

/-- **Discs in the boundary.**  Let `R` be a convex body in the unit disc of the plane which is
symmetric in the real axis, and let `κ` and `κ'` embed it in the boundary of the compact
three-manifold `K`, whose boundary is connected.  A homeomorphism of `K` carries the one disc to the
other, and the parameters correspond, perhaps after the reflection of `R`. -/
theorem exists_homeomorph_boundary_disc {K : Type} [TopologicalSpace K] [CompactSpace K]
    (hK : Canon.IsTopologicalManifoldWithBoundary 3 K)
    (hc : IsPreconnected (Canon.manifoldBoundary 3 K)) {R : Set ℂ} (hR : IsCompact R)
    (hRc : Convex ℝ R) (hRi : (interior R).Nonempty) (hR1 : R ⊆ closedBall 0 1)
    (hconj : ∀ z ∈ R, conj z ∈ R) {κ κ' : R → K} (hκ : Continuous κ) (hκi : Injective κ)
    (hκb : ∀ z, κ z ∈ Canon.manifoldBoundary 3 K) (hκ' : Continuous κ') (hκi' : Injective κ')
    (hκb' : ∀ z, κ' z ∈ Canon.manifoldBoundary 3 K) :
    ∃ ψ : K ≃ₜ K, (∀ z, ψ (κ z) = κ' z) ∨ ∀ z : R, ψ (κ z) = κ' ⟨conj (z : ℂ), hconj z z.2⟩ := by
  classical
  have := hK.t2Space
  have := hK.secondCountable
  have hex : ∀ {κ : R → K}, Continuous κ → Injective κ →
      (∀ z, κ z ∈ Canon.manifoldBoundary 3 K) →
        ∃ f : ℂ → Canon.manifoldBoundary 3 K, IsOpenEmbedding f ∧ ∀ z : R, (f z : K) = κ z :=
    fun {κ} h hi hb => by
      obtain ⟨z₀, hz₀⟩ := hRi.mono interior_subset
      let G : ℂ → Canon.manifoldBoundary 3 K := fun z =>
        if hz : z ∈ R then ⟨κ ⟨z, hz⟩, hb _⟩ else ⟨κ ⟨z₀, hz₀⟩, hb _⟩
      have hG : ∀ z : R, (G z : K) = κ z := fun z => by simp [G]
      obtain ⟨f, hf, hfG⟩ := SkeinStructure.Guts.exists_openEmbedding_extending
        (Canon.DehnLemma.hasPlaneCharts_manifoldBoundary hK) hR hRc hRi (G := G)
        (IsInducing.subtypeVal.continuousOn_iff.2
          (continuousOn_iff_continuous_domRestrict.2 (h.congr fun z => (hG z).symm)))
        fun z hz w hw e => congrArg Subtype.val
          (hi (((hG ⟨z, hz⟩).symm.trans (congrArg Subtype.val e)).trans (hG ⟨w, hw⟩)))
      exact ⟨f, hf, fun z => (congrArg Subtype.val (hfG z.2)).trans (hG z)⟩
  obtain ⟨f, hf, hfκ⟩ := hex hκ hκi hκb
  obtain ⟨f', hf', hfκ'⟩ := hex hκ' hκi' hκb'
  obtain ⟨H, r, hH, hr, hfr⟩ := LowDimensionalTopology.exists_isMovedWithin_disc isOpen_univ
    (isPreconnected_iff_preconnectedSpace.1 hc).isPreconnected_univ
    (fun x _ => LowDimensionalTopology.isPlanarAt_manifoldBoundary hK x) hf hf' (subset_univ _)
    (subset_univ _)
  obtain ⟨ψ, hψ, -⟩ := LowDimensionalTopology.exists_homeomorph_boundaryPush hK hH isOpen_univ
    fun _ _ => mem_univ _
  have h : ∀ z : R, ψ (κ z) = f' (r z) := fun z => by
    rw [← hfκ, hψ, hfr z (mem_closedBall_zero_iff.1 (hR1 z.2))]
  refine ⟨ψ, hr.imp ?_ ?_⟩ <;> rintro rfl z
  · exact (h z).trans (hfκ' z)
  · exact (h z).trans (hfκ' ⟨conj (z : ℂ), hconj z z.2⟩)

end Manifold3
