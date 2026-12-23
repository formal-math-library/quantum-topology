import Canon.Other.Proofs.Lemmas.Manifold.SeifertDecomposition.DiscChart
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.Planar.PathSign
import Canon.Other.Proofs.Manifold.SurfaceOrientation

/-!
# The topological orientation given by positive discs

The inverses of the positive discs of a smooth oriented surface are an oriented atlas.

## Main results

* `Canon.ClosedOrientedManifold.exists_surfaceOrientation`: the orientation.
* `Canon.ClosedOrientedManifold.isClosedTopologicalManifold_two`: the surface is closed.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Canon.ClosedOrientedManifold

/-- The underlying space of a closed oriented surface is a closed topological surface. -/
theorem isClosedTopologicalManifold_two (S : ClosedOrientedManifold 2) :
    IsClosedTopologicalManifold 2 S.carrier where
  compactSpace := inferInstance
  t2Space := inferInstance
  secondCountable := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) _
  interior_eq_univ := eq_univ_of_forall fun x => ⟨chartAt _ x, mem_chart_source _ x⟩

/-- A closed oriented surface has an orientation as a topological surface for which the positive
discs are positive. -/
theorem exists_surfaceOrientation (S : ClosedOrientedManifold 2) :
    ∃ o : SurfaceOrientation S.carrier, ∀ c, IsPositiveDiscChart S c → ∀ z, o.IsPositiveAt c z := by
  let E : Set (OpenPartialHomeomorph S.carrier ℂ) :=
    {e | ∃ c, ∃ hc : IsPositiveDiscChart S c,
      e = (hc.isOpenEmbedding.toOpenPartialHomeomorph c).symm}
  have hcompat : ∀ c (hc : IsPositiveDiscChart S c) d (hd : IsPositiveDiscChart S d) (z : ℂ),
      c z ∈ range d → IsPlaneOrientationPreservingAt
        ((hd.isOpenEmbedding.toOpenPartialHomeomorph d).symm ∘ c) z := by
    intro c hc d hd z hz
    set e := hd.isOpenEmbedding.toOpenPartialHomeomorph d
    set g : ℂ → ℂ := e.symm ∘ c
    have hsm : ∀ z', c z' ∈ range d → ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g z' := by
      rintro z' ⟨w, hw⟩
      obtain ⟨Φ, hΦ, hΦe⟩ := hd.isLocalDiffeomorph w
      have hmem : c z' ∈ Φ.target := hw ▸ (hΦe hΦ).symm ▸ Φ.map_source' hΦ
      have hsymm : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℂ) ∞ Φ.symm (c z') :=
        Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds hmem)
      refine (hsymm.comp z' (hc.contMDiff z')).congr_of_eventuallyEq ?_
      filter_upwards [hc.contMDiff.continuous.continuousAt.preimage_mem_nhds
        (Φ.open_target.mem_nhds hmem)] with u hu
      have h1 : d (Φ.symm (c u)) = c u := (hΦe (Φ.map_target' hu)).trans (Φ.right_inv' hu)
      show e.symm (c u) = Φ.symm (c u)
      conv_lhs => rw [← h1]
      exact hd.isOpenEmbedding.toOpenPartialHomeomorph_left_inv d
    have hd' : DifferentiableAt ℝ g z := ((hsm z hz).contDiffAt).differentiableAt (by simp)
    have hnear : ∀ᶠ u in 𝓝 z, c u ∈ range d :=
      hc.contMDiff.continuous.continuousAt.preimage_mem_nhds (hd.isOpen_range.mem_nhds hz)
    have heq : c =ᶠ[𝓝 z] d ∘ g := hnear.mono fun u hu => by
      obtain ⟨w, hw⟩ := hu
      show c u = d (e.symm (c u))
      rw [← hw, hd.isOpenEmbedding.toOpenPartialHomeomorph_left_inv d]
    have hpos := hc.det_fderiv_pos hd heq hd'
    let A : ℂ ≃L[ℝ] ℂ :=
      ((fderiv ℝ g z).toLinearMap.equivOfDetNeZero hpos.ne').toContinuousLinearEquiv
    exact (StringNet.PlanarWords.isPlaneOrientationPreservingAt_iff_det_pos (A := A)
      (show HasFDerivAt g (A : ℂ →L[ℝ] ℂ) z from hd'.hasFDerivAt)
      (hnear.mono fun u hu => (hsm u hu).continuousAt)).2 hpos
  let o : SurfaceOrientation S.carrier :=
    { charts := E
      exists_chart := fun x _ => by
        obtain ⟨c, hc, h0, -⟩ := exists_isPositiveDiscChart S x univ_mem
        refine ⟨_, ⟨c, hc, rfl⟩, ?_⟩
        simp [← h0]
      compatible := by
        rintro _ ⟨c, hc, rfl⟩ _ ⟨d, hd, rfl⟩ x ⟨hx, hx'⟩
        simp only [OpenPartialHomeomorph.symm_symm, IsOpenEmbedding.toOpenPartialHomeomorph_apply]
        have hxc : x ∈ range c := by simpa using hx
        obtain ⟨z, rfl⟩ := hxc
        rw [hc.isOpenEmbedding.toOpenPartialHomeomorph_left_inv c]
        exact hcompat c hc d hd z (by simpa using hx') }
  refine ⟨o, fun c hc z => ⟨S.isClosedTopologicalManifold_two.interior_eq_univ ▸ mem_univ _,
    hc.contMDiff.continuous.continuousAt, ?_⟩⟩
  rintro _ ⟨d, hd, rfl⟩ hp
  exact hcompat c hc d hd z (by simpa using hp)

end Canon.ClosedOrientedManifold
