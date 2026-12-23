/-
The counts of monopoles do not change under orientation preserving diffeomorphisms.
-/
import Canon.Lemmas.EulerStructure.Homologous

/-!
# Pull-backs of homologous fields

* `SmoothEulerStructure.continuousOn_pullback_diffeomorph`: a family of fields continuous on a set
  is pulled back to one continuous on its preimage.
* `SmoothEulerStructure.Homologous.pullback_diffeomorph`: the pull-backs of homologous fields are
  homologous.
-/

open scoped Manifold ContDiff
open Set  Manifold  Filter Module

noncomputable section

namespace SmoothEulerStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  [BoundarylessManifold I' N]
  {F : N ≃ₘ^∞⟮I', I⟯ M}

omit [BoundarylessManifold I' N] in
/-- A family of fields continuous on a set is pulled back to one continuous on its preimage. -/
theorem continuousOn_pullback_diffeomorph {s : Set (ℝ × M)} {v : ℝ → ∀ y : M, TangentSpace I y}
    (hv : ContinuousOn (fun p : ℝ × M => (⟨p.2, v p.1 p.2⟩ : TangentBundle I M)) s) :
    ContinuousOn (fun p : ℝ × N =>
        (⟨p.2, mfderiv I I' F.symm (F p.2) (v p.1 (F p.2))⟩ : TangentBundle I' N))
      ((fun p : ℝ × N => (p.1, F p.2)) ⁻¹' s) := by
  have hTs : ContMDiff I.tangent I'.tangent ∞ (tangentMap I I' F.symm) :=
    F.symm.contMDiff.contMDiff_tangentMap le_rfl
  have hT : Continuous (tangentMap I I' F.symm) := hTs.continuous
  have hg : Continuous fun p : ℝ × N => (p.1, F p.2) :=
    continuous_fst.prodMk (F.continuous.comp continuous_snd)
  exact (hT.comp_continuousOn (hv.comp hg.continuousOn fun _ hp => hp)).congr fun p _ =>
    congrArg (fun z => (⟨z, mfderiv I I' F.symm (F p.2) (v p.1 (F p.2))⟩ : TangentBundle I' N))
      (F.symm_apply_apply p.2).symm

/-- The pull-backs of homologous fields are homologous. -/
theorem Homologous.pullback_diffeomorph {u v : ∀ y : M, TangentSpace I y}
    (h : Homologous I u v) :
    Homologous I' (fun x => (mfderiv I I' F.symm (F x) (u (F x)) : TangentSpace I' x))
      (fun x => (mfderiv I I' F.symm (F x) (v (F x)) : TangentSpace I' x)) := fun x => by
  obtain ⟨G, hG, hG', hG''⟩ := h (F x)
  have hmem : ∀ y, y ∈ connectedComponent x \ {x} → F y ∈ connectedComponent (F x) \ {F x} :=
    fun y hy => ⟨F.continuous.mapsTo_connectedComponent x hy.1,
      fun hxy => hy.2 (F.injective hxy)⟩
  refine ⟨fun t y => mfderiv I I' F.symm (F y) (G t (F y)),
    (continuousOn_pullback_diffeomorph hG).mono fun p hp => ⟨hp.1, hmem p.2 hp.2⟩,
    fun t ht y hy => ⟨fun h0 => (hG' t ht (F y) (hmem y hy)).1 ?_, fun hb => ?_⟩,
    fun y hy => ⟨congrArg (mfderiv I I' F.symm (F y)) (hG'' (F y) (hmem y hy)).1,
      congrArg (mfderiv I I' F.symm (F y)) (hG'' (F y) (hmem y hy)).2⟩⟩
  · exact (F.symm.mfderivToContinuousLinearEquiv (by simp) (F y)).injective
      (h0.trans (map_zero (F.symm.mfderivToContinuousLinearEquiv (by simp) (F y))).symm)
  · rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hb
    exact absurd hb (notMem_empty y)

end SmoothEulerStructure
