/-
Upright arcs given by framed curves and by bands.
-/
import Canon.Lemmas.Links5.Proofs.StatedTangle.Side
import Canon.Lemmas.QuantumTrace.SquareArc

/-!
# Upright arcs given by framed curves and by bands

## Main result

* `Links5.exists_thickens_isVerticalArc`: an upright framed arc without double points in the surface
  is thickened by a vertical arc.
-/

noncomputable section

open Set Skein
open Canon.Skein (FramedPoint IsTangleBand arcVelocity endTime thickeningModel)
open scoped Manifold ContDiff

namespace Links5

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- **Upright arcs are vertical arcs.**  A tangle that consists of one upright framed arc without
double points in the surface is thickened by a vertical arc with the same ends, over the same curve
of the surface. -/
theorem exists_thickens_isVerticalArc {loop : Fin 0 → ℝ → FramedPoint F}
    {arc : Fin 1 → ℝ → FramedPoint F} (h : IsTangleBand loop arc) (σ : Fin 1 × Bool → ℤˣ)
    (hv : ∀ t ∈ Icc (0 : ℝ) 1, ∃ k > (0 : ℝ), (arc 0 t).vector = (0, k))
    (hi : InjOn (fun t => (arc 0 t).proj.1) (Icc 0 1)) :
    ∃ T : StatedSurfaceTangle (𝓡∂ 2) F, Thickens ⟨⟨0, 1, loop, arc, h⟩, σ⟩ T ∧
      T.IsVerticalArc (arc 0 0).proj (arc 0 1).proj (σ (0, false)) (σ (0, true)) ∧
      ∀ q ∈ T.1.1, ∃ t ∈ Icc (0 : ℝ) 1, q.1 = (arc 0 t).proj.1 := by
  set γ : ℝ → F := fun t => (arc 0 t).proj.1
  set η : ℝ → ℝ := fun t => (arc 0 t).proj.2
  have hs : ContMDiffOn 𝓘(ℝ) thickeningModel ∞ (fun t => (arc 0 t).proj) (Icc 0 1) :=
    (Bundle.contMDiff_proj _).comp_contMDiffOn (h.smooth 0)
  have hγ : ContMDiffOn 𝓘(ℝ) (𝓡∂ 2) ∞ γ (Icc 0 1) := contMDiff_fst.comp_contMDiffOn hs
  have hη : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ) ∞ η (Icc 0 1) := contMDiff_snd.comp_contMDiffOn hs
  obtain ⟨r, hr, hgap⟩ : ∃ r > 0, connectedComponentIn ((𝓡∂ 2).boundary F) (γ 0) =
      connectedComponentIn ((𝓡∂ 2).boundary F) (γ 1) → 2 * r < |η 0 - η 1| := by
    by_cases he : connectedComponentIn ((𝓡∂ 2).boundary F) (γ 0) =
      connectedComponentIn ((𝓡∂ 2).boundary F) (γ 1)
    · have hne : η 0 ≠ η 1 := h.heights_ne (0, false) (0, true) (by simp)
        (he.symm.subset (mem_connectedComponentIn (h.end_boundary 0 true)))
      have := abs_pos.2 (sub_ne_zero.2 hne)
      exact ⟨|η 0 - η 1| / 4, by linarith, fun _ => by linarith⟩
    · exact ⟨1, one_pos, fun e => absurd e he⟩
  have hp : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) (fun i : Fin 0 => i.elim0)
      fun _ : Fin 1 => verticalBand γ η r := by
    refine isTangleParam_verticalArc _ hγ (fun t ht hd => ?_) hη.contDiffOn hr hi (fun t ht => ?_)
      (h.end_boundary 0 false) (h.end_boundary 0 true) hgap
    · obtain ⟨k, hk, e⟩ := hv t ht
      have hu := (uniqueDiffOn_Icc (zero_lt_one (α := ℝ))).uniqueMDiffOn t ht
      obtain ⟨v, hvel⟩ : ∃ v : ℝ, arcVelocity (fun u => (arc 0 u).proj) t = (0, v) := by
        refine ⟨mfderivWithin 𝓘(ℝ) 𝓘(ℝ) η (Icc 0 1) t (1 : ℝ), ?_⟩
        show mfderivWithin 𝓘(ℝ) thickeningModel (fun u => (γ u, η u)) (Icc 0 1) t (1 : ℝ) = _
        rw [mfderivWithin_prodMk ((hγ t ht).mdifferentiableWithinAt (by simp))
          ((hη t ht).mdifferentiableWithinAt (by simp)) hu, hd]
        rfl
      have := h.independent 0 t ht
      rw [hvel, e] at this
      simpa [hk.ne'] using (LinearIndependent.pair_iff.1 this k (-v) (by ext <;> simp [mul_comm])).1
    · refine ⟨fun hb => ?_, ?_⟩
      · by_contra! hne
        exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 (h.arc_interior 0 t
          ⟨lt_of_le_of_ne ht.1 (Ne.symm hne.1), lt_of_le_of_ne ht.2 hne.2⟩) hb
      · rintro (rfl | rfl)
        exacts [h.end_boundary 0 false, h.end_boundary 0 true]
  have hstate : (fun (_ : Fin 1) b => bif b then σ (0, true) else σ (0, false)) =
      fun j b => σ (j, b) := by
    funext j b
    obtain rfl := Subsingleton.elim j 0
    cases b <;> rfl
  refine ⟨arcTangle hp (σ (0, false)) (σ (0, true)), ⟨_, _, hp, ⟨fun i => i.elim0, fun j t ht => ?_,
    fun i => i.elim0, fun j t ht => ?_⟩, ?_⟩, ?_, fun q hq => ?_⟩
  · obtain rfl := Subsingleton.elim j 0
    simp [verticalBand, γ, η]
  · obtain rfl := Subsingleton.elim j 0
    obtain ⟨k, hk, e⟩ := hv t ht
    have hd : HasDerivAt (fun s => η t + r * s) r 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul r).const_add (η t)
    have hw : bandWidth (verticalBand γ η r) t = (r / k) • (arc 0 t).vector := by
      rw [bandWidth_of_vertical (fun s => rfl) hd.differentiableAt, e]
      exact Prod.ext (smul_zero _).symm (hd.deriv.trans (div_mul_cancel₀ r hk.ne').symm)
    rw [hw]
    exact (isBeside_self.2 (h.independent 0 t ht)).smul_right (div_pos hr hk)
  · exact Prod.ext rfl (congrArg (bandEnds _) hstate)
  · exact isVerticalArc_arcTangle_verticalBand hr hp hi _ _
  · rw [arcTangle_bands] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    exact ⟨p.1, hp.1, rfl⟩

end Links5
