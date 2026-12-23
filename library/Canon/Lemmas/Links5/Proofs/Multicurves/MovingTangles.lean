/-
The curves under a moving tangle without crossings are moving curves.
-/
import Canon.Lemmas.Links5.Proofs.SurfaceIsotopy.MovingCurves
import Canon.Other.Proofs.Lemmas.Manifold.OpensDifferential
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.ShadowIsotopy
import Canon.Other.Proofs.Lemmas.Skein.StatedSpanning.ArcSweep

/-!
# The curves under a moving tangle

A tangle over an open part of a surface moves, and its framing stays vertical and its projection to
the surface free of double points.  Then its projection consists of moving curves of the surface.

## Main results

* `Links5.isMovingCurves_of_isEmbeddedDiagram`: the projection.
-/

open Set TopologicalSpace
open scoped Manifold ContDiff
open Canon.Skein

noncomputable section

namespace Links5

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {U : Opens F} {n m : ℕ}

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- A curve in an open part of a surface has the same velocity in the surface. -/
theorem mfderivWithin_val_comp {x : ℝ → U} {s : Set ℝ} {t : ℝ}
    (hx : MDifferentiableWithinAt 𝓘(ℝ) (𝓡∂ 2) x s t) (hs : UniqueDiffWithinAt ℝ s t) :
    (mfderivWithin 𝓘(ℝ) (𝓡∂ 2) (fun u => (x u : F)) s t : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)) =
      mfderivWithin 𝓘(ℝ) (𝓡∂ 2) x s t := by
  have h := mfderiv_comp_mfderivWithin t
    ((contMDiff_subtype_val (I := 𝓡∂ 2) (n := ∞) (U := U)).mdifferentiableAt (by simp)) hx
    hs.uniqueMDiffWithinAt
  rw [Canon.mfderiv_subtypeVal_opens] at h
  exact h

/-- The projection of a moving tangle with vertical framing and without double points consists of
moving curves. -/
theorem isMovingCurves_of_isEmbeddedDiagram {Φ : Fin n → ℝ × ℝ → FramedPoint U}
    {Ψ : Fin m → ℝ × ℝ → FramedPoint U}
    (h : ∀ s, IsTangleBand (fun i t => Φ i (s, t)) fun i t => Ψ i (s, t))
    (hΦ : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞ (Φ i))
    (hΨ : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞ (Ψ i) (univ ×ˢ Icc 0 1))
    (hd : ∀ s, (⟨_, _, _, _, h s⟩ : Tangle U).IsEmbeddedDiagram) :
    IsMovingCurves (fun i q => ((Φ i q).proj.1 : F)) fun i q => ((Ψ i q).proj.1 : F) := by
  have hc : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ fun q => (Φ i q).proj.1 := fun i =>
    contMDiff_shadow.comp (hΦ i)
  have ha : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (fun q => (Ψ i q).proj.1)
      (univ ×ˢ Icc 0 1) := fun i => contMDiff_shadow.comp_contMDiffOn (hΨ i)
  have hax : ∀ i s, ∀ t ∈ Icc (0 : ℝ) 1,
      MDifferentiableWithinAt 𝓘(ℝ) (𝓡∂ 2) (fun u => (Ψ i (s, u)).proj.1) (Icc 0 1) t :=
    fun i s t ht => ((ha i).comp (contMDiff_const.prodMk_space contMDiff_id).contMDiffOn
      (fun t ht => ⟨mem_univ _, ht⟩) t ht).mdifferentiableWithinAt (by simp)
  have hav := fun i s t ht => mfderivWithin_val_comp (hax i s t ht)
    (uniqueDiffOn_Icc zero_lt_one t ht)
  refine
    { loop_smooth := fun i => contMDiff_subtype_val.comp (hc i)
      loop_periodic := fun i s t =>
        congrArg (fun k : FramedPoint U => (k.proj.1 : F)) ((h s).loops.periodic i t)
      loop_interior := fun i q => (𝓡∂ 2).isInteriorPoint_iff_isInteriorPoint_val.1
        ((h q.1).loop_interior i q.2)
      loop_velocity := fun i s t => ?_
      loop_injective := fun i j s t u e => (hd s).2.2.1 i j t u (Subtype.ext e)
      arc_smooth := fun i => contMDiff_subtype_val.comp_contMDiffOn (ha i)
      arc_interior := fun i s t ht => (𝓡∂ 2).isInteriorPoint_iff_isInteriorPoint_val.1
        ((h s).arc_interior i t ht)
      arc_boundary := fun i s => ⟨(𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.1
        ((h s).end_boundary i false), (𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.1
        ((h s).end_boundary i true)⟩
      arc_velocity := fun i s t ht => ?_
      arc_transverse := fun i s t ht => ?_
      arc_injective := fun i j s t ht u hu e => (hd s).2.2.2.2 i j t ht u hu (Subtype.ext e)
      disjoint := fun i j s t u hu e => (hd s).2.2.2.1 i j t u hu (Subtype.ext e) }
  · have hx : MDifferentiableAt 𝓘(ℝ) (𝓡∂ 2) (fun u => (Φ i (s, u)).proj.1) t :=
      ((hc i).comp (contMDiff_const.prodMk_space contMDiff_id)).mdifferentiableAt (by simp)
    have h1 := mfderivWithin_val_comp hx.mdifferentiableWithinAt uniqueDiffWithinAt_univ
    rw [mfderivWithin_univ, mfderivWithin_univ] at h1
    exact fun h0 => (hd s).isVertical.hasImmersedShadow.1 i t
      ((DFunLike.congr_fun h1 1).symm.trans h0)
  · exact fun h0 => (hd s).isVertical.hasImmersedShadow.2 i t ht
      ((DFunLike.congr_fun (hav i s t ht) 1).symm.trans h0)
  · obtain ⟨b, rfl⟩ : ∃ b, endTime b = t := by
      rcases ht with rfl | rfl
      exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
    have htI := endTime_mem b
    refine fun h0 => (h s).transverse i b ?_
    have h1 := (Manifold.mem_boundaryTangentSpace_iff
      ((𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.1 ((h s).end_boundary i b)) _).1 h0
    have hz : MDifferentiableWithinAt 𝓘(ℝ) 𝓘(ℝ) (fun u => (Ψ i (s, u)).proj.2) (Icc 0 1)
        (endTime b) :=
      ((contMDiff_height.comp_contMDiffOn ((h s).smooth i)) _ htI).mdifferentiableWithinAt (by simp)
    refine (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0)
      (arcVelocity_prodMk_fst htI (hax i s _ htI) hz)).trans ?_
    exact (congrArg (fun A : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => A 1 0)
      (hav i s _ htI)).symm.trans h1

/-- The projection of a tangle with vertical framing and without double points, at rest. -/
theorem isMovingCurves_const {T : Tangle U} (hT : T.IsEmbeddedDiagram) :
    IsMovingCurves (fun i q => ((T.loop i q.2).proj.1 : F)) fun i q => ((T.arc i q.2).proj.1 : F) :=
  isMovingCurves_of_isEmbeddedDiagram (Φ := fun i q => T.loop i q.2) (Ψ := fun i q => T.arc i q.2)
    (fun _ => T.isTangleBand)
    (fun i => (T.isTangleBand.loops.smooth i).comp contDiff_snd.contMDiff)
    (fun i => (T.isTangleBand.smooth i).comp contDiff_snd.contMDiff.contMDiffOn fun _ hq => hq.2)
    fun _ => hT

end Links5
