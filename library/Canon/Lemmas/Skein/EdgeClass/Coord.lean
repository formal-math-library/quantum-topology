/-
Coordinates of an oriented surface near a boundary point, read off a half-disc chart.
-/
import Canon.Lemmas.Jordan.Arc
import Canon.Lemmas.Skein.Cut.Inverse
import Canon.Lemmas.Skein.HalfPlaneBand
import Canon.Lemmas.Skein.TwoPunctures
import Canon.Skein.Stated

/-!
# Coordinates at a boundary point

An orientation-preserving half-disc chart `ψ` whose image of the open square of half-side `2` is
open has an inverse on that image, which is smooth up to the boundary.  A positively oriented
parametrised piece of the surface has positive determinant in these coordinates.

## Main results

* `Skein.IsOrientedHalfDisc.exists_coord`: the coordinates;
* `Skein.IsOrientedHalfDisc.fderivWithin_coord_det_pos`: positive pieces have positive
  determinant.
-/

open Set Module Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Skein.IsOrientedHalfDisc

open HalfPlaneBand

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {ψ : EuclideanHalfSpace 2 → S}

/-- The differential of a half-disc chart is injective. -/
theorem injective_mfderiv (hψ : IsOrientedHalfDisc o ψ) (x : EuclideanHalfSpace 2) :
    Function.Injective (mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ x) := by
  obtain ⟨A, hA, -⟩ := hψ.2.1 x
  exact fun u v h => A.injective (by rw [hA, hA, h])

/-- **The coordinates of a half-disc chart** on the image of the open square of half-side `2`. -/
theorem exists_coord [T2Space S] (hψ : IsOrientedHalfDisc o ψ) :
    ∃ z : S → EuclideanSpace ℝ (Fin 2),
      ContMDiffOn (𝓡∂ 2) (𝓡 2) ∞ z (ψ '' {x | ∀ k, |x.val k| < 2}) ∧
      (∀ x : EuclideanHalfSpace 2, (∀ k, |x.val k| < 2) → z (ψ x) = x.val) ∧
      (∀ y ∈ ψ '' {x | ∀ k, |x.val k| < 2}, 0 ≤ z y 0 ∧ ψ (pt (z y 0) (z y 1)) = y ∧
        (y ∈ (𝓡∂ 2).boundary S ↔ z y 0 = 0)) := by
  set ρ := Function.invFunOn ψ standardHalfDisc with hρ
  have hsub : {x : EuclideanHalfSpace 2 | ∀ k, |x.val k| < 2} ⊆ standardHalfDisc :=
    fun x hx k => (hx k).le.trans (by norm_num)
  have hleft : ∀ x ∈ standardHalfDisc, ρ (ψ x) = x := fun x hx =>
    hψ.2.2.1.leftInvOn_invFunOn hx
  refine ⟨fun y => (ρ y).val, ?_, fun x hx => by simp only [hleft x (hsub hx)], ?_⟩
  · have hK : IsCompact (standardHalfDisc : Set (EuclideanHalfSpace 2)) :=
      TwoPunctures.isCompact_standardHalfDisc
    have hc : ContinuousOn ρ (ψ '' {x | ∀ k, |x.val k| < 2}) :=
      (Jordan.continuousOn_invFunOn hK hψ.1.continuous.continuousOn hψ.2.2.1).mono (image_mono hsub)
    have hs : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ ρ (ψ '' {x | ∀ k, |x.val k| < 2}) := by
      refine contMDiffOn_of_comp hψ.1 hψ.injective_mfderiv hc ?_
      refine contMDiffOn_id.congr ?_
      rintro _ ⟨x, hx, rfl⟩
      simp [hleft x (hsub hx)]
    exact (ModelWithCorners.contMDiff (𝓡∂ 2)).comp_contMDiffOn hs
  · rintro _ ⟨x, hx, rfl⟩
    simp only [hleft x (hsub hx)]
    refine ⟨x.2, congrArg ψ (PuncturedHalfPlane.ext_val ?_ ?_), hψ.2.2.2 x⟩
    · rw [pt_val_zero, max_eq_left x.2]
    · rw [pt_val_one]

/-- **Positive pieces have positive determinant.**  Let `g` be a piece of the surface
parametrised by the plane, differentiable within `D` at `p`, whose differential sends the
standard basis to a positively oriented basis.  A lift `h` of `g` through the chart has positive
determinant there. -/
theorem fderivWithin_coord_det_pos (hψ : IsOrientedHalfDisc o ψ)
    {g : EuclideanSpace ℝ (Fin 2) → S} {h : EuclideanSpace ℝ (Fin 2) → EuclideanHalfSpace 2}
    {D : Set (EuclideanSpace ℝ (Fin 2))} {p : EuclideanSpace ℝ (Fin 2)}
    (hu : UniqueDiffWithinAt ℝ D p)
    (hh : MDifferentiableWithinAt (𝓡 2) (𝓡∂ 2) h D p)
    (heq : g =ᶠ[𝓝[D] p] ψ ∘ h) (hp : g p = ψ (h p))
    (hb : ∃ b : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) (g p)),
      (∀ i : Fin 2, b i = mfderivWithin (𝓡 2) (𝓡∂ 2) g D p (EuclideanSpace.single i (1 : ℝ))) ∧
      (b.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)).orientation =
        o.toFun (g p)) :
    0 < fderivWithin ℝ (fun q => (h q).val) D p (EuclideanSpace.single 0 1) 0 *
        fderivWithin ℝ (fun q => (h q).val) D p (EuclideanSpace.single 1 1) 1 -
      fderivWithin ℝ (fun q => (h q).val) D p (EuclideanSpace.single 1 1) 0 *
        fderivWithin ℝ (fun q => (h q).val) D p (EuclideanSpace.single 0 1) 1 := by
  obtain ⟨b, hb, hbo⟩ := hb
  obtain ⟨A, hA, hAo⟩ := hψ.2.1 (h p)
  set L := fderivWithin ℝ (fun q => (h q).val) D p with hL
  have hLd : mfderivWithin (𝓡 2) (𝓡∂ 2) h D p = L := by
    rw [hh.mfderivWithin]
    simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend, chartAt_self_eq,
      mfld_simps]
    rfl
  have hd : mfderivWithin (𝓡 2) (𝓡∂ 2) g D p =
      (mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ (h p)).comp (mfderivWithin (𝓡 2) (𝓡∂ 2) h D p) := by
    rw [heq.mfderivWithin_eq hp]
    exact mfderiv_comp_mfderivWithin p ((hψ.1 _).mdifferentiableAt (by simp)) hh
      (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 hu)
  let A' : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := A
  let b' : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) := b
  have hcol : ∀ i : Fin 2, b' i = A' (L (EuclideanSpace.single i 1)) := fun i => by
    refine (hb i).trans ?_
    rw [hd, ← hLd]
    exact (hA _).symm
  let σ : Fin 2 ≃ Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))) :=
    finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm
  let e : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let c := b'.map A'.symm
  have hω : ((e.reindex σ).orientation) =
      (halfPlaneOrientation.toFun (h p) : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
        (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))))) := by
    rw [Basis.orientation_reindex]
    rfl
  have e3 : ((b'.reindex σ).orientation : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))))) = o.toFun (ψ (h p)) :=
    hbo.trans (congrArg (fun y : S => (id (o.toFun y) : _root_.Orientation ℝ
      (EuclideanSpace ℝ (Fin 2)) (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))))) hp)
  have e4 : _root_.Orientation.map _ A' (e.reindex σ).orientation = o.toFun (ψ (h p)) := by
    rw [hω]
    exact (Manifold.Orientation.reindex_finCongr_self _ _).symm.trans hAo
  have hco : (e.reindex σ).orientation = (c.reindex σ).orientation := by
    refine (_root_.Orientation.map _ A').injective (e4.trans (e3.symm.trans ?_))
    have : b'.reindex σ = (c.reindex σ).map A' :=
      Basis.eq_of_apply_eq fun i => by simp [c]
    rw [this, Basis.orientation_map]
  have hpos := (Basis.orientation_eq_iff_det_pos _ _).1 hco
  rw [Basis.det_reindex] at hpos
  have hcol' : ∀ i, c i = L (EuclideanSpace.single i 1) := fun i => by simp [c, hcol]
  have hfun : (c.reindex σ : Fin _ → EuclideanSpace ℝ (Fin 2)) ∘ σ = c := by
    funext i
    simp
  rw [hfun, Basis.det_apply, Matrix.det_fin_two] at hpos
  simpa [Basis.toMatrix_apply, e, hcol'] using hpos

end Skein.IsOrientedHalfDisc
