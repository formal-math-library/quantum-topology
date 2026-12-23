/-
The spectral flow between conjugate pairs.
-/
import Canon.Lemmas.MonopoleFloer.ConjugateHessian

/-!
# The flow for a conjugate field

Two fields whose directions are conjugate by a map to the unit quaternions give the same spin-c
structure.  The flow between two pairs for one field is the flow between the conjugate pairs for the
other.

## Main result

* `SeibergWitten.SpinorFlow.flow_conjugateField`
-/

open Manifold Quaternion Set
open FarTopology.InstantonClosed FurtherProofs.MonopoleKnot
open MonopoleFloer (conjugateField sliceOperator_conjugateField_of_eq_const)
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.SpinorFlow

/-- **The flow for a conjugate field.** -/
theorem flow_conjugateField (D : SliceDatum) {c c' : MonopoleFloer.Field D.Slice}
    (hq : D.perturbation = fun _ => c) {g : D.Slice → ℍ[ℝ]} (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g)
    (hg1 : ∀ y, Quaternion.normSq (g y) = 1) {X : (y : D.Slice) → TangentSpace (𝓡 3) y}
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun y => (⟨y, X y⟩ : TangentBundle (𝓡 3) D.Slice))
    (hX0 : ∀ y, X y ≠ 0)
    (hgX : ∀ y, imQ (direction D.isLocalFrameOn X y) =
      star (g y) * imQ (direction D.isLocalFrameOn D.field y) * g y)
    (hc' : MonopoleFloer.IsTame D.isLocalFrameOn X fun _ => c') {x y : MonopoleFloer.Field D.Slice}
    (hx : MonopoleFloer.IsSmoothField x) (hy : MonopoleFloer.IsSmoothField y) :
    ({ D with
        field := X, contMDiff_field := hX, field_ne_zero := hX0,
        perturbation := fun _ => c', isTame := hc',
        allowed := univ, gaugeField_mem := fun _ _ _ _ => trivial } : SliceDatum).flow
      (conjugateField D.isLocalFrameOn D.field g x) (conjugateField D.isLocalFrameOn D.field g y) =
        D.flow x y := by
  set D' : SliceDatum := { D with
    field := X, contMDiff_field := hX, field_ne_zero := hX0,
    perturbation := fun _ => c', isTame := hc',
    allowed := univ, gaugeField_mem := fun _ _ _ _ => trivial } with hD'
  have hn := contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field D.field_ne_zero
  let o : Manifold.Orientation (𝓡 3) D.Slice :=
    { toFun := fun y => ((D.isLocalFrameOn.toBasisAt (mem_univ y)).reindex
        (finCongr finrank_euclideanSpace_fin.symm)).orientation
      locally_const := Orientation.eventually_map_frame_orientation finrank_euclideanSpace_fin
        (fun y => D.isLocalFrameOn.toBasisAt (mem_univ y)) fun i => by
          simp only [IsLocalFrameOn.toBasisAt_coe]
          exact (contMDiffOn_univ.1 (D.isLocalFrameOn.contMDiffOn i)).continuous }
  obtain ⟨G, G', hG, hGg, -⟩ := exists_isGaugeField_sliceSymbol
    (o := o) ⟨D.frame, D.isLocalFrameOn, fun _ => rfl⟩ (h := g) ⟨hg, fun y => by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, sq, ← normSq_eq_norm_mul_self, hg1, one_pow]⟩
  have key : ∀ {z : MonopoleFloer.Field D.Slice}, MonopoleFloer.IsSmoothField z →
      boundedFlow (jetValue D.isLocalFrameOn SpinorPair)
        (diracL D.isLocalFrameOn sliceSymbol _ isFrameChange_one) (D.zeroPart z)
          (D'.zeroPart (conjugateField D.isLocalFrameOn D.field g z)) =
        -gaugeFlow D.isLocalFrameOn isFrameChange_one hG := fun {z} hz => by
    have hz' := hz.conjugateField hn hg
    obtain ⟨L, hL⟩ := exists_isGradientOf_gradient (he := D.isLocalFrameOn) D.contMDiff_field
      D.field_ne_zero D.isTame
    obtain ⟨L', hL'⟩ := exists_isGradientOf_gradient (he := D.isLocalFrameOn) hX hX0 hc'
    refine (SliceDatum.isZeroPart_zeroPart hz).boundedFlow_eq_neg_gaugeFlow
      isCliffordSystem_sliceSymbol (SliceDatum.isZeroPart_zeroPart (D := D') hz')
        (isSymmetric_sliceOperator _ _ hz hL) (isSymmetric_sliceOperator _ _ hz' hL') hG
        fun v w hvw y => ?_
    exact (sliceOperator_conjugateField_of_eq_const hn D.field_ne_zero hg hg1 hgX hq rfl
      D.isTame.smooth _ _ hz hz' (a := v) (fun y => (hvw y).trans (hGg y _ _)) y).trans
        (hGg y _ _).symm
  have := completeSpace_frameSobolevJets (V := SpinorPair) D.isLocalFrameOn
  have hcr := compactResolvent_diracL isCliffordSystem_sliceSymbol D.isLocalFrameOn
    (isFrameChange_one (I := 𝓡 3) (M := D.Slice))
  have sx := SliceDatum.zeroPart_mem_symmOps (D := D) hx
  have sy := SliceDatum.zeroPart_mem_symmOps (D := D) hy
  have sx' := SliceDatum.zeroPart_mem_symmOps (D := D') (hx.conjugateField hn hg)
  have sy' := SliceDatum.zeroPart_mem_symmOps (D := D') (hy.conjugateField hn hg)
  have h1 := boundedFlow_add hcr sx sx' sy'
  have h2 := boundedFlow_add hcr sx sy sy'
  rw [key hx] at h1
  rw [key hy] at h2
  exact add_left_cancel (h1.trans (h2.symm.trans (add_comm _ _)))

end SeibergWitten.SpinorFlow
