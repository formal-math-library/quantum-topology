/-
The degrees of conjugate pairs.
-/
import Canon.Lemmas.Manifold.FrameHodge.SupBound
import Canon.Lemmas.MonopoleFloer.Conjugate.Basic
import Canon.Lemmas.MonopoleFloer.Levels.Datum
import Canon.Lemmas.SeibergWitten.SpinorFlow.ConjugateFlow
import Canon.Lemmas.SeibergWitten.SpinorFlow.SpinorFlow
import Canon.Lemmas.SeibergWitten.VortexSurface.ReebPath

/-!
# Conjugate pairs have the same degree

Right multiplication of the spinors by a map to the unit quaternions that is homotopic to one does
not change the spectral flow to large constant spinors.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.boundedFlow_conjugateField`: the flow to the conjugate
  pair.
* `FurtherProofs.MonopoleKnot.SliceDatum.HasDegree.conjugateField`: the degree.
-/

open FarTopology.InstantonClosed Filter Manifold MeasureTheory MonopoleFloer Quaternion
open FurtherProofs.MonopoleKnot SeibergWitten SeibergWitten.SpinorFlow Set
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum} {g : D.Slice → ℍ[ℝ]} {X : (y : D.Slice) → TangentSpace (𝓡 3) y}
  {q' : MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice} {x : MonopoleFloer.Field D.Slice}

/-- The flow from the extended Hessian at a pair to that at the conjugate pair. -/
theorem boundedFlow_conjugateField
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun y => (⟨y, X y⟩ : TangentBundle (𝓡 3) D.Slice))
    (hX0 : ∀ y, X y ≠ 0) (hq' : IsTame D.isLocalFrameOn X q')
    (h : AreConjugate D.isLocalFrameOn g D.field X D.perturbation q') (hx : IsSmoothField x)
    {G G' : D.Slice → SpinorPair →L[ℝ] SpinorPair} (hG : IsGaugeField (I := 𝓡 3) sliceSymbol G G')
    (hGg : ∀ y v w, G y (WithLp.toLp 2 (v, w)) = WithLp.toLp 2 (v, w * g y)) :
    boundedFlow (jetValue D.isLocalFrameOn SpinorPair)
      (diracL D.isLocalFrameOn sliceSymbol _ isFrameChange_one) (D.zeroPart x)
        (({ D with
          field := X, contMDiff_field := hX, field_ne_zero := hX0, perturbation := q',
          isTame := hq', allowed := univ, gaugeField_mem := fun _ _ _ _ => trivial } :
            SliceDatum).zeroPart
            (MonopoleFloer.conjugateField D.isLocalFrameOn D.field g x)) =
      -gaugeFlow D.isLocalFrameOn isFrameChange_one hG := by
  have hx' := hx.conjugateField h.contMDiff_direction h.contMDiff
  obtain ⟨L, hL⟩ := exists_isGradientOf_gradient (he := D.isLocalFrameOn) D.contMDiff_field
    D.field_ne_zero D.isTame
  obtain ⟨L', hL'⟩ := exists_isGradientOf_gradient (he := D.isLocalFrameOn) hX hX0 hq'
  refine (isZeroPart_zeroPart hx).boundedFlow_eq_neg_gaugeFlow
    isCliffordSystem_sliceSymbol (isZeroPart_zeroPart (D := { D with
          field := X, contMDiff_field := hX, field_ne_zero := hX0, perturbation := q',
          isTame := hq', allowed := univ, gaugeField_mem := fun _ _ _ _ => trivial }) hx')
      (isSymmetric_sliceOperator _ _ hx hL) (isSymmetric_sliceOperator _ _ hx' hL') hG
      fun v w hvw y => ?_
  exact (sliceOperator_conjugateField h.contMDiff_direction h.field_ne_zero h.contMDiff
    h.normSq_eq_one h.imQ_direction D.isTame.smooth hq'.smooth h.perturbation _ hx hx' (a := v)
      (fun y => (hvw y).trans (hGg y _ _)) y).trans (hGg y _ _).symm

/-- There is no flow between large spinors of length one which are homotopic. -/
theorem eventually_flow_eq_zero (D : SliceDatum) {c : MonopoleFloer.Field D.Slice}
    (hq : D.perturbation = fun _ => c) {g : D.Slice → ℍ[ℝ]} (hg : VortexSurface.IsUnitHomotopic g)
    {a : D.Slice → Fin 3 → ℝ} (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a) :
    ∀ᶠ t : ℝ in atTop, D.flow (a, fun y => t * g y) (0, fun _ => (t : ℍ[ℝ])) = 0 := by
  obtain ⟨o, e, he⟩ := FrameHodge.exists_orientedFrame D.isLocalFrameOn
  obtain ⟨K, hK, hK1, hK0, hKg⟩ := hg
  have hm (t : ℝ) : (fun y => K (t, y)) ∈ InstantonFloer.Closed.gaugeGroup D.Slice :=
    ⟨hK.comp (contMDiff_const.prodMk contMDiff_id), fun y => hK1 (t, y)⟩
  have hg1 (y : D.Slice) : ‖g y‖ = 1 := by rw [← hKg, hK1]
  have hgs : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g := (hm 1).1.congr fun y => (hKg y).symm
  have hdeg : spinorDegree e g = spinorDegree e fun _ => 1 := by
    refine Eq.trans ?_ ((gaugeDegree_eq_of_homotopy e hK hm 1 0).trans ?_)
    · exact congrArg (InstantonFloer.Closed.gaugeDegree e) (funext fun y => by simp [hKg, hg1])
    · exact congrArg (InstantonFloer.Closed.gaugeDegree e) (funext fun y => by simp [hK0])
  obtain ⟨t₀, ht₀⟩ := exists_forall_flow_eq D e he hq (x := (a, g)) (y := (0, fun _ => 1)) ⟨ha, hgs⟩
    ⟨contMDiff_const, contMDiff_const⟩
    (fun y hy => one_ne_zero ((hg1 y).symm.trans (norm_eq_zero.2 hy))) fun _ => one_ne_zero
  filter_upwards [eventually_ge_atTop t₀] with t ht
  have h1 := ht₀ t ht t ht
  rw [hdeg, sub_self, Int.cast_eq_zero] at h1
  have h2 : (fun y => (t : ℍ[ℝ]) * g y) = t • g :=
    funext fun y => Quaternion.coe_mul_eq_smul t (g y)
  have h3 : (fun _ : D.Slice => (t : ℍ[ℝ])) = t • fun _ => 1 := funext fun y =>
    Algebra.algebraMap_eq_smul_one (A := ℍ[ℝ]) t
  rw [h2, h3]
  exact h1

/-- The flows between four operators. -/
private theorem boundedFlow_eq {X 𝓗 : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗]
    {j T : X →L[ℝ] 𝓗} (h : SpectralFlow.CompactResolvent j T) {A A' B B' C : 𝓗 →L[ℝ] 𝓗}
    (hA : A ∈ symmOps 𝓗) (hA' : A' ∈ symmOps 𝓗) (hB : B ∈ symmOps 𝓗) (hB' : B' ∈ symmOps 𝓗)
    (hC : C ∈ symmOps 𝓗)
    {n k : ℤ} (h1 : boundedFlow j T A A' = n) (h2 : boundedFlow j T B B' = n)
    (h3 : boundedFlow j T A B = k) (h4 : boundedFlow j T B' C = 0) : boundedFlow j T A' C = k := by
  have h5 := boundedFlow_add h hA hA' hB'
  have h6 := boundedFlow_add h hA hB hB'
  have h7 := boundedFlow_add h hA' hB' hC
  linarith

/-- **Conjugate pairs have the same degree.** -/
theorem HasDegree.conjugateField (hg : VortexSurface.IsUnitHomotopic g)
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun y => (⟨y, X y⟩ : TangentBundle (𝓡 3) D.Slice))
    (hX0 : ∀ y, X y ≠ 0) (hq' : IsTame D.isLocalFrameOn X q')
    (h : AreConjugate D.isLocalFrameOn g D.field X D.perturbation q')
    (hx : IsSmoothField x) {k : ℤ} (hk : D.HasDegree x k) :
    ({ D with
        field := X, contMDiff_field := hX, field_ne_zero := hX0, perturbation := q',
        isTame := hq', allowed := univ, gaugeField_mem := fun _ _ _ _ => trivial } :
          SliceDatum).HasDegree
      (MonopoleFloer.conjugateField D.isLocalFrameOn D.field g x) k := by
  let D' : SliceDatum := { D with
    field := X, contMDiff_field := hX, field_ne_zero := hX0, perturbation := q', isTame := hq',
    allowed := univ, gaugeField_mem := fun _ _ _ _ => trivial }
  obtain ⟨o, e, -⟩ := FrameHodge.exists_orientedFrame D.isLocalFrameOn
  obtain ⟨G, G', hG, hGg, -⟩ := exists_isGaugeField_sliceSymbol e (h := g) ⟨h.contMDiff, fun y => by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, sq, ← normSq_eq_norm_mul_self, h.normSq_eq_one,
      one_pow]⟩
  have h0 : AreConjugate D.isLocalFrameOn g D.field X 0 0 :=
    { h with perturbation := fun _ => Prod.ext rfl (funext fun y => (zero_mul _).symm) }
  have := completeSpace_frameSobolevJets (V := SpinorPair) D.isLocalFrameOn
  have hcr := compactResolvent_diracL isCliffordSystem_sliceSymbol D.isLocalFrameOn
    (isFrameChange_one (I := 𝓡 3) (M := D.Slice))
  have hs (t : ℝ) : IsSmoothField ((0, fun _ => (t : ℍ[ℝ])) : MonopoleFloer.Field D.Slice) :=
    ⟨contMDiff_const, contMDiff_const⟩
  have hc {y : MonopoleFloer.Field D.Slice} (hy : IsSmoothField y) :=
    hy.conjugateField h.contMDiff_direction h.contMDiff
  filter_upwards [hk, eventually_flow_eq_zero D'.unperturbed (c := 0) rfl hg (hc (hs 0)).1]
    with t ht ht'
  exact boundedFlow_eq hcr (zeroPart_mem_symmOps hx) (zeroPart_mem_symmOps (D := D') (hc hx))
    (zeroPart_mem_symmOps (D := D.unperturbed) (hs t))
    (zeroPart_mem_symmOps (D := D'.unperturbed) (hc (hs t)))
    (zeroPart_mem_symmOps (D := D'.unperturbed) (hs t))
    (boundedFlow_conjugateField hX hX0 hq' h hx hG hGg)
    (boundedFlow_conjugateField (D := D.unperturbed) hX hX0 D'.unperturbed.isTame h0 (hs t) hG hGg)
    ht ht'

end FurtherProofs.MonopoleKnot.SliceDatum
