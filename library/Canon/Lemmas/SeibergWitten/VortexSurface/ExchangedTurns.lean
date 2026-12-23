/-
Fields over two slices which are turned back to static unit fields and exchanged.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.ExchangedFields
import Canon.Lemmas.SeibergWitten.VortexSurface.TurnField
import Canon.Lemmas.SeibergWitten.VortexSurface.TurnedEquations

/-!
# Turned fields over two slices whose cores are exchanged

The fields over two slices have complex structures by moving unit fields. These are turned back to
static unit fields, so that the structures are fields of linear maps over the slices. We give the
values of the complex structure which exchanges the fields in the cores.

## Main definitions

* `FurtherProofs.MonopoleKnot.SliceDatum.IsTurned`: a moving unit field, which is turned back.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsTurned.field`: the complex structure on the slice.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.IsTurned.inner_oppositePath`: products of turned fields.
* `FurtherProofs.MonopoleKnot.SliceDatum.AreCores.exchange_oppositePath`: **the fields of both
  slices** after the exchange.
-/

open ContinuousLinearMap (adjoint)
open Manifold MeasureTheory MonopoleFloer Set UniformSpace
open FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace Topology

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface

section Turn

variable {D : SliceDatum} {v : ℝ → D.Slice → Fin 3 → ℝ} {w : D.Slice → Fin 3 → ℝ}
  {g : D.Slice → ℂ}

variable (D g v w) in
/-- The values of fields which are turned back from `v` to `w`, in the opposite frame and in the
gauge `g`. -/
private def turnGauge (t : ℝ) (y : D.Slice) : SpinorPair →ₗ[ℝ] SpinorPair :=
  gaugePair (direction D.isLocalFrameOn D.field y) (g y) ∘ₗ
    flipPair.toLinearEquiv.toLinearMap ∘ₗ (formMul (star (turnPath (v t y) (w y) 1))).toLinearMap

private theorem turnPair_gaugePair (w n : Fin 3 → ℝ) (c : ℂ) (X : SpinorPair) :
    turnPair w n (gaugePair n c X) = gaugePair n c (turnPair w n X) := by
  refine pair_ext rfl ?_
  change X.snd * _ * _ = X.snd * _ * _
  rw [mul_assoc, mul_assoc, sub_mul, mul_sub (imQ n), smul_mul_assoc, mul_smul_comm,
    Quaternion.coe_commutes]

private theorem turnPair_flipPair (w n : Fin 3 → ℝ) (X : SpinorPair) :
    turnPair w n (flipPair X) = flipPair (turnPair w n X) :=
  pair_ext (neg_mul _ _) rfl

/-- Turned fields and the complex structures. -/
private theorem turnPair_turnGauge {t : ℝ} {y : D.Slice} (hv : v t y ⬝ᵥ v t y = 1)
    (hw : w y ⬝ᵥ w y = 1) (X : SpinorPair) :
    turnPair (w y) (direction D.isLocalFrameOn D.field y) (turnGauge D v w g t y X) =
      turnGauge D v w g t y (turnPair (v t y) (direction D.isLocalFrameOn D.field y) X) := by
  have h1 := congrArg star (turnPath_mul_imQ hv hw)
  have h2 : star (turnPath (v t y) (w y) 1) * imQ (w y) =
      imQ (v t y) * star (turnPath (v t y) (w y) 1) := by
    rw [star_mul, star_mul, star_imQ, star_imQ, neg_mul, mul_neg, neg_inj] at h1
    exact h1.symm
  change turnPair _ _ (gaugePair _ _ (flipPair (formMul _ X))) = _
  rw [turnPair_gaugePair, turnPair_flipPair, turnPair_formMul h2]
  rfl

/-- The unit quaternions depend smoothly on both fields. -/
private theorem contDiffAt_turnPath {v w : Fin 3 → ℝ} (h : 0 < 1 + w ⬝ᵥ v) :
    ContDiffAt ℝ ∞ (fun x : (Fin 3 → ℝ) × (Fin 3 → ℝ) => turnPath x.1 x.2 1) (v, w) := by
  let z : (Fin 3 → ℝ) × (Fin 3 → ℝ) → ℍ[ℝ] := fun x => 1 - (1 : ℝ) • (imQCLM x.2 * imQCLM x.1)
  have h1 : ContDiff ℝ ∞ z := by fun_prop
  have h2 : z (v, w) ≠ 0 := fun h0 => h.ne' (by
    have h3 : 1 - (1 : ℝ) • (imQ w * imQ v) = 0 := h0
    have h4 := congrArg (fun x : ℍ[ℝ] => x.re) h3
    rw [one_smul, imQ_mul_imQ_eq] at h4
    simpa [imQ_re] using h4)
  exact ((h1.contDiffAt.norm ℝ h2).inv (norm_ne_zero_iff.2 h2)).smul h1.contDiffAt

/-- Test fields in another gauge are test fields. -/
private theorem isTestField_gaugePair (hg : g ∈ gaugeGroup D.Slice)
    {V : ℝ → D.Slice → SpinorPair} (hV : IsTestField univ V) :
    IsTestField univ fun t y =>
      gaugePair (direction D.isLocalFrameOn D.field y) (g y) (V t y) := by
  have h1 : ContDiff ℝ ∞ fun x : ℍ[ℝ] × ℂ × (Fin 3 → ℝ) =>
      x.1 * (algebraMapCLM ℝ ℍ[ℝ] (Complex.reCLM x.2.1) -
        Complex.imCLM x.2.1 • imQCLM x.2.2) := by fun_prop
  have h2 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ fun p : ℝ × D.Slice => g p.2 :=
    hg.1.comp contMDiff_snd
  have h3 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞
      fun p : ℝ × D.Slice => direction D.isLocalFrameOn D.field p.2 :=
    (contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field D.field_ne_zero).comp
      contMDiff_snd
  have h4 := h1.comp_contMDiff
    (((WithLp.sndL 2 ℝ ℍ[ℝ] ℍ[ℝ]).contMDiff.comp hV.1).prodMk_space (h2.prodMk_space h3))
  exact hV.of_eq_zero ((WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ] ℍ[ℝ]).symm.contDiff.comp_contMDiff
    (((WithLp.fstL 2 ℝ ℍ[ℝ] ℍ[ℝ]).contMDiff.comp hV.1).prodMk_space h4)) fun t y h => by
      rw [h, map_zero]

variable (hg : g ∈ gaugeGroup D.Slice)
  (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × D.Slice => v p.1 p.2)
  (hw : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ w) (hvw : ∀ t y, 0 < 1 + w y ⬝ᵥ v t y)

include hv hw hvw

private theorem contMDiff_turnPath : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
    fun p : ℝ × D.Slice => turnPath (v p.1 p.2) (w p.2) 1 := fun p =>
  (contDiffAt_turnPath (hvw p.1 p.2)).contMDiffAt.comp p
    (hv.prodMk_space (hw.comp contMDiff_snd) p)

/-- Turned fields are test fields. -/
private theorem isTestField_turnBack {V : ℝ → D.Slice → SpinorPair} (hV : IsTestField univ V) :
    IsTestField univ (turnBack v w 1 V) :=
  hV.of_eq_zero ((WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ] ℍ[ℝ]).symm.contDiff.comp_contMDiff
    ((contDiff_mul.comp_contMDiff (((WithLp.fstL 2 ℝ ℍ[ℝ] ℍ[ℝ]).contMDiff.comp hV.1).prodMk_space
      (starQuaternionCLM.contMDiff.comp (contMDiff_turnPath hv hw hvw)))).prodMk_space
        ((WithLp.sndL 2 ℝ ℍ[ℝ] ℍ[ℝ]).contMDiff.comp hV.1))) fun t y h => by
    rw [turnBack, h, map_zero]

include hg

private theorem isTestField_turnGauge {V : ℝ → D.Slice → SpinorPair} (hV : IsTestField univ V) :
    IsTestField univ fun t y => turnGauge D v w g t y (V t y) := by
  have h1 : IsTestField univ fun t y => flipPair (turnBack v w 1 V t y) :=
    (isTestField_turnBack hv hw hvw hV).of_eq_zero
      (flipPair.toContinuousLinearEquiv.toContinuousLinearMap.contMDiff.comp
        (isTestField_turnBack hv hw hvw hV).1) fun t y h => by rw [h, map_zero]
  have h2 := isTestField_gaugePair hg h1
  exact h2

end Turn

/-- Where nothing is turned. -/
private theorem turnGauge_eq {D D' : SliceDatum} {v : ℝ → D.Slice → Fin 3 → ℝ}
    {w : D.Slice → Fin 3 → ℝ} {g : D.Slice → ℂ} {v' : ℝ → D'.Slice → Fin 3 → ℝ}
    {w' : D'.Slice → Fin 3 → ℝ} {g' : D'.Slice → ℂ} {t : ℝ} {y : D.Slice} {y' : D'.Slice}
    (hv : v t y = w y) (hv' : v' t y' = w' y') (hg : g' y' = g y)
    (hd : direction D'.isLocalFrameOn D'.field y' = direction D.isLocalFrameOn D.field y) :
    turnGauge D' v' w' g' t y' = turnGauge D v w g t y := by
  rw [turnGauge, turnGauge, hv, hv', turnPath_self _ zero_le_one, turnPath_self _ zero_le_one, hg,
    hd]

end SeibergWitten.VortexSurface

namespace FurtherProofs.MonopoleKnot.SliceDatum

open SeibergWitten SeibergWitten.VortexSurface

variable {D D' : SliceDatum} {X ι : Type*} [TopologicalSpace X] [Fintype ι]
  {c : ι → OpenPartialHomeomorph X D.Slice} {c' : ι → OpenPartialHomeomorph X D'.Slice}
  {B : Matrix ι ι ℝ} {χ : D.Slice → ℝ} {χ' : D'.Slice → ℝ}

/-- A gauge transformation `g`, and a moving field `v` which is turned back to the static field `w`.
The two fields are never opposite. Where `s` is not zero they are unit fields. -/
structure IsTurned (D : SliceDatum) (g : D.Slice → ℂ) (s : D.Slice → ℝ)
    (v : ℝ → D.Slice → Fin 3 → ℝ) (w : D.Slice → Fin 3 → ℝ) : Prop where
  mem_gaugeGroup : g ∈ gaugeGroup D.Slice
  contMDiff_factor : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ s
  contMDiff : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × D.Slice => v p.1 p.2
  contMDiff_static : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ w
  pos (t : ℝ) (y : D.Slice) : 0 < 1 + w y ⬝ᵥ v t y
  dotProduct_self {y : D.Slice} (hy : s y ≠ 0) (t : ℝ) : v t y ⬝ᵥ v t y = 1 ∧ w y ⬝ᵥ w y = 1

namespace IsTurned

variable {g : D.Slice → ℂ} {s : D.Slice → ℝ} {v : ℝ → D.Slice → Fin 3 → ℝ}
  {w : D.Slice → Fin 3 → ℝ} (h : IsTurned D g s v w)

/-- The field of linear maps which turns the fields by the static field `w`, with the factor `s`. -/
def field : C(D.Slice, SpinorPair →L[ℝ] SpinorPair) :=
  VortexSurface.turnField h.contMDiff_factor h.contMDiff_static
    (contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field D.field_ne_zero)

include h

private theorem isTestField {V : ℝ → D.Slice → SpinorPair} (hV : IsTestField univ V) :
    IsTestField univ fun t y => turnGauge D v w g t y (V t y) :=
  isTestField_turnGauge h.mem_gaugeGroup h.contMDiff h.contMDiff_static h.pos hV

private theorem field_turnGauge (t : ℝ) (y : D.Slice) (X : SpinorPair) :
    h.field y (turnGauge D v w g t y X) = turnGauge D v w g t y
      (s y • VortexSurface.turnPair (v t y) (direction D.isLocalFrameOn D.field y) X) := by
  rw [field, turnField_apply, map_smul]
  by_cases hy : s y = 0
  · rw [hy, zero_smul, zero_smul]
  · rw [turnPair_turnGauge (h.dotProduct_self hy t).1 (h.dotProduct_self hy t).2]

/-- **Products** of turned variations in the opposite frame. -/
theorem inner_oppositePath {e : Fin 3 → (y : D.Slice) → TangentSpace (𝓡 3) y}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {u : (y : D.Slice) → TangentSpace (𝓡 3) y} (ho : AreOpposite e D.frame u D.field 0 0)
    {V W : ℝ → D.Slice → SpinorPair} (hV : IsTestField univ V) (hW : IsTestField univ W) :
    ⟪D.oppositePath g (turnBack v w 1 V), D.oppositePath g (turnBack v w 1 W)⟫ =
      ∫ p : ℝ × D.Slice, ⟪V p.1 p.2, W p.1 p.2⟫ ∂(volume.prod (frameVolume e)) := by
  refine (SliceDatum.inner_oppositePath (he := he) h.mem_gaugeGroup ho
    (isTestField_turnBack h.contMDiff h.contMDiff_static h.pos hV)
    (isTestField_turnBack h.contMDiff h.contMDiff_static h.pos hW)).trans ?_
  refine integral_congr_ae (.of_forall fun p => ?_)
  let T : SpinorPair →ₗᵢ[ℝ] SpinorPair :=
    ⟨formMul (star (VortexSurface.turnPath (v p.1 p.2) (w p.2) 1)),
      norm_formMul ((norm_star _).trans (norm_turnPath (h.pos p.1 p.2) ⟨zero_le_one, le_rfl⟩))⟩
  exact T.inner_map_map _ _

end IsTurned

/-- **The fields of both slices** after the exchange. -/
theorem AreCores.exchange_oppositePath (h : AreCores D D' c c' B χ χ') {g : D.Slice → ℂ}
    {s : D.Slice → ℝ} {v : ℝ → D.Slice → Fin 3 → ℝ} {w : D.Slice → Fin 3 → ℝ}
    (hT : IsTurned D g s v w) {g' : D'.Slice → ℂ} {s' : D'.Slice → ℝ}
    {v' : ℝ → D'.Slice → Fin 3 → ℝ} {w' : D'.Slice → Fin 3 → ℝ} (hT' : IsTurned D' g' s' v' w')
    (hTT' : ∀ {k i}, B k i ≠ 0 → ∀ p ∈ (c i).source, χ (c i p) ≠ 0 → ∀ t,
      v t (c i p) = w (c i p) ∧ v' t (c' k p) = w' (c' k p) ∧ g' (c' k p) = g (c i p) ∧
        direction D'.isLocalFrameOn D'.field (c' k p) = direction D.isLocalFrameOn D.field (c i p))
    {U V W : ℝ → D.Slice → SpinorPair} {U' V' W' : ℝ → D'.Slice → SpinorPair}
    (hV : IsTestField univ V) (hV' : IsTestField univ V')
    (hW : ∀ t i, ∀ p ∈ (c i).source, W t (c i p) = ∑ k, B k i • V' t (c' k p))
    (hW' : ∀ t k, ∀ p ∈ (c' k).source, W' t (c' k p) = ∑ i, B k i • V t (c i p))
    (hU : ∀ t y, U t y = s y • VortexSurface.turnPair (v t y)
      (direction D.isLocalFrameOn D.field y) (V t y) - χ y • W t y)
    (hU' : ∀ t y, U' t y = s' y • VortexSurface.turnPair (v' t y)
      (direction D'.isLocalFrameOn D'.field y) (V' t y) + χ' y • W' t y) :
    let ι (V : ℝ → D.Slice → SpinorPair) := D.oppositePath g (turnBack v w 1 V)
    let ι' (V : ℝ → D'.Slice → SpinorPair) := D'.oppositePath g' (turnBack v' w' 1 V)
    (D.fieldTerm hT.field).compLpL 2 volume (ι V) -
        (adjoint h.coreTerm).compLpL 2 volume (ι' V') = ι U ∧
      h.coreTerm.compLpL 2 volume (ι V) + (D'.fieldTerm hT'.field).compLpL 2 volume (ι' V') =
        ι' U' := by
  refine h.exchange_squarePath (T := turnGauge D v w g) (T' := turnGauge D' v' w' g')
    (fun V hV => hT.isTestField hV) (fun V hV => hT'.isTestField hV) (fun {k i} hB p hp h0 t => ?_)
    (contMDiff_turnField _ _ _) (contMDiff_turnField _ _ _) hT.field_turnGauge hT'.field_turnGauge
    hV hV' (fun t i p hp => ?_) (fun t y hy => ?_) (fun t k p hp => ?_) fun t y hy => ?_
  · obtain ⟨h1, h2, h3, h4⟩ := hTT' hB p hp h0 t
    exact turnGauge_eq h1 h2 h3 h4
  · rw [hU, hW t i p hp]
  · rw [hU, hy, zero_smul, sub_zero]
  · rw [hU', hW' t k p hp]
  · rw [hU', hy, zero_smul, add_zero]

end FurtherProofs.MonopoleKnot.SliceDatum
