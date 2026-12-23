/-
Gauge transformations and paths of fields in the opposite frame.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.PathTurns
import Canon.Lemmas.SeibergWitten.VortexSurface.OppositePaths
import Canon.Lemmas.SeibergWitten.VortexSurface.TurnedOperators

/-!
# Paths of fields in another gauge

Gauge transformations of a slice act on the fields over the slice. We compute their action on the
smooth fields, and on the paths of fields in the opposite frame.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_turnValues_eq`: smooth fields.
* `FurtherProofs.MonopoleKnot.SliceDatum.turnValues_oppositePath`: **paths of fields.**
-/

open FarTopology.InstantonClosed (FrameFields)
open FarTopology.InstantonClosed.Cylinder (completionCongr_coe)
open Manifold MeasureTheory MonopoleFloer FurtherProofs.InstantonKnot SeibergWitten
open SeibergWitten.VortexSurface Set UniformSpace WithLp
open scoped ContDiff

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum}

/-- Gauge transformations in terms of the frame. -/
theorem exists_turnValues_eq (u : D.turns) (v : FrameFields D.isLocalFrameOn SpinorPair) :
    ∃ w : FrameFields D.isLocalFrameOn SpinorPair, turnValues u (D.sectionEquiv v) =
        (D.sectionEquiv w : Completion (SmoothSection D.pairs)) ∧
      ∀ y, w y = gaugePair (direction D.isLocalFrameOn D.field y) (u.1 y) (v y) :=
  ⟨_, (completionCongr_coe (D.turnSection u) _).trans (congrArg _ (sectionEquiv_turnFields u
    (hn := contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field D.field_ne_zero)
      v).symm), fun _ => rfl⟩

/-- Multiplication of spinors in terms of constant linear maps. -/
private theorem spinorSMul_eq (n : Fin 3 → ℝ) (c : ℂ) (q : Quaternion ℝ) :
    spinorSMul n c q = spinorSMul 0 0 q + c.re • (q - spinorSMul 0 0 q) +
      c.im • (n 0 • (spinorSMul ![1, 0, 0] Complex.I q - spinorSMul 0 0 q) +
        n 1 • (spinorSMul ![0, 1, 0] Complex.I q - spinorSMul 0 0 q) +
        n 2 • (spinorSMul ![0, 0, 1] Complex.I q - spinorSMul 0 0 q)) := by
  first
  | (ext <;> simp [spinorSMul, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;> ring1)
  | (ext <;> simp [spinorSMul, imQ_re, imQ_imI, imQ_imJ, imQ_imK, -mul_eq_mul_left_iff,
      -mul_eq_mul_right_iff] <;> ring1)
  | (ext <;> simp [spinorSMul, imQ, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;> ring1)
  | (ext <;> simp [spinorSMul] <;> ring1)

/-- Gauge transformations of pairs in terms of constant linear maps. -/
private theorem gaugePair_eq (n : Fin 3 → ℝ) (c : ℂ) (X : SpinorPair) :
    gaugePair n c X = gaugePair 0 0 X + c.re • (X - gaugePair 0 0 X) +
      c.im • (n 0 • (gaugePair ![1, 0, 0] Complex.I X - gaugePair 0 0 X) +
        n 1 • (gaugePair ![0, 1, 0] Complex.I X - gaugePair 0 0 X) +
        n 2 • (gaugePair ![0, 0, 1] Complex.I X - gaugePair 0 0 X)) := by
  have h1 {E : Type} [AddCommGroup E] [Module ℝ E] (q : E) : q = q + c.re • (q - q) +
      c.im • (n 0 • (q - q) + n 1 • (q - q) + n 2 • (q - q)) := by simp
  exact WithLp.ofLp_injective 2 (Prod.ext (h1 X.fst) (spinorSMul_eq n c X.snd))

/-- Fields in the opposite frame and in another gauge. -/
private theorem isTestField_gaugePair {g : D.Slice → ℂ} (hg : g ∈ gaugeGroup D.Slice)
    {V : ℝ → D.Slice → SpinorPair} (hV : IsTestField univ V) : IsTestField univ fun t y =>
      gaugePair (direction D.isLocalFrameOn D.field y) (g y) (flipPair (V t y)) := by
  have h1 : IsTestField univ fun t y => flipPair (V t y) :=
    ⟨flipPair.toContinuousLinearEquiv.toContinuousLinearMap.contMDiff.comp hV.1,
      hV.2.1.comp_left (map_zero flipPair), subset_univ _⟩
  have h2 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞
      fun p : ℝ × D.Slice => flipPair (V p.1 p.2) := h1.1
  have hL (n : Fin 3 → ℝ) (c : ℂ) : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞
      fun p : ℝ × D.Slice => gaugePair n c (flipPair (V p.1 p.2)) :=
    (LinearMap.toContinuousLinearMap (gaugePair n c)).contMDiff.comp h2
  have hn (k : Fin 3) : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : ℝ × D.Slice => direction D.isLocalFrameOn D.field p.2 k :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k).contMDiff.comp
      ((contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field D.field_ne_zero).comp
        contMDiff_snd)
  have hc : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ fun p : ℝ × D.Slice => g p.2 :=
    hg.1.comp contMDiff_snd
  have hre : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × D.Slice => (g p.2).re :=
    Complex.reCLM.contMDiff.comp hc
  have him : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × D.Slice => (g p.2).im :=
    Complex.imCLM.contMDiff.comp hc
  have h3 := ((hL 0 0).add (hre.smul (h2.sub (hL 0 0)))).add (him.smul
    ((((hn 0).smul ((hL ![1, 0, 0] Complex.I).sub (hL 0 0))).add
      ((hn 1).smul ((hL ![0, 1, 0] Complex.I).sub (hL 0 0)))).add
      ((hn 2).smul ((hL ![0, 0, 1] Complex.I).sub (hL 0 0)))))
  refine ⟨?_, h1.2.1.mono fun p hp h => hp ((congrArg
    (⇑(gaugePair (direction D.isLocalFrameOn D.field p.2) (g p.2))) h).trans (map_zero _)),
    subset_univ _⟩
  exact Eq.mpr (congrArg (ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞)
    (funext fun p : ℝ × D.Slice => gaugePair_eq (direction D.isLocalFrameOn D.field p.2) (g p.2)
      (flipPair (V p.1 p.2)))) h3

/-- **Gauge transformations act on paths of fields** in the opposite frame. -/
theorem turnValues_oppositePath (u : D.turns) {g : D.Slice → ℂ} (hg : g ∈ gaugeGroup D.Slice)
    {V : ℝ → D.Slice → SpinorPair} (hV : IsTestField univ V) :
    (turnValues u).compLpL 2 volume (D.oppositePath g V) =
      D.oppositePath (fun y => u.1 y * g y) V := by
  have h1 := isTestField_gaugePair hg hV
  have h2 := isTestField_gaugePair (mul_mem_gaugeGroup (coe_mem_gaugeGroup u) hg) hV
  obtain ⟨v, hv⟩ := exists_frameFields h1
  choose w hw hw' using fun t => exists_turnValues_eq u (v t)
  refine Lp.ext ?_
  filter_upwards [(turnValues u).coeFn_compLpL (p := 2) (D.oppositePath g V),
    coeFn_squarePath h1 hv, coeFn_squarePath h2 (v := w) fun t y => by
      rw [hw', hv, gaugePair_gaugePair D.field_ne_zero, mul_comm]] with t h3 h4 h5
  exact h3.trans ((congrArg _ h4).trans ((hw t).trans h5.symm))

end FurtherProofs.MonopoleKnot.SliceDatum
