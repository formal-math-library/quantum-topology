/-
Weak solutions of the Seiberg-Witten equations on a three-manifold are smooth.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.ClosedRegularity
import Canon.Lemmas.SeibergWitten.FlowAsymptotics.PairJets
import Canon.Lemmas.SeibergWitten.LargeField.Laplacian
import Canon.Lemmas.SeibergWitten.VortexSurface.RoughSolution

/-!
# Smoothness of weak solutions

On a closed three-manifold a configuration of class `L²_1` with co-closed one-form, which solves the
Seiberg-Witten equations almost everywhere, is smooth.  For this it is read as a solution on the
product with the line that does not depend on the time.

## Main result

* `SeibergWitten.FlowAsymptotics.exists_eq_pairJet`: the configuration is that of a smooth pair.
-/

open Manifold MeasureTheory MonopoleFloer Set
open FurtherProofs FurtherProofs.MonopoleKnot
open FurtherProofs.InstantonKnot (MetricFrame convergesLocally_comp_snd cylinderFrame
  isLocalFrameOn_cylinderFrame frameDeriv_cylinderFrame_succ_comp_snd
  frameDeriv_cylinderFrame_zero_comp_snd)
open FurtherProofs.PropertyP (ConvergesLocally IsLocalJet isWeakFrameDeriv_of_convergesLocally)
open SeibergWitten.VortexSurface
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.FlowAsymptotics

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

/-- A one-form and a spinor as a pair of quaternions. -/
private def pairValue : ℍ[ℝ] × (Fin 3 → ℝ) →L[ℝ] SpinorPair := LinearMap.toContinuousLinearMap
  { toFun p := WithLp.toLp 2 ((1 / 2 : ℝ) • imQ p.2, (1 / 2 : ℝ) • p.1)
    map_add' p q := by simp only [Prod.fst_add, Prod.snd_add, imQ_add, smul_add,
      ← WithLp.toLp_add, Prod.mk_add_mk]
    map_smul' c p := by simp only [Prod.smul_fst, Prod.smul_snd, imQ_smul, smul_comm c,
      RingHom.id_apply, ← WithLp.toLp_smul, Prod.smul_mk] }

private theorem pairValue_apply (p : ℍ[ℝ] × (Fin 3 → ℝ)) :
    pairValue p = WithLp.toLp 2 ((1 / 2 : ℝ) • imQ p.2, (1 / 2 : ℝ) • p.1) :=
  rfl

private theorem valueTriple_pairValue (p : ℍ[ℝ] × (Fin 3 → ℝ)) :
    valueTriple (pairValue p) = pairToTriple p := by
  refine Prod.ext ?_ (Prod.ext (funext fun k => ?_) ?_)
  · simp [valueTriple_apply, pairValue_apply, smul_smul]
  · fin_cases k <;> simp [valueTriple_apply, pairValue_apply, imQ_imI, imQ_imJ, imQ_imK]
  · simp [valueTriple_apply, pairValue_apply, imQ_re]

/-- The quadratic part of the equations. -/
private theorem tripleValue_quadratic (n : Fin 3 → ℝ) (p : ℍ[ℝ] × (Fin 3 → ℝ)) :
    tripleValue (pairToTriple ((1 / 2 : ℝ) • tripleToPair (linearizationCross n p
      (pairToTriple p)))) = pathQuadratic n (pairValue p) (pairValue p) := by
  have h1 : (fun k => (quadraticPolar n p.1 p.1 (Pi.single k 1)).im) =
      (1 / 2 : ℝ) • LargeField.spinorVector n p.1 := funext fun k => by
    rw [quadraticPolar_diag, Pi.smul_apply, ← LargeField.two_mul_quadratic_im, smul_eq_mul]
    ring
  refine (WithLp.ofLp_injective 2) (Prod.ext ?_ ?_)
  · change (1 / 4 : ℝ) • ((0 : ℝ) : ℍ[ℝ]) - (1 / 2 : ℝ) • imQ ((1 / 2 : ℝ) •
      fun k => (quadraticPolar n p.1 p.1 (Pi.single k 1)).im) = -(1 / 4 : ℝ) •
        ((1 / 2 : ℝ) • p.1 * imQ n * star ((1 / 2 : ℝ) • p.1) +
          (1 / 2 : ℝ) • p.1 * imQ n * star ((1 / 2 : ℝ) • p.1))
    rw [h1, imQ_smul, imQ_smul, LargeField.imQ_spinorVector, Quaternion.star_smul,
      smul_mul_assoc, smul_mul_assoc, mul_smul_comm, Quaternion.coe_zero]
    module
  · change (-(1 / 2) : ℝ) • (1 / 2 : ℝ) • ((1 / 2 : ℝ) • spinorSMul n Complex.I (clifford p.2 p.1)
      + (1 / 2 : ℝ) • spinorSMul n Complex.I (clifford p.2 p.1) -
        (0 : ℝ) • spinorSMul n Complex.I p.1) = (1 / 2 : ℝ) •
          (((1 / 2 : ℝ) • imQ p.2 * (1 / 2 : ℝ) • p.1 + (1 / 2 : ℝ) • imQ p.2 * (1 / 2 : ℝ) • p.1) *
            imQ n)
    rw [spinorSMul_I, clifford, smul_mul_smul_comm, add_mul, smul_mul_assoc]
    module

/-- The equations with co-closed one-form at a point, in terms of pairs of quaternions. -/
private theorem equation_eq {η : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 2]→L[ℝ] ℝ} {y : Y}
    {K : (ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))} (h : seibergWittenAt he u η y K = 0)
    (hK : ∑ i, ((K.2 i).2 i + frameDivergence he i y * K.1.2 i) = 0) :
    tripleValue (pairToTriple (seibergWittenAt he u η y 0)) +
      (∑ k, MonopoleKnot.sliceSymbol k (pairValue (K.2 k)) + sliceTerm u 0 he y (pairValue K.1)) +
        pathQuadratic (direction he u y) (pairValue K.1) (pairValue K.1) = 0 := by
  have h1 : pairToTriple (tripleToPair (linearizationSymbol he u y 0 0 (pairJetToTriple K))) =
      linearizationSymbol he u y 0 0 (pairJetToTriple K) := by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    simp [linearizationSymbol, linearizationFunction, hK, spinorInner, spinorSMul]
  have h2 : tripleValue (linearizationSymbol he u y 0 0 (pairJetToTriple K)) =
      ∑ k, MonopoleKnot.sliceSymbol k (pairValue (K.2 k)) + sliceTerm u 0 he y (pairValue K.1) := by
    have h3 : pairJetToTriple K = (0, fun k => valueTriple (pairValue (K.2 k))) +
        (valueTriple (pairValue K.1), 0) := by
      simp [valueTriple_pairValue]
    rw [h3, linearizationSymbol_add, map_add, tripleValue_linearizationSymbol]
    simp [sliceTerm]
    rfl
  have h4 := congrArg (fun p => tripleValue (pairToTriple p)) (seibergWittenAt_zero_add he u η y K)
  simp only [map_add, h1, h2, h, map_zero] at h4
  rw [← tripleValue_quadratic, ← h4]

variable [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]

/-- Functions of class `L²_1` that do not depend on the time. -/
private theorem isLocalJet_comp_snd {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {f : Y → V} {g : Fin 3 → Y → V} (h : IsLocalJet he f g) :
    IsLocalJet (isLocalFrameOn_cylinderFrame he) (fun p => f p.2)
      (Fin.cons (fun _ => 0) fun i p => g i p.2) := by
  have := isLocallyFiniteMeasure_frameVolume (isLocalFrameOn_cylinderFrame he)
  obtain ⟨w, hw, hwf, hwg⟩ := h.exists_approx
  have key {F : ℕ → Y → V} {f : Y → V} (h : ConvergesLocally 2 (frameVolume e) F f) :
      ConvergesLocally 2 (frameVolume (cylinderFrame e)) (fun k p => F k p.2) fun p => f p.2 := by
    have h1 := h univ isCompact_univ
    rw [Measure.restrict_univ] at h1
    exact convergesLocally_comp_snd (MetricFrame.ofFrame he) h1
  have h1 := key hwf
  have h2 (i : Fin 4) : ConvergesLocally 2 (frameVolume (cylinderFrame e))
      (fun k => frameDeriv (cylinderFrame e) i fun p => w k p.2)
      ((Fin.cons (fun _ => 0) fun i p => g i p.2 : Fin 4 → ℝ × Y → V) i) := by
    have hd (k : ℕ) (y : Y) : MDifferentiableAt (𝓡 3) 𝓘(ℝ, V) (w k) y :=
      (hw k).mdifferentiableAt (by simp)
    refine Fin.cases (fun K _ => ?_) (fun i K hK => ?_) i
    · have h3 : ConvergesInMean 2 ((frameVolume (cylinderFrame e)).restrict K)
        (fun _ _ => (0 : V)) fun _ => 0 := .const MemLp.zero'
      exact h3.congr (fun k => ae_of_all _ fun p =>
        (frameDeriv_cylinderFrame_zero_comp_snd (hd k p.2)).symm) (ae_eq_refl _)
    · exact (key (hwg i) K hK).congr (fun k => ae_of_all _ fun p =>
        (frameDeriv_cylinderFrame_succ_comp_snd (hd k p.2) i).symm) (ae_eq_refl _)
  exact ⟨fun K hK => (h1 K hK).2.1, fun i K hK => (h2 i K hK).2.1, fun i =>
    isWeakFrameDeriv_of_convergesLocally (fun k => isWeakFrameDeriv_frameDeriv _ i
      (((hw k).comp contMDiff_snd).of_le (by simp))) h1.of_two (h2 i).of_two⟩

/-- **Weak solutions are smooth.** -/
theorem exists_eq_pairJet
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) {c : Y → Fin 3 → ℝ}
    (hc : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ c) {d : Configuration he} (hd : d ∈ coclosedSlice he)
    (h : ∀ᵐ y ∂frameVolume e, seibergWittenAt he u (frameTwoForm he c) y (d.1 y) = 0) :
    ∃ (x : MonopoleFloer.Field Y) (hx : IsSmoothField x), d = pairJet he hx := by
  have := isFiniteMeasure_frameVolume he
  have h0 : IsSmoothField (0 : MonopoleFloer.Field Y) := ⟨contMDiff_const, contMDiff_const⟩
  have hg : IsSmoothField (gradient he u (fun _ => (c, 0)) 0) := by
    have h1 := isSmoothField_gradient he (contMDiff_direction he u hu hu0) h0
    rw [gradient_eq_add]
    exact ⟨h1.1.add hc, h1.2.add contMDiff_const⟩
  have hE : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ fun p : ℝ × Y =>
      tripleValue (pairToTriple (seibergWittenAt he u (frameTwoForm he c) p.2 0)) := by
    refine (tripleValue ∘L pairToTriple).contMDiff.comp
      (((contMDiff_doubledPair hg).neg.comp contMDiff_snd).congr fun p => ?_)
    have h1 : doubledJet e 0 p.2 = 0 := by
      change (doubledPair 0 p.2, fun i => frameDeriv e i (doubledPair 0) p.2) = 0
      rw [doubledPair_zero]
      exact Prod.ext rfl (funext fun i => frameDeriv_fun_const e i 0 p.2)
    rw [Function.comp_apply, ← h1, seibergWittenAt_frameTwoForm c h0]
  have hJ : IsLocalJet he (fun y => pairValue (d.1 y).1) fun i y => pairValue ((d.1 y).2 i) := by
    exact ⟨fun K _ => (pairValue.comp_memLp' (Lp.memLp d.1).fst).restrict K,
      fun i K _ => (pairValue.comp_memLp' (memLp_pi_iff.1 (Lp.memLp d.1).snd i)).restrict K,
      fun i => (d.2 i).clm_comp pairValue⟩
  obtain ⟨W, hW, hdW, -⟩ := exists_contMDiff_of_isLocalJet (A := fun _ _ => 0) (φ := fun _ _ => 0)
    (E := fun _ y => tripleValue (pairToTriple (seibergWittenAt he u (frameTwoForm he c) y 0)))
    hu hu0 contMDiff_const contMDiff_const hE (isLocalJet_comp_snd hJ) (by
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae (h.and hd)] with p hp
      have h2 (k : Fin 3) (w : SpinorPair) :
          pathSymbol 1 (unit k.succ) w = MonopoleKnot.sliceSymbol k w := by
        have h : (unit k.succ).re = 0 ∧ (unit k.succ).im = imQ (Pi.single k 1) := by
          fin_cases k <;> exact ⟨rfl, rfl⟩
        rw [pathSymbol, h.1, h.2]
        refine (WithLp.ofLp_injective 2) (Prod.ext ?_ ?_)
        · simp [MonopoleKnot.sliceSymbol, sliceClifford_apply]
        · simp [MonopoleKnot.sliceSymbol, sliceClifford_apply]
      have h3 : pathSymbol 1 (unit 0) 0 = 0 := (symbolBilin 1 (unit 0)).map_zero
      have h4 : fieldTerm 1 (direction he u p.2) 0 0 (pairValue (d.1 p.2).1) = 0 := by
        simp [fieldTerm]
      refine Eq.trans ?_ (equation_eq hp.1 hp.2)
      rw [Fin.sum_univ_succ, h4, add_zero]
      simp only [Fin.cons_zero, Fin.cons_succ, h2, h3, zero_add])
  obtain ⟨t, ht⟩ := (Measure.ae_ae_of_ae_prod hdW).exists
  have hWt : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ (W t) :=
    hW.comp (contMDiff_const.prodMk contMDiff_id)
  obtain ⟨x, hx, hxW⟩ := exists_eq_doubledPair ((tripleToPair ∘L valueTriple).contMDiff.comp hWt)
  refine ⟨x, hx, eq_pairJet hx (ht.mono fun y hy => ?_)⟩
  rw [hxW, Function.comp_apply, ← hy.1]
  exact (congrArg tripleToPair (valueTriple_pairValue (d.1 y).1)).symm

end SeibergWitten.FlowAsymptotics
