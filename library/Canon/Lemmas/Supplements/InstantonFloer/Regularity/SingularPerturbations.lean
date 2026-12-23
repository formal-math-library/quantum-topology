/-
Perturbations with a singular solution near a given one, for families of smooth equations over
orbifolds.
-/
import Canon.Lemmas.Supplements.InstantonFloer.Regularity.OtherMetric
import Canon.Lemmas.Supplements.InstantonFloer.Regularity.SliceFamily
import Canon.Lemmas.Supplements.InstantonFloer.Regularity.TwoParameters
import Canon.Lemmas.FurtherProofs.Orbifold.Count.CurvatureBound
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.UniversalCharts
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Ends
import Canon.Lemmas.FurtherProofs.Orbifold.SecondOrder.Ends

/-!
# Perturbations with a singular solution

A family of metrics and smooth perturbations on an orbifold with ends has further perturbations from
a smooth space.  Near a solution these perturbations with a singular solution form a closed set
without interior, whatever the dimension of the solution is.

## Main result

* `Supplements.Orbifold.exists_isClosed_singular`: the perturbations with a singular solution.
-/

open scoped Manifold ContDiff Quaternion NNReal Topology
open Set Manifold MeasureTheory Function Filter
open FurtherProofs.InstantonKnot (ImaginaryForm Represents toForm)
open FurtherProofs.Orbifold FurtherProofs.Orbifold.MetricBundle
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace Supplements.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [I.Boundaryless] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} [Finite κ] {N : κ → SliceDatum J}
  {ε : κ → ℝ} {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
  [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {ι : Type} [Fintype ι] {P : Family F Λ} {D : PerturbationSpace F X} {b : ι → Λ → ℝ} {f : Λ → Φ}

omit [FiniteDimensional ℝ Λ] in
/-- **Regularity of order two** of the linearised equation in the direction of the forms, for each
metric of a family. -/
theorem exists_toJet_eq_of_isLinearization (W : F.Ends N ε) (c : Λ → (M → FormSpace) → Φ) {l : Λ}
    {A : M → FormSpace} (hA : F.IsConnection A) {k : ℝ≥0} (hk : ∀ x, F.forms.orderSize 1 A x ≤ k)
    {L : Λ × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Φ}
    (hL : (P.problem c).IsLinearization (l, A) L) {J : F.imaginaryForms.jets}
    {J' : F.imaginaryValues.jets} (h : (L (0, J)).1 = F.imaginaryValues.jetValue J') :
    ∃ K, F.imaginaryForms.toJet K = J := by
  obtain ⟨R, hR⟩ := P.isCompact_core.bddAbove_image W.isEndSystem.contMDiff.continuous.continuousOn
  have h1 : ∀ x, max R 0 < W.time x → (P.metric l).toFun x = 1 := fun x hx =>
    P.metric_eq_one l fun hx' => ((le_max_left R 0).trans_lt hx).not_ge (hR ⟨x, hx', rfl⟩)
  let W' := W.stretch (le_max_right R 0) h1
  obtain ⟨S, hS⟩ := W.isEndSystem.exists_isSobolevPiece_univ
  obtain ⟨S', hS'⟩ := W'.isEndSystem.exists_isSobolevPiece_univ
  obtain ⟨B, hB⟩ := W'.isEndSystem.exists_isCurvatureBound
    fun k => (W'.toEnd k).isSliceBundle_imaginaryForms
  obtain ⟨B', hB'⟩ := W'.exists_isCurvatureBound_forms
  obtain ⟨Q, -, hQ, -⟩ := P.exists_perturbation l
  exact exists_toJet_eq (G := P.metric l) (P := Q) W.isEndSystem.isExhaustion
    W'.isEndSystem.isSecondExhaustion hB hB' (F.imaginaryForms.isEmbedded hS) hS' P.isCompact_core
    (fun x hx => P.metric_eq_one l hx) hA hk
    (D := .fst ℝ _ _ ∘L L ∘L .inr ℝ Λ F.imaginaryForms.jets)
    (fun J w hJ => Family.toForm_linearization hQ hA hL hJ) h

/-- **The perturbations with a singular solution** near a given one form a closed set without
interior. -/
theorem exists_isClosed_singular [FiniteDimensional ℝ Φ] [CompleteSpace X]
    (hb : ∀ i, ContDiff ℝ ∞ (b i)) (hP : P.fixedTerm.IsSmoothTerm)
    (hP' : ∀ m, (P.localTerm m).IsSmoothTerm) (hD : IsSmoothSpace D) (hf : ContDiff ℝ ∞ f)
    (W : F.Ends N ε) {z : (Λ × (ι → X)) × (M → FormSpace)}
    (hz : (P.universal D b fun l _ => f l).IsSolution z) {k : ℝ≥0}
    (hk : ∀ x, F.forms.orderSize 1 z.2 x ≤ k)
    {Ψ : (Λ × (ι → X)) × F.imaginaryForms.jets → Lp (ImaginaryForm 4) 2 T.volume × Φ}
    (hΨ : ContDiff ℝ 1 Ψ) (hΨ' : (P.universal D b fun l _ => f l).IsSliceMap z Ψ)
    (hF : (fderiv ℝ Ψ 0 ∘L .inr ℝ (Λ × (ι → X)) F.imaginaryForms.jets).IsFredholm)
    (hs : Surjective (fderiv ℝ Ψ 0)) :
    ∃ Z : Set (ι → X), IsClosed Z ∧ interior Z = ∅ ∧ ∀ᶠ y in 𝓝 0, Ψ y = 0 → y.1.2 ∉ Z →
      DenseRange fun v : Λ × F.imaginaryForms.jets => fderiv ℝ Ψ y ((v.1, 0), v.2) := by
  have := FiniteDimensional.complete ℝ Φ
  obtain ⟨⟨l, w⟩, A⟩ := z
  have hA : F.IsConnection A := hz.isField.1
  obtain ⟨S, hS⟩ := W.isEndSystem.exists_isSobolevPiece_univ
  obtain ⟨Θ, hΘ, hΘ'⟩ := exists_contDiff_sliceEquation hb hP hP' hD hz.equation_eq_zero hA hk hS
  have hL := Family.isLinearization_withTerms hb hA (Family.isLinearization_universal hb hz.isField
    hΨ' (hΨ.differentiable one_ne_zero 0))
  have h1 (q : Λ × (ι → X)) (J : F.imaginaryForms.secondJets) :
      (Ψ (q, F.imaginaryForms.toJet J)).1 = F.imaginaryValues.jetValue (Θ (q, J)) := by
    refine F.imaginaryForms.denseRange_testJet.induction_on J (isClosed_eq (continuous_fst.comp
      (hΨ'.continuous.comp (by fun_prop))) (F.imaginaryValues.jetValue.continuous.comp
        (hΘ.continuous.comp (by fun_prop)))) fun a => ?_
    have h1 := (hΨ'.apply_eq q (J := F.imaginaryForms.toJet (F.imaginaryForms.testJet a))
      (isSecondJet_testJet a).fst).1
    exact Represents.eq h1 (hΘ' q a)
  have h2 (q : Λ × (ι → X)) (J : F.imaginaryForms.jets) : (Ψ (q, J)).2 = f (l + q.1) := by
    refine F.imaginaryForms.denseRange_smoothJet.induction_on J (isClosed_eq (continuous_snd.comp
      (hΨ'.continuous.comp (by fun_prop))) continuous_const) fun u => ?_
    exact (hΨ'.apply_eq q (isJet_smoothJet u)).2
  exact exists_isClosed_of_restriction F.imaginaryForms.injective_toJet
    F.imaginaryValues.injective_jetValue F.imaginaryValues.denseRange_jetValue hΨ hΘ
    (f := fun q => f (l + q)) (hf.comp (contDiff_const.add contDiff_id)) h1 h2
    (fun J y h => exists_toJet_eq_of_isLinearization W _ hA hk hL h) hF hs

end Supplements.Orbifold
