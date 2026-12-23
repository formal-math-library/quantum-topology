/-
Monopoles in the slice of co-closed one-forms for a smooth perturbation are smooth.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.SeibergWitten.Generic.Bootstrap

/-!
# Regularity of monopoles

On a closed three-manifold with a frame a monopole `(ψ, A₀ + i a)` of class `L²_1` for a smooth
perturbation, with `a` co-closed, is smooth: the equations and the gauge condition read
`T₀ w + (1/2) B (w, w) = g` for the triple `w = (ψ, a, 0)` with `g` smooth, and differentiating
them gains one derivative at a time.

## Main results

* `SeibergWitten.operatorZeroAt_pairJetToTriple`: the equations as an equation on triples.
* `SeibergWitten.exists_contMDiff_ae_eq_of_isMonopole`: monopoles are smooth.
-/

open Set Filter Topology MeasureTheory Module Quaternion Manifold
open scoped Manifold ContDiff ENNReal RealInnerProductSpace

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  SeminormedAddCommGroup.toPseudoMetricSpace SeminormedAddCommGroup.toIsTopologicalAddGroup
  NormedSpace.toModule DivisionSemiring.toSemiring Field.toDivisionRing NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
attribute [local instance 5000] NormedShortcuts.prod

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten

attribute [local instance] holderTriple_four fact_one_le_four

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {u : (x : M) → TangentSpace I x}
  (he : IsLocalFrameOn I E ∞ e univ)

/-- The inhomogeneous term of the equations on triples. -/
def equationDatum (u : (x : M) → TangentSpace I x)
    (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (x : M) : TripleSpace :=
  tripleEquiv (pairToTriple (-seibergWittenAt he u η x 0))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [CompactSpace M] in
/-- At a point, the equations with co-closed one-form are `T₀ w + (1/2) B (w, w) = g` for the
triple `w = (ψ, a, 0)`. -/
theorem operatorZeroAt_pairJetToTriple (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (x : M)
    (K : C₇ × (Fin 3 → C₇)) (h : seibergWittenAt he u η x K = 0)
    (hdiv : ∑ i, ((K.2 i).2 i + frameDivergence he i x * K.1.2 i) = 0) :
    operatorZeroAt he u x (pairJetToTriple K) +
        (1 / 2 : ℝ) • pairPotentialAt (direction he u x) K.1 (pairToTriple K.1) =
      equationDatum he u η x := by
  have hf : (linearizationSymbol he u x 0 0 (pairJetToTriple K)).2.2 = 0 := by
    simp [linearizationSymbol, linearizationFunction, hdiv, spinorInner, spinorSMul]
  have hsymb : linearizationSymbol he u x 0 0 (pairJetToTriple K) =
      pairToTriple (tripleToPair (linearizationSymbol he u x 0 0 (pairJetToTriple K))) :=
    Prod.ext rfl (Prod.ext rfl hf)
  have heq := seibergWittenAt_zero_add he u η x K
  rw [h, add_assoc] at heq
  rw [operatorZeroAt_apply, hsymb, pairPotentialAt_apply, equationDatum, ← map_smul, ← map_add,
    ← map_smul, ← map_add]
  refine congrArg (fun p : C₇ => tripleEquiv (pairToTriple p)) ?_
  simp only [pairToTriple_apply, tripleToPair_apply] at heq ⊢
  exact eq_neg_of_add_eq_zero_right heq

variable (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)

include hu in
/-- One step: if the solution is of class `L²_{k+1}`, so is its derivative along each field. -/
theorem memFrameL2Sobolev_deriv_of_equation (hE : finrank ℝ E = 3) {k : ℕ}
    {g : M → TripleSpace} (hg : ContMDiff I 𝓘(ℝ, TripleSpace) ∞ g)
    (W : ↥(frameSobolevJets V₈ he)) {p : M → C₇} {dp : Fin 3 → M → C₇}
    (hWp : ∀ᵐ x ∂frameVolume e, W.1 x = (pairToTriple (p x), fun i => pairToTriple (dp i x)))
    (hp : MemFrameL2Sobolev he (k + 1) p) (hdp : ∀ i, IsWeakFrameDeriv he i p (dp i))
    (hW : ∀ᵐ x ∂frameVolume e, operatorZeroAt he u x (W.1 x) +
      (1 / 2 : ℝ) • pairPotentialAt (direction he u x) (p x) (pairToTriple (p x)) = g x)
    (j : Fin 3) : MemFrameL2Sobolev he (k + 1) (dp j) := by
  have := isFiniteMeasure_frameVolume he
  have hei := contMDiff_totalSpace_of_isLocalFrameOn he
  set B : M → C₇ →L[ℝ] V₈ →L[ℝ] TripleSpace := fun x => pairPotentialAt (direction he u x)
  have hB : ContMDiff I 𝓘(ℝ, C₇ →L[ℝ] V₈ →L[ℝ] TripleSpace) ∞ B :=
    contMDiff_pairPotentialAt he hu
  have hsym : ∀ x c v w, ⟪B x c v, tripleEquiv w⟫ = ⟪tripleEquiv v, B x c w⟫ := fun x =>
    inner_pairPotentialAt he hu x
  have hdpk : ∀ i, MemFrameL2Sobolev he k (dp i) := fun i => hp.of_isWeakFrameDeriv (hdp i)
  have hdp2 : ∀ i, MemLp (dp i) 2 (frameVolume e) := fun i => (hdpk i).memLp
  have hw : MemFrameL2Sobolev he (k + 1) fun x => pairToTriple (p x) := hp.clm_comp pairToTriple
  have hWv : MemFrameL2Sobolev he (k + 1) fun x => (W.1 x).1 :=
    hw.congr_ae (hWp.mono fun x hx => by simp only [hx])
  have hp4 : MemLp p 4 (frameVolume e) := by
    obtain ⟨C, hC⟩ := SobolevEmbedding.exists_eLpNorm_le_sobolev (V := C₇) hE he (p := 4)
      (by norm_num)
    exact (hC p dp hp.memLp hdp2 hdp).1
  have hD := SobolevEmbedding.isWeakFrameDeriv_bilin_field he hB hp.memLp hdp2 hdp
    (pairToTriple.comp_memLp' hp.memLp) (pairToTriple.comp_memLp' (hdp2 j))
    ((hdp j).clm_comp pairToTriple)
  have hκ' : IsWeakFrameDeriv he j
      (fun x => g x + (-(1 / 2) : ℝ) • B x (p x) (pairToTriple (p x)))
      fun x => frameDeriv e j g x + (-(1 / 2) : ℝ) • (B x (dp j x) (pairToTriple (p x)) +
        B x (p x) (pairToTriple (dp j x)) + frameDeriv e j B x (p x) (pairToTriple (p x))) :=
    (isWeakFrameDeriv_frameDeriv he j (hg.of_le (by simp))).add (hD.const_smul (-(1 / 2)))
  set R : M → TripleSpace := fun x => frameDeriv e j g x + derivCommutator he u j x (W.1 x) +
    (-(1 / 2) : ℝ) • frameDeriv e j B x (p x) (pairToTriple (p x))
  have hR : MemFrameL2Sobolev he k R :=
    ((memFrameL2Sobolev_of_contMDiff he k (contMDiff_frameDeriv (hei j) hg)).add
      ((memFrameL2Sobolev_jet W hWv).clm_field (contMDiff_derivCommutator he hu j))).add
      ((hp.bilin_field hE (contMDiff_frameDeriv (hei j) hB) hw).const_smul (-(1 / 2)))
  have hBi : Integrable (fun x => B x (p x) (pairToTriple (p x))) (frameVolume e) := by
    have h1 : MemFrameL2Sobolev he 1 p := ⟨hp.memLp, dp, fun i => ⟨hdp i, hdp2 i⟩⟩
    exact (MemFrameL2Sobolev.bilin_field (k := 0) hE hB h1
      (h1.clm_comp pairToTriple)).memLp.integrable one_le_two
  obtain ⟨a, ha, ha'⟩ := exists_jet_frameDeriv he hu hE j hB hsym hp4 W
    (κ := fun x => g x + (-(1 / 2) : ℝ) • B x (p x) (pairToTriple (p x))) (R := R)
    (hW.mono fun x hx => by rw [← hx, neg_smul, add_assoc, add_neg_cancel, add_zero])
    ((hg.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).add
      (hBi.smul (-(1 / 2) : ℝ))) hκ' hR.memLp
    (hWp.mono fun x hx => by
      simp only [R, hx, pairPotentialAt_comm (direction he u x) (dp j x) (p x), B]
      module)
  refine ((memFrameL2Sobolev_succ_of_solution he hu hE hB hsym k hp hR a ha').clm_comp
    tripleToPair).congr_ae ?_
  filter_upwards [ha, hWp] with x hx hx'
  rw [hx, hx']
  simp

include hu in
/-- **Monopoles are smooth.**  For a smooth perturbation a monopole of class `L²_1` whose one-form
is co-closed is almost everywhere equal to a smooth configuration, with its derivatives. -/
theorem exists_contMDiff_ae_eq_of_isMonopole (hE : finrank ℝ E = 3)
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : ∀ i j, ContMDiff I 𝓘(ℝ) ∞ fun x => η x ![e i x, e j x]) {c : Configuration he}
    (hc : IsMonopole he u η c)
    (hdiv : ∀ᵐ x ∂frameVolume e,
      ∑ i, (((c.1 x).2 i).2 i + frameDivergence he i x * (c.1 x).1.2 i) = 0) :
    ∃ f : M → C₇, ContMDiff I 𝓘(ℝ, C₇) ∞ f ∧
      ∀ᵐ x ∂frameVolume e, c.1 x = (f x, fun i => frameDeriv e i f x) := by
  obtain ⟨T, hT⟩ := SobolevEmbedding.exists_jetComp he pairToTriple
  have hg : ContMDiff I 𝓘(ℝ, TripleSpace) ∞ (equationDatum he u η) :=
    ((tripleEquiv : V₈ →L[ℝ] TripleSpace) ∘L pairToTriple).contMDiff.comp
      (contMDiff_seibergWittenAt_zero he hu hη).neg
  have hW : ∀ᵐ x ∂frameVolume e, operatorZeroAt he u x ((T c).1 x) +
      (1 / 2 : ℝ) • pairPotentialAt (direction he u x) (c.1 x).1 (pairToTriple (c.1 x).1) =
        equationDatum he u η x := by
    filter_upwards [hT c, hc, hdiv] with x hx h1 h2
    rw [hx]
    exact operatorZeroAt_pairJetToTriple he η x (c.1 x) h1 h2
  have hall : ∀ k, MemFrameL2Sobolev he (k + 1) fun x => (c.1 x).1 := fun k => by
    induction k with
    | zero => exact memFrameL2Sobolev_one_jet c
    | succ k ih =>
      exact ⟨ih.memLp, fun i x => (c.1 x).2 i, fun i => ⟨c.2 i,
        memFrameL2Sobolev_deriv_of_equation he hu hE hg (T c) (hT c) ih c.2 hW i⟩⟩
  obtain ⟨f, hf, hcf⟩ := SobolevEmbedding.exists_contMDiff_ae_eq_of_forall_memFrameL2Sobolev he
    fun k => (hall k).of_succ
  refine ⟨f, hf, ?_⟩
  have hd : ∀ i, ∀ᵐ x ∂frameVolume e, (c.1 x).2 i = frameDeriv e i f x := fun i =>
    ((c.2 i).congr hcf (ae_eq_refl _)).ae_eq
      (isWeakFrameDeriv_frameDeriv he i (hf.of_le (by simp)))
  filter_upwards [hcf, ae_all_iff.2 hd] with x hx hx'
  exact Prod.ext hx (funext hx')

end SeibergWitten
