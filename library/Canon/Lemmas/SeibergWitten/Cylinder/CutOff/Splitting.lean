/-
Cutting triples off along shared cut-offs and glueing them back.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.CutOff.Operator
import Canon.Lemmas.MeasureTheory.TailMultiplier
import Canon.Lemmas.Manifold.WeakFrameBilinear

/-!
# Cutting off and glueing back

A cut-off shared by two identified framed three-manifolds gives four bounded maps: cutting off
and glueing, on triples of class `L²_1` and of class `L²`.  They commute with the inclusions,
almost commute with the linearised operators, and are adjoint on `L²`.  When the squares of two
cut-offs have sum one, glueing back what was cut off gives back every triple and the squares of
the norms of the two parts add up.  Glueing almost keeps the norms of a finite dimensional space
when the cut-offs tend to one.

## Main definitions

* `SeibergWitten.Cylinder.IsCutPair`: the four maps.

## Main results

* `SeibergWitten.Cylinder.exists_isCutPair`: they exist.
* `SeibergWitten.Cylinder.IsCutPair.norm_linearization_cut_le`: the commutator; for glueing use
  `SeibergWitten.Cylinder.IsCutPair.symm`.
* `SeibergWitten.Cylinder.IsCutPair.glue_cut_add`, `SeibergWitten.Cylinder.IsCutPair.sq_norm_add`:
  two parts of a partition.
* `SeibergWitten.Cylinder.eventually_le_norm_glue`: glueing almost keeps norms.
-/

open scoped Manifold ContDiff ENNReal Topology Quaternion RealInnerProductSpace
open Set Filter Manifold Quaternion MeasureTheory

noncomputable section

namespace SeibergWitten.Cylinder

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold I N]
  {e : Fin 3 → (x : M) → TangentSpace I x} {e' : Fin 3 → (x : N) → TangentSpace I x}

/-- The maps of cutting off and of glueing along a shared cut-off, on triples of class `L²_1` and
on square integrable triples. -/
structure IsCutPair (he : IsLocalFrameOn I E ∞ e univ) (he' : IsLocalFrameOn I E ∞ e' univ)
    (j : OpenPartialHomeomorph N M) (δ : ℝ) (χ : N → ℝ) (χ' : M → ℝ)
    (cut : ↥(frameSobolevJets V₈ he) →L[ℝ] ↥(frameSobolevJets V₈ he'))
    (glue : ↥(frameSobolevJets V₈ he') →L[ℝ] ↥(frameSobolevJets V₈ he))
    (cutH : Lp TripleSpace 2 (frameVolume e) →L[ℝ] Lp TripleSpace 2 (frameVolume e'))
    (glueH : Lp TripleSpace 2 (frameVolume e') →L[ℝ] Lp TripleSpace 2 (frameVolume e)) :
    Prop where
  identification : IsFrameIdentification e' e j
  cutoff : IsSharedCutoff e j δ χ χ'
  coeFn_cut : ∀ J : ↥(frameSobolevJets V₈ he),
    ((cut J).1 : N → V₈ × (Fin 3 → V₈)) =ᵐ[frameVolume e'] fun x =>
      (χ x • (J.1 (j x)).1, fun i => χ x • (J.1 (j x)).2 i + frameDeriv e' i χ x • (J.1 (j x)).1)
  coeFn_glue : ∀ J : ↥(frameSobolevJets V₈ he'),
    ((glue J).1 : M → V₈ × (Fin 3 → V₈)) =ᵐ[frameVolume e] fun y =>
      (χ' y • (J.1 (j.symm y)).1,
        fun i => χ' y • (J.1 (j.symm y)).2 i + frameDeriv e i χ' y • (J.1 (j.symm y)).1)
  coeFn_cutH : ∀ F, cutH F =ᵐ[frameVolume e'] fun x => χ x • F (j x)
  coeFn_glueH : ∀ F, glueH F =ᵐ[frameVolume e] fun y => χ' y • F (j.symm y)
  norm_cut_le : ‖cut‖ ≤ 1 + δ
  norm_glue_le : ‖glue‖ ≤ 1 + δ
  norm_cutH_le : ‖cutH‖ ≤ 1
  norm_glueH_le : ‖glueH‖ ≤ 1

variable {he : IsLocalFrameOn I E ∞ e univ} {he' : IsLocalFrameOn I E ∞ e' univ}
  {j : OpenPartialHomeomorph N M} {δ : ℝ} {χ : N → ℝ} {χ' : M → ℝ}
  {cut : ↥(frameSobolevJets V₈ he) →L[ℝ] ↥(frameSobolevJets V₈ he')}
  {glue : ↥(frameSobolevJets V₈ he') →L[ℝ] ↥(frameSobolevJets V₈ he)}
  {cutH : Lp TripleSpace 2 (frameVolume e) →L[ℝ] Lp TripleSpace 2 (frameVolume e')}
  {glueH : Lp TripleSpace 2 (frameVolume e') →L[ℝ] Lp TripleSpace 2 (frameVolume e)}

/-- **The maps exist.** -/
theorem exists_isCutPair [T2Space M] [SigmaCompactSpace M] [T2Space N] [SigmaCompactSpace N]
    (hj : IsFrameIdentification e' e j) (h : IsSharedCutoff e j δ χ χ') :
    ∃ cut glue cutH glueH, IsCutPair he he' j δ χ χ' cut glue cutH glueH := by
  obtain ⟨C, hC, hCf⟩ := hj.exists_cutJets (he := he) (he' := he') (V := V₈) h.contMDiff
    h.tsupport_subset h.nonneg h.abs_le_left (h.abs_frameDeriv_left_le hj)
  obtain ⟨G, hG, hGf⟩ := hj.symm.exists_cutJets (he := he') (he' := he) (V := V₈) h.contMDiff'
    h.tsupport_subset' h.nonneg h.abs_le h.abs_frameDeriv_le
  obtain ⟨CH, hCH, hCHf⟩ := h.exists_cutLp hj (W := TripleSpace)
  obtain ⟨GH, hGH, hGHf⟩ := (h.symm hj).exists_cutLp hj.symm (W := TripleSpace)
  exact ⟨C, G, CH, GH, hj, h, hCf, hGf, hCHf, hGHf, hC, hG, hCH, hGH⟩

namespace IsCutPair

variable (P : IsCutPair he he' j δ χ χ' cut glue cutH glueH)
include P

/-- The same maps with the roles exchanged. -/
theorem symm : IsCutPair he' he j.symm δ χ' χ glue cut glueH cutH where
  identification := P.identification.symm
  cutoff := P.cutoff.symm P.identification
  coeFn_cut := P.coeFn_glue
  coeFn_glue := P.coeFn_cut
  coeFn_cutH := P.coeFn_glueH
  coeFn_glueH := P.coeFn_cutH
  norm_cut_le := P.norm_glue_le
  norm_glue_le := P.norm_cut_le
  norm_cutH_le := P.norm_glueH_le
  norm_glueH_le := P.norm_cutH_le

variable [SigmaCompactSpace N]

/-- Cutting off commutes with the inclusions. -/
theorem tripleIncl_cut (J : ↥(frameSobolevJets V₈ he)) :
    tripleIncl he' (cut J) = cutH (tripleIncl he J) :=
  Cylinder.tripleIncl_cut P.cutoff P.identification J (P.coeFn_cut J) (P.coeFn_cutH _)

/-- Scalar products of parts cut off. -/
theorem inner_cutH (F G : Lp TripleSpace 2 (frameVolume e)) :
    ⟪cutH F, cutH G⟫ = ∫ y, χ' y * χ' y * ⟪F y, G y⟫ ∂frameVolume e :=
  P.cutoff.inner_cut P.identification P.cutoff (P.coeFn_cutH F) (P.coeFn_cutH G)

/-- Cutting off is adjoint to glueing. -/
theorem inner_cutH_eq (F : Lp TripleSpace 2 (frameVolume e))
    (g : Lp TripleSpace 2 (frameVolume e')) : ⟪cutH F, g⟫ = ⟪F, glueH g⟫ :=
  P.cutoff.inner_cut_eq P.identification (P.coeFn_cutH F) (P.coeFn_glueH g)

variable {u : (x : M) → TangentSpace I x} {u' : (x : N) → TangentSpace I x}

/-- **The commutator with linearised operators.**  Any two operators given by the pointwise
formula almost commute with cutting off. -/
theorem norm_linearization_cut_le
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hdir : ∀ x ∈ j.source, direction he' u' x = direction he u (j x)) {c' : N → C₇} {c : M → C₇}
    {η : ℝ} (hη : 0 ≤ η) (hc : ∀ᵐ x ∂frameVolume e', χ x ≠ 0 → ‖c' x - c (j x)‖ ≤ η)
    {A : ↥(frameSobolevJets V₈ he') →L[ℝ] Lp TripleSpace 2 (frameVolume e')}
    {B : ↥(frameSobolevJets V₈ he) →L[ℝ] Lp TripleSpace 2 (frameVolume e)}
    (hA : ∀ J, A J =ᵐ[frameVolume e']
      fun x => tripleEquiv (linearizationSymbol he' u' x (c' x).1 (c' x).2 (J.1 x)))
    (hB : ∀ J, B J =ᵐ[frameVolume e]
      fun y => tripleEquiv (linearizationSymbol he u y (c y).1 (c y).2 (J.1 y)))
    (J : ↥(frameSobolevJets V₈ he)) :
    ‖A (cut J) - cutH (B J)‖ ≤ cutConstant * (δ + η) * ‖tripleIncl he J‖ :=
  norm_linearization_cut_sub_le P.cutoff P.identification hu hdir hη hc J (P.coeFn_cut J)
    (hA _) (hB _) (P.coeFn_cutH _)

variable [SigmaCompactSpace M]
  {N₂ : Type*} [TopologicalSpace N₂] [ChartedSpace H N₂] [IsManifold I ∞ N₂] [MeasurableSpace N₂]
  [BorelSpace N₂] [BoundarylessManifold I N₂]
  {e₂ : Fin 3 → (x : N₂) → TangentSpace I x} {he₂ : IsLocalFrameOn I E ∞ e₂ univ}
  {j₂ : OpenPartialHomeomorph N₂ M} {δ₂ : ℝ} {ψ : N₂ → ℝ} {ψ' : M → ℝ}
  {cut₂ : ↥(frameSobolevJets V₈ he) →L[ℝ] ↥(frameSobolevJets V₈ he₂)}
  {glue₂ : ↥(frameSobolevJets V₈ he₂) →L[ℝ] ↥(frameSobolevJets V₈ he)}
  {cutH₂ : Lp TripleSpace 2 (frameVolume e) →L[ℝ] Lp TripleSpace 2 (frameVolume e₂)}
  {glueH₂ : Lp TripleSpace 2 (frameVolume e₂) →L[ℝ] Lp TripleSpace 2 (frameVolume e)}

omit [SigmaCompactSpace N] in
/-- **Glueing back the two parts of a partition** gives back the triple. -/
theorem glue_cut_add (Q : IsCutPair he he₂ j₂ δ₂ ψ ψ' cut₂ glue₂ cutH₂ glueH₂)
    (hsum : ∀ y, χ' y ^ 2 + ψ' y ^ 2 = 1) (J : ↥(frameSobolevJets V₈ he)) :
    glue (cut J) + glue₂ (cut₂ J) = J := by
  have hd : ∀ i y, frameDeriv e i (fun z => χ' z * χ' z) y +
      frameDeriv e i (fun z => ψ' z * ψ' z) y = 0 := fun i y => by
    have h1 : MDifferentiableAt I 𝓘(ℝ) (fun z => χ' z * χ' z) y :=
      (P.cutoff.contMDiff'.mul P.cutoff.contMDiff').mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt I 𝓘(ℝ) (fun z => ψ' z * ψ' z) y :=
      (Q.cutoff.contMDiff'.mul Q.cutoff.contMDiff').mdifferentiableAt (by simp)
    rw [← frameDeriv_fun_add e i h1 h2]
    simp only [← sq, hsum]
    unfold frameDeriv
    rw [mfderiv_const]
    rfl
  refine Subtype.ext (Lp.ext ?_)
  filter_upwards [Lp.coeFn_add (glue (cut J)).1 (glue₂ (cut₂ J)).1, P.coeFn_glue (cut J),
    Q.coeFn_glue (cut₂ J),
    P.cutoff.ae_glue_cutJet P.identification P.cutoff.contMDiff' P.cutoff.tsupport_subset'
      (F := (J.1 : M → V₈ × (Fin 3 → V₈))) (P.coeFn_cut J),
    Q.cutoff.ae_glue_cutJet Q.identification Q.cutoff.contMDiff' Q.cutoff.tsupport_subset'
      (F := (J.1 : M → V₈ × (Fin 3 → V₈))) (Q.coeFn_cut J)] with y h1 h2 h3 h4 h5
  rw [Submodule.coe_add, h1, Pi.add_apply, h2, h3, h4, h5]
  have hy : χ' y * χ' y + ψ' y * ψ' y = 1 := by rw [← sq, ← sq, hsum]
  refine Prod.ext ?_ (funext fun i => ?_)
  · simp only [Prod.fst_add, ← add_smul, hy, one_smul]
  · simp only [Prod.snd_add, Pi.add_apply]
    rw [add_add_add_comm, ← add_smul, ← add_smul, hy, hd, one_smul, zero_smul, add_zero]

omit [SigmaCompactSpace M] in
/-- **The squares of the norms of the two parts add up.** -/
theorem sq_norm_add [SigmaCompactSpace N₂]
    (Q : IsCutPair he he₂ j₂ δ₂ ψ ψ' cut₂ glue₂ cutH₂ glueH₂)
    (hsum : ∀ y, χ' y ^ 2 + ψ' y ^ 2 = 1) (F : Lp TripleSpace 2 (frameVolume e)) :
    ‖cutH F‖ ^ 2 + ‖cutH₂ F‖ ^ 2 = ‖F‖ ^ 2 := by
  have hint : ∀ {θ : M → ℝ}, Continuous θ → (∀ y, |θ y| ≤ 1) →
      Integrable (fun y => θ y * θ y * ⟪F y, F y⟫) (frameVolume e) := fun hc h1 =>
    (L2.integrable_inner (𝕜 := ℝ) F F).bdd_mul (c := 1) (hc.mul hc).aestronglyMeasurable
      (ae_of_all _ fun y => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_one₀ (h1 y) (abs_nonneg _) (h1 y))
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, P.inner_cutH, Q.inner_cutH,
    ← integral_add (hint P.cutoff.contMDiff'.continuous P.cutoff.abs_le)
      (hint Q.cutoff.contMDiff'.continuous Q.cutoff.abs_le),
    ← real_inner_self_eq_norm_sq F, L2.inner_def]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  show χ' y * χ' y * ⟪F y, F y⟫ + ψ' y * ψ' y * ⟪F y, F y⟫ = ⟪F y, F y⟫
  rw [← add_mul, ← sq, ← sq, hsum, one_mul]

end IsCutPair

section Tails

variable [SigmaCompactSpace M] {α : Type*} {l : Filter α} [l.IsCountablyGenerated]
  {ea : α → Fin 3 → (x : M) → TangentSpace I x}
  {hea : ∀ a, IsLocalFrameOn I E ∞ (ea a) univ}
  {ja : α → OpenPartialHomeomorph N M} {δa : α → ℝ} {χa : α → N → ℝ} {χa' : α → M → ℝ}
  {cuta : ∀ a, ↥(frameSobolevJets V₈ (hea a)) →L[ℝ] ↥(frameSobolevJets V₈ he')}
  {gluea : ∀ a, ↥(frameSobolevJets V₈ he') →L[ℝ] ↥(frameSobolevJets V₈ (hea a))}
  {cutHa : ∀ a, Lp TripleSpace 2 (frameVolume (ea a)) →L[ℝ] Lp TripleSpace 2 (frameVolume e')}
  {glueHa : ∀ a, Lp TripleSpace 2 (frameVolume e') →L[ℝ] Lp TripleSpace 2 (frameVolume (ea a))}

/-- **Glueing almost keeps the norms of a finite dimensional space** when the cut-offs tend to
one. -/
theorem eventually_le_norm_glue
    (hP : ∀ a, IsCutPair (hea a) he' (ja a) (δa a) (χa a) (χa' a) (cuta a) (gluea a) (cutHa a)
      (glueHa a))
    (hlim : ∀ᵐ x ∂frameVolume e', Tendsto (fun a => χa a x) l (𝓝 1))
    (W : Submodule ℝ ↥(frameSobolevJets V₈ he')) [FiniteDimensional ℝ W] {θ : ℝ} (hθ : 0 < θ) :
    ∀ᶠ a in l, ∀ w ∈ W,
      (1 - θ) * ‖tripleIncl he' w‖ ^ 2 ≤ ‖tripleIncl (hea a) (gluea a w)‖ ^ 2 := by
  have hρm : ∀ a, AEStronglyMeasurable (fun x => χa a x * χa a x) (frameVolume e') := fun a =>
    ((hP a).cutoff.contMDiff.continuous.mul
      (hP a).cutoff.contMDiff.continuous).aestronglyMeasurable
  have hρ1 : ∀ a, ∀ᵐ x ∂frameVolume e', |χa a x * χa a x| ≤ 1 := fun a => ae_of_all _ fun x => by
    rw [abs_mul]
    exact mul_le_one₀ ((hP a).cutoff.abs_le_left x) (abs_nonneg _) ((hP a).cutoff.abs_le_left x)
  have hρ : ∀ᵐ x ∂frameVolume e', Tendsto (fun a => χa a x * χa a x) l (𝓝 1) := by
    filter_upwards [hlim] with x hx
    simpa using hx.mul hx
  filter_upwards [eventually_sub_le_inner_self hρm hρ1 hρ
    (W.map (tripleIncl he' : _ →ₗ[ℝ] Lp TripleSpace 2 (frameVolume e'))) hθ] with a ha w hw
  refine (ha _ (Submodule.mem_map_of_mem hw)).trans_eq ?_
  rw [(hP a).symm.tripleIncl_cut, ← real_inner_self_eq_norm_sq, (hP a).symm.inner_cutH]
  rfl

end Tails

end SeibergWitten.Cylinder
