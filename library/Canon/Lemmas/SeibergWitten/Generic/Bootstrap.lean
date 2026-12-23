/-
Solutions of the linearised Seiberg-Witten operator gain one derivative on the right hand side.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.Manifold.SobolevEmbedding.Smooth
import Canon.Lemmas.SeibergWitten.Generic.Differentiate

/-!
# Bootstrap for the perturbed linearised operator

On a closed three-manifold with a frame, for a smooth symmetric field `B`, a solution of
`T₀ v + B (c, v) = g` of class `L²_1` is of class `L²_{k+1}` if `c` is of class `L²_{k+1}` and `g`
of class `L²_k`: differentiate the equation and use that weak solutions are of class `L²_1`.

## Main results

* `SeibergWitten.memFrameL2Sobolev_succ_of_solution`: the gain of one derivative.
* `SeibergWitten.exists_contMDiff_ae_eq_of_solution`: smooth data give smooth solutions.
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

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {e : ι → (x : M) → TangentSpace I x}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {he : IsLocalFrameOn I E ∞ e univ}

omit [DecidableEq ι] in
/-- Finite sums preserve the classes `L²_k`. -/
theorem MemFrameL2Sobolev.finsetSum {κ : Type*} {k : ℕ} (s : Finset κ) {f : κ → M → V}
    (h : ∀ a ∈ s, MemFrameL2Sobolev he k (f a)) :
    MemFrameL2Sobolev he k fun x => ∑ a ∈ s, f a x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using memFrameL2Sobolev_zero he k
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

/-- A jet whose value is of class `L²_{k+1}` is itself of class `L²_k`. -/
theorem memFrameL2Sobolev_jet [T2Space M] [SigmaCompactSpace M] {k : ℕ}
    (J : ↥(frameSobolevJets V he)) (h : MemFrameL2Sobolev he (k + 1) fun x => (J.1 x).1) :
    MemFrameL2Sobolev he k fun x => J.1 x := by
  have hsum := (h.of_succ.clm_comp (ContinuousLinearMap.inl ℝ V (ι → V))).add
    (MemFrameL2Sobolev.finsetSum Finset.univ fun i _ => (h.of_isWeakFrameDeriv (J.2 i)).clm_comp
      ((ContinuousLinearMap.inr ℝ V (ι → V)).comp (ContinuousLinearMap.single ℝ (fun _ : ι => V) i)))
  convert hsum using 2 with x
  refine Prod.ext ?_ (funext fun i => ?_) <;> simp [Prod.fst_sum, Prod.snd_sum]

omit [DecidableEq ι] in
/-- The value of a jet is of class `L²_1`. -/
theorem memFrameL2Sobolev_one_jet (J : ↥(frameSobolevJets V he)) :
    MemFrameL2Sobolev he 1 fun x => (J.1 x).1 :=
  ⟨(ContinuousLinearMap.fst ℝ V (ι → V)).comp_memLp' (Lp.memLp J.1),
    fun i x => (J.1 x).2 i, fun i => ⟨J.2 i,
      ((ContinuousLinearMap.proj i : (ι → V) →L[ℝ] V).comp
        (ContinuousLinearMap.snd ℝ V (ι → V))).comp_memLp' (Lp.memLp J.1)⟩⟩

end Manifold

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
  (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)

/-- A summand on the other side, as a multiple by `-1`. -/
private theorem eq_add_neg_one_smul {W : Type*} [AddCommGroup W] [Module ℝ W] {a b c : W}
    (h : a + b = c) : a = c + (-1 : ℝ) • b := by
  rw [← h, neg_one_smul, add_neg_cancel_right]

/-- A subtracted sum with its middle term apart. -/
private theorem add_neg_smul_add_add {W : Type*} [AddCommGroup W] [Module ℝ W] (g k p q r : W) :
    g + (-1 : ℝ) • (p + q + r) + k = g + k + (-1 : ℝ) • (p + r) - q := by
  module

/-- The right hand side of the equation for the derivative along `e j` of a solution of
`T₀ v + B (c, v) = g`. -/
def derivDatum (u : (x : M) → TangentSpace I x) (j : Fin 3)
    (B : M → C₇ →L[ℝ] V₈ →L[ℝ] TripleSpace) (c c' : M → C₇) (g' : M → TripleSpace)
    (J : M → V₈ × (Fin 3 → V₈)) (x : M) : TripleSpace :=
  g' x + derivCommutator he u j x (J x) +
    (-1 : ℝ) • (B x (c' x) (J x).1 + frameDeriv e j B x (c x) (J x).1)

include hu in
/-- The right hand side of the differentiated equation has the class of `g'`. -/
theorem memFrameL2Sobolev_derivDatum (hE : finrank ℝ E = 3) (j : Fin 3)
    {B : M → C₇ →L[ℝ] V₈ →L[ℝ] TripleSpace}
    (hB : ContMDiff I 𝓘(ℝ, C₇ →L[ℝ] V₈ →L[ℝ] TripleSpace) ∞ B) {k : ℕ} {c c' : M → C₇}
    (hc : MemFrameL2Sobolev he (k + 1) c) (hc' : MemFrameL2Sobolev he (k + 1) c')
    {g' : M → TripleSpace} (hg' : MemFrameL2Sobolev he k g')
    (J : ↥(frameSobolevJets V₈ he)) (hJ : MemFrameL2Sobolev he (k + 1) fun x => (J.1 x).1) :
    MemFrameL2Sobolev he k (derivDatum he u j B c c' g' fun x => J.1 x) := by
  have hC : MemFrameL2Sobolev he k fun x => derivCommutator he u j x (J.1 x) :=
    (memFrameL2Sobolev_jet J hJ).clm_field (contMDiff_derivCommutator he hu j)
  exact (hg'.add hC).add (((hc'.bilin_field hE hB hJ).add
    (hc.bilin_field hE (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he j) hB)
      hJ)).const_smul (-1))

include hu in
/-- The derivative along a frame field of a solution of class `L²_1` solves the differentiated
equation. -/
theorem exists_jet_deriv_of_solution (hE : finrank ℝ E = 3) (j : Fin 3)
    {B : M → C₇ →L[ℝ] V₈ →L[ℝ] TripleSpace}
    (hB : ContMDiff I 𝓘(ℝ, C₇ →L[ℝ] V₈ →L[ℝ] TripleSpace) ∞ B)
    (hsym : ∀ x c v w, ⟪B x c v, tripleEquiv w⟫ = ⟪tripleEquiv v, B x c w⟫) {c : M → C₇}
    (hc : MemFrameL2Sobolev he 2 c) {c' : M → C₇} (hcc' : IsWeakFrameDeriv he j c c')
    {g g' : M → TripleSpace} (hg : MemLp g 2 (frameVolume e))
    (hg' : MemLp g' 2 (frameVolume e)) (hgg' : IsWeakFrameDeriv he j g g')
    (J : ↥(frameSobolevJets V₈ he))
    (hJ : ∀ᵐ x ∂frameVolume e, operatorZeroAt he u x (J.1 x) + B x (c x) (J.1 x).1 = g x) :
    ∃ a : ↥(frameSobolevJets V₈ he), (∀ᵐ x ∂frameVolume e, (a.1 x).1 = (J.1 x).2 j) ∧
      ∀ᵐ x ∂frameVolume e, operatorZeroAt he u x (a.1 x) + B x (c x) (a.1 x).1 =
        derivDatum he u j B c c' g' (fun x => J.1 x) x := by
  have := isFiniteMeasure_frameVolume he
  have hc1 : MemFrameL2Sobolev he 1 c := hc.of_succ
  obtain ⟨dc, hdc⟩ := hc1.2
  have hc4 : MemLp c 4 (frameVolume e) := by
    obtain ⟨C, hC⟩ := SobolevEmbedding.exists_eLpNorm_le_sobolev (V := C₇) hE he (p := 4)
      (by norm_num)
    exact (hC c dc hc1.memLp (fun i => (hdc i).2) fun i => (hdc i).1).1
  have hv := (ContinuousLinearMap.fst ℝ V₈ (Fin 3 → V₈)).comp_memLp' (Lp.memLp J.1)
  have hvj : MemLp (fun x => (J.1 x).2 j) 2 (frameVolume e) :=
    ((ContinuousLinearMap.proj j : (Fin 3 → V₈) →L[ℝ] V₈).comp
      (ContinuousLinearMap.snd ℝ V₈ (Fin 3 → V₈))).comp_memLp' (Lp.memLp J.1)
  have hD := SobolevEmbedding.isWeakFrameDeriv_bilin_field he hB hc1.memLp (fun i => (hdc i).2)
    (fun i => (hdc i).1) hv hvj (J.2 j)
  have hdc' : dc j =ᵐ[frameVolume e] c' := (hdc j).1.ae_eq hcc'
  have hκ' : IsWeakFrameDeriv he j (fun x => g x + (-1 : ℝ) • B x (c x) (J.1 x).1)
      fun x => g' x + (-1 : ℝ) • (B x (dc j x) (J.1 x).1 + B x (c x) ((J.1 x).2 j) +
        frameDeriv e j B x (c x) (J.1 x).1) := hgg'.add (hD.const_smul (-1))
  have hBm : MemFrameL2Sobolev he 0 fun x => B x (c x) (J.1 x).1 :=
    MemFrameL2Sobolev.bilin_field hE hB hc1 (memFrameL2Sobolev_one_jet J)
  refine exists_jet_frameDeriv he hu hE j hB hsym hc4 J
    (κ := fun x => g x + (-1 : ℝ) • B x (c x) (J.1 x).1) ?_
    ((hg.integrable one_le_two).add ((MemLp.integrable one_le_two hBm.memLp).smul (-1 : ℝ))) hκ' ?_ ?_
  · exact hJ.mono fun x hx => eq_add_neg_one_smul hx
  · exact (memFrameL2Sobolev_derivDatum he hu hE j hB (k := 0) hc1
      (hc.of_isWeakFrameDeriv hcc') hg' J (memFrameL2Sobolev_one_jet J)).memLp
  · filter_upwards [hdc'] with x hx
    rw [hx]
    exact add_neg_smul_add_add _ _ _ _ _

include hu in
/-- **Gain of one derivative.**  A solution of class `L²_1` of `T₀ v + B (c, v) = g` is of class
`L²_{k+1}` for `c` of class `L²_{k+1}` and `g` of class `L²_k`. -/
theorem memFrameL2Sobolev_succ_of_solution (hE : finrank ℝ E = 3)
    {B : M → C₇ →L[ℝ] V₈ →L[ℝ] TripleSpace}
    (hB : ContMDiff I 𝓘(ℝ, C₇ →L[ℝ] V₈ →L[ℝ] TripleSpace) ∞ B)
    (hsym : ∀ x c v w, ⟪B x c v, tripleEquiv w⟫ = ⟪tripleEquiv v, B x c w⟫) (k : ℕ) {c : M → C₇}
    (hc : MemFrameL2Sobolev he (k + 1) c) {g : M → TripleSpace} (hg : MemFrameL2Sobolev he k g)
    (J : ↥(frameSobolevJets V₈ he))
    (hJ : ∀ᵐ x ∂frameVolume e, operatorZeroAt he u x (J.1 x) + B x (c x) (J.1 x).1 = g x) :
    MemFrameL2Sobolev he (k + 1) fun x => (J.1 x).1 := by
  induction k generalizing c g J with
  | zero => exact memFrameL2Sobolev_one_jet J
  | succ k ih =>
    have hv := ih hc.of_succ hg.of_succ J hJ
    obtain ⟨dc, hdc⟩ := hc.2
    obtain ⟨dg, hdg⟩ := hg.2
    have hc2 : ∀ n, MemFrameL2Sobolev he (n + 2) c → MemFrameL2Sobolev he 2 c := fun n => by
      induction n with
      | zero => exact id
      | succ n ihn => exact fun h => ihn h.of_succ
    refine ⟨hv.memLp, fun j x => (J.1 x).2 j, fun j => ⟨J.2 j, ?_⟩⟩
    obtain ⟨a, ha, ha'⟩ := exists_jet_deriv_of_solution he hu hE j hB hsym (hc2 k hc) (hdc j).1
      hg.memLp (hdg j).2.memLp (hdg j).1 J hJ
    exact (ih hc.of_succ
      (memFrameL2Sobolev_derivDatum he hu hE j hB hc.of_succ (hdc j).2 (hdg j).2 J hv) a
      ha').congr_ae ha

include hu in
/-- **Smoothness.**  With smooth `c` and `g` a solution of class `L²_1` is smooth. -/
theorem exists_contMDiff_ae_eq_of_solution (hE : finrank ℝ E = 3)
    {B : M → C₇ →L[ℝ] V₈ →L[ℝ] TripleSpace}
    (hB : ContMDiff I 𝓘(ℝ, C₇ →L[ℝ] V₈ →L[ℝ] TripleSpace) ∞ B)
    (hsym : ∀ x c v w, ⟪B x c v, tripleEquiv w⟫ = ⟪tripleEquiv v, B x c w⟫) {c : M → C₇}
    (hc : ContMDiff I 𝓘(ℝ, C₇) ∞ c) {g : M → TripleSpace}
    (hg : ContMDiff I 𝓘(ℝ, TripleSpace) ∞ g) (J : ↥(frameSobolevJets V₈ he))
    (hJ : ∀ᵐ x ∂frameVolume e, operatorZeroAt he u x (J.1 x) + B x (c x) (J.1 x).1 = g x) :
    ∃ v : M → V₈, ContMDiff I 𝓘(ℝ, V₈) ∞ v ∧ ∀ᵐ x ∂frameVolume e, (J.1 x).1 = v x :=
  SobolevEmbedding.exists_contMDiff_ae_eq_of_forall_memFrameL2Sobolev he fun k =>
    (memFrameL2Sobolev_succ_of_solution he hu hE hB hsym k
      (memFrameL2Sobolev_of_contMDiff he _ hc) (memFrameL2Sobolev_of_contMDiff he _ hg) J
      hJ).of_succ

end SeibergWitten
