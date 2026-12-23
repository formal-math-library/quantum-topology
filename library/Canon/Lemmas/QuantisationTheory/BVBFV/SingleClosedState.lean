/-
States with the vertex variable set to one are closed.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.PathExponential
import Canon.Lemmas.QuantisationTheory.BVBFV.FormalState
import Canon.Lemmas.QuantisationTheory.BVBFV.MasterCombinations
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Pushforward
import Canon.Lemmas.QuantisationTheory.BVBFV.ResidualImage
import Canon.Lemmas.QuantisationTheory.BVBFV.SingleFormalImage
import Canon.Lemmas.QuantisationTheory.BVBFV.SingleMasterEquation

/-!
# Closed states with the vertex variable set to one

To each power of `ħ` contribute finitely many words, orders and vertex numbers.  So a formal
series with a bound on its vertices that solves the master equation gives, at one and times any
constant, a functional with image zero.  For BF-like models this is the state on any space of
residual fields.

## Main results

* `QuantisationTheory.BVBFV.exists_shapes_masterOperator`
* `QuantisationTheory.BVBFV.isFormalImage_masterOperator_smul_zero`
* `QuantisationTheory.BVBFV.isFormalImage_master_normalisedState`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N]
  {ι : Type} [Fintype ι] {V : Interaction n M ι} {G : GaugeData n M N}
  (oN : Manifold.Orientation (𝓡 n) N)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **Finitely many words, orders and vertices contribute** to the operator of the master
equation. -/
theorem exists_shapes_masterOperator (hn : n ≠ 0) (h3 : ∀ t, 3 ≤ V.arity t)
    (hwords : HasBoundedWords V G) (l : List (G.variables ι).Point) :
    ∃ Ws : Set (List (Option (Bool × List ι))), Ws.Finite ∧
      ∀ F ∈ formalFunctionals (G.variables ι) (LaurentSeries ℂ), ∀ (a : ℤ) (K : ℕ) (e : ℤ),
        (PowerSeries.coeff K (masterOperator V G oN (orderPart F a) l)).coeff e ≠ 0 →
          (∃ m, wordShape m ∈ Ws ∧ (F m).coeff a ≠ 0) ∧
            (K : ℤ) ≤ 2 * (e - a) + letterCount l := by
  obtain ⟨Ws, hfin, hWs⟩ := exists_shapes_boundaryOperator oN hn h3 hwords l
  refine ⟨insert (none :: none :: wordShape l) Ws, hfin.insert _, fun F hF a K e hne => ?_⟩
  rw [masterOperator, Pi.add_apply, map_add, AddMonoidAlgebra.coeff_add,
    Finsupp.add_apply] at hne
  by_cases h0 : (PowerSeries.coeff K (constantCoefficient 1 2 *
      residualLaplacian G (orderPart F a) l)).coeff e = 0
  · rw [h0, zero_add] at hne
    obtain ⟨⟨m, hm, hm'⟩, hK⟩ := hWs F hF a K e hne
    exact ⟨⟨m, Or.inr hm, hm'⟩, hK⟩
  simp only [residualLaplacian, Finset.mul_sum, map_sum, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply] at h0
  obtain ⟨i, -, h0⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
  obtain ⟨r, -, h0⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
  rw [koszulSign, orderPart, unit_mul_constantCoefficient, constantCoefficient_mul,
    coeff_coeff_constantCoefficient] at h0
  obtain ⟨⟨rfl, rfl⟩, hz⟩ := ite_ne_right_iff.1 h0
  refine ⟨⟨_, Or.inl ?_, fun hc => hz (by rw [hc]; simp)⟩, by omega⟩
  simp [wordShape, residualPoint, CompositeIndex.block?]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space N] [CompactSpace N] [Fintype ι] in
/-- The weight of a list by its words. -/
theorem sum_variableWeight_eq_of_wordShape {m : List (G.variables ι).Point}
    {s : List (Option (Bool × List ι))} (h : wordShape m = s) :
    (m.map variableWeight).sum = (s.map fun o => o.elim 1 fun b => b.2.length).sum := by
  subst h
  rw [wordShape, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun x _ => ?_)
  obtain ⟨_ | c, v⟩ := x <;> rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space N] [CompactSpace N] [Fintype ι] in
/-- The orders of a value at one are bounded below on finitely many words. -/
theorem exists_lower_of_hasWeightBound {c : ℤ} {Φ : List (G.variables ι).Point → StateRing}
    {f : List (G.variables ι).Point → LaurentSeries ℂ}
    (hΦ : HasWeightBound variableWeight c Φ) (hf : IsValueAtOne Φ f)
    {Ws : Set (List (Option (Bool × List ι)))} (hWs : Ws.Finite) :
    ∃ B : ℤ, 0 ≤ B ∧ (∀ m, wordShape m ∈ Ws → ∀ (K : ℕ) (p : ℤ),
        (PowerSeries.coeff K (Φ m)).coeff p ≠ 0 → (K : ℤ) ≤ 2 * p + B) ∧
      ∀ m, wordShape m ∈ Ws → ∀ p < -B, (f m).coeff p = 0 := by
  obtain ⟨B, hB⟩ := (hWs.image fun s : List (Option (Bool × List ι)) =>
    ((s.map fun o => o.elim 1 fun b => b.2.length).sum : ℕ)).bddAbove
  have hK : ∀ m, wordShape m ∈ Ws → ∀ (K : ℕ) (p : ℤ),
      (PowerSeries.coeff K (Φ m)).coeff p ≠ 0 → (K : ℤ) ≤ 2 * p + ((B : ℤ) + |c|) := by
    intro m hm K p hne
    have h1 := hΦ m K p hne
    have h2 : (m.map variableWeight).sum ≤ B :=
      (sum_variableWeight_eq_of_wordShape rfl).le.trans (hB ⟨_, hm, rfl⟩)
    have := le_abs_self c
    omega
  refine ⟨(B : ℤ) + |c|, by positivity, hK, fun m hm p hp => ?_⟩
  rw [(hf m p).2]
  refine finsum_eq_zero_of_forall_eq_zero fun K => ?_
  by_contra hne
  have := hK m hm K p hne
  have := abs_nonneg c
  omega

/-- The coefficient of a real multiple, in the algebra structure of the formal functionals. -/
theorem coeff_real_smul (t : ℝ) (x : LaurentSeries ℂ) (p : ℤ) :
    (@HSMul.hSMul ℝ (LaurentSeries ℂ) (LaurentSeries ℂ) (@instHSMul _ _ Algebra.toSMul) t x).coeff
      p = (t : ℂ) * x.coeff p := by
  rw [Algebra.smul_def, HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply,
    HahnSeries.ofPowerSeries_C, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul]
  rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space N] [CompactSpace N] [Fintype ι] in
/-- One coefficient in the vertex variable of a formal functional is formal. -/
theorem seriesPart_mem {Φ : List (G.variables ι).Point → StateRing}
    (hΦ : Φ ∈ formalFunctionals (G.variables ι) StateRing) (j : ℕ) :
    seriesPart Φ j ∈ formalFunctionals (G.variables ι) (LaurentSeries ℂ) := by
  refine comp_mem_formalFunctionals (AddMonoidHom.mk'
    (fun x : StateRing => HahnSeries.ofFinsupp (PowerSeries.coeff j x).coeff) fun x y => ?_)
    (fun t x => ?_) hΦ
  · ext p
    simp
  · ext p
    simp [LinearMap.map_smul_of_tower, coeff_real_smul]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space N] [CompactSpace N] [Fintype ι] in
/-- The value at one of a formal functional is formal. -/
theorem valueAtOne_mem {Φ : List (G.variables ι).Point → StateRing}
    {f : List (G.variables ι).Point → LaurentSeries ℂ}
    (hΦ : Φ ∈ formalFunctionals (G.variables ι) StateRing) (hf : IsValueAtOne Φ f) :
    f ∈ formalFunctionals (G.variables ι) (LaurentSeries ℂ) := by
  have hval : ∀ m e, (f m).coeff e = ∑ᶠ j : ℕ, (seriesPart Φ j m).coeff e := fun m e => (hf m e).2
  have hfin : ∀ m e, (Function.support fun j : ℕ => (seriesPart Φ j m).coeff e).Finite :=
    fun m e => (hf m e).1
  have hj := fun j => seriesPart_mem hΦ j
  refine ⟨fun pre post i v v' => ?_, fun pre post i t v => ?_, fun pre post x y => ?_⟩ <;>
    ext e
  · rw [HahnSeries.coeff_add, hval, hval, hval, ← finsum_add_distrib (hfin _ e) (hfin _ e)]
    exact finsum_congr fun j => by rw [(hj j).1, HahnSeries.coeff_add]
  · rw [coeff_real_smul, hval, hval, mul_finsum' _ _ (hfin _ e)]
    exact finsum_congr fun j => by rw [(hj j).2.1, coeff_real_smul]
  · rw [koszulSign, ← zsmul_eq_mul, HahnSeries.coeff_smul, hval, hval, smul_finsum' _ (hfin _ e)]
    exact finsum_congr fun j => by
      rw [(hj j).2.2, koszulSign, ← zsmul_eq_mul, HahnSeries.coeff_smul]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The value at one of the image under the operator of the master equation** is the image of
the value at one. -/
theorem isFormalImage_masterOperator_of_eq (hn : n ≠ 0) (hA : IsClopen G.aPart)
    (h3 : ∀ t, 3 ≤ V.arity t) (hwords : HasBoundedWords V G) {c : ℤ}
    {Φ Φ' : List (G.variables ι).Point → StateRing}
    {f f' : List (G.variables ι).Point → LaurentSeries ℂ}
    (hΦ : Φ ∈ formalFunctionals (G.variables ι) StateRing)
    (hw : HasWeightBound variableWeight c Φ) (hf : IsValueAtOne Φ f) (hf' : IsValueAtOne Φ' f')
    (heq : masterOperator V G oN Φ = Φ') :
    IsFormalImage (masterOperator V G oN) f f' := by
  choose Ws hWfin hWs using exists_shapes_masterOperator oN hn h3 hwords
  choose B hB0 hBK hBf using fun l => exists_lower_of_hasWeightBound hw hf (hWfin l)
  refine isFormalImage_of_eq (hasCombinations_masterOperator oN hn hA) hf hf' heq fun l e => ?_
  refine (((Set.finite_Icc (-B l) (|e| + letterCount l)).prod
    (Set.finite_Iic (2 * (|e| + B l) + letterCount l).toNat)).prod
      (Set.finite_Iic (2 * (|e| + letterCount l) + B l).toNat)).subset ?_
  rintro ⟨⟨p, i⟩, j⟩ hx
  obtain ⟨⟨m, hm, hne⟩, hi⟩ := hWs l _ (seriesPart_mem hΦ j) p i e hx
  have hj := hBK l m hm j p hne
  have := le_abs_self e
  have := hB0 l
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;> simp only [Set.mem_Iic] <;> omega

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **A solution of the master equation gives image zero at one, times any constant.** -/
theorem isFormalImage_masterOperator_smul_zero (hn : n ≠ 0) (hA : IsClopen G.aPart)
    (h3 : ∀ t, 3 ≤ V.arity t) (hwords : HasBoundedWords V G) {c : ℤ}
    {Φ : List (G.variables ι).Point → StateRing} {f : List (G.variables ι).Point → LaurentSeries ℂ}
    (hΦ : Φ ∈ formalFunctionals (G.variables ι) StateRing)
    (hw : HasWeightBound variableWeight c Φ) (hf : IsValueAtOne Φ f)
    (hzero : masterOperator V G oN Φ = 0) (κ : LaurentSeries ℂ) :
    IsFormalImage (masterOperator V G oN) (κ • f) 0 := by
  have hT := hasCombinations_masterOperator (V := V) oN hn hA
  choose Ws hWfin hWs using exists_shapes_masterOperator oN hn h3 hwords
  choose B hB0 hBK hBf using fun l => exists_lower_of_hasWeightBound hw hf (hWfin l)
  refine isFormalImage_smul_zero hT (isFormalImage_masterOperator_of_eq oN hn hA h3 hwords hΦ hw hf
    (fun l e => by simp) hzero) κ (valueAtOne_mem hΦ hf) fun l => ?_
  refine ⟨{m | wordShape m ∈ Ws l}, -B l, letterCount l, hBf l, fun F hF p i e hne => ?_⟩
  obtain ⟨⟨m, hm, hne⟩, hi⟩ := hWs l F hF p i e hne
  exact ⟨⟨m, hm, hne⟩, by omega⟩

section Models

variable {P : PolarisedManifold n} [DecidableEq ι]
  {Vs : ∀ Q : PolarisedManifold n, Interaction n Q.M ι}
  {S : ∀ Q : PolarisedManifold n, Set (ResidualSpace Q)} {Z : Set (LaurentSeries ℂ)}

omit [Fintype ι] [DecidableEq ι] in
/-- The dimension of the boundary of a BF-like model is positive. -/
theorem ne_zero_of_isBFOrSplitChernSimons (h : IsBFOrSplitChernSimons Vs S Z) : n ≠ 0 := by
  cases h <;> omega

/-- **The normalised states of BF-like models are annihilated by `ħ² Δ + Ω`.** -/
theorem isFormalImage_master_normalisedState (h : IsBFOrSplitChernSimons Vs S Z)
    (W : ResidualSpace P)
    (hhidden : HiddenFacesVanish (Vs P) W.gaugeData)
    {ψ : List (compositeSpace n P.N ι W.Res P.aPart W.deg).Point → LaurentSeries ℂ}
    (hψ : IsNormalisedState (Vs P) W ψ) : IsFormalImage (W.master (Vs P)) ψ 0 := by
  obtain ⟨κ, f, -, hf, rfl⟩ := hψ
  have hn := ne_zero_of_isBFOrSplitChernSimons h
  exact isFormalImage_masterOperator_smul_zero P.boundaryOrientation hn P.isClopen_aPart
    (three_le_arity h P) (hasBoundedWords_of_isBFOrSplitChernSimons h P W.gaugeData)
    (state_mem_formalFunctionals (Vs P) W) (hasWeightBound_state (Vs P) (three_le_arity h P) W)
    hf (master_state_eq_zero W hn (satisfiesCME_of_isBFOrSplitChernSimons h P)
      (isUnimodular_of_isBFOrSplitChernSimons h P) hhidden) κ

end Models

end QuantisationTheory.BVBFV
