/-
Split Chern–Simons theory on the three-torus, where short loops contribute zero.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.Rearrangement
import Canon.Lemmas.FieldTheory.BVBFV.PeriodsAgree
import Canon.Lemmas.FieldTheory.BVBFV.RelativeTorsionExistence
import Canon.Lemmas.FurtherTheory.SmoothTriangulation.Exists
import Canon.Lemmas.HQFT.StateSum.Marks
import Canon.Lemmas.FurtherNotions.BVBFVTests.SplitGeneralLinear
import Canon.Lemmas.QuantisationTheory.BVBFV.MasterEquationFree
import Canon.Lemmas.QuantisationTheory.BVBFV.TwoVertexThree.Failure
import Canon.Lemmas.FieldTheoryResults.BVBFV.HiddenFaces
import Canon.Lemmas.FieldTheoryResults.BVBFV.MasterEquation

/-!
# Short loops that contribute zero on one manifold only

Split Chern–Simons theory of the two by two matrices with the pairing `tr (x y) - tr x tr y` has the
interaction `A⁰ B₀ A¹ + A⁰ B₀ B₁` in a suitable basis, which is not unimodular.  On the three-torus
short loops contribute zero nevertheless for some gauge fixings, and so do hidden faces.  The master
equation fails for one of them.

## Main definitions

* `QuantisationTheory.BVBFV.TwoVertexThree.columnBasis`: the basis.
* `QuantisationTheory.BVBFV.TwoVertexThree.splitRearrangement`: the monomials of the theory that are
  not zero, as multiples of the two monomials.

## Main results

* `QuantisationTheory.BVBFV.TwoVertexThree.feynmanState_splitChernSimons`: the states agree.
* `QuantisationTheory.BVBFV.TwoVertexThree.exists_masterOperator_ne_zero`: **the master equation
  fails** although short loops and hidden faces contribute zero.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open Matrix

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.TwoVertexThree

open _root_.BVBFV FurtherNotions.BVBFVTests

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The basis `E₁₂, E₁₁` with the dual basis `E₂₁, -E₂₂`. -/
def columnBasis : Module.Basis (Fin 2 ⊕ Fin 2) ℝ (Matrix (Fin 2) (Fin 2) ℝ) :=
  rowBasis.reindex ((Equiv.swap 0 1).sumCongr (Equiv.swap 0 1))

/-- Its elements, as matrices over the integers. -/
def columnMatrix : Fin 2 ⊕ Fin 2 → Matrix (Fin 2) (Fin 2) ℤ :=
  Sum.elim ![!![0, 1; 0, 0], !![1, 0; 0, 0]] ![!![0, 0; 1, 0], !![0, 0; 0, -1]]

/-- The basis consists of these matrices. -/
theorem columnBasis_apply (c : Fin 2 ⊕ Fin 2) :
    columnBasis c = (Int.castRingHom ℝ).mapMatrix (columnMatrix c) := by
  rw [columnBasis, Module.Basis.reindex_apply, rowBasis_apply]
  rcases c with c | c <;> fin_cases c <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [columnMatrix]

/-- The value of the pairing on a basis element and a bracket of two. -/
def structureConstant (s : (Fin 2 ⊕ Fin 2) × (Fin 2 ⊕ Fin 2) × (Fin 2 ⊕ Fin 2)) : ℤ :=
  (columnMatrix s.1 * (columnMatrix s.2.1 * columnMatrix s.2.2 -
    columnMatrix s.2.2 * columnMatrix s.2.1)).trace

/-- The structure constants of the theory. -/
theorem rowForm_columnBasis (s : (Fin 2 ⊕ Fin 2) × (Fin 2 ⊕ Fin 2) × (Fin 2 ⊕ Fin 2)) :
    rowForm (columnBasis s.1) ⁅columnBasis s.2.1, columnBasis s.2.2⁆ = structureConstant s := by
  have h (x : Matrix (Fin 2) (Fin 2) ℤ) :
      ((Int.castRingHom ℝ).mapMatrix x).trace = (x.trace : ℝ) := by simp [trace_fin_two]
  rw [rowForm_apply, Ring.lie_def, trace_sub, trace_mul_comm (columnBasis s.2.1), sub_self,
    mul_zero, sub_zero]
  simp only [columnBasis_apply, ← map_mul, ← map_sub, h, structureConstant]

/-- One of the two monomials with its fields in another order. -/
def permutedMonomial (a : Bool × Equiv.Perm (Fin 3)) :
    (Fin 2 ⊕ Fin 2) × (Fin 2 ⊕ Fin 2) × (Fin 2 ⊕ Fin 2) :=
  (slotField a.1 (a.2.symm 0), slotField a.1 (a.2.symm 1), slotField a.1 (a.2.symm 2))

/-- Different orders are different monomials of the theory. -/
theorem permutedMonomial_injective : Function.Injective permutedMonomial := by
  decide +kernel

/-- Their coefficients are the signs of the orders. -/
theorem structureConstant_permutedMonomial :
    ∀ a, structureConstant (permutedMonomial a) = Equiv.Perm.sign a.2 := by
  decide +kernel

/-- All other coefficients are zero. -/
theorem structureConstant_eq_zero :
    ∀ s, (∀ a, permutedMonomial a ≠ s) → structureConstant s = 0 := by
  decide +kernel

/-- The sign of a permutation of three odd fields. -/
theorem sortingSign_perm_three : ∀ σ : Equiv.Perm (Fin 3),
    sortingSign ((List.finRange 3).map fun p => ((1 : ℤ), σ.symm p)) = Equiv.Perm.sign σ := by
  decide +kernel

variable (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (2 + 1)) M]

/-- A monomial of the theory that is not zero is a multiple of one of the two monomials, with the
fields in another order. -/
def splitRearrangement (a : Bool × Equiv.Perm (Fin 3)) :
    Rearrangement (interaction M) (Interaction.splitChernSimons M rowForm columnBasis) a.1
      (permutedMonomial a) where
  place := a.2
  field_place p := by
    obtain ⟨t, σ⟩ := a
    have h : ∀ q : Fin 3, ![slotField t (σ.symm 0), slotField t (σ.symm 1),
        slotField t (σ.symm 2)] q = slotField t (σ.symm q) := fun q => by fin_cases q <;> rfl
    exact (h (σ p)).trans (congrArg (slotField t) (σ.symm_apply_apply p))
  coeffDegree_eq := rfl
  scale := 6⁻¹ * ((Equiv.Perm.sign a.2 : ℤ) : ℝ)
  coeffAt_eq x := by
    refine congrArg (Sigma.mk 0) (ContinuousAlternatingMap.ext fun v => ?_)
    show 6⁻¹ * rowForm (columnBasis (permutedMonomial a).1)
      ⁅columnBasis (permutedMonomial a).2.1, columnBasis (permutedMonomial a).2.2⁆ =
        6⁻¹ * ((Equiv.Perm.sign a.2 : ℤ) : ℝ) * 1
    rw [rowForm_columnBasis, structureConstant_permutedMonomial, mul_one]

/-- Each of the six orders contributes one sixth. -/
theorem factor_splitRearrangement (a : Bool × Equiv.Perm (Fin 3)) :
    (splitRearrangement M a).factor = 6⁻¹ := by
  have h : sortingSign ((List.finRange 3).map fun p =>
      (fieldDegree 2 ((Interaction.splitChernSimons M rowForm columnBasis).field
        (permutedMonomial a) p), a.2.symm p)) = Equiv.Perm.sign a.2 := by
    simp only [fieldDegree_eq_one]
    exact sortingSign_perm_three a.2
  refine (congrArg (fun z => (splitRearrangement M a).scale * signValue z) h).trans ?_
  show 6⁻¹ * ((Equiv.Perm.sign a.2 : ℤ) : ℝ) * signValue (Equiv.Perm.sign a.2) = _
  rcases Int.units_eq_one_or (Equiv.Perm.sign a.2) with h | h <;> simp [h, signValue]

variable {M} [IsManifold (𝓡∂ (2 + 1)) ∞ M] {N : Type} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) N] [IsManifold (𝓡 2) ∞ N] [T2Space M] [CompactSpace M]
  [T2Space N] [CompactSpace N]

/-- **The state of split Chern–Simons theory of the matrices** is that of `A⁰ B₀ A¹ + A⁰ B₀ B₁`. -/
theorem feynmanState_splitChernSimons {G : GaugeData 2 M N} (hdeg : ∀ r, G.deg r ≤ 2 + 1)
    (oM : Manifold.Orientation (𝓡∂ (2 + 1)) M) (oN : Manifold.Orientation (𝓡 2) N) :
    feynmanState (Interaction.splitChernSimons M rowForm columnBasis) G oM oN =
      feynmanState (interaction M) G oM oN := by
  have hzero : ∀ s, (∀ a, permutedMonomial a ≠ s) →
      6⁻¹ * rowForm (columnBasis s.1) ⁅columnBasis s.2.1, columnBasis s.2.2⁆ = 0 := fun s hs => by
    rw [rowForm_columnBasis, structureConstant_eq_zero s hs, Int.cast_zero, mul_zero]
  have hcard : ∀ t : Bool,
      (Finset.univ.filter fun a : Bool × Equiv.Perm (Fin 3) => a.1 = t).card = 6 := by
    decide +kernel
  refine feynmanState_eq_of_rearrangement (splitRearrangement M) permutedMonomial_injective
    (fun s hs x => ContinuousAlternatingMap.ext fun v => hzero s fun a ha => hs ⟨a, ha⟩)
    (fun t => ?_) hdeg oM oN
  refine (Finset.sum_congr (s₂ := Finset.univ.filter fun a : Bool × Equiv.Perm (Fin 3) => a.1 = t)
    (by ext a; simp) fun a _ => factor_splitRearrangement M a).trans ?_
  rw [Finset.sum_const, hcard, nsmul_eq_mul]
  norm_num

/-- On the three-torus the master equation fails for this theory and some gauge fixing whose
propagator is symmetric up to smooth forms, although the differential of a short loop is zero. -/
private theorem exists_not_solves_of_shortLoopDifferential :
    ∃ (gf : GaugeFixing torus) (c : ResidualBases gf), IsSymmetricUpToSmooth gf.propagator ∧
      (∀ x u, shortLoopDifferential c.gaugeData x u = 0) ∧
      ¬ SolvesModifiedQME (Interaction.splitChernSimons torus.M rowForm columnBasis) c
        (feynmanState (Interaction.splitChernSimons torus.M rowForm columnBasis) c.gaugeData
          torus.orientation torus.boundaryOrientation) := by
  classical
  obtain ⟨gf, c, mirror, hsym, hinv, hm⟩ := exists_mirroredGauge torus
  have hG := isMirrored_gaugeData hinv hm
  obtain ⟨α, hα⟩ := exists_classA_one_ne_zero
  obtain ⟨i⟩ : Nonempty (Fin (c.rank 1)) := by
    by_contra he
    have := not_nonempty_iff.1 he
    exact hα ((c.basisA 1).repr.injective (Subsingleton.elim _ _))
  obtain ⟨rb, hrb, hT⟩ := exists_productIntegral_ne_zero (c := c) i
  set θ : (x : torus.M) → TangentSpace (𝓡∂ (2 + 1)) x [⋀^Fin 2]→L[ℝ] ℝ := c.gaugeData.chiDual ⟨1, i⟩
  have hθ : Manifold.IsSmoothForm (𝓡∂ (2 + 1)) θ := (gf.repB _ (c.basisB 1 i)).1.2.1
  have hθd : Manifold.extDeriv (𝓡∂ (2 + 1)) θ = 0 :=
    LinearMap.mem_ker.1 (gf.repB _ (c.basisB 1 i)).2
  obtain ⟨gf', c', hsym', hc'⟩ := exists_shiftedGauge c hsym hθ hθd
  have hsl := hG.shortLoopDifferential_eq_zero
  by_contra! h
  have h1 := sum_coeff_eq_zero_of_solves _ c (h gf c hsym hsl) ⟨1, i⟩ rb
  have h2 := sum_coeff_eq_zero_of_solves _ c' (h gf' c' hsym' (hc' ▸ hsl))
  rw [feynmanState_splitChernSimons (G := c.gaugeData) fun r => Nat.le_of_lt_succ r.1.isLt] at h1
  rw [feynmanState_splitChernSimons (G := c'.gaugeData) fun r => Nat.le_of_lt_succ r.1.isLt,
    hc'] at h2
  have hchi : ∀ r, Manifold.IsSmoothForm (𝓡∂ (2 + 1)) (c.gaugeData.chi r) := fun r =>
    (gf.repA _ (c.basisA r.1 r.2)).1.2.1
  have hdual : ∀ r, Manifold.IsSmoothForm (𝓡∂ (2 + 1)) (c.gaugeData.chiDual r) := fun r =>
    (gf.repB _ (c.basisB r.1 r.2)).1.2.1
  have hγ : IsSmoothOnTwoPoints torus (firstPoint θ) := by
    refine isSmoothOnTwoPoints_of_isSmoothForm ?_
    rw [firstPoint_eq_pullback]
    exact hθ.pullback contMDiff_fst
  have hadd := sum_coeff_withEta_add (G := c.gaugeData) rfl hchi hdual
    (gf.isPropagator.1.sub hγ) hγ ⟨1, i⟩ rb
  rw [sub_add_cancel] at hadd
  have hval := IsMirrored.sum_coeff_feynmanState (G := withEta c.gaugeData (firstPoint θ))
    (ra := ⟨1, i⟩) (rb := rb) (mirror := mirror)
    ⟨hG.involutive, hG.deg_add, hG.leafA_mirror, hG.pairing⟩ rfl hchi hdual hθ rfl hγ
    (fun r => Nat.le_of_lt_succ r.1.isLt) rfl hrb
  have h0 := h1.symm.trans (hadd.trans (congrArg₂ (· + ·) (h2 ⟨1, i⟩ rb) hval))
  rw [zero_add, hbarMonomial] at h0
  have hc0 := (mul_eq_zero.1 h0.symm).resolve_right (LaurentPolynomial.isUnit_T _).ne_zero
  simp [pairConstant_ne_zero, pairSign_ne_zero] at hc0
  exact hT hc0

/-- **On the three-torus the master equation fails** for this theory and some gauge fixing whose
propagator is symmetric up to smooth forms, although short loops contribute zero. -/
theorem exists_not_solves_splitChernSimons :
    ∃ (gf : GaugeFixing torus) (c : ResidualBases gf), IsSymmetricUpToSmooth gf.propagator ∧
      (∀ V : Interaction 2 torus.M (Fin 2), ShortLoopsContributeZero V c.gaugeData) ∧
      ¬ SolvesModifiedQME (Interaction.splitChernSimons torus.M rowForm columnBasis) c
        (feynmanState (Interaction.splitChernSimons torus.M rowForm columnBasis) c.gaugeData
          torus.orientation torus.boundaryOrientation) :=
  let ⟨gf, c, hsym, hs, h⟩ := exists_not_solves_of_shortLoopDifferential
  ⟨gf, c, hsym, fun _ _ x u => mul_eq_zero_of_right _ (hs x u), h⟩

/-- The pairing of the two by two matrices is invariant, and the basis is adapted to it. -/
theorem rowForm_columnBasis_spec : rowForm.lieInvariant (Matrix (Fin 2) (Fin 2) ℝ) ∧
    LinearMap.BilinForm.toMatrix columnBasis rowForm = Matrix.fromBlocks 0 1 1 0 := by
  refine ⟨fun x y z => ?_, ?_⟩
  · rw [← lie_skew, map_neg, LinearMap.neg_apply, rowForm_lie]
  · ext i j
    rw [LinearMap.BilinForm.toMatrix_apply, rowForm_apply, columnBasis, Module.Basis.reindex_apply,
      Module.Basis.reindex_apply, rowBasis_apply, rowBasis_apply]
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.trace_fin_two]

/-- The torus has a triangulation of class `C¹`. -/
theorem exists_triangulation_torus :
    ∃ K : TriangulationB torus.M, K.IsOfClass (𝓡∂ (2 + 1)) 1 := by
  obtain ⟨T, hT⟩ := FurtherTheory.SmoothTriangulation.exists_isOfClass_one (𝓡 3)
    (Manifold.FlatTorus 3)
  exact ⟨_, hT.map_diffeomorph toSpace⟩

open FieldTheoryResults.BVBFV Gauge.IsReidemeisterTorsion in
/-- **Short loops that contribute zero on one manifold do not give the master equation there**: on
the three-torus they do in split Chern–Simons theory of the two by two matrices, for a gauge fixing
without hidden faces whose propagator is symmetric up to smooth forms, but the state does not solve
the equation. -/
theorem exists_masterOperator_ne_zero :
    ∃ (g : GaugeFixing torus) (c : ResidualBases g),
      let V := BFLikeTheory.splitChernSimons torus.M rowForm columnBasis rowForm_columnBasis_spec.1
        rowForm_columnBasis_spec.2
      let W := ResidualSpace.ofBases c
      IsSymmetricUpToSmooth g.propagator ∧
        (∀ w x, V.loopCoefficient w x ![] • W.shortLoopDifferential x = 0) ∧
        (∀ (j : ℕ) E w place x q (v : Fin q → _), 0 < j →
          W.bulkFace (j := j) V E w place x v = 0) ∧
        ∃ Ψ : List (W.fields (Fin 2)).Point → StateRing, W.IsState V Ψ ∧
          W.masterOperator V Ψ ≠ 0 := by
  obtain ⟨g, c, hsym, hd, h⟩ := exists_not_solves_of_shortLoopDifferential
  have hloop : ∀ V : Interaction 2 torus.M (Fin 2), ShortLoopsContributeZero V c.gaugeData :=
    fun _ _ x u => mul_eq_zero_of_right _ (hd x u)
  obtain ⟨K, hK⟩ := exists_triangulation_torus
  refine ⟨g, c, hsym, (ResidualSpace.shortLoopsContributeZero_iff _ _).1 (hloop _),
    fun j E w place x q v hj => ?_, ?_⟩
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    exact ResidualSpace.bulkFace_splitChernSimons _ hsym _ _ _ _ E w place x v
  · obtain ⟨Ψ, hΨ⟩ := FieldTheoryResults.BVBFV.exists_isState (W := ResidualSpace.ofBases c)
      (V := BFLikeTheory.splitChernSimons torus.M rowForm columnBasis rowForm_columnBasis_spec.1
        rowForm_columnBasis_spec.2)
      (fun _ b => exists_isRelativeTorsion hK (by rintro _ ⟨y, -, rfl⟩; exact isEmptyElim y)
        (periodsAgree hK) b) g
    refine ⟨Ψ, hΨ, fun h0 => h ?_⟩
    have h1 := (masterOperator_eq_zero_iff hΨ).1 h0
    rw [MasterEquationFree.state_eq_feynmanState _ _ fun _ _ => rfl] at h1
    exact funext_iff.1 h1

end QuantisationTheory.BVBFV.TwoVertexThree

end
