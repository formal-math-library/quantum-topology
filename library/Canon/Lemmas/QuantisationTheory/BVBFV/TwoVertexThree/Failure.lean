/-
An interaction in dimension three for which the modified master equation fails.
-/
import Canon.FieldTheory.BVBFV.ModifiedMasterEquation
import Canon.Lemmas.QuantisationTheory.BVBFV.SymmetricFaces.Vanishing
import Canon.Lemmas.QuantisationTheory.BVBFV.TwoVertexThree.Gauge
import Canon.Lemmas.QuantisationTheory.BVBFV.TwoVertexThree.Torus
import Canon.Lemmas.QuantisationTheory.BVBFV.WeakHypotheses.GraphFaces
import Canon.QuantisationTheory.BVBFV.MasterEquation

/-!
# The condition on two vertices is needed in dimension three

On the three-torus the interaction `A⁰ B₀ A¹ + A⁰ B₀ B₁` satisfies the classical master equation
and is not unimodular.  For a propagator symmetric up to smooth forms its faces of three or more
vertices vanish, and in mirrored coordinates short loops contribute nothing.  Adding to such a
propagator the pull-back of a closed two-form along the first point keeps all this and changes the
second order of the Laplacian of the state by a number that is not zero.  So for one of the two
gauge fixings the modified quantum master equation fails: for `d = 3` the faces of two vertices
are a condition of their own if the interaction is not unimodular.

## Main results

* `QuantisationTheory.BVBFV.TwoVertexThree.sum_coeff_eq_zero_of_solves`: what a solution satisfies.
* `QuantisationTheory.BVBFV.TwoVertexThree.exists_not_solvesModifiedQME`: **the equation fails.**
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.TwoVertexThree

open _root_.BVBFV

variable {P : PolarisedManifold 2} [IsEmpty P.N]

/-- Without boundary the state vanishes on lists with a boundary variable. -/
theorem feynmanState_eq_zero_of_block (G : GaugeData 2 P.M P.N) (V : Interaction 2 P.M (Fin 2))
    (l : List (G.variables (Fin 2)).Point) (h : ∃ x ∈ l, ∃ b, CompositeIndex.block? x.1 = some b) :
    feynmanState V G P.orientation P.boundaryOrientation l = 0 := by
  obtain ⟨x, hx, b, hb⟩ := h
  obtain ⟨a, rfl⟩ := List.get_of_mem hx
  have hmem : a ∈ boundaryPositions G l :=
    List.mem_filter.2 ⟨List.mem_finRange a, by rw [hb]; rfl⟩
  have : Nonempty (Fin (boundaryCount G l)) := ⟨⟨0, List.length_pos_of_mem hmem⟩⟩
  refine PowerSeries.ext fun K => ?_
  rw [coeff_feynmanState, map_zero, Finset.sum_eq_zero fun τ _ => Finset.sum_eq_zero fun Q _ => ?_,
    smul_zero]
  have h0 : configurationIntegral P.orientation P.boundaryOrientation
      (graphIntegrand V G τ l Q) = 0 := by
    unfold configurationIntegral
    split_ifs
    exacts [finsum_of_isEmpty _, rfl]
  rw [graphWeight, h0, mul_zero, hbarMonomial, map_zero, zero_mul]

/-- **The second order of the Laplacian of a solution** at `z^{0,a}` and `z⁺_{0,b}`. -/
theorem sum_coeff_eq_zero_of_solves {gf : GaugeFixing P} (V : Interaction 2 P.M (Fin 2))
    (c : ResidualBases gf)
    (h : SolvesModifiedQME V c
      (feynmanState V c.gaugeData P.orientation P.boundaryOrientation)) (ra rb : c.gaugeData.Res) :
    ∑ i : Fin 2, ∑ r : c.gaugeData.Res, PowerSeries.coeff 2
      (feynmanState V c.gaugeData P.orientation P.boundaryOrientation
        (testList c.gaugeData i r ra rb)) = 0 := by
  set l := [residualPoint c.gaugeData (ι := Fin 2) true 0 ra,
    residualPoint c.gaugeData false 0 rb] with hl
  set F := feynmanState V c.gaugeData P.orientation P.boundaryOrientation
  have hdR : boundaryDeRhamOperator c.gaugeData F l = 0 := by
    simp [boundaryDeRhamOperator, hl, boundaryDeRhamAux, boundaryDifferential, residualPoint]
  have hval : ∀ (inA : Bool) (J : List (Fin 2)) (q : ℕ)
      (σ : (y : P.N) → TangentSpace (𝓡 2) y [⋀^Fin q]→L[ℝ] ℝ) rest,
      collapsedValue c.gaugeData P.boundaryOrientation inA J q σ F rest = 0 := by
    intro inA J q σ rest
    have h0 : Manifold.integral (𝓡 2) P.boundaryOrientation σ = 0 := by
      unfold Manifold.integral
      split_ifs
      exacts [finsum_of_isEmpty _, rfl]
    rw [collapsedValue]
    split_ifs
    · exact feynmanState_eq_zero_of_block _ V _ ⟨_, List.mem_cons_self, _, rfl⟩
    · rfl
    · exact finsum_of_isEmpty _
    · simp [h0, constantCoefficient, hbarMonomial]
  have hpert : perturbativeBoundaryOperator V c.gaugeData P.boundaryOrientation F l = 0 := by
    refine PowerSeries.ext fun K => ?_
    simp [perturbativeBoundaryOperator, collapseTerm, hval]
  have hunit : hbarMonomial 1 2 ≠ 0 := by
    rw [hbarMonomial, map_one, one_mul]
    exact (LaurentPolynomial.isUnit_T (R := ℂ) 2).ne_zero
  have h2 := congrArg (PowerSeries.coeff 2) (h l)
  rw [hdR, hpert, add_zero, add_zero, constantCoefficient, PowerSeries.coeff_C_mul, map_zero] at h2
  have h3 := (mul_eq_zero.1 h2).resolve_left hunit
  rw [residualLaplacian, map_sum] at h3
  have hk : ∀ r : c.gaugeData.Res,
      koszulSign StateRing 1 (1 + (2 : ℤ) * (1 - (c.gaugeData.deg r : ℤ))) = -1 := fun r => by
    rw [koszulSign, one_mul, Int.negOnePow_odd _ ⟨1 - (c.gaugeData.deg r : ℤ), by ring⟩]
    simp
  simp only [Nat.cast_ofNat, hk, map_sum, neg_one_mul, map_neg, Finset.sum_neg_distrib,
    neg_eq_zero] at h3
  exact h3

omit [IsEmpty P.N] in
/-- The second order of the state as a sum over the places of the leaves. -/
theorem coeff_two_feynmanState (G : GaugeData 2 P.M P.N) (i : Fin 2) (r ra rb : G.Res) :
    PowerSeries.coeff 2 (feynmanState (interaction P.M) G P.orientation P.boundaryOrientation
        (testList G i r ra rb)) =
      (Nat.factorial 2 : ℂ)⁻¹ • ∑ τ : Fin 2 → Bool,
        ∑ place ∈ Finset.univ.filter (IsValid τ i),
          graphWeight (interaction P.M) G P.orientation P.boundaryOrientation τ
            (testList G i r ra rb) (graphOf G τ r ra rb i place) := by
  rw [coeff_feynmanState]
  exact congrArg (_ • ·) (Finset.sum_congr rfl fun τ _ => sum_isGraph _)

omit [IsEmpty P.N] in
/-- **The sum is additive in the propagator.** -/
theorem sum_coeff_withEta_add {G : GaugeData 2 P.M P.N} (hincl : G.incl = P.incl)
    (hchi : ∀ r, Manifold.IsSmoothForm (𝓡∂ (2 + 1)) (G.chi r))
    (hdual : ∀ r, Manifold.IsSmoothForm (𝓡∂ (2 + 1)) (G.chiDual r))
    {e e' : P.PairForm 2} (he : IsSmoothOnTwoPoints P e) (he' : IsSmoothOnTwoPoints P e')
    (ra rb : G.Res) :
    ∑ i : Fin 2, ∑ r : G.Res, PowerSeries.coeff 2 (feynmanState (interaction P.M)
        (withEta G (e + e')) P.orientation P.boundaryOrientation
        (testList (withEta G (e + e')) i r ra rb)) =
      ∑ i : Fin 2, ∑ r : G.Res, PowerSeries.coeff 2 (feynmanState (interaction P.M)
          (withEta G e) P.orientation P.boundaryOrientation (testList (withEta G e) i r ra rb)) +
        ∑ i : Fin 2, ∑ r : G.Res, PowerSeries.coeff 2 (feynmanState (interaction P.M)
          (withEta G e') P.orientation P.boundaryOrientation
          (testList (withEta G e') i r ra rb)) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  refine (coeff_two_feynmanState (withEta G (e + e')) i r ra rb).trans (Eq.trans ?_ (congrArg₂
    (· + ·) (coeff_two_feynmanState (withEta G e) i r ra rb).symm
    (coeff_two_feynmanState (withEta G e') i r ra rb).symm))
  refine Eq.trans (congrArg (_ • ·) (Eq.trans (Finset.sum_congr rfl fun τ _ =>
    (Finset.sum_congr rfl fun place hp => graphWeight_withEta_add hincl hchi hdual he he'
      (Finset.mem_filter.1 hp).2).trans Finset.sum_add_distrib) Finset.sum_add_distrib))
    (smul_add _ _ _)

omit [IsEmpty P.N] in
/-- The contraction of a short loop at a vertex, with `A¹` left over. -/
theorem not_isUnimodular_interaction [Nonempty P.M] : ¬ (interaction P.M).IsUnimodular :=
    fun h => by
  classical
  obtain ⟨x⟩ := (inferInstance : Nonempty P.M)
  set w : List (Fin 2 ⊕ Fin 2) := [Sum.inl 1]
  set z : ℤ := ∑ i : Fin 2, ∑ t : Bool, ∑ a : Fin 3, ∑ b : Fin 3,
    ∑ σ : {p : Fin 3 // p ≠ a ∧ p ≠ b} → Fin w.length,
      if slotField t a = Sum.inl i ∧ slotField t b = Sum.inr i ∧ Function.Bijective σ ∧
          (∀ p, w.get (σ p) = slotField t p.1) then
        ((sortingSign (α := WithBot (WithBot (WithBot (Fin w.length))))
            (((0 : ℤ), WithBot.some (WithBot.some ⊥)) ::
              (List.finRange 3).map fun p => (fieldDegree 2 (slotField t p),
                if h : p ≠ a ∧ p ≠ b then WithBot.some (WithBot.some (WithBot.some (σ ⟨p, h⟩)))
                else if p = a then ⊥ else WithBot.some ⊥)) : ℤˣ) : ℤ)
      else 0 with hz
  have hne : z ≠ 0 := by
    rw [hz]
    decide +kernel
  have hone : ∀ t, wedgeValue [(interaction P.M).coeffAt t x]
      (![] : Fin 0 → EuclideanSpace ℝ (Fin (2 + 1))) = 1 := fun t => by
    exact (wedgeValue_cons_scalar (V := EuclideanSpace ℝ (Fin (2 + 1)))
      (constantForm (n := 2) 1 x) [] ![]).trans ((one_mul _).trans rfl)
  refine hne (Int.cast_eq_zero.1 ((Eq.trans ?_ (h w x 0 ![])) : (z : ℝ) = 0))
  simp only [Interaction.loopCoefficient, hz, Int.cast_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl
    fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun σ _ => ?_
  split_ifs with h1
  · rw [hone, mul_one]; rfl
  · exact Int.cast_zero

omit [IsEmpty P.N] in
/-- Symmetric propagators have no faces of three or more vertices for this interaction. -/
theorem fibresVanishBeyondTwo_interaction {gf : GaugeFixing P} (c : ResidualBases gf)
    (hsym : IsSymmetricUpToSmooth gf.propagator) :
    FibresVanishBeyondTwo (interaction P.M) c.gaugeData := fun j _ hx _ _ hQ _ v =>
  hiddenFaceIntegral_eq_zero_of_symmetric (c := fun _ => 1) (j := j + 1) even_two two_ne_zero rfl
    gf.isPropagator.1 hsym (fun _ _ => rfl) (Nat.le_add_left _ _) hQ hx v

/-- **For `d = 3` the condition on two vertices is needed** if the interaction is not unimodular:
an interaction with the master equation and both assumptions has a state for which the modified
master equation fails. -/
theorem exists_not_solvesModifiedQME :
    ∃ (P : PolarisedManifold 2) (gf : GaugeFixing P) (c : ResidualBases gf)
      (V : Interaction 2 P.M (Fin 2)), V.SatisfiesCME ∧ ¬ V.IsUnimodular ∧
        ShortLoopsContributeZero V c.gaugeData ∧ FibresVanishBeyondTwo V c.gaugeData ∧
        ¬ SolvesModifiedQME V c
          (feynmanState V c.gaugeData P.orientation P.boundaryOrientation) := by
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
  have : Nonempty torus.M := ⟨toTorus (Classical.arbitrary _)⟩
  have hsl := hG.shortLoopsContributeZero (interaction torus.M)
  by_cases hgf : SolvesModifiedQME (interaction torus.M) c
      (feynmanState (interaction torus.M) c.gaugeData torus.orientation torus.boundaryOrientation)
  swap
  · exact ⟨torus, gf, c, interaction torus.M, satisfiesCME_interaction,
      not_isUnimodular_interaction, hsl, fibresVanishBeyondTwo_interaction c hsym, hgf⟩
  refine ⟨torus, gf', c', interaction torus.M, satisfiesCME_interaction,
    not_isUnimodular_interaction, ?_, fibresVanishBeyondTwo_interaction c' hsym',
    fun hgf' => ?_⟩
  · rw [hc']
    exact hsl
  have h1 := sum_coeff_eq_zero_of_solves _ c hgf ⟨1, i⟩ rb
  have h2 := sum_coeff_eq_zero_of_solves _ c' hgf'
  rw [hc'] at h2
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

end QuantisationTheory.BVBFV.TwoVertexThree

end
