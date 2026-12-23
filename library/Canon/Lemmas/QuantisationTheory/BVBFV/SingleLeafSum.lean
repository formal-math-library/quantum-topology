/-
The master equation with a differential that takes a residual coordinate to several.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.SingleShiftedLeaf

/-!
# The master equation with the differential of the residual fields

A linear field on the residual coordinates may send one coordinate to several, whose forms add up
to the signed differential of its form.  Its derivation on the state gives the terms of the
differential at the leaves, so the master operator with this derivation added kills the state.

## Main results

* `QuantisationTheory.BVBFV.coeff_derivation_feynmanState_of_sum`
* `QuantisationTheory.BVBFV.coeff_masterOperator_add_derivation_eq_zero`
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type}

open Classical in
/-- **The derivation on the state**: the terms of the differential at the leaves. -/
theorem coeff_derivation_feynmanState_of_sum {V : Interaction n P.M ι} {G : GaugeData n P.M P.N}
    (hconv : FeynmanStateConverges V G P.orientation P.boundaryOrientation)
    (L : GradedMap (G.variables ι) (G.variables ι) (-1))
    (hL : ∀ (l : List (G.variables ι).Point) (a : Fin l.length),
      CarriesDifferentialSum a (L.apply (l.get a)))
    (K : ℕ) (l : List (G.variables ι).Point) :
    PowerSeries.coeff K (constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1 *
        derivation L (feynmanState V G P.orientation P.boundaryOrientation) l) =
      (K.factorial : ℂ)⁻¹ • ∑ τ : Fin K → V.Monomial,
        ∑ Γ ∈ Finset.univ.filter (IsGraph V G τ l),
          hbarMonomial ((-1) ^ (n + 1) * Complex.I * graphConstant Γ *
            ∑ i ∈ leafSlotSet Γ, configurationIntegral P.orientation P.boundaryOrientation
              (differentialTerm Γ i))
            (graphExponent Γ + 1) := by
  set zs := fun a : Fin l.length => L.apply (l.get a)
  set u := fun a : Fin l.length => hbarMonomial
    (((-1 * (G.variables ι).listDegree (l.take a.1)).negOnePow : ℤ) : ℂ) 0
  set S := fun a : Fin l.length => ((zs a).map fun z =>
    PowerSeries.coeff K (feynmanState V G P.orientation P.boundaryOrientation (l.set a.1 z))).sum
  set U : (τ : Fin K → V.Monomial) → (HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) →
      Fin l.length → LaurentPolynomial ℂ := fun τ Γ a =>
    if hb : CompositeIndex.block? (l.get a).1 = none then
      u a * ∑ j : Fin (zs a).length,
        graphWeight V G P.orientation P.boundaryOrientation τ (l.set a.1 ((zs a).get j))
          (graphTransport V
            (boundaryPositions_setPositions
              (((hL l a).2 hb).1 _ (List.get_mem (zs a) j)).block.1)
            (block_setPositions (((hL l a).2 hb).1 _ (List.get_mem (zs a) j)).block.1) τ Γ)
    else 0
  have hS : ∀ a, u a * S a = (K.factorial : ℂ)⁻¹ • ∑ τ : Fin K → V.Monomial,
      ∑ Γ ∈ Finset.univ.filter (IsGraph V G τ l), U τ Γ a := by
    intro a
    by_cases hb : CompositeIndex.block? (l.get a).1 = none
    · have hz := fun j : Fin (zs a).length => ((hL l a).2 hb).1 _ (List.get_mem (zs a) j)
      have hterm : ∀ j : Fin (zs a).length, PowerSeries.coeff K
          (feynmanState V G P.orientation P.boundaryOrientation (l.set a.1 ((zs a).get j))) =
          (K.factorial : ℂ)⁻¹ • ∑ τ : Fin K → V.Monomial,
            ∑ Γ ∈ Finset.univ.filter (IsGraph V G τ l),
              graphWeight V G P.orientation P.boundaryOrientation τ (l.set a.1 ((zs a).get j))
                (graphTransport V (boundaryPositions_setPositions (hz j).block.1)
                  (block_setPositions (hz j).block.1) τ Γ) := fun j => by
        rw [coeff_feynmanState]
        congr 1
        refine Finset.sum_congr rfl fun τ _ => (Finset.sum_equiv (graphTransport V
          (boundaryPositions_setPositions (hz j).block.1)
          (block_setPositions (hz j).block.1) τ)
          (fun Γ => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ((hz j).isGraph_iff Γ).symm) fun Γ _ => rfl).symm
      have hSa : S a = ∑ j : Fin (zs a).length, PowerSeries.coeff K
          (feynmanState V G P.orientation P.boundaryOrientation (l.set a.1 ((zs a).get j))) := by
        show ((zs a).map _).sum = _
        conv_lhs => rw [← List.ofFn_get (zs a)]
        rw [List.map_ofFn, List.sum_ofFn]
        rfl
      simp only [U, dif_pos hb, hSa, hterm, ← Finset.smul_sum, mul_smul_comm, ← Finset.mul_sum]
      refine congrArg ((K.factorial : ℂ)⁻¹ • ·) (congrArg (u a * ·) ?_)
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun τ _ => Finset.sum_comm
    · have hSa : S a = 0 := by
        show ((zs a).map _).sum = 0
        rw [show zs a = [] from (hL l a).1 hb]
        rfl
      rw [hSa, mul_zero]
      refine (smul_eq_zero.mpr (Or.inr ?_)).symm
      exact Finset.sum_eq_zero fun τ _ => Finset.sum_eq_zero fun Γ _ => by simp only [U, dif_neg hb]
  have hterm : ∀ (τ : Fin K → V.Monomial), ∀ Γ ∈ Finset.univ.filter (IsGraph V G τ l),
      hbarMonomial ((-1) ^ (n + 1) * Complex.I) 1 * ∑ a, U τ Γ a =
        hbarMonomial ((-1) ^ (n + 1) * Complex.I * graphConstant Γ *
          ∑ i ∈ leafSlotSet Γ, configurationIntegral P.orientation P.boundaryOrientation
            (differentialTerm Γ i)) (graphExponent Γ + 1) := fun τ Γ hΓ => by
    have hΓ' := (Finset.mem_filter.mp hΓ).2
    have key : ∀ i g a, (graphSlots V G τ l Γ).get i = Sum.inr g → Γ g = Sum.inr a →
        U τ Γ a = hbarMonomial (graphConstant Γ *
          configurationIntegral P.orientation P.boundaryOrientation (differentialTerm Γ i))
          (graphExponent Γ) := by
      intro i g a hi ha
      have hb := block_eq_none_of_isGraph hΓ' g a ha
      simp only [U, dif_pos hb]
      exact sum_graphWeight_set_shifted hconv hΓ' hi ha (hL l a)
        fun j => ((hL l a).2 hb).1 _ (List.get_mem (zs a) j)
    have key0 : ∀ a, CompositeIndex.block? (l.get a).1 ≠ none → U τ Γ a = 0 :=
      fun a ha => by simp only [U, dif_neg ha]
    rw [sum_leafSlotSet hΓ' _ (U τ Γ) key key0, ← hbarMonomial_sum, ← Finset.mul_sum,
      hbarMonomial_mul, ← mul_assoc, add_comm (1 : ℤ) (graphExponent Γ)]
  rw [coeff_constantCoefficient_mul, derivation, derivationAux_eq_sum, map_sum]
  simp only [List.nil_append, coeff_koszulSign_mul, map_list_sum, List.map_map, Function.comp_def]
  rw [Finset.sum_congr rfl fun a _ => hS a, ← Finset.smul_sum, Finset.sum_comm, mul_smul_comm,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  exact Finset.sum_congr rfl (hterm τ)

open Classical in
/-- **The master equation with the differential of the residual fields**: with `(-1)^d i ħ` times
the derivation by the differential added, the master operator kills the state. -/
theorem coeff_masterOperator_add_derivation_eq_zero [Fintype ι] [DecidableEq ι]
    {V : Interaction n P.M ι} {G : GaugeData n P.M P.N} (hG : IsStokesGaugeData P G)
    (hB : IsBoundaryAdapted P G) (hcme : V.SatisfiesCME) (hV : V.IsUnimodular)
    (hhidden : HiddenFacesVanish V G) (L : GradedMap (G.variables ι) (G.variables ι) (-1))
    (hL : ∀ (l : List (G.variables ι).Point) (a : Fin l.length),
      CarriesDifferentialSum a (L.apply (l.get a)))
    (K : ℕ) (l : List (G.variables ι).Point) :
    PowerSeries.coeff K (masterOperator V G P.boundaryOrientation
        (feynmanState V G P.orientation P.boundaryOrientation) l +
      constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1 *
        derivation L (feynmanState V G P.orientation P.boundaryOrientation) l) = 0 := by
  have hconv := hG.feynmanStateConverges V
  have hsplit : ∀ (τ : Fin K → V.Monomial), ∀ Γ ∈ Finset.univ.filter (IsGraph V G τ l),
      hbarMonomial ((-1) ^ (n + 1) * Complex.I * graphConstant Γ *
          ∑ i ∈ edgeSlotSet Γ, configurationIntegral P.orientation P.boundaryOrientation
            (differentialTerm Γ i)) (graphExponent Γ + 1) +
        hbarMonomial ((-1) ^ (n + 1) * Complex.I * graphConstant Γ *
          ∑ i ∈ boundarySlotSet Γ, configurationIntegral P.orientation P.boundaryOrientation
            (differentialTerm Γ i)) (graphExponent Γ + 1) +
        hbarMonomial ((-1) ^ (n + 1) * Complex.I * graphConstant Γ *
          ∑ i ∈ leafSlotSet Γ, configurationIntegral P.orientation P.boundaryOrientation
            (differentialTerm Γ i)) (graphExponent Γ + 1) =
      hbarMonomial ((-1) ^ (n + 1) * Complex.I * graphConstant Γ *
          ∑ T : BoundaryStratum K (boundaryCount G l), graphFaceValue Γ (Sum.inl T))
          (graphExponent Γ + 1) +
        hbarMonomial ((-1) ^ (n + 1) * Complex.I * graphConstant Γ *
          ∑ T : InteriorStratum K, graphFaceValue Γ (Sum.inr T))
          (graphExponent Γ + 1) := fun τ Γ hΓ => by
    have hΓ := (Finset.mem_filter.mp hΓ).2
    have hstokes :
        configurationIntegral P.orientation P.boundaryOrientation (differentialIntegrand Γ) =
          (∑ T : BoundaryStratum K (boundaryCount G l), graphFaceValue Γ (Sum.inl T)) +
            ∑ T : InteriorStratum K, graphFaceValue Γ (Sum.inr T) := by
      by_cases hdeg :
          slotDegreeSum Γ (graphSlots V G τ l Γ) + 1 = K * (n + 1) + boundaryCount G l * n
      · rw [configurationIntegral_differentialIntegrand_eq_sum_graphFaceValue hG hΓ hdeg,
          Fintype.sum_sum_type]
      · rw [differentialIntegrand_of_degree_ne hdeg,
          Finset.sum_eq_zero fun T _ => graphFaceValue_of_degree_ne hdeg _,
          Finset.sum_eq_zero fun T _ => graphFaceValue_of_degree_ne hdeg _, add_zero]
        simp [configurationIntegral, configurationIntegrand]
    rw [configurationIntegral_differentialIntegrand_eq_three hG hΓ] at hstokes
    simp only [hbarMonomial, ← add_mul, ← map_add, ← mul_add, hstokes]
  have hsum : PowerSeries.coeff K (constantCoefficient 1 2 *
          residualLaplacian G (feynmanState V G P.orientation P.boundaryOrientation) l) +
        PowerSeries.coeff K
          (boundaryDeRhamOperator G (feynmanState V G P.orientation P.boundaryOrientation) l) +
        PowerSeries.coeff K (constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1 *
          derivation L (feynmanState V G P.orientation P.boundaryOrientation) l) =
      boundaryFaceSum V K l + interiorFaceSum V K l := by
    rw [coeff_residualLaplacian_feynmanState hG.hasResidualKernel hconv,
      coeff_boundaryDeRhamOperator_feynmanState hG.isClopen_aPart.isClosed
        hG.isClopen_aPart.compl.isClosed hconv, coeff_derivation_feynmanState_of_sum hconv L hL,
      Finset.sum_eq_zero (f := fun r => hbarMonomial ((laplacianSign G r : ℤ) : ℂ) 2 *
        loopRemainder V l P.orientation P.boundaryOrientation K r) fun r _ => by
          rw [loopRemainder_eq_zero hV hG.deg_le hconv, mul_zero],
      add_zero, boundaryFaceSum, interiorFaceSum, ← smul_add, ← smul_add, ← smul_add]
    refine congrArg (fun t => ((K.factorial : ℂ)⁻¹ • t : LaurentPolynomial ℂ)) ?_
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl (hsplit τ)
  have hb := boundaryFaceSum_eq (V := V) hG hB K l
  have hi := interiorFaceSum_eq_zero hG hcme hhidden K l
  simp only [masterOperator, boundaryOperator, Pi.add_apply, map_add]
  rw [← add_assoc, add_right_comm, hsum, hb, hi, add_zero, neg_add_cancel]

end QuantisationTheory.BVBFV
