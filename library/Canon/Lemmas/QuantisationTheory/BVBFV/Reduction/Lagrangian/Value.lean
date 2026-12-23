/-
Differences of fibre integrals with the vertex variable set to one.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Lagrangian.Exact
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Lagrangian.ResidualProduct
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.StateSums

/-!
# Exact differences of pushforwards

Each approximation of the primitive is a product of functions of the residual fields alone with
finitely many residual derivatives and a substitution of the state, so its value at one is a
state.  At each weight and power of `ħ` the primitive is one of them, so its value at one is a
state of bounded order, of degree minus one, whose image under the operator of the master equation
is the difference of the values at one of the two series.

## Main definitions

* `QuantisationTheory.BVBFV.IsDerivativeCombination`: combinations of residual derivatives.

## Main results

* `QuantisationTheory.BVBFV.exists_valueAtOne_primitiveTerm`: approximations are states.
* `QuantisationTheory.BVBFV.exists_exact_sub_valueAtOne`: the exact difference.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff Classical Matrix
open Module BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

section Constants

variable {G : GradedSpace.{0}}

/-- **A product with a functional free of the vertex variable at one.** -/
theorem isValueAtOne_mul_const {E Φ : List G.Point → StateRing}
    {z : List G.Point → LaurentPolynomial ℂ}
    (hE : ∀ l, E l = PowerSeries.C (z l)) {f : List G.Point → LaurentSeries ℂ}
    (hf : IsValueAtOne Φ f) :
    IsValueAtOne (mul E Φ) (mul (fun l => laurentHom (z l)) f) := by
  intro l
  induction l generalizing E Φ z f with
  | nil =>
    intro e
    simp only [mul_nil, hE]
    exact coeff_finsum_C_mul (z []) (fun e => (hf [] e).1) (fun e => (hf [] e).2) e
  | cons x l ih =>
    intro e
    have h₁ := ih (E := insertion x E) (z := fun k => z (x :: k)) (fun k => hE _) hf e
    have h₂ := ih (E := twist (G.degree x.1) E) (Φ := insertion x Φ)
      (f := insertion x f)
      (z := fun k => ((G.degree x.1 * G.listDegree k).negOnePow : ℤ) • z k)
      (fun k => by rw [twist, hE, koszulSign, ← zsmul_eq_mul, map_zsmul])
      (fun k e => hf (x :: k) e) e
    rw [show (fun k => laurentHom (((G.degree x.1 * G.listDegree k).negOnePow : ℤ) • z k)) =
      twist (G.degree x.1) (fun k => laurentHom (z k)) from funext fun k => by
        rw [twist, map_zsmul, koszulSign, zsmul_eq_mul]] at h₂
    simp only [mul_cons, map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      HahnSeries.coeff_add]
    refine ⟨(h₁.1.union h₂.1).subset fun K hK => ?_, ?_⟩
    · by_contra hc
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hc
      exact hK (by rw [hc.1, hc.2, add_zero])
    · rw [finsum_add_distrib h₁.1 h₂.1, ← h₁.2, ← h₂.2]
      rfl

/-- A functional free of the vertex variable is its own value at one. -/
theorem isValueAtOne_const {E : List G.Point → StateRing} {z : List G.Point → LaurentPolynomial ℂ}
    (hE : ∀ l, E l = PowerSeries.C (z l)) :
    IsValueAtOne E fun l => laurentHom (z l) := fun l e => by
  refine ⟨(Set.finite_singleton 0).subset fun K hK => ?_, ?_⟩
  · by_contra hne
    exact hK (by rw [hE, PowerSeries.coeff_C, if_neg (show K ≠ 0 from hne)]; rfl)
  · rw [finsum_eq_single _ 0 fun K hK => by rw [hE, PowerSeries.coeff_C, if_neg hK]; rfl, hE,
      PowerSeries.coeff_zero_C]
    rfl

end Constants

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} [Fintype ι] {W W' : ResidualSpace P}

/-- An operation which is a combination, with coefficients free of the vertex variable, of
derivatives along residual coordinates. -/
def IsDerivativeCombination (Φ : (List (W.gaugeData.variables ι).Point → StateRing) →
    List (W.gaugeData.variables ι).Point → StateRing) : Prop :=
  ∃ as : List (LaurentPolynomial ℂ × List (W.gaugeData.variables ι).Point),
    (∀ a ∈ as, ∀ x ∈ a.2, CompositeIndex.block? x.1 = none) ∧
      ∀ G l, Φ G l = (as.map fun a => PowerSeries.C a.1 * G (a.2 ++ l)).sum

variable {Φ Ψ : (List (W.gaugeData.variables ι).Point → StateRing) →
    List (W.gaugeData.variables ι).Point → StateRing}

omit [Fintype ι] in
theorem isDerivativeCombination_id :
    IsDerivativeCombination (W := W) (ι := ι) fun G => G :=
  ⟨[(1, [])], by simp, fun G l => by simp⟩

omit [Fintype ι] in
theorem IsDerivativeCombination.add (hΦ : IsDerivativeCombination Φ)
    (hΨ : IsDerivativeCombination Ψ) : IsDerivativeCombination fun G => Φ G + Ψ G := by
  obtain ⟨as, has, hΦ⟩ := hΦ
  obtain ⟨bs, hbs, hΨ⟩ := hΨ
  exact ⟨as ++ bs, fun a ha => (List.mem_append.1 ha).elim (has a) (hbs a), fun G l => by
    simp [hΦ, hΨ]⟩

omit [Fintype ι] in
theorem isDerivativeCombination_sum {α : Type*} (s : Finset α)
    {Φ : α → (List (W.gaugeData.variables ι).Point → StateRing) →
      List (W.gaugeData.variables ι).Point → StateRing}
    (h : ∀ a ∈ s, IsDerivativeCombination (Φ a)) :
    IsDerivativeCombination fun G => ∑ a ∈ s, Φ a G := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨[], by simp, fun G l => by simp⟩
  | cons a s ha ih =>
    simp only [Finset.sum_cons]
    exact (h a (Finset.mem_cons_self _ _)).add (ih fun b hb => h b (Finset.mem_cons_of_mem hb))

omit [Fintype ι] in
theorem IsDerivativeCombination.smul (hΦ : IsDerivativeCombination Φ) (z : LaurentPolynomial ℂ) :
    IsDerivativeCombination fun G => (PowerSeries.C z : StateRing) • Φ G := by
  obtain ⟨as, has, hΦ⟩ := hΦ
  refine ⟨as.map fun a => (z * a.1, a.2), fun a ha => ?_, fun G l => ?_⟩
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
    exact has b hb
  · simp [hΦ, ← List.sum_map_mul_left, Function.comp_def, map_mul, mul_assoc]

/-- A second derivative after a combination of derivatives is one. -/
theorem IsDerivativeCombination.secondOrder (hΦ : IsDerivativeCombination Φ)
    (c : Matrix (Bool × ι × W.Res) (Bool × ι × W.Res) ℝ) :
    IsDerivativeCombination fun G => QuantisationTheory.BVBFV.secondOrder c (Φ G) := by
  obtain ⟨as, has, hΦ⟩ := hΦ
  refine ⟨(Finset.univ : Finset (Bool × ι × W.Res)).toList.flatMap fun y =>
      (Finset.univ : Finset (Bool × ι × W.Res)).toList.flatMap fun z => as.map fun a =>
        (LaurentPolynomial.C (c y z : ℂ) * a.1, a.2 ++ [coordinatePoint W y, coordinatePoint W z]),
    fun a ha => ?_, fun G l => ?_⟩
  · simp only [List.mem_flatMap, List.mem_map] at ha
    obtain ⟨y, -, z, -, b, hb, rfl⟩ := ha
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact has b hb x hx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> rfl
  · simp only [QuantisationTheory.BVBFV.secondOrder, hΦ, List.flatMap_def, List.map_flatten,
      List.sum_flatten, List.map_map, Function.comp_def, Finset.sum_map_toList, Algebra.smul_def,
      ← List.sum_map_mul_left]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ =>
      congrArg List.sum (List.map_congr_left fun a _ => ?_)
    rw [map_mul, mul_assoc, List.append_assoc, IsScalarTower.algebraMap_apply ℝ ℂ StateRing,
      PowerSeries.algebraMap_apply]
    rfl

/-- So is a contraction after one. -/
theorem IsDerivativeCombination.scaledContraction (hΦ : IsDerivativeCombination Φ)
    (c : Matrix (Bool × ι × W.Res) (Bool × ι × W.Res) ℝ) :
    IsDerivativeCombination fun G => QuantisationTheory.BVBFV.scaledContraction c (Φ G) :=
  (hΦ.secondOrder c).smul (hbarMonomial (Complex.I / 2) 1)

variable {c₀ c₁ : Matrix (Bool × ι × W.Res) (Bool × ι × W.Res) ℝ}

/-- The means of contractions are such combinations. -/
theorem isDerivativeCombination_contractionMean (N : ℕ) :
    IsDerivativeCombination fun G : List (W.gaugeData.variables ι).Point → StateRing =>
      contractionMean c₁ c₀ N G := by
  have hit : ∀ j, IsDerivativeCombination fun G :
      List (W.gaugeData.variables ι).Point → StateRing =>
      (QuantisationTheory.BVBFV.scaledContraction c₀)^[j] G := by
    intro j
    induction j with
    | zero => exact isDerivativeCombination_id
    | succ j ih =>
      simp only [Function.iterate_succ_apply']
      exact ih.scaledContraction c₀
  have hsum : ∀ j, IsDerivativeCombination fun G :
      List (W.gaugeData.variables ι).Point → StateRing =>
      contractionSum c₁ c₀ j G := by
    intro j
    induction j with
    | zero => exact isDerivativeCombination_id
    | succ j ih =>
      simp only [contractionSum_succ]
      exact (ih.scaledContraction c₁).add (hit (j + 1))
  refine isDerivativeCombination_sum _ fun j _ => ?_
  simp only [algebraMap_eq_constantCoefficient, constantCoefficient]
  exact (hsum j).smul _

variable [hd : DecidableEq ι] {V : Interaction n P.M ι} {M : Bool → W'.Res → W.Res → ℝ}

omit [Fintype ι] in
/-- Plus and minus the exponential of the residual action are free of the vertex variable. -/
theorem exists_exp_residualAction_eq_C (W : ResidualSpace P) :
    (∃ z : List (W.gaugeData.variables ι).Point → LaurentPolynomial ℂ,
      ∀ l, exp W.residualAction l = PowerSeries.C (z l)) ∧
    ∃ z : List (W.gaugeData.variables ι).Point → LaurentPolynomial ℂ,
      ∀ l, exp (-W.residualAction) l = PowerSeries.C (z l) := by
  have h : ∀ l : List (W.gaugeData.variables ι).Point,
      W.residualAction l ∈ (PowerSeries.C (R := LaurentPolynomial ℂ)).range := fun l => by
    by_cases hl : l.length = 2
    swap
    · rw [residualAction_eq_zero W l hl]
      exact Subring.zero_mem _
    obtain ⟨⟨x | a, u⟩, ⟨y | b, v⟩, rfl⟩ := List.length_eq_two.1 hl
    · exact ⟨_, rfl⟩
    all_goals exact Subring.zero_mem _
  have h₁ := exp_mem_range h
  have h₂ := exp_mem_range fun l => Subring.neg_mem _ (h l)
  choose z₁ hz₁ using h₁
  choose z₂ hz₂ using h₂
  exact ⟨⟨z₁, fun l => (hz₁ l).symm⟩, z₂, fun l => (hz₂ l).symm⟩

omit [Fintype ι] hd in
/-- The value at one of such an exponential is formal, of degree zero and sees no composite
field. -/
theorem laurentHom_residualOnly {E : List (W.gaugeData.variables ι).Point → StateRing}
    (hEm : E ∈ formalFunctionals (W.gaugeData.variables ι) StateRing)
    (hE : IsResidualOnly W.gaugeData E) (hd : HasDegree 0 E)
    {z : List (W.gaugeData.variables ι).Point → LaurentPolynomial ℂ}
    (hz : ∀ l, E l = PowerSeries.C (z l)) :
    (fun l => laurentHom (z l)) ∈
        formalFunctionals (W.gaugeData.variables ι) (LaurentSeries ℂ) ∧
      (∀ l, (∃ x ∈ l, CompositeIndex.block? x.1 ≠ none) → laurentHom (z l) = 0) ∧
      HasDegree 0 fun l => laurentHom (z l) := by
  have h0 : ∀ l, E l = 0 → laurentHom (z l) = 0 := fun l h => by
    rw [hz] at h
    rw [PowerSeries.C_injective (h.trans (map_zero _).symm), map_zero]
  exact ⟨valueAtOne_mem (G := W.gaugeData) hEm (isValueAtOne_const hz),
    fun l hl => h0 l (hE l hl), fun l hl => h0 l (hd l hl)⟩

/-- **The value at one of an approximation of the primitive is a state.** -/
theorem exists_valueAtOne_primitiveTerm (h3 : ∀ t, 3 ≤ V.arity t)
    (hW : ∀ f, IsValueAtOne (W.state V) f →
      f ∈ stateSpace ι P.aPart W.Res W.deg P.boundaryOrientation)
    (c₁ c₀ : Matrix (Bool × ι × W.Res) (Bool × ι × W.Res) ℝ) (N : ℕ) :
    ∃ f ∈ stateSpace ι P.aPart W'.Res W'.deg P.boundaryOrientation,
      IsValueAtOne (primitiveTerm W W' M c₁ c₀
      (feynmanState V W.gaugeData P.orientation P.boundaryOrientation) N) f := by
  obtain ⟨-, zm, hzm⟩ := exists_exp_residualAction_eq_C (ι := ι) W
  obtain ⟨⟨z', hz'⟩, -⟩ := exists_exp_residualAction_eq_C (ι := ι) W'
  obtain ⟨fW, hfW⟩ := exists_isValueAtOne (hasWeightBound_state V h3 W)
  set F := feynmanState V W.gaugeData P.orientation P.boundaryOrientation
  have hneg : HasDegree 0 (-W.residualAction : List (W.gaugeData.variables ι).Point → StateRing) :=
    fun l hl => by rw [Pi.neg_apply, hasDegree_residualAction W l hl, neg_zero]
  obtain ⟨hm₁, hr₁, hd₁⟩ := laurentHom_residualOnly
    (exp_mem (Submodule.neg_mem _ (residualAction_mem W)))
    (exp_eq_zero_of_marked fun l hl => by
      rw [Pi.neg_apply, isResidualOnly_residualAction W l hl, neg_zero]) hneg.exp hzm
  have hF : IsValueAtOne F (mul (fun l => laurentHom (zm l)) fW) := by
    have h := isValueAtOne_mul_const hzm hfW
    rwa [ResidualSpace.state, ← mul_assoc', ← exp_add (twist_eq_self_of_hasDegree hneg)
      (twist_residualAction W), neg_add_cancel, exp_zero', one_mul'] at h
  have hFs := mul_residualOnly_mem_stateSpace hm₁ hr₁ hd₁ (hW fW hfW)
  set fF := mul (fun l => laurentHom (zm l)) fW
  obtain ⟨as, has, hΦ⟩ := ((isDerivativeCombination_contractionMean (c₁ := c₁) (c₀ := c₀)
    (N + 1)).secondOrder (c₀ * pairingMatrix (ι := ι) n W.deg * (c₁ - c₀)))
  set S := substitutionMap (componentMatrix ι M)
  let g : List (W'.gaugeData.variables ι).Point → LaurentSeries ℂ :=
    (as.map fun a => laurentHom a.1 • comap S fun k => fF (a.2 ++ k)).sum
  have hgs : g ∈ stateSpace ι P.aPart W'.Res W'.deg P.boundaryOrientation :=
      list_sum_mem fun x hx => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    exact Submodule.smul_mem _ _ (comap_prefix_mem_stateSpace _ hFs (has a ha))
  have hg : IsValueAtOne (comap S (secondOrder (c₀ * pairingMatrix (ι := ι) n W.deg * (c₁ - c₀))
      (contractionMean c₁ c₀ (N + 1) F))) g := by
    intro l e
    have hl : comap S (secondOrder (c₀ * pairingMatrix (ι := ι) n W.deg * (c₁ - c₀))
        (contractionMean c₁ c₀ (N + 1) F)) l =
          (as.map fun a => PowerSeries.C a.1 * comap S (fun k => F (a.2 ++ k)) l).sum := by
      rw [show secondOrder (c₀ * pairingMatrix (ι := ι) n W.deg * (c₁ - c₀))
          (contractionMean c₁ c₀ (N + 1) F) = fun k =>
            (as.map fun a => PowerSeries.C a.1 * F (a.2 ++ k)).sum from funext (hΦ F),
        Restriction.comap_list_sum]
      exact congrArg List.sum (List.map_congr_left fun a _ =>
        congrFun (comap_smul S (PowerSeries.C a.1) fun k => F (a.2 ++ k)) l)
    have hc : ∀ a ∈ as, ∀ e₂, {K : ℕ | (PowerSeries.coeff K
        (comap S (fun k => F (a.2 ++ k)) l)).coeff e₂ ≠ 0}.Finite ∧
        (comap S (fun k => fF (a.2 ++ k)) l).coeff e₂ =
          ∑ᶠ K : ℕ, (PowerSeries.coeff K (comap S (fun k => F (a.2 ++ k)) l)).coeff e₂ :=
      fun a _ e₂ => coeff_finsum_list_sum _ (fun k _ e₃ => hF (a.2 ++ k) e₃) e₂
    rw [hl, show g l = (as.map fun a => laurentHom a.1 * comap S (fun k => fF (a.2 ++ k)) l).sum
      from list_sum_map_apply as _ l]
    exact coeff_finsum_list_sum as (fun a ha e₁ => coeff_finsum_C_mul a.1
      (fun e₂ => (hc a ha e₂).1) (fun e₂ => (hc a ha e₂).2) e₁) e
  obtain ⟨hm₂, hr₂, hd₂⟩ := laurentHom_residualOnly (exp_mem (residualAction_mem W'))
    (isResidualOnly_exp_residualAction W') (hasDegree_exp_residualAction W') hz'
  refine ⟨laurentHom (LaurentPolynomial.C ((2⁻¹ : ℝ) : ℂ)) •
      mul (fun l => laurentHom (z' l)) g,
    Submodule.smul_mem _ _ (mul_residualOnly_mem_stateSpace hm₂ hr₂ hd₂ hgs), fun l e => ?_⟩
  have hmul := isValueAtOne_mul_const hz' hg l
  rw [primitiveTerm, Pi.smul_apply, smul_eq_mul, IsScalarTower.algebraMap_apply ℝ ℂ StateRing,
    PowerSeries.algebraMap_apply]
  exact coeff_finsum_C_mul _ (fun e => (hmul e).1) (fun e => (hmul e).2) e

/-- **The values at one of two such series differ by the image of a state of bounded order and
degree minus one.** -/
theorem exists_exact_sub_valueAtOne (hn : n ≠ 0) (h3 : ∀ t, 3 ≤ V.arity t)
    (hwords : HasBoundedWords V { W'.gaugeData with eta := W.propagator })
    (hcme : V.SatisfiesCME) (hV : V.IsUnimodular) (hhidden : HiddenFacesVanish V W.gaugeData)
    (hW : ∀ f, IsValueAtOne (W.state V) f →
      f ∈ stateSpace ι P.aPart W.Res W.deg P.boundaryOrientation)
    (hM : IsResidualReduction W W' M)
    (hc₀ : IsHomotopyTensor W W' M c₀) (hc₁ : IsHomotopyTensor W W' M c₁)
    {Ψ₀ Ψ₁ : List (W'.gaugeData.variables ι).Point → StateRing}
    (he₀ : ∀ l K, ∀ᶠ N in Filter.atTop, PowerSeries.coeff K (Ψ₀ l) = PowerSeries.coeff K
      (mul (exp W'.residualAction) (comap (substitutionMap (componentMatrix ι M))
        (contractionExp c₀ N
          (feynmanState V W.gaugeData P.orientation P.boundaryOrientation))) l))
    (he₁ : ∀ l K, ∀ᶠ N in Filter.atTop, PowerSeries.coeff K (Ψ₁ l) = PowerSeries.coeff K
      (mul (exp W'.residualAction) (comap (substitutionMap (componentMatrix ι M))
        (contractionExp c₁ N
          (feynmanState V W.gaugeData P.orientation P.boundaryOrientation))) l))
    {f₀ f₁ : List (W'.gaugeData.variables ι).Point → LaurentSeries ℂ}
    (hf₀ : IsValueAtOne Ψ₀ f₀) (hf₁ : IsValueAtOne Ψ₁ f₁) :
    ∃ ξ ∈ boundedOrderStates ι W'.Res P.aPart W'.deg P.boundaryOrientation, HasDegree (-1) ξ ∧
      IsFormalImage (masterOperator V { W'.gaugeData with eta := W.propagator }
        P.boundaryOrientation) ξ (f₁ - f₀) := by
  obtain ⟨Ξ, hagree, hmem, hdeg, hwt, heq⟩ :=
    exists_primitive_sub_contractionExp hn hcme hV hhidden hM hc₀ hc₁ he₀ he₁
  have hw := hwt h3
  obtain ⟨f, hf⟩ := exists_isValueAtOne hw
  have hweight : ∀ l : List (W'.gaugeData.variables ι).Point,
      listWeight l = ((l.map variableWeight).sum : ℕ) := fun l => by
    simp only [listWeight, Nat.cast_list_sum, List.map_map]
    exact congrArg List.sum (List.map_congr_left fun x _ => by
      obtain ⟨_ | c, v⟩ := x <;> rfl)
  refine ⟨f, mem_boundedOrderStates_of_locally (c := -3) (fun l e hle => ?_) fun w e => ?_,
    fun l hl => ?_,
    isFormalImage_masterOperator_of_eq (G := { W'.gaugeData with eta := W.propagator })
      P.boundaryOrientation hn P.isClopen_aPart h3 hwords hmem hw hf (fun l e => ?_) heq⟩
  · rw [(hf l e).2]
    refine finsum_eq_zero_of_forall_eq_zero fun K => ?_
    by_contra hne
    have := hw l K e hne
    rw [hweight] at hle
    omega
  · obtain ⟨N, hN⟩ := (hagree (2 * e + w + 3).toNat w.toNat).exists
    obtain ⟨g, hgs, hg⟩ := exists_valueAtOne_primitiveTerm (W' := W') (M := M) h3 hW c₁ c₀ N
    refine ⟨g, hgs, fun l hl => ?_⟩
    rw [(hf l e).2, (hg l e).2]
    rw [hweight] at hl
    refine finsum_congr fun K => ?_
    by_cases hK : (K : ℤ) ≤ 2 * e + w + 3
    · exact congrArg (fun p : LaurentPolynomial ℂ => p.coeff e)
        (hN l (by omega) K (by omega))
    · have hz : ∀ {Φ : List (W'.gaugeData.variables ι).Point → StateRing},
          HasWeightBound variableWeight 3 Φ → (PowerSeries.coeff K (Φ l)).coeff e = 0 := by
        intro Φ hΦ
        by_contra hne
        have := hΦ l K e hne
        omega
      rw [hz hw, hz (hasWeightBound_primitiveTerm (fun l =>
        (hasWeightBound_feynmanState P.orientation P.boundaryOrientation h3 l).mono (by omega))
        c₁ c₀ N)]
  · ext e
    rw [(hf l e).2, HahnSeries.coeff_zero, hdeg l hl]
    simp
  · simp only [Pi.sub_apply, map_sub, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
      HahnSeries.coeff_sub, (hf₀ l e).2, (hf₁ l e).2]
    refine ⟨((hf₁ l e).1.union (hf₀ l e).1).subset fun K hK => ?_,
      (finsum_sub_distrib (hf₁ l e).1 (hf₀ l e).1).symm⟩
    by_contra hc
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hc
    exact hK (by rw [hc.1, hc.2, sub_zero])

end QuantisationTheory.BVBFV
