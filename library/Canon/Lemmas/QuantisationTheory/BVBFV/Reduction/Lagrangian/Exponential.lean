/-
Fibre integrals of the Feynman series as exponentials of contractions.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ConstantCoefficient
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.StateBound
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.WickSeries

/-!
# Fibre integrals as exponentials of contractions

A fibre integral of the state along a reduction is, coefficient by coefficient, the exponential
of the smaller residual action times the restriction of the exponential of the contraction with a
homotopy tensor applied to the Feynman series: its quadratic form on the lines is that of the
residual action, and a Wick contraction on the lines is a second derivative along residual
coordinates.

## Main results

* `QuantisationTheory.BVBFV.seriesContraction_mul_comap`: one contraction.
* `QuantisationTheory.BVBFV.exists_homotopyTensor_eventually`: the formula for a fibre integral.
-/

open scoped Manifold ContDiff Classical Matrix
open Module BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

/-- The coefficient `(i/ħ) t` determines `t`. -/
theorem actionCoeff_injective : Function.Injective actionCoeff := by
  intro t u h
  rw [actionCoeff_apply, actionCoeff_apply] at h
  have h' := congrArg (fun x : StateRing => (PowerSeries.coeff 0 x).coeff (-1)) h
  simp only [constantCoefficient, hbarMonomial, ← LaurentPolynomial.single_eq_C_mul_T,
    PowerSeries.coeff_zero_C, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at h'
  exact_mod_cast mul_left_cancel₀ Complex.I_ne_zero h'

/-- The coefficient of a Wick contraction is a power of that of one contraction. -/
theorem wickCoefficient_eq (j : ℕ) :
    wickCoefficient j =
      algebraMap ℝ StateRing ((j.factorial : ℝ)⁻¹) *
        constantCoefficient (Complex.I / 2) 1 ^ j := by
  have hp : ∀ j : ℕ, constantCoefficient (Complex.I / 2) 1 ^ j =
      constantCoefficient ((Complex.I / 2) ^ j) j := by
    intro j
    induction j with
    | zero => simp [constantCoefficient_one_zero]
    | succ j ih => rw [pow_succ, ih, constantCoefficient_mul, pow_succ, Nat.cast_succ]
  rw [hp, algebraMap_eq_constantCoefficient, constantCoefficient_mul, zero_add, wickCoefficient]
  refine congrArg (constantCoefficient · _) ?_
  push_cast
  ring

/-- On parameters a functional of the parameters alone is that functional. -/
theorem comap_forgetLines_map_parameter {m : ℕ} (de : Fin m → ℤ) (G : GradedSpace.{0})
    (F : List G.Point → StateRing) (l : List G.Point) :
    comap (forgetLines de G) F (l.map (parameter de G)) = F l := by
  induction l generalizing F with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons, comap_cons]
    show List.sum [comap _ (insertion ⟨x.1, x.2⟩ F) _] = _
    rw [List.sum_singleton, ih]
    rfl

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} [Fintype ι] {W W' : ResidualSpace P}
  {M : Bool → W'.Res → W.Res → ℝ} {m : ℕ} {de : Fin m → ℤ}
  {e : Fin m → Bool × ι × W.Res → ℝ} {q : Matrix (Fin m) (Fin m) ℝ}
  {X : List (W.gaugeData.variables ι).Point → StateRing}

/-- Iterated contractions are powers of the coefficient times iterated second derivatives. -/
theorem iterate_scaledContraction_eq (c : Matrix (Bool × ι × W.Res) (Bool × ι × W.Res) ℝ)
    (j : ℕ) : (scaledContraction c)^[j] X =
      constantCoefficient (Complex.I / 2) 1 ^ j • (secondOrder c)^[j] X := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, scaledContraction_smul, scaledContraction, smul_smul,
      ← pow_succ, ← Function.iterate_succ_apply' (secondOrder c)]

/-- **A contraction on the lines is a second derivative along residual coordinates.** -/
theorem seriesContraction_mul_comap (he : ∀ r y, coordinateDegree W.deg y ≠ de r → e r y = 0)
    {E : List (W'.gaugeData.variables ι).Point → StateRing} (hE : ∀ b, twist b E = E)
    (hX : X ∈ formalFunctionals (W.gaugeData.variables ι) StateRing) :
    seriesContraction de q _ (mul (comap (forgetLines de _) E)
        (comap (fibreMap n P.aPart W.deg W'.deg de e (componentMatrix ι M)) X)) =
      mul (comap (forgetLines de _) E)
        (comap (fibreMap n P.aPart W.deg W'.deg de e (componentMatrix ι M))
          (secondOrder (contractionTensor e q) X)) := by
  set φ := forgetLines de (W'.gaugeData.variables ι)
  set L := fibreMap n P.aPart W.deg W'.deg de e (componentMatrix ι M)
  have hline : ∀ (G : List (W.gaugeData.variables ι).Point → StateRing),
      G ∈ formalFunctionals (W.gaugeData.variables ι) StateRing → ∀ r k,
      comap L G (unitLine de _ r :: k) = comap L (vectorInsertion (e r) G) k := by
    intro G hG r k
    rw [← sum_comap_insertion L hG (he r) k, comap_cons]
    simp only [GradedMap.apply, L, fibreMap, List.map_map, Function.comp_def]
    rfl
  have hpair : ∀ r s, (fun k => comap L X (unitLines de _ [r, s] ++ k)) =
      comap L (vectorInsertion (e s) (vectorInsertion (e r) X)) := fun r s => funext fun k =>
    (hline X hX r _).trans (hline _ (vectorInsertion_mem _ hX) s k)
  have hsum : comap L (secondOrder (contractionTensor e q) X) =
      ∑ r, ∑ s, algebraMap ℝ StateRing (q⁻¹ r s) •
        comap L (vectorInsertion (e s) (vectorInsertion (e r) X)) := by
    rw [show secondOrder (contractionTensor e q) X = ∑ r, ∑ s, algebraMap ℝ StateRing (q⁻¹ r s) •
        vectorInsertion (e s) (vectorInsertion (e r) X) from funext fun k => ?_]
    · simp only [comap_finset_sum, comap_smul]
    simp only [secondOrder, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      vectorInsertion_vectorInsertion, ← Algebra.smul_def, Finset.smul_sum, smul_smul,
      contractionTensor_apply, Finset.sum_smul]
    rw [Finset.sum_congr rfl fun y _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_congr rfl fun y _ => Finset.sum_comm, Finset.sum_comm]
  funext l
  rw [hsum]
  simp only [mul_finset_sum', BVBFV.mul_smul', Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    seriesContraction]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  rw [← Algebra.smul_def, ← hpair]
  refine congrArg (q⁻¹ r s • ·) ?_
  show mul (comap φ E) (comap L X) (unitLines de _ [r, s] ++ l) = _
  rw [mul_comap_forgetLines_unitLines, hE]

/-- **A truncated average is the exponential of the contraction.** -/
theorem truncatedExpectation_mul_comap (he : ∀ r y, coordinateDegree W.deg y ≠ de r → e r y = 0)
    {E : List (W'.gaugeData.variables ι).Point → StateRing} (hE : ∀ b, twist b E = E)
    (hX : X ∈ formalFunctionals (W.gaugeData.variables ι) StateRing) (N : ℕ) :
    truncatedExpectation de q _ N (mul (comap (forgetLines de _) E)
        (comap (fibreMap n P.aPart W.deg W'.deg de e (componentMatrix ι M)) X)) =
      mul E (comap (substitutionMap (componentMatrix ι M))
        (contractionExp (contractionTensor e q) N X)) := by
  set L := fibreMap n P.aPart W.deg W'.deg de e (componentMatrix ι M)
  set c := contractionTensor e q
  have hmem : ∀ j, (secondOrder c)^[j] X ∈
      formalFunctionals (W.gaugeData.variables ι) StateRing := by
    intro j
    induction j with
    | zero => exact hX
    | succ j ih => rw [Function.iterate_succ_apply']; exact secondOrder_mem ih
  have hit : ∀ j, (seriesContraction de q _)^[j] (mul (comap (forgetLines de _) E) (comap L X)) =
      mul (comap (forgetLines de _) E) (comap L ((secondOrder c)^[j] X)) := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih, seriesContraction_mul_comap he hE (hmem j),
        ← Function.iterate_succ_apply' (secondOrder c)]
  funext l
  simp only [truncatedExpectation, hit, contractionExp, comap_finset_sum, comap_smul,
    iterate_scaledContraction_eq, mul_finset_sum', BVBFV.mul_smul', Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [wickCoefficient_eq, mul_assoc, mul_comp_map (parameter de _) fun _ => rfl]
  refine congrArg (_ * ·) (congrArg (_ * ·) (congrArg₂ (fun f g => mul f g l) (funext fun k => ?_)
    (funext fun k => comap_map_parameter de e _ _ k)))
  exact comap_forgetLines_map_parameter de _ E k

/-- The reduced coordinates and the lines are not coupled by the residual action. -/
theorem actionValue_image_eq_zero (hM : IsResidualReduction W W' M)
    (he : ∀ r y, coordinateDegree W.deg y ≠ de r → e r y = 0)
    (horth : ∀ r x, coordinatePairing n W.deg (e r) (componentMatrix ι M x) = 0)
    (r : Fin m) (x : Bool × ι × W'.Res) :
    actionValue W (componentMatrix ι M x) (e r) = 0 ∧
      actionValue W (e r) (componentMatrix ι M x) = 0 := by
  have h1 : actionValue W (componentMatrix ι M x) (e r) = 0 := by
    set Mm := reductionMatrix W W' ι M
    set A := actionMatrix W ι
    set Q := pairingMatrix (ι := ι) n W.deg
    let E : Matrix (Fin m) (Bool × ι × W.Res) ℝ := Matrix.of e
    have hMPE : Mm * (Q * Eᵀ) = 0 := by
      ext y s
      have h : (Mm * (Q * Eᵀ)) y s =
          coordinatePairing n W.deg (componentMatrix ι M y) (e s) := by
        rw [← pairingMatrix_apply_pairing, ← Matrix.mul_assoc]
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Mm, E, Q,
          reductionMatrix, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      rw [h, coordinatePairing_comm, horth, Matrix.zero_apply]
    have h : Mm * A * Eᵀ = 0 := by
      rw [show Mm * A * Eᵀ = Mm * (A * Q) * (Q * Eᵀ) by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc Q Q, pairingMatrix_mul_self, Matrix.one_mul],
        reductionMatrix_mul_action hM, Matrix.mul_assoc (actionMatrix W' ι * _), hMPE,
        Matrix.mul_zero]
    refine Eq.trans ?_ (congrFun (congrFun h x) r)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Mm, A, E,
      reductionMatrix, actionMatrix, actionValue, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  refine ⟨h1, ?_⟩
  rw [actionValue_symm W (e r) (componentMatrix ι M x) (he r)
    (fun y hy => reductionMatrix_eq_zero hM hy), h1, mul_zero]

variable [hd : DecidableEq ι]

/-- The exponent of a fibre integral is the residual action on its lines, if the remaining factor
is one at order zero on residual variables. -/
theorem actionValue_eq_exponent_of_factor
    {g : List ((W'.gaugeData.variables ι).prod (lineSpace de)).Point → StateRing}
    (he : ∀ r y, coordinateDegree W.deg y ≠ de r → e r y = 0)
    (hq : ∀ r s, de r + de s ≠ 0 → q r s = 0)
    (hg₂ : ∀ r s, PowerSeries.coeff 0 (g [⟨Sum.inr r, (1 : ℝ)⟩, ⟨Sum.inr s, (1 : ℝ)⟩]) = 0)
    (hX : ∀ res : List (W.gaugeData.variables ι).Point,
      (∀ x ∈ res, CompositeIndex.block? x.1 = none) →
        PowerSeries.coeff 0 (X res) = if res = [] then 1 else 0)
    (hFg : comap (fibreMap n P.aPart W.deg W'.deg de e (componentMatrix ι M))
      (mul (exp W.residualAction) X) = mul (exp (seriesQuadratic de q _)) g) (r s : Fin m) :
    actionValue W (e r) (e s) = q r s := by
  obtain rfl : hd = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  set L := fibreMap n P.aPart W.deg W'.deg de e (componentMatrix ι M)
  have hL : comap L W.residualAction [unitLine de _ r, unitLine de _ s] =
      actionCoeff ((1 : ℝ) * 1 * actionValue W (e r) (e s)) := by
    rw [comap_pair]
    simp only [L, GradedMap.apply, fibreMap, List.map_map, Function.comp_def,
      Finset.sum_map_toList]
    exact sum_residualAction (e r) (e s) (he r) (he s) 1 1
  have hd' := difference_eq_zero_of_factor he hq hg₂ hX hFg r s
  rw [Pi.add_apply, hL, show (-seriesQuadratic de q (W'.gaugeData.variables ι))
    [unitLine de _ r, unitLine de _ s] = -actionCoeff ((1 : ℝ) * 1 * q r s) from
    congrArg Neg.neg (actionCoeff_apply _).symm, neg_add_eq_zero] at hd'
  simpa using (actionCoeff_injective hd').symm

/-- The exponent of a fibre integral of the state is the residual action on its lines. -/
theorem actionValue_eq_exponent {V : Interaction n P.M ι}
    {g : List ((W'.gaugeData.variables ι).prod (lineSpace de)).Point → StateRing}
    (he : ∀ r y, coordinateDegree W.deg y ≠ de r → e r y = 0)
    (hq : ∀ r s, de r + de s ≠ 0 → q r s = 0)
    (hg₂ : ∀ r s, PowerSeries.coeff 0 (g [⟨Sum.inr r, (1 : ℝ)⟩, ⟨Sum.inr s, (1 : ℝ)⟩]) = 0)
    (hFg : comap (fibreMap n P.aPart W.deg W'.deg de e (componentMatrix ι M)) (W.state V) =
      mul (exp (seriesQuadratic de q _)) g) (r s : Fin m) :
    actionValue W (e r) (e s) = q r s :=
  actionValue_eq_exponent_of_factor he hq hg₂ (coeff_zero_feynmanState_residual V) hFg r s

/-- **The Gaussian average of the exponential of the residual action times a factor**, along lines
orthogonal to the image, is the exponential of the smaller action times the restriction of the
exponential of a contraction of the factor, coefficient by coefficient. -/
theorem eventually_coeff_eq_contractionExp (hM : IsResidualReduction W W' M)
    (he : ∀ r y, coordinateDegree W.deg y ≠ de r → e r y = 0)
    (horth : ∀ r x, coordinatePairing n W.deg (e r) (componentMatrix ι M x) = 0)
    (hq : ∀ r s, de r + de s ≠ 0 → q r s = 0) (hact : ∀ r s, actionValue W (e r) (e s) = q r s)
    (hX : X ∈ formalFunctionals (W.gaugeData.variables ι) StateRing)
    {g : List ((W'.gaugeData.variables ι).prod (lineSpace de)).Point → StateRing}
    (hFg : comap (fibreMap n P.aPart W.deg W'.deg de e (componentMatrix ι M))
      (mul (exp W.residualAction) X) = mul (exp (seriesQuadratic de q _)) g)
    {Ψ₀ : List (W'.gaugeData.variables ι).Point → StateRing}
    (hΨ : IsSeriesExpectation de q _ g Ψ₀) (l : List (W'.gaugeData.variables ι).Point) (K : ℕ) :
    ∀ᶠ N in Filter.atTop, PowerSeries.coeff K (Ψ₀ l) = PowerSeries.coeff K
      (mul (exp W'.residualAction) (comap (substitutionMap (componentMatrix ι M))
        (contractionExp (contractionTensor e q) N X)) l) := by
  obtain rfl : hd = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  set L := fibreMap n P.aPart W.deg W'.deg de e (componentMatrix ι M)
  have hA : comap L W.residualAction = seriesQuadratic de q _ + comap (forgetLines de _)
      (W'.residualAction : List (W'.gaugeData.variables ι).Point → StateRing) := by
    refine (comap_residualAction hM he (actionValue_image_eq_zero hM he horth)).trans ?_
    rw [show (Matrix.of fun r s => actionValue W (e r) (e s)) = q from Matrix.ext hact]
  have hg : g = mul (comap (forgetLines de _) (exp (W'.residualAction :
      List (W'.gaugeData.variables ι).Point → StateRing))) (comap L X) := by
    rw [← mul_exp_neg_mul_exp hq g, ← hFg, comap_mul, comap_exp L (twist_residualAction W), hA,
      exp_add (twist_seriesQuadratic de _ q hq)
        (fun b => by rw [← comap_twist, twist_residualAction]),
      ← comap_exp _ (twist_residualAction W'), mul_assoc', mul_exp_neg_mul_exp hq]
  refine (eventually_coeff_truncatedExpectation hΨ l K).mono fun N hN => hN.trans ?_
  rw [hg, truncatedExpectation_mul_comap he (fun b => twist_exp (twist_residualAction W') b) hX]

/-- **A fibre integral of the state is the exponential of a homotopy contraction of the Feynman
series times that of the smaller action**, coefficient by coefficient. -/
theorem exists_homotopyTensor_eventually {V : Interaction n P.M ι}
    (hM : IsResidualReduction W W' M)
    {Ψ₀ : List (W'.gaugeData.variables ι).Point → StateRing} {κ : LaurentSeries ℂ}
    (h : ∃ L, IsFibreIntegral n P.aPart W.deg W'.deg (componentMatrix ι M) L (W.state V) Ψ₀ κ) :
    ∃ c : Matrix (Bool × ι × W.Res) (Bool × ι × W.Res) ℝ, IsHomotopyTensor W W' M c ∧
      ∀ (l : List (W'.gaugeData.variables ι).Point) (K : ℕ), ∀ᶠ N in Filter.atTop,
        PowerSeries.coeff K (Ψ₀ l) = PowerSeries.coeff K
          (mul (exp W'.residualAction) (comap (substitutionMap (componentMatrix ι M))
            (contractionExp c N
              (feynmanState V W.gaugeData P.orientation P.boundaryOrientation))) l) := by
  obtain rfl : hd = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  obtain ⟨_, m, de, e, f, σ, q, g, -, hdeg, horth, hdual, -, -, -, hqq, hdet, -, hg₂, hFg, hΨ, -⟩ :=
    h
  have he := fun r y => (hdeg r y).1
  have hq := fun r s => (hqq r s).2
  have hact := fun r s => actionValue_eq_exponent he hq hg₂ hFg r s
  exact ⟨contractionTensor e q,
    isHomotopyTensor_contractionTensor hM σ hdeg horth hdual hdet hq hact,
    eventually_coeff_eq_contractionExp hM he (fun r x => (horth r x).1) hq hact
      (feynmanState_mem_formalFunctionals W.deg_le (feynmanStateConverges W V)) hFg hΨ⟩

end QuantisationTheory.BVBFV
