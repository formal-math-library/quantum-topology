/-
Fibre integrals of the Feynman series solve the master equation of its propagator.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Average
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.LaplacianFrame
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.StateBound
import Canon.Lemmas.QuantisationTheory.BVBFV.SingleClosedState

/-!
# The chain map of fibre integrals

Along a reduction the Gaussian average carries `ħ² Δ + Ω` into the same operator on the smaller
space: `Ω` commutes with it and the Laplacian along the complement is a derivative along the
lines, whose average is zero by integration by parts, as the Feynman series carries boundedly
many residual variables at each order.  So fibre integrals of the Feynman series are closed.

## Main results

* `QuantisationTheory.BVBFV.masterOperator_eq_zero_of_isFibreIntegral`: the master equation.
* `QuantisationTheory.BVBFV.isFormalImage_master_pushforwardState`: pushforwards are closed.
-/

open scoped Manifold ContDiff Classical
open Module BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

/-- The exponential of a functional free of the vertex variable is free of it. -/
theorem exp_mem_range {G : GradedSpace.{0}} {f : List G.Point → StateRing}
    (hf : ∀ k, f k ∈ (PowerSeries.C (R := LaurentPolynomial ℂ)).range) (k : List G.Point) :
    exp f k ∈ (PowerSeries.C (R := LaurentPolynomial ℂ)).range := by
  set S := (PowerSeries.C (R := LaurentPolynomial ℂ)).range
  have hQ : ∀ k, (fun k => if k.length = 0 then 0 else f k) k ∈ S := by
    intro k
    simp only
    split
    exacts [Subring.zero_mem _, hf k]
  have hpow : ∀ (j : ℕ) k, BVBFV.pow (fun k => if k.length = 0 then 0 else f k) j k ∈ S := by
    intro j
    induction j with
    | zero =>
      intro k
      show (one : List G.Point → StateRing) k ∈ S
      rw [one]
      split
      exacts [Subring.one_mem _, Subring.zero_mem _]
    | succ j ih =>
      intro k
      exact list_sum_mem fun x hx => by
        obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
        exact Subring.mul_mem _ (sign_mem_range ht) (Subring.mul_mem _ (hQ _) (ih _))
  exact Subring.sum_mem _ fun j _ => by
    rw [Algebra.smul_def]
    exact Subring.mul_mem _ (algebraMap_mem_range _) (hpow j k)

section Algebra

variable {m : ℕ} {de : Fin m → ℤ} {G : GradedSpace.{0}} {q : Matrix (Fin m) (Fin m) ℝ}

theorem seriesQuadratic_eq_zero_of_left (k : List (G.prod (lineSpace de)).Point)
    (hk : ∃ x ∈ k, Sum.isLeft x.1 = true) : seriesQuadratic de q G k = 0 := by
  by_cases hl : k.length = 2
  swap; · exact seriesQuadratic_eq_zero de G q k hl
  obtain ⟨⟨i | r, v⟩, ⟨j | s, w⟩, rfl⟩ := List.length_eq_two.1 hl
  rotate_right
  · simp at hk
  all_goals simp [seriesQuadratic]

theorem exp_neg_seriesQuadratic_eq_zero (k : List (G.prod (lineSpace de)).Point)
    (hk : ∃ x ∈ k, Sum.isLeft x.1 = true) : exp (-seriesQuadratic de q G) k = 0 :=
  exp_eq_zero_of_marked (p := fun x : (G.prod (lineSpace de)).Point => Sum.isLeft x.1 = true)
    (fun l hl => by rw [Pi.neg_apply, seriesQuadratic_eq_zero_of_left l hl, neg_zero]) k hk

theorem hasDegree_exp_neg_seriesQuadratic (hq : ∀ r s, de r + de s ≠ 0 → q r s = 0) :
    HasDegree 0 (exp (-seriesQuadratic de q G)) := by
  refine HasDegree.exp fun k hk => ?_
  rw [Pi.neg_apply, neg_eq_zero]
  exact hasDegree_zero_of_pairs (seriesQuadratic_eq_zero de G q) (fun x y h => by
    obtain ⟨i | r, v⟩ := x <;> obtain ⟨j | s, w⟩ := y
    rotate_right
    · simp [seriesQuadratic, hq r s h, constantCoefficient, hbarMonomial]
    all_goals simp [seriesQuadratic]) k hk

/-- The exponent of a graded symmetric matrix is formal. -/
theorem seriesQuadratic_mem (hsymm : ∀ r s, q r s = koszulSign ℝ (de r) (de s) * q s r) :
    seriesQuadratic de q G ∈ formalFunctions (G.prod (lineSpace de)) StateRing := by
  have e : ∀ (r s : Fin m) (u w : ℝ), seriesQuadratic de q G
      [(⟨Sum.inr r, u⟩ : (G.prod (lineSpace de)).Point), ⟨Sum.inr s, w⟩] =
        actionCoeff (u * w * q r s) := fun r s u w => (actionCoeff_apply _).symm
  refine mem_formalFunctionals_of_pairs (seriesQuadratic_eq_zero de G q) ?_ ?_ ?_
  · rintro (i | r) v v' ⟨j | s, w⟩
    rotate_right
    · refine (e r s _ w).trans (Eq.trans ?_ (congrArg₂ (· + ·) (e r s v w) (e r s v' w)).symm)
      rw [← map_add]
      exact congrArg _ ((fun a b c d : ℝ => (by ring : (a + b) * c * d = a * c * d + b * c * d))
        v v' w (q r s))
    all_goals simp [seriesQuadratic]
  · rintro (i | r) c v ⟨j | s, w⟩
    rotate_right
    · refine (e r s _ w).trans (Eq.trans ?_ (congrArg (c • ·) (e r s v w)).symm)
      show _ = c • actionCoeff _
      rw [← map_smul, smul_eq_mul]
      exact congrArg _ ((fun a b d : ℝ => (by ring : c * a * b * d = c * (a * b * d))) v w (q r s))
    all_goals simp [seriesQuadratic]
  · rintro ⟨i | r, v⟩ ⟨j | s, w⟩
    rotate_right
    · refine (e r s v w).trans (Eq.trans ?_
        (congrArg (koszulSign StateRing _ _ * ·) (e s r w v)).symm)
      show _ = koszulSign StateRing (de r) (de s) * _
      rw [← koszulSign_smul_actionCoeff, hsymm r s]
      exact congrArg _ ((fun a b k d : ℝ => (by ring : a * b * (k * d) = k * (b * a * d))) v w _ _)
    all_goals simp [seriesQuadratic]

/-- The weight is free of the vertex variable. -/
theorem exp_neg_seriesQuadratic_mem_range (k : List (G.prod (lineSpace de)).Point) :
    exp (-seriesQuadratic de q G) k ∈ (PowerSeries.C (R := LaurentPolynomial ℂ)).range := by
  refine exp_mem_range (fun k => ?_) k
  rw [Pi.neg_apply]
  refine Subring.neg_mem _ ?_
  by_cases hl : k.length = 2
  swap
  · rw [seriesQuadratic_eq_zero de G q k hl]
    exact Subring.zero_mem _
  obtain ⟨⟨i | r, v⟩, ⟨j | s, w⟩, rfl⟩ := List.length_eq_two.1 hl
  rotate_right
  · exact ⟨_, rfl⟩
  all_goals exact Subring.zero_mem _

/-- A parameter passes the weight. -/
theorem mul_insertion_parameter (hq : ∀ r s, de r + de s ≠ 0 → q r s = 0) (x : G.Point)
    (X : List (G.prod (lineSpace de)).Point → StateRing) :
    mul (exp (-seriesQuadratic de q G)) (insertion (parameter de G x) X) =
      insertion (parameter de G x) (mul (exp (-seriesQuadratic de q G)) X) := by
  funext l
  refine Eq.symm ((mul_cons _ _ _ l).trans ?_)
  rw [show insertion (parameter de G x) (exp (-seriesQuadratic de q G)) = 0 from
      funext fun k => exp_neg_seriesQuadratic_eq_zero _ ⟨_, List.mem_cons_self, rfl⟩,
    zero_mul', Pi.zero_apply, zero_add, twist_exp (twist_neg_seriesQuadratic hq)]

/-- The weight times a derivative along a line is the derivative of the product plus the product
with the derivative of the exponent. -/
theorem mul_insertion_unitLine (hq : ∀ r s, de r + de s ≠ 0 → q r s = 0) (r : Fin m)
    (X : List (G.prod (lineSpace de)).Point → StateRing) :
    mul (exp (-seriesQuadratic de q G)) (insertion (unitLine de G r) X) =
      insertion (unitLine de G r) (mul (exp (-seriesQuadratic de q G)) X) +
        mul (insertion (unitLine de G r) (seriesQuadratic de q G))
          (mul (exp (-seriesQuadratic de q G)) X) := by
  have hneg := twist_neg_seriesQuadratic (G := G) hq
  have hins : insertion (unitLine de G r) (exp (-seriesQuadratic de q G)) =
      (-1 : StateRing) • mul (insertion (unitLine de G r) (seriesQuadratic de q G))
        (exp (-seriesQuadratic de q G)) := by
    refine (funext fun l => exp_cons hneg (unitLine de G r) l).trans ?_
    rw [show insertion (unitLine de G r) (-seriesQuadratic de q G) =
      (-1 : StateRing) • insertion (unitLine de G r) (seriesQuadratic de q G) from
      funext fun l => (neg_one_mul _).symm, BVBFV.smul_mul']
  funext l
  rw [Pi.add_apply, show insertion (unitLine de G r) (mul (exp (-seriesQuadratic de q G)) X) l =
    mul (insertion (unitLine de G r) (exp (-seriesQuadratic de q G))) X l +
      mul (twist (de r) (exp (-seriesQuadratic de q G))) (insertion (unitLine de G r) X) l from
    mul_cons _ _ _ _, twist_exp hneg, hins, BVBFV.smul_mul', mul_assoc', Pi.smul_apply,
    smul_eq_mul]
  ring

/-- The truncated average is additive. -/
theorem truncatedExpectation_add (N : ℕ) (f g : List (G.prod (lineSpace de)).Point → StateRing) :
    truncatedExpectation de q G N (f + g) =
      truncatedExpectation de q G N f + truncatedExpectation de q G N g := funext fun l => by
  simp only [truncatedExpectation, iterate_seriesContraction_add, Pi.add_apply, mul_add,
    Finset.sum_add_distrib]

/-- The truncated average commutes with scalars. -/
theorem truncatedExpectation_smul (N : ℕ) (c : StateRing)
    (f : List (G.prod (lineSpace de)).Point → StateRing) :
    truncatedExpectation de q G N (c • f) = c • truncatedExpectation de q G N f :=
  funext fun l => by
    simp only [truncatedExpectation, iterate_seriesContraction_smul, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring

/-- The truncated average as a linear map. -/
def expectationLinear (de : Fin m → ℤ) (q : Matrix (Fin m) (Fin m) ℝ) (G : GradedSpace.{0})
    (N : ℕ) :
    (List (G.prod (lineSpace de)).Point → StateRing) →ₗ[StateRing] (List G.Point → StateRing) where
  toFun := truncatedExpectation de q G N
  map_add' := truncatedExpectation_add N
  map_smul' := truncatedExpectation_smul N

/-- A truncated average keeps formal functionals. -/
theorem truncatedExpectation_mem {g : List (G.prod (lineSpace de)).Point → StateRing}
    (hg : g ∈ formalFunctions (G.prod (lineSpace de)) StateRing) (N : ℕ) :
    truncatedExpectation de q G N g ∈ formalFunctions G StateRing := by
  have hj : ∀ j, (seriesContraction de q G)^[j] g ∈
      formalFunctions (G.prod (lineSpace de)) StateRing := by
    intro j
    induction j with
    | zero => exact hg
    | succ j ih => rw [Function.iterate_succ_apply']; exact seriesContraction_mem ih
  have hpar : ∀ j, (fun l : List G.Point => (seriesContraction de q G)^[j] g
      (l.map (parameter de G))) ∈ formalFunctions G StateRing := fun j =>
    ⟨fun pre post i v v' => by
      simp only [List.map_append, List.map_cons]
      exact (hj j).1 (pre.map (parameter de G)) (post.map (parameter de G)) (Sum.inl i) v v',
    fun pre post i c v => by
      simp only [List.map_append, List.map_cons]
      exact (hj j).2.1 (pre.map (parameter de G)) (post.map (parameter de G)) (Sum.inl i) c v,
    fun pre post x y => by
      simp only [List.map_append, List.map_cons]
      exact (hj j).2.2 (pre.map (parameter de G)) (post.map (parameter de G)) (parameter de G x)
          (parameter de G y)⟩
  rw [show truncatedExpectation de q G N g = ∑ j ∈ Finset.range N, wickCoefficient j •
    fun l : List G.Point => (seriesContraction de q G)^[j] g (l.map (parameter de G)) from
    funext fun l => by simp [truncatedExpectation, Finset.sum_apply]]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hpar j)

/-- A series average of a formal functional is formal. -/
theorem mem_of_isSeriesExpectation {g : List (G.prod (lineSpace de)).Point → StateRing}
    {Ψ₀ : List G.Point → StateRing}
    (hg : g ∈ formalFunctions (G.prod (lineSpace de)) StateRing)
    (h : IsSeriesExpectation de q G g Ψ₀) : Ψ₀ ∈ formalFunctions G StateRing := by
  have hN := fun N => truncatedExpectation_mem (q := q) hg N
  have he := eventually_coeff_truncatedExpectation h
  refine ⟨fun pre post i v v' => ?_, fun pre post i c v => ?_, fun pre post x y => ?_⟩ <;>
    refine PowerSeries.ext fun K => ?_
  · obtain ⟨N, h₁, h₂, h₃⟩ := ((he (pre ++ ⟨i, v + v'⟩ :: post) K).and
      ((he (pre ++ ⟨i, v⟩ :: post) K).and (he (pre ++ ⟨i, v'⟩ :: post) K))).exists
    rw [map_add, h₁, h₂, h₃, ← map_add, (hN N).1]
  · obtain ⟨N, h₁, h₂⟩ := ((he (pre ++ ⟨i, c • v⟩ :: post) K).and
      (he (pre ++ ⟨i, v⟩ :: post) K)).exists
    rw [Algebra.smul_def, PowerSeries.algebraMap_apply, PowerSeries.coeff_C_mul, h₁, h₂,
      ← PowerSeries.coeff_C_mul, ← PowerSeries.algebraMap_apply, ← Algebra.smul_def, (hN N).2.1]
  · obtain ⟨N, h₁, h₂⟩ := ((he (pre ++ x :: y :: post) K).and
      (he (pre ++ y :: x :: post) K)).exists
    rw [h₁, (hN N).2.2, koszulSign, ← zsmul_eq_mul, ← zsmul_eq_mul, map_zsmul, map_zsmul, h₂]

/-- Agreement up to an order is kept by truncated averages of products. -/
theorem agreeUpTo_truncatedExpectation_mul {A : GradedSpace.{0}}
    (L : GradedMap (G.prod (lineSpace de)) A 0) (E : List (G.prod (lineSpace de)).Point → StateRing)
    {K : ℕ} {f g : List A.Point → StateRing} (h : ∀ l, AgreeUpTo K (f l) (g l)) (N : ℕ)
    (l : List G.Point) :
    AgreeUpTo K (truncatedExpectation de q G N (mul E (comap L f)) l)
      (truncatedExpectation de q G N (mul E (comap L g)) l) := by
  have hj : ∀ (j : ℕ) k, AgreeUpTo K ((seriesContraction de q G)^[j] (mul E (comap L f)) k)
      ((seriesContraction de q G)^[j] (mul E (comap L g)) k) := by
    intro j
    induction j with
    | zero =>
      exact fun k => AgreeUpTo.list_sum _ fun s _ =>
        ((AgreeUpTo.list_sum _ fun c _ => h c).mul_left _).mul_left _
    | succ j ih =>
      intro k i hi
      simp only [Function.iterate_succ_apply', seriesContraction, map_sum, Algebra.smul_def]
      exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ =>
        (ih _).mul_left _ i hi
  intro i hi
  simp only [truncatedExpectation, map_sum]
  exact Finset.sum_congr rfl fun j _ => (hj j _).mul_left _ i hi

end Algebra

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} [Fintype ι] [hd : DecidableEq ι]
  {W W' : ResidualSpace P} {M : Bool → W'.Res → W.Res → ℝ}

variable {m : ℕ} {de : Fin m → ℤ} {e : Fin m → Bool × ι × W.Res → ℝ}
  {q : Matrix (Fin m) (Fin m) ℝ} (V : Interaction n P.M ι)
  {g : List ((W'.gaugeData.variables ι).prod (lineSpace de)).Point → StateRing}
  (he : ∀ r y, coordinateDegree W.deg y ≠ de r → e r y = 0)
  (hq : ∀ r s, de r + de s ≠ 0 → q r s = 0)
  (hg₂ : ∀ r s, PowerSeries.coeff 0 (g [⟨Sum.inr r, (1 : ℝ)⟩, ⟨Sum.inr s, (1 : ℝ)⟩]) = 0)
  (hFg : comap (fibreMap n P.aPart W.deg W'.deg de e (componentMatrix ι M)) (W.state V) =
    mul (exp (seriesQuadratic de q _)) g)

include he hq hg₂ hFg in
/-- **The quadratic part of the exponent on the lines is that of the residual action.** -/
theorem difference_eq_zero (r s : Fin m) :
    (-seriesQuadratic de q (W'.gaugeData.variables ι) +
      comap (fibreMap n P.aPart W.deg W'.deg de e (componentMatrix ι M)) W.residualAction)
        [unitLine de _ r, unitLine de _ s] = 0 :=
  difference_eq_zero_of_factor he hq hg₂ (coeff_zero_feynmanState_residual V) hFg r s

omit [Fintype ι] hd in
/-- A variable has positive weight. -/
theorem one_le_lineWeight
    (x : ((W'.gaugeData.variables ι).prod (lineSpace de)).Point) : 1 ≤ lineWeight x := by
  obtain ⟨(x | ⟨b, I, p⟩) | r, v⟩ := x
  exacts [le_rfl, List.length_pos_of_ne_nil I.2, le_rfl]

include he hq hg₂ hFg in
/-- **Weighted restrictions of the exponential of the residual action times a factor with few
residual variables carry few lines.** -/
theorem hasLeafBound_weighted {X : List (W.gaugeData.variables ι).Point → StateRing}
    (hX : HasLeafBound variableWeight
      (fun x : (W.gaugeData.variables ι).Point => CompositeIndex.block? x.1 = none) X) :
    HasLeafBound lineWeight (fun x : ((W'.gaugeData.variables ι).prod (lineSpace de)).Point =>
        ∃ r, x = unitLine de _ r)
      (mul (exp (-seriesQuadratic de q _))
        (comap (fibreMap n P.aPart W.deg W'.deg de e (componentMatrix ι M))
          (mul (exp W.residualAction) X))) := by
  set L := fibreMap n P.aPart W.deg W'.deg de e (componentMatrix ι M)
  have hA := twist_residualAction (ι := ι) W
  rw [comap_mul, comap_exp L hA, ← mul_assoc',
    ← exp_add (twist_neg_seriesQuadratic hq) fun b => by rw [← comap_twist, hA]]
  refine (hasLeafBound_exp one_le_lineWeight fun res l hres hlt => ?_).mul
    (hX.comap block_of_mem_apply_fibreMap variableWeight_le_of_mem_apply)
  by_cases h2 : (res ++ l).length = 2
  · rw [List.length_append] at h2
    obtain rfl : l = [] := List.length_eq_zero_iff.1 (by omega)
    obtain ⟨x, y, rfl⟩ := List.length_eq_two.1 (by simpa using h2 : res.length = 2)
    obtain ⟨r, rfl⟩ := hres x List.mem_cons_self
    obtain ⟨s, rfl⟩ := hres y (List.mem_cons_of_mem _ List.mem_cons_self)
    exact difference_eq_zero V he hq hg₂ hFg r s
  · rw [Pi.add_apply, Pi.neg_apply, seriesQuadratic_eq_zero de _ q _ h2,
      comap_eq_zero_of_length L (residualAction_eq_zero W) _ h2, neg_zero, add_zero]

include he hq hg₂ hFg in
/-- **The weighted derivatives of the Feynman series along lines carry boundedly many lines.** -/
theorem hasLeafBound_weightedDerivative (v : Bool × ι × W.Res → ℝ) :
    HasLeafBound lineWeight (fun x : ((W'.gaugeData.variables ι).prod (lineSpace de)).Point =>
        ∃ r, x = unitLine de _ r)
      (mul (exp (-seriesQuadratic de q _))
        (comap (fibreMap n P.aPart W.deg W'.deg de e (componentMatrix ι M))
          (vectorInsertion v (W.state V)))) := by
  set A := (W.residualAction : List (W.gaugeData.variables ι).Point → StateRing)
  set R := feynmanState V W.gaugeData P.orientation P.boundaryOrientation
  have hA := twist_residualAction (ι := ι) W
  let X := ∑ y, algebraMap ℝ StateRing (v y) •
    (mul (insertion (⟨Sum.inl y, (1 : ℝ)⟩ : (W.gaugeData.variables ι).Point) A) R +
      insertion (⟨Sum.inl y, (1 : ℝ)⟩ : (W.gaugeData.variables ι).Point) R)
  have hv : vectorInsertion v (W.state V) = mul (exp A) X := by
    simp only [vectorInsertion, X, mul_finset_sum', BVBFV.mul_smul']
    refine Finset.sum_congr rfl fun y _ => congrArg (_ • ·) (funext fun l => ?_)
    show mul (exp A) R (_ :: l) = _
    rw [mul_cons, twist_exp hA, show insertion _ (exp A) = mul (insertion _ A) (exp A) from
      funext fun k => exp_cons hA _ k, ← mul_comm_of_even (twist_exp hA), mul_assoc', mul_add']
    rfl
  rw [hv]
  refine hasLeafBound_weighted V he hq hg₂ hFg (HasLeafBound.sum fun y _ => ?_)
  obtain ⟨hR, -⟩ := hasLeafBound_feynmanState V W
  refine HasLeafBound.smul (HasLeafBound.add (HasLeafBound.mul ?_ hR) (hR.insertion ?_)) _
  · refine (hasLeafBound_of_length (p := fun x : (W.gaugeData.variables ι).Point =>
      CompositeIndex.block? x.1 = none) 2 fun l hl => ?_).insertion rfl
    exact residualAction_eq_zero W l (by omega)
  · rfl

omit hd in
/-- **The average of the Laplacian** is the Laplacian of the average up to a last contraction. -/
theorem exists_truncatedExpectation_residualLaplacian (hM : IsResidualReduction W W' M)
    {f : Fin m → Bool × ι × W.Res → ℝ}
    (σ : (Bool × ι × W'.Res) ⊕ Fin m ⊕ Fin m ≃ Bool × ι × W.Res)
    (hdeg : ∀ r y, (coordinateDegree W.deg y ≠ de r → e r y = 0) ∧
      (coordinateDegree W.deg y ≠ -1 - de r → f r y = 0))
    (horth : ∀ r x, coordinatePairing n W.deg (e r) (componentMatrix ι M x) = 0 ∧
      coordinatePairing n W.deg (f r) (componentMatrix ι M x) = 0)
    (hdual : ∀ r s, coordinatePairing n W.deg (e r) (e s) = 0 ∧
      coordinatePairing n W.deg (e r) (f s) = if r = s then 1 else 0)
    (hsymm : ∀ r s, q r s = koszulSign ℝ (de r) (de s) * q s r) (hdet : q.det ≠ 0)
    (hq : ∀ r s, de r + de s ≠ 0 → q r s = 0)
    {F : List (W.gaugeData.variables ι).Point → StateRing}
    (hF : F ∈ formalFunctions (W.gaugeData.variables ι) StateRing) :
    ∃ f' : Fin m → Bool × ι × W.Res → ℝ, ∀ N l,
      weightedAverage de e (componentMatrix ι M) q (exp (-seriesQuadratic de q _)) (N + 1)
          (residualLaplacian W.gaugeData F) l =
        residualLaplacian { W'.gaugeData with eta := W.propagator }
            (weightedAverage de e (componentMatrix ι M) q (exp (-seriesQuadratic de q _)) (N + 1) F)
            l +
          ∑ r, wickCoefficient N * (seriesContraction de q _)^[N] (insertion (unitLine de _ r)
            (mul (exp (-seriesQuadratic de q _))
              (comap (fibreMap n P.aPart W.deg W'.deg de e (componentMatrix ι M))
                (vectorInsertion (f' r) F)))) (l.map (parameter de _)) := by
  obtain ⟨f', hf'⟩ := exists_comap_residualLaplacian hM σ hdeg horth hdual hF
  refine ⟨f', fun N l => ?_⟩
  set L := fibreMap n P.aPart W.deg W'.deg de e (componentMatrix ι M)
  set E := exp (-seriesQuadratic de q (W'.gaugeData.variables ι))
  set T := expectationLinear de q (W'.gaugeData.variables ι) (N + 1)
  have hEm : E ∈ formalFunctions ((W'.gaugeData.variables ι).prod (lineSpace de)) StateRing := by
    refine exp_mem (Submodule.neg_mem _ ?_)
    exact seriesQuadratic_mem hsymm
  let pF := fun i t => parameter de _ (residualPoint W'.gaugeData (ι := ι) false i t)
  let pT := fun i t => parameter de _ (residualPoint W'.gaugeData (ι := ι) true i t)
  have hsum : mul E (comap L (residualLaplacian W.gaugeData F)) =
      (∑ i, ∑ t, koszulSign StateRing 1 (1 + (n : ℤ) * (1 - (W'.deg t : ℤ))) •
        insertion (pT i t) (insertion (pF i t) (mul E (comap L F)))) +
      ∑ r, (insertion (unitLine de _ r) (mul E (comap L (vectorInsertion (f' r) F))) +
        mul (insertion (unitLine de _ r) (seriesQuadratic de q _))
          (mul E (comap L (vectorInsertion (f' r) F)))) := by
    rw [show comap L (residualLaplacian W.gaugeData F) =
      (∑ i, ∑ t, koszulSign StateRing 1 (1 + (n : ℤ) * (1 - (W'.deg t : ℤ))) •
        insertion (pT i t) (insertion (pF i t) (comap L F))) +
      ∑ r, insertion (unitLine de _ r) (comap L (vectorInsertion (f' r) F)) from
      funext fun k => (hf' k).trans (by simp [Finset.sum_apply, insertion, pF, pT])]
    simp only [mul_add', mul_finset_sum', BVBFV.mul_smul', pF, pT, E,
      mul_insertion_parameter hq, mul_insertion_unitLine hq]
  show T (mul E (comap L (residualLaplacian W.gaugeData F))) l = _
  rw [hsum, map_add, map_sum, map_sum, Pi.add_apply, Finset.sum_apply, Finset.sum_apply]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun r _ => ?_)
  · simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => congrArg (_ * ·) ?_
    show truncatedExpectation de q _ (N + 1) _ l = _
    simp only [truncatedExpectation, pF, pT, iterate_seriesContraction_insertion hdet hq
        (mul_mem hEm (comap_mem L hF)),
      iterate_seriesContraction_insertion hdet hq
        (insertion_mem (mul_mem hEm (comap_mem L hF)) _)]
    rfl
  · exact truncatedExpectation_stokes hdet hq hsymm
      (mul_mem hEm (comap_mem L (vectorInsertion_mem _ hF))) r N l

/-- **A fibre integral of the Feynman series solves the master equation of its propagator.** -/
theorem masterOperator_eq_zero_of_isFibreIntegral (hn : n ≠ 0) (hcme : V.SatisfiesCME)
    (hV : V.IsUnimodular) (hhidden : HiddenFacesVanish V W.gaugeData)
    (hM : IsResidualReduction W W' M)
    {Ψ₀ : List (W'.gaugeData.variables ι).Point → StateRing} {κ : LaurentSeries ℂ}
    (h : ∃ L, IsFibreIntegral n P.aPart W.deg W'.deg (componentMatrix ι M) L (W.state V) Ψ₀ κ) :
    masterOperator V { W'.gaugeData with eta := W.propagator } P.boundaryOrientation Ψ₀ = 0 := by
  obtain ⟨_, m, de, e, f, σ, q, g, -, hdeg, horth, hdual, -, -, -, hqq, hdet, -, hg₂, hFg, hΨ, -⟩ :=
    h
  have hq := fun r s => (hqq r s).2
  set oN := P.boundaryOrientation
  set G' : GaugeData n P.M P.N := { W'.gaugeData with eta := W.propagator }
  set F := W.state V
  have hF : F ∈ formalFunctions (W.gaugeData.variables ι) StateRing :=
    state_mem_formalFunctionals V W
  set E := exp (-seriesQuadratic de q (W'.gaugeData.variables ι))
  obtain ⟨f', hf'⟩ := exists_truncatedExpectation_residualLaplacian hM σ hdeg horth hdual
    (fun r s => (hqq r s).1) hdet hq hF
  set T := fun N => weightedAverage de e (componentMatrix ι M) q E N F
  have hgE : g = mul E (comap (fibreMap n P.aPart W.deg W'.deg de e (componentMatrix ι M)) F) := by
    rw [hFg, mul_exp_neg_mul_exp hq]
  funext l
  refine PowerSeries.ext fun K => ?_
  rw [Pi.zero_apply, map_zero]
  obtain ⟨p, hp⟩ := hasCombinations_masterOperator (V := V) (G := G') oN hn P.isClopen_aPart K l
  have hev₁ : ∀ᶠ N in Filter.atTop, ∀ c ∈ {c | c ∈ p}, ∀ j ∈ Set.Iic K,
      PowerSeries.coeff j (Ψ₀ c.2) = PowerSeries.coeff j (T (N + 1) c.2) := by
    refine (List.finite_toSet p).eventually_all.2 fun c _ => ?_
    refine (Set.finite_Iic K).eventually_all.2 fun j _ => ?_
    have he := eventually_coeff_truncatedExpectation hΨ c.2 j
    rw [hgE] at he
    exact (Filter.tendsto_add_atTop_nat 1).eventually he
  have hrem : ∀ (r : Fin m) (j : ℕ), ∀ᶠ N in Filter.atTop,
      PowerSeries.coeff j ((seriesContraction de q _)^[N] (insertion (unitLine de _ r)
        (mul E (comap (fibreMap n P.aPart W.deg W'.deg de e (componentMatrix ι M))
          (vectorInsertion (f' r) F)))) (l.map (parameter de _))) = 0 := by
    intro r j
    obtain ⟨B, hB⟩ := hasLeafBound_weightedDerivative V (fun r y => (hdeg r y).1) hq hg₂ hFg
      (f' r) j ((l.map (parameter de _)).map lineWeight).sum
    refine Filter.eventually_atTop.2 ⟨B, fun N hN =>
      coeff_iterate_seriesContraction_eq_zero de q _ _ j N fun rs hrs => ?_⟩
    refine hB (unitLine de _ r :: unitLines de _ rs) _ (fun x hx => ?_) le_rfl ?_
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨r, rfl⟩
      · obtain ⟨t, -, rfl⟩ := List.mem_map.1 hx
        exact ⟨t, rfl⟩
    · show B < (rs.map fun t => unitLine de _ t).length + 1
      rw [List.length_map, hrs]
      omega
  have hev₂ : ∀ᶠ N in Filter.atTop, ∀ r ∈ (Set.univ : Set (Fin m)), ∀ j ∈ Set.Iic K,
      PowerSeries.coeff j ((seriesContraction de q _)^[N] (insertion (unitLine de _ r)
        (mul E (comap (fibreMap n P.aPart W.deg W'.deg de e (componentMatrix ι M))
          (vectorInsertion (f' r) F)))) (l.map (parameter de _))) = 0 :=
    Set.finite_univ.eventually_all.2 fun r _ =>
      (Set.finite_Iic K).eventually_all.2 fun j _ => hrem r j
  obtain ⟨N, h₁, h₂⟩ := (hev₁.and hev₂).exists
  have hΨT : PowerSeries.coeff K (listKernelValue p Ψ₀) =
      PowerSeries.coeff K (listKernelValue p (T (N + 1))) :=
    (AgreeUpTo.list_sum p fun c hc =>
      AgreeUpTo.mul_left (fun j hj => h₁ c hc j hj) c.1) K le_rfl
  rw [hp Ψ₀ K le_rfl, hΨT, ← hp (T (N + 1)) K le_rfl]
  let c₂ : StateRing := constantCoefficient 1 2
  have hagree : ∀ (G : GaugeData n P.M P.N) (hA : IsClopen G.aPart)
      (X : List (G.variables ι).Point → StateRing) (k : List (G.variables ι).Point),
      AgreeUpTo K (masterOperator V G oN X k)
        ((c₂ • residualLaplacian G X + truncatedOperator G V hA oN K X) k) :=
      fun G hA X k j hj => by
    simp only [masterOperator, truncatedOperator, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      map_add, agreeUpTo_boundaryOperator G hA V hn oN K X k j hj, c₂]
  have hEzero := exp_neg_seriesQuadratic_eq_zero (de := de) (q := q)
    (G := W'.gaugeData.variables ι)
  rw [hagree G' P.isClopen_aPart (T (N + 1)) l K le_rfl]
  have hΩ := congrFun (truncatedOperator_weightedAverage de e (componentMatrix ι M) q E hEzero
    (hasDegree_exp_neg_seriesQuadratic hq) exp_neg_seriesQuadratic_mem_range hdet hq V oN
    P.isClopen_aPart K hn hF (N + 1)) l
  rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hΩ,
    eq_sub_of_add_eq (hf' N l).symm, mul_sub, Finset.mul_sum, sub_add_eq_add_sub, map_sub,
    map_sum, Finset.sum_eq_zero fun r _ => ?_, sub_zero]
  · have hzero : ∀ k, AgreeUpTo K ((c₂ • residualLaplacian W.gaugeData F +
        truncatedOperator W.gaugeData V P.isClopen_aPart oN K F) k)
          ((0 : List (W.gaugeData.variables ι).Point → StateRing) k) := fun k j hj => by
      rw [← hagree W.gaugeData P.isClopen_aPart F k j hj]
      exact congrArg _ (congrFun (master_state_eq_zero W hn hcme hV hhidden) k)
    have h := agreeUpTo_truncatedExpectation_mul (q := q)
      (fibreMap n P.aPart W.deg W'.deg de e (componentMatrix ι M)) E hzero (N + 1) l K le_rfl
    rw [comap_add, comap_smul, mul_add', BVBFV.mul_smul', truncatedExpectation_add,
      truncatedExpectation_smul, show comap (fibreMap n P.aPart W.deg W'.deg de e
        (componentMatrix ι M)) (0 : List (W.gaugeData.variables ι).Point → StateRing) = 0 from
        funext fun k => List.sum_eq_zero fun v hv => by
          obtain ⟨k', -, rfl⟩ := List.mem_map.1 hv; rfl, mul_zero'] at h
    refine h.trans ?_
    rw [show truncatedExpectation de q (W'.gaugeData.variables ι) (N + 1) 0 = 0 from
      map_zero (expectationLinear de q _ (N + 1))]
    simp
  · rw [← mul_assoc]
    rw [PowerSeries.coeff_mul]
    exact Finset.sum_eq_zero fun x hx => by
      rw [h₂ r (Set.mem_univ r) x.2 (by
        have := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
        show x.2 ≤ K
        omega), mul_zero]

omit hd in
/-- A fibre integral of a formal functional is formal. -/
theorem mem_of_isFibreIntegral {ρ ρ' : Type} [Fintype ρ] [Fintype ρ'] {deg : ρ → ℕ}
    {deg' : ρ' → ℕ} {M : Bool × ι × ρ' → Bool × ι × ρ → ℝ}
    {F : List (compositeSpace n P.N ι ρ P.aPart deg).Point → StateRing}
    {Ψ₀ : List (compositeSpace n P.N ι ρ' P.aPart deg').Point → StateRing} {κ : LaurentSeries ℂ}
    (h : ∃ L, IsFibreIntegral n P.aPart deg deg' M L F Ψ₀ κ) :
    Ψ₀ ∈ formalFunctions (compositeSpace n P.N ι ρ' P.aPart deg') StateRing := by
  obtain ⟨_, m, de, e, f, σ, q, g, -, -, -, -, -, -, -, -, -, hg, -, -, hΨ, -⟩ := h
  exact mem_of_isSeriesExpectation hg hΨ

/-- **Pushforwards of states of BF-like models are closed for the propagator of the larger
space.** -/
theorem isFormalImage_master_pushforwardState
    {Vs : ∀ Q : PolarisedManifold n, Interaction n Q.M ι}
    {S : ∀ Q : PolarisedManifold n, Set (ResidualSpace Q)} {Z : Set (LaurentSeries ℂ)}
    (h : IsBFOrSplitChernSimons Vs S Z) (hhidden : HiddenFacesVanish (Vs P) W.gaugeData)
    (hM : IsResidualReduction W W' M)
    {φ : List (compositeSpace n P.N ι W'.Res P.aPart W'.deg).Point → LaurentSeries ℂ}
    (hφ : IsPushforwardState (Vs P) W W' M φ) :
    IsFormalImage (masterOperator (Vs P) { W'.gaugeData with eta := W.propagator }
      P.boundaryOrientation) φ 0 := by
  obtain rfl : hd = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  obtain ⟨κ, κ₀, Ψ₀, f, -, -, hΨ, hf, rfl⟩ := hφ
  have hn := ne_zero_of_isBFOrSplitChernSimons h
  exact isFormalImage_masterOperator_smul_zero
    (G := { W'.gaugeData with eta := W.propagator }) P.boundaryOrientation hn P.isClopen_aPart
    (three_le_arity h P) (hasBoundedWords_of_isBFOrSplitChernSimons h P _)
    (mem_of_isFibreIntegral hΨ)
    (hasWeightBound_of_isFibreIntegral (hasWeightBound_state (Vs P) (three_le_arity h P) W) hΨ)
    hf (masterOperator_eq_zero_of_isFibreIntegral (Vs P) hn
      (satisfiesCME_of_isBFOrSplitChernSimons h P)
      (isUnimodular_of_isBFOrSplitChernSimons h P) hhidden hM hΨ) (κ * κ₀)

end QuantisationTheory.BVBFV
