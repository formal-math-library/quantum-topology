/-
The coordinates of the differentials of products of two forms as an exact term.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.PairList
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.PairTests
import Canon.Lemmas.QuantisationTheory.BVBFV.ExactLimit.Master
import Canon.Lemmas.QuantisationTheory.BVBFV.StateScaling

/-!
# Contraction of pairs of test coordinates

For finitely many pairs of forms `a`, `b` with degrees adding up to one less than that of a
propagator, the coordinates of `da, b` and `a, db` in front of the state with test coordinates,
with the signs of `d (a × b)`, are `(ħ² Δ + Ω) ξ + (-1)^d i ħ D ξ`, where `ξ` puts the coordinates
of `a` and `b` in front and `D` is the derivation of the residual differential.

## Main definitions

* `QuantisationTheory.BVBFV.contraction`: the primitive.

## Main results

* `QuantisationTheory.BVBFV.coeff_sum_pairList_eq_master_contraction`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} (W : ResidualSpace P)
  {S : Type} [Fintype S] {pa pb : S → ℕ}

omit [Fintype S] in
/-- The degrees of the forms are at most that of a propagator. -/
theorem pairBound (hpq : ∀ s, pa s + pb s + 1 = n) : ∀ t, Sum.elim pa pb t ≤ n
  | Sum.inl s => by have := hpq s; simp only [Sum.elim_inl]; omega
  | Sum.inr s => by have := hpq s; simp only [Sum.elim_inr]; omega

/-- The forms of the pairs as one family of test forms. -/
def pairTestForms (a : ∀ s, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (pa s)]→L[ℝ] ℝ)
    (b : ∀ s, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (pb s)]→L[ℝ] ℝ) :
    ∀ t, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (Sum.elim pa pb t)]→L[ℝ] ℝ
  | Sum.inl s => a s
  | Sum.inr s => b s

variable (hpq : ∀ s, pa s + pb s + 1 = n)
  (a : ∀ s, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (pa s)]→L[ℝ] ℝ)
  (b : ∀ s, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (pb s)]→L[ℝ] ℝ)

/-- The space with test coordinates for the first forms on the side of the `A`-fields and for the
second on that of the `B`-fields. -/
abbrev pairTests : GaugeData n P.M P.N :=
  withTests W Sum.isRight (pairBound hpq) (pairTestForms a b)

/-- The index of the coordinate of `a s`, or of its derivative. -/
abbrev leftTest (s : S) (e : Bool) : (pairTests W hpq a b).Res := Sum.inr (Sum.inl s, e)

/-- The index of the coordinate of `b s`, or of its derivative. -/
abbrev rightTest (s : S) (e : Bool) : (pairTests W hpq a b).Res := Sum.inr (Sum.inr s, e)

variable {ι : Type}

/-- A list of variables of the space with test coordinates. -/
abbrev liftList (l : List (W.gaugeData.variables ι).Point) :
    List ((pairTests W hpq a b).variables ι).Point :=
  l.map (includeResidual W Sum.isRight (pairBound hpq) (pairTestForms a b))

/-- **The primitive**: the coordinates of `a` and `b` in front of the state. -/
def contraction [Fintype ι] (V : Interaction n P.M ι) (l : List (W.gaugeData.variables ι).Point) :
    StateRing :=
  ∑ j, ∑ s, ((((pa s : ℤ) + 1).negOnePow : ℤ) : StateRing) *
    feynmanState V (pairTests W hpq a b) P.orientation P.boundaryOrientation
      (pairList (liftList W hpq a b l) j (leftTest W hpq a b s false) (rightTest W hpq a b s false))

/-- The degree of the coordinate of `b s`. -/
theorem degree_rightTest (j : ι) (s : S) :
    ((pairTests W hpq a b).variables ι).degree
      (residualPoint (pairTests W hpq a b) false j (rightTest W hpq a b s false)).1 = pa s := by
  show (((n + 1 - (pb s + 0) : ℕ) : ℤ) - 2) = pa s
  have := hpq s
  omega

/-- The degree of the coordinate of `a s`. -/
theorem degree_leftTest (j : ι) (s : S) :
    ((pairTests W hpq a b).variables ι).degree
      (residualPoint (pairTests W hpq a b) true j (leftTest W hpq a b s false)).1 =
        1 - (pa s : ℤ) := by
  show 1 - ((pa s + 0 : ℕ) : ℤ) = _
  rw [add_zero]

variable [Fintype ι] (V : Interaction n P.M ι)

omit [Fintype ι] in
/-- The derivation on the coordinates of `a` and `b` in front. -/
theorem derivation_pair (hf : feynmanState V (pairTests W hpq a b) P.orientation
      P.boundaryOrientation ∈ formalFunctionals ((pairTests W hpq a b).variables ι) StateRing)
    (j : ι) (s : S) (l : List (W.gaugeData.variables ι).Point) :
    derivation (testsDifferential W Sum.isRight (pairBound hpq) (pairTestForms a b) ι)
        (feynmanState V (pairTests W hpq a b) P.orientation P.boundaryOrientation)
        (pairList (liftList W hpq a b l) j (leftTest W hpq a b s false)
          (rightTest W hpq a b s false)) =
      (((pa s : ℤ).negOnePow : ℤ) : StateRing) *
          feynmanState V (pairTests W hpq a b) P.orientation P.boundaryOrientation
            (pairList (liftList W hpq a b l) j (leftTest W hpq a b s false)
              (rightTest W hpq a b s true)) -
        feynmanState V (pairTests W hpq a b) P.orientation P.boundaryOrientation
          (pairList (liftList W hpq a b l) j (leftTest W hpq a b s true)
            (rightTest W hpq a b s false)) -
        derivation (residualDifferential W ι)
          (fun m => feynmanState V (pairTests W hpq a b) P.orientation P.boundaryOrientation
            (pairList (liftList W hpq a b m) j (leftTest W hpq a b s false)
              (rightTest W hpq a b s false))) l := by
  set D := testsDifferential W Sum.isRight (pairBound hpq) (pairTestForms a b) ι
  set G := pairTests W hpq a b
  set x := residualPoint G false j (rightTest W hpq a b s false)
  set y := residualPoint G true j (leftTest W hpq a b s false)
  have hdx : (G.variables ι).degree x.1 = pa s := degree_rightTest W hpq a b j s
  have hdy : (G.variables ι).degree y.1 = 1 - (pa s : ℤ) := degree_leftTest W hpq a b j s
  have happ : ∀ (c : Bool) (r r' : G.Res),
      (D.components (Sum.inl (c, j, r))) = [⟨Sum.inl (c, j, r'),
        show ℝ →ₗ[ℝ] ℝ from ((((G.variables ι).degree
          (Sum.inl (c, j, r))).negOnePow : ℤ) : ℝ) • LinearMap.id⟩] →
      D.apply (residualPoint G c j r) = [⟨Sum.inl (c, j, r'),
        (((((G.variables ι).degree (residualPoint G c j r).1).negOnePow : ℤ) : ℝ))⟩] := by
    intro c r r' h
    simp only [GradedMap.apply, residualPoint, h]
    refine congrArg (fun v : ℝ => [(⟨Sum.inl (c, j, r'), v⟩ : (G.variables ι).Point)]) ?_
    exact mul_one _
  have hx := happ false (rightTest W hpq a b s false) (rightTest W hpq a b s true) rfl
  have hy := happ true (leftTest W hpq a b s false) (leftTest W hpq a b s true) rfl
  have hz : ∀ (z : ℤ) (u : StateRing), ((z : ℝ)) • u = (z : StateRing) * u := fun z u => by
    rw [Int.cast_smul_eq_zsmul, zsmul_eq_mul]
  rw [hdx] at hx
  rw [hdy] at hy
  have hk : ∀ d : ℤ, koszulSign StateRing (-1) d = ((d.negOnePow : ℤ) : StateRing) := fun d => by
    rw [koszulSign, neg_one_mul, Int.negOnePow_neg]
  have e1 : feynmanState V G P.orientation P.boundaryOrientation
        (⟨Sum.inl (false, j, rightTest W hpq a b s true), (((pa s : ℤ).negOnePow : ℤ) : ℝ)⟩ ::
          y :: liftList W hpq a b l) =
      (((pa s : ℤ).negOnePow : ℤ) : StateRing) * feynmanState V G P.orientation
        P.boundaryOrientation (residualPoint G false j (rightTest W hpq a b s true) :: y ::
          liftList W hpq a b l) :=
    (apply_residual_cons (G := G) hf [] (y :: liftList W hpq a b l) false j
      (rightTest W hpq a b s true) _).trans (hz _ _)
  have e2 : feynmanState V G P.orientation P.boundaryOrientation
        (x :: ⟨Sum.inl (true, j, leftTest W hpq a b s true),
          (((1 - (pa s : ℤ)).negOnePow : ℤ) : ℝ)⟩ :: liftList W hpq a b l) =
      (((1 - (pa s : ℤ)).negOnePow : ℤ) : StateRing) * feynmanState V G P.orientation
        P.boundaryOrientation (x :: residualPoint G true j (leftTest W hpq a b s true) ::
          liftList W hpq a b l) :=
    (apply_residual_cons (G := G) hf [x] (liftList W hpq a b l) true j
      (leftTest W hpq a b s true) _).trans (hz _ _)
  refine (derivation_testsDifferential_pair W _ x y _ _ hx hy l).trans ?_
  refine (congrArg₂ (fun u v => u + koszulSign StateRing (-1) ((G.variables ι).degree x.1) *
    (v + koszulSign StateRing (-1) ((G.variables ι).degree y.1) *
      derivation (residualDifferential W ι) (fun m => feynmanState V G P.orientation
        P.boundaryOrientation (x :: y :: liftList W hpq a b m)) l)) e1 e2).trans ?_
  rw [hdx, hdy, hk, hk]
  have hsq : (((pa s : ℤ).negOnePow : ℤ) : StateRing) *
      (((1 - (pa s : ℤ)).negOnePow : ℤ) : StateRing) = -1 := by
    rw [← Int.cast_mul, ← Units.val_mul, ← Int.negOnePow_add, add_sub_cancel]
    simp
  linear_combination (feynmanState V G P.orientation P.boundaryOrientation
      (x :: residualPoint G true j (leftTest W hpq a b s true) :: liftList W hpq a b l) +
    derivation (residualDifferential W ι) (fun m => feynmanState V G P.orientation
      P.boundaryOrientation (x :: y :: liftList W hpq a b m)) l) * hsq

variable [DecidableEq ι] (hn : n ≠ 0) {V}
  (hcme : V.SatisfiesCME) (hV : V.IsUnimodular) (hhidden : HiddenFacesVanish V W.gaugeData)
  (ha : ∀ s, Manifold.IsSmoothForm (𝓡∂ (n + 1)) (a s))
  (hb : ∀ s, Manifold.IsSmoothForm (𝓡∂ (n + 1)) (b s))
  (ha0 : ∀ s, ∀ y ∈ P.aPart, Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (a s) y = 0)
  (hb0 : ∀ s, ∀ y ∈ P.bPart, Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (b s) y = 0)

omit [Fintype S] [DecidableEq ι] in
include ha hb in
/-- The test forms are smooth. -/
theorem isSmoothForm_pairTestForms : ∀ t, Manifold.IsSmoothForm (𝓡∂ (n + 1)) (pairTestForms a b t)
  | Sum.inl s => ha s
  | Sum.inr s => hb s

omit [Fintype S] [DecidableEq ι] in
include ha0 hb0 in
/-- The test forms vanish on their parts of the boundary. -/
theorem pullback_pairTestForms : ∀ t, ∀ y ∉ (bif Sum.isRight t then P.aPart else P.bPart),
    Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (pairTestForms a b t) y = 0
  | Sum.inl s, y, hy => ha0 s y (by simpa [PolarisedManifold.bPart] using hy)
  | Sum.inr s, y, hy => hb0 s y (by simpa [PolarisedManifold.bPart] using hy)

include hn hcme hV hhidden ha hb ha0 hb0

/-- **The coordinates of the differentials of the products are exact.** -/
theorem coeff_sum_pairList_eq_master_contraction (K : ℕ)
    (l : List (W.gaugeData.variables ι).Point) :
    PowerSeries.coeff K (constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1 * ∑ j, ∑ s,
        ((((pa s : ℤ).negOnePow : ℤ) : StateRing) *
          feynmanState V (pairTests W hpq a b) P.orientation P.boundaryOrientation
            (pairList (liftList W hpq a b l) j (leftTest W hpq a b s true)
              (rightTest W hpq a b s false)) -
          feynmanState V (pairTests W hpq a b) P.orientation P.boundaryOrientation
            (pairList (liftList W hpq a b l) j (leftTest W hpq a b s false)
              (rightTest W hpq a b s true)))) =
      PowerSeries.coeff K (masterOperator V W.gaugeData P.boundaryOrientation
          (contraction W hpq a b V) l +
        constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1 *
          derivation (residualDifferential W ι) (contraction W hpq a b V) l) := by
  set G := pairTests W hpq a b
  set ψ := feynmanState V G P.orientation P.boundaryOrientation
  set c₁ : StateRing := constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1
  have hβ := isSmoothForm_pairTestForms a b ha hb
  have hG := isStokesGaugeData_withTests W (inA := Sum.isRight) (hp := pairBound hpq) hβ
  have hψ : ψ ∈ formalFunctionals (G.variables ι) StateRing :=
    feynmanState_mem_formalFunctionals hG.deg_le (hG.feynmanStateConverges V)
  set f : ι → S → List (W.gaugeData.variables ι).Point → StateRing := fun j s m =>
    ψ (pairList (liftList W hpq a b m) j (leftTest W hpq a b s false) (rightTest W hpq a b s false))
  set σ : S → StateRing := fun s => ((((pa s : ℤ) + 1).negOnePow : ℤ) : StateRing)
  have hξ : contraction W hpq a b V = ∑ j, ∑ s, σ s • f j s := by
    funext m
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rfl
  have hM : masterOperator V W.gaugeData P.boundaryOrientation (contraction W hpq a b V) l =
      ∑ j, ∑ s, σ s * masterOperator V W.gaugeData P.boundaryOrientation (f j s) l := by
    let L := IsLinearMap.mk' _
      (isFiniteLinear_masterOperator V W.gaugeData P.boundaryOrientation hn l).1
    show L _ = _
    rw [hξ, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    exact congrFun (StateScaling.masterOperator_smul (σ s) (f j s)) l
  have hD : derivation (residualDifferential W ι) (contraction W hpq a b V) l =
      ∑ j, ∑ s, σ s * derivation (residualDifferential W ι) (f j s) l := by
    refine (derivation_finset_sum _ Finset.univ (fun j m => ∑ s, σ s * f j s m) l).trans ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    refine (derivation_finset_sum _ Finset.univ (fun s m => σ s * f j s m) l).trans ?_
    exact Finset.sum_congr rfl fun s _ => congrFun (derivation_smul _ (σ s) (f j s)) l
  rw [hM, hD]
  simp only [Finset.mul_sum, map_sum, map_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun s _ => ?_
  have h := coeff_master_withTests_add_derivation_eq_zero W hcme hV hhidden hβ
    (pullback_pairTestForms a b ha0 hb0) (hp := pairBound hpq) K
    (pairList (liftList W hpq a b l) j (leftTest W hpq a b s false) (rightTest W hpq a b s false))
  rw [masterOperator_withTests_pair W V hn hβ rfl rfl (by
      rw [degree_rightTest, degree_leftTest, add_sub_cancel]; exact odd_one),
    derivation_pair W hpq a b V hψ j s l] at h
  have hσ : σ s = -(((pa s : ℤ).negOnePow : ℤ) : StateRing) := by
    simp [σ, Int.negOnePow_succ]
  have hsq : (((pa s : ℤ).negOnePow : ℤ) : StateRing) * (((pa s : ℤ).negOnePow : ℤ) : StateRing) =
      1 := by
    rw [← Int.cast_mul, ← Units.val_mul, ← Int.negOnePow_add, ← two_mul, Int.negOnePow_two_mul]
    simp
  rw [← sub_eq_zero, ← map_add, ← map_sub]
  refine Eq.trans (congrArg (PowerSeries.coeff K) (a₂ := σ s *
      (-masterOperator V W.gaugeData P.boundaryOrientation (f j s) l + c₁ *
        ((((pa s : ℤ).negOnePow : ℤ) : StateRing) *
            ψ (pairList (liftList W hpq a b l) j (leftTest W hpq a b s false)
              (rightTest W hpq a b s true)) -
          ψ (pairList (liftList W hpq a b l) j (leftTest W hpq a b s true)
              (rightTest W hpq a b s false)) -
          derivation (residualDifferential W ι) (f j s) l))) ?_) ?_
  · rw [hσ]
    linear_combination c₁ * ψ (pairList (liftList W hpq a b l) j (leftTest W hpq a b s false)
      (rightTest W hpq a b s true)) * hsq
  · rw [← zsmul_eq_mul, map_zsmul, h, smul_zero]

end QuantisationTheory.BVBFV
