/-
Products of two forms as exact terms on a space with test coordinates.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.ContractionProperties
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.TestVariation.Inclusion

/-!
# Contraction of pairs next to test coordinates

For a space with test coordinates for forms `β` and pairs of forms `a`, `b` with degrees adding up
to one less than that of a propagator, the coordinates of `da, b` and `a, db` in front of the state
with both families are `(ħ² Δ + Ω) ξ + (-1)^d i ħ D ξ`, with `ξ` the coordinates of `a` and `b` in
front and `D` the derivation of the differential of residual fields and test coordinates.  The
primitive `ξ` is formal, symmetric in the letters, of degree `-1` and vanishes on the dead
coordinates.

## Main definitions

* `QuantisationTheory.BVBFV.testsContraction`: the primitive.

## Main results

* `QuantisationTheory.BVBFV.coeff_sum_pairList_eq_master_testsContraction`
* `QuantisationTheory.BVBFV.testsContraction_properties`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} (W : ResidualSpace P)
  {T : Type} [Fintype T] {p : T → ℕ} {inA : T → Bool} {hp : ∀ t, p t ≤ n}
  {β : ∀ t, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (p t)]→L[ℝ] ℝ}
  {ι : Type}

section Joined

variable {U : Type} [Fintype U] {p' : U → ℕ} {inA' : U → Bool} {hp' : ∀ u, p' u ≤ n}
  {β' : ∀ u, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (p' u)]→L[ℝ] ℝ}

omit [Fintype T] [Fintype U] in
/-- Both families are smooth. -/
theorem isSmoothForm_joinedForms (hβ : ∀ t, Manifold.IsSmoothForm (𝓡∂ (n + 1)) (β t))
    (hβ' : ∀ u, Manifold.IsSmoothForm (𝓡∂ (n + 1)) (β' u)) :
    ∀ z, Manifold.IsSmoothForm (𝓡∂ (n + 1)) (joinedForms β β' z)
  | Sum.inl t => hβ t
  | Sum.inr u => hβ' u

omit [Fintype T] [Fintype U] in
/-- Both families vanish off their parts of the boundary. -/
theorem pullback_joinedForms
    (hβ0 : ∀ t, ∀ y ∉ (bif inA t then P.aPart else P.bPart),
      Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (β t) y = 0)
    (hβ0' : ∀ u, ∀ y ∉ (bif inA' u then P.aPart else P.bPart),
      Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (β' u) y = 0) :
    ∀ z, ∀ y ∉ (bif Sum.elim inA inA' z then P.aPart else P.bPart),
      Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (joinedForms β β' z) y = 0
  | Sum.inl t => hβ0 t
  | Sum.inr u => hβ0' u

/-- A formal functional with fixed entries in front is one of the variables of one family. -/
theorem comp_includeTests_mem_formalFunctionals
    {f : List ((joinedTests W inA hp β inA' hp' β').variables ι).Point → StateRing}
    (hf : f ∈ formalFunctionals ((joinedTests W inA hp β inA' hp' β').variables ι) StateRing)
    (pre₀ : List ((joinedTests W inA hp β inA' hp' β').variables ι).Point) :
    (fun l => f (pre₀ ++ l.map (includeTests W inA hp β inA' hp' β'))) ∈
      formalFunctionals ((withTests W inA hp β).variables ι) StateRing := by
  obtain ⟨h₁, h₂, h₃⟩ := hf
  refine ⟨fun pre post i v v' => ?_, fun pre post i c v => ?_, fun pre post x y => ?_⟩ <;>
    simp only [List.map_append, List.map_cons, ← List.append_assoc]
  · rcases i with ⟨d, j, r | ⟨t, e⟩⟩ | d
    · exact h₁ (pre₀ ++ pre.map (includeTests W inA hp β inA' hp' β'))
        (post.map (includeTests W inA hp β inA' hp' β')) (Sum.inl (d, j, Sum.inl r)) v v'
    · exact h₁ (pre₀ ++ pre.map (includeTests W inA hp β inA' hp' β'))
        (post.map (includeTests W inA hp β inA' hp' β'))
        (Sum.inl (d, j, Sum.inr (Sum.inl t, e))) v v'
    · exact h₁ (pre₀ ++ pre.map (includeTests W inA hp β inA' hp' β'))
        (post.map (includeTests W inA hp β inA' hp' β')) (Sum.inr d) v v'
  · rcases i with ⟨d, j, r | ⟨t, e⟩⟩ | d
    · exact h₂ (pre₀ ++ pre.map (includeTests W inA hp β inA' hp' β'))
        (post.map (includeTests W inA hp β inA' hp' β')) (Sum.inl (d, j, Sum.inl r)) c v
    · exact h₂ (pre₀ ++ pre.map (includeTests W inA hp β inA' hp' β'))
        (post.map (includeTests W inA hp β inA' hp' β'))
        (Sum.inl (d, j, Sum.inr (Sum.inl t, e))) c v
    · exact h₂ (pre₀ ++ pre.map (includeTests W inA hp β inA' hp' β'))
        (post.map (includeTests W inA hp β inA' hp' β')) (Sum.inr d) c v
  · rw [h₃ (pre₀ ++ pre.map (includeTests W inA hp β inA' hp' β'))
        (post.map (includeTests W inA hp β inA' hp' β')), degree_includeTests, degree_includeTests]

end Joined

variable (inA hp β) {S : Type} [Fintype S] {pa pb : S → ℕ} (hpq : ∀ s, pa s + pb s + 1 = n)
  (a : ∀ s, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (pa s)]→L[ℝ] ℝ)
  (b : ∀ s, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (pb s)]→L[ℝ] ℝ)

/-- The space with test coordinates for the family and for the pairs. -/
abbrev testsPairs : GaugeData n P.M P.N :=
  joinedTests W inA hp β Sum.isRight (pairBound hpq) (pairTestForms a b)

/-- The index of the coordinate of `a s`, or of its derivative. -/
abbrev testsLeft (s : S) (e : Bool) : (testsPairs W inA hp β hpq a b).Res :=
  Sum.inr (Sum.inr (Sum.inl s), e)

/-- The index of the coordinate of `b s`, or of its derivative. -/
abbrev testsRight (s : S) (e : Bool) : (testsPairs W inA hp β hpq a b).Res :=
  Sum.inr (Sum.inr (Sum.inr s), e)

/-- A list of variables with the test coordinates of the family. -/
abbrev testsLift (l : List ((withTests W inA hp β).variables ι).Point) :
    List ((testsPairs W inA hp β hpq a b).variables ι).Point :=
  l.map (includeTests W inA hp β Sum.isRight (pairBound hpq) (pairTestForms a b))

/-- **The primitive**: the coordinates of `a` and `b` in front of the state. -/
def testsContraction [Fintype ι] (V : Interaction n P.M ι)
    (l : List ((withTests W inA hp β).variables ι).Point) : StateRing :=
  ∑ j, ∑ s, ((((pa s : ℤ) + 1).negOnePow : ℤ) : StateRing) *
    feynmanState V (testsPairs W inA hp β hpq a b) P.orientation P.boundaryOrientation
      (pairList (testsLift W inA hp β hpq a b l) j (testsLeft W inA hp β hpq a b s false)
        (testsRight W inA hp β hpq a b s false))

/-- The degree of the coordinate of `b s`. -/
theorem degree_testsRight (j : ι) (s : S) :
    ((testsPairs W inA hp β hpq a b).variables ι).degree
      (residualPoint (testsPairs W inA hp β hpq a b) false j
        (testsRight W inA hp β hpq a b s false)).1 = pa s := by
  show (((n + 1 - (pb s + 0) : ℕ) : ℤ) - 2) = pa s
  have := hpq s
  omega

/-- The degree of the coordinate of `a s`. -/
theorem degree_testsLeft (j : ι) (s : S) :
    ((testsPairs W inA hp β hpq a b).variables ι).degree
      (residualPoint (testsPairs W inA hp β hpq a b) true j
        (testsLeft W inA hp β hpq a b s false)).1 = 1 - (pa s : ℤ) := by
  show 1 - ((pa s + 0 : ℕ) : ℤ) = _
  rw [add_zero]

variable [Fintype ι] (V : Interaction n P.M ι)

omit [Fintype ι] in
/-- The derivation on the coordinates of `a` and `b` in front. -/
theorem derivation_testsPair (hf : feynmanState V (testsPairs W inA hp β hpq a b) P.orientation
      P.boundaryOrientation ∈
        formalFunctionals ((testsPairs W inA hp β hpq a b).variables ι) StateRing)
    (j : ι) (s : S) (l : List ((withTests W inA hp β).variables ι).Point) :
    derivation (testsDifferential W (Sum.elim inA Sum.isRight) (joinedBound hp (pairBound hpq))
        (joinedForms β (pairTestForms a b)) ι)
        (feynmanState V (testsPairs W inA hp β hpq a b) P.orientation P.boundaryOrientation)
        (pairList (testsLift W inA hp β hpq a b l) j (testsLeft W inA hp β hpq a b s false)
          (testsRight W inA hp β hpq a b s false)) =
      (((pa s : ℤ).negOnePow : ℤ) : StateRing) *
          feynmanState V (testsPairs W inA hp β hpq a b) P.orientation P.boundaryOrientation
            (pairList (testsLift W inA hp β hpq a b l) j (testsLeft W inA hp β hpq a b s false)
              (testsRight W inA hp β hpq a b s true)) -
        feynmanState V (testsPairs W inA hp β hpq a b) P.orientation P.boundaryOrientation
          (pairList (testsLift W inA hp β hpq a b l) j (testsLeft W inA hp β hpq a b s true)
            (testsRight W inA hp β hpq a b s false)) -
        derivation (testsDifferential W inA hp β ι)
          (fun m => feynmanState V (testsPairs W inA hp β hpq a b) P.orientation
            P.boundaryOrientation (pairList (testsLift W inA hp β hpq a b m) j
              (testsLeft W inA hp β hpq a b s false)
              (testsRight W inA hp β hpq a b s false))) l := by
  set D := testsDifferential W (Sum.elim inA Sum.isRight) (joinedBound hp (pairBound hpq))
    (joinedForms β (pairTestForms a b)) ι
  set G := testsPairs W inA hp β hpq a b
  set L := testsLeft W inA hp β hpq a b s
  set R := testsRight W inA hp β hpq a b s
  set x := residualPoint G false j (R false)
  set y := residualPoint G true j (L false)
  have hdx : (G.variables ι).degree x.1 = pa s := degree_testsRight W inA hp β hpq a b j s
  have hdy : (G.variables ι).degree y.1 = 1 - (pa s : ℤ) := degree_testsLeft W inA hp β hpq a b j s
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
  have hx := happ false (R false) (R true) rfl
  have hy := happ true (L false) (L true) rfl
  have hz : ∀ (z : ℤ) (u : StateRing), ((z : ℝ)) • u = (z : StateRing) * u := fun z u => by
    rw [Int.cast_smul_eq_zsmul, zsmul_eq_mul]
  rw [hdx] at hx
  rw [hdy] at hy
  have hk : ∀ d : ℤ, koszulSign StateRing (-1) d = ((d.negOnePow : ℤ) : StateRing) := fun d => by
    rw [koszulSign, neg_one_mul, Int.negOnePow_neg]
  set ψ := feynmanState V G P.orientation P.boundaryOrientation
  set A := testsLift W inA hp β hpq a b l
  have e1 : ψ (⟨Sum.inl (false, j, R true), (((pa s : ℤ).negOnePow : ℤ) : ℝ)⟩ :: y :: A) =
      (((pa s : ℤ).negOnePow : ℤ) : StateRing) *
        ψ (residualPoint G false j (R true) :: y :: A) :=
    (apply_residual_cons (G := G) hf [] (y :: A) false j (R true) _).trans (hz _ _)
  have e2 : ψ (x :: ⟨Sum.inl (true, j, L true), (((1 - (pa s : ℤ)).negOnePow : ℤ) : ℝ)⟩ :: A) =
      (((1 - (pa s : ℤ)).negOnePow : ℤ) : StateRing) *
        ψ (x :: residualPoint G true j (L true) :: A) :=
    (apply_residual_cons (G := G) hf [x] A true j (L true) _).trans (hz _ _)
  refine (derivation_testsDifferential_tests_pair W ψ x y _ _ hx hy l).trans ?_
  refine (congrArg₂ (fun u v => u + koszulSign StateRing (-1) ((G.variables ι).degree x.1) *
    (v + koszulSign StateRing (-1) ((G.variables ι).degree y.1) *
      derivation (testsDifferential W inA hp β ι)
        (fun m => ψ (x :: y :: testsLift W inA hp β hpq a b m)) l)) e1 e2).trans ?_
  rw [hdx, hdy, hk, hk]
  have hsq : (((pa s : ℤ).negOnePow : ℤ) : StateRing) *
      (((1 - (pa s : ℤ)).negOnePow : ℤ) : StateRing) = -1 := by
    rw [← Int.cast_mul, ← Units.val_mul, ← Int.negOnePow_add, add_sub_cancel]
    simp
  linear_combination (ψ (x :: residualPoint G true j (L true) :: A) +
    derivation (testsDifferential W inA hp β ι)
      (fun m => ψ (x :: y :: testsLift W inA hp β hpq a b m)) l) * hsq

variable [DecidableEq ι] (hn : n ≠ 0) {V}
  (hcme : V.SatisfiesCME) (hV : V.IsUnimodular) (hhidden : HiddenFacesVanish V W.gaugeData)
  (hβ : ∀ t, Manifold.IsSmoothForm (𝓡∂ (n + 1)) (β t))
  (hβ0 : ∀ t, ∀ y ∉ (bif inA t then P.aPart else P.bPart),
    Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (β t) y = 0)
  (ha : ∀ s, Manifold.IsSmoothForm (𝓡∂ (n + 1)) (a s))
  (hb : ∀ s, Manifold.IsSmoothForm (𝓡∂ (n + 1)) (b s))
  (ha0 : ∀ s, ∀ y ∈ P.aPart, Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (a s) y = 0)
  (hb0 : ∀ s, ∀ y ∈ P.bPart, Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (b s) y = 0)

include hn hcme hV hhidden hβ hβ0 ha hb ha0 hb0

/-- **The coordinates of the differentials of the products are exact.** -/
theorem coeff_sum_pairList_eq_master_testsContraction (K : ℕ)
    (l : List ((withTests W inA hp β).variables ι).Point) :
    PowerSeries.coeff K (constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1 * ∑ j, ∑ s,
        ((((pa s : ℤ).negOnePow : ℤ) : StateRing) *
          feynmanState V (testsPairs W inA hp β hpq a b) P.orientation P.boundaryOrientation
            (pairList (testsLift W inA hp β hpq a b l) j (testsLeft W inA hp β hpq a b s true)
              (testsRight W inA hp β hpq a b s false)) -
          feynmanState V (testsPairs W inA hp β hpq a b) P.orientation P.boundaryOrientation
            (pairList (testsLift W inA hp β hpq a b l) j (testsLeft W inA hp β hpq a b s false)
              (testsRight W inA hp β hpq a b s true)))) =
      PowerSeries.coeff K (masterOperator V (withTests W inA hp β) P.boundaryOrientation
          (testsContraction W inA hp β hpq a b V) l +
        constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1 *
          derivation (testsDifferential W inA hp β ι)
            (testsContraction W inA hp β hpq a b V) l) := by
  set G := testsPairs W inA hp β hpq a b
  set ψ := feynmanState V G P.orientation P.boundaryOrientation
  set c₁ : StateRing := constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1
  set D := testsDifferential W inA hp β ι
  have hpair := isSmoothForm_pairTestForms a b ha hb
  have hG := isStokesGaugeData_withTests W (inA := Sum.elim inA Sum.isRight)
    (hp := joinedBound hp (pairBound hpq)) (isSmoothForm_joinedForms hβ hpair)
  have hψ : ψ ∈ formalFunctionals (G.variables ι) StateRing :=
    feynmanState_mem_formalFunctionals hG.deg_le (hG.feynmanStateConverges V)
  set f : ι → S → List ((withTests W inA hp β).variables ι).Point → StateRing := fun j s m =>
    ψ (pairList (testsLift W inA hp β hpq a b m) j (testsLeft W inA hp β hpq a b s false)
      (testsRight W inA hp β hpq a b s false))
  set σ : S → StateRing := fun s => ((((pa s : ℤ) + 1).negOnePow : ℤ) : StateRing)
  have hξ : testsContraction W inA hp β hpq a b V = ∑ j, ∑ s, σ s • f j s := by
    funext m
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rfl
  have hM : masterOperator V (withTests W inA hp β) P.boundaryOrientation
      (testsContraction W inA hp β hpq a b V) l =
      ∑ j, ∑ s, σ s *
        masterOperator V (withTests W inA hp β) P.boundaryOrientation (f j s) l := by
    let L := IsLinearMap.mk' _
      (isFiniteLinear_masterOperator V (withTests W inA hp β) P.boundaryOrientation hn l).1
    show L _ = _
    rw [hξ, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    exact congrFun (StateScaling.masterOperator_smul (σ s) (f j s)) l
  have hD : derivation D (testsContraction W inA hp β hpq a b V) l =
      ∑ j, ∑ s, σ s * derivation D (f j s) l := by
    refine (derivation_finset_sum _ Finset.univ (fun j m => ∑ s, σ s * f j s m) l).trans ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    refine (derivation_finset_sum _ Finset.univ (fun s m => σ s * f j s m) l).trans ?_
    exact Finset.sum_congr rfl fun s _ => congrFun (derivation_smul _ (σ s) (f j s)) l
  rw [hM, hD]
  simp only [Finset.mul_sum, map_sum, map_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun s _ => ?_
  have h := coeff_master_withTests_add_derivation_eq_zero W (inA := Sum.elim inA Sum.isRight)
    hcme hV hhidden (isSmoothForm_joinedForms hβ hpair)
    (pullback_joinedForms hβ0 (pullback_pairTestForms a b ha0 hb0))
    (hp := joinedBound hp (pairBound hpq)) K
    (pairList (testsLift W inA hp β hpq a b l) j (testsLeft W inA hp β hpq a b s false)
      (testsRight W inA hp β hpq a b s false))
  rw [masterOperator_tests_pair W V hn hβ hpair rfl rfl (by
      rw [degree_testsRight, degree_testsLeft, add_sub_cancel]; exact odd_one),
    derivation_testsPair W inA hp β hpq a b V hψ j s l] at h
  have hσ : σ s = -(((pa s : ℤ).negOnePow : ℤ) : StateRing) := by
    simp [σ, Int.negOnePow_succ]
  have hsq : (((pa s : ℤ).negOnePow : ℤ) : StateRing) * (((pa s : ℤ).negOnePow : ℤ) : StateRing) =
      1 := by
    rw [← Int.cast_mul, ← Units.val_mul, ← Int.negOnePow_add, ← two_mul, Int.negOnePow_two_mul]
    simp
  rw [← sub_eq_zero, ← map_add, ← map_sub]
  refine Eq.trans (congrArg (PowerSeries.coeff K) (a₂ := σ s *
      (-masterOperator V (withTests W inA hp β) P.boundaryOrientation (f j s) l + c₁ *
        ((((pa s : ℤ).negOnePow : ℤ) : StateRing) *
            ψ (pairList (testsLift W inA hp β hpq a b l) j (testsLeft W inA hp β hpq a b s false)
              (testsRight W inA hp β hpq a b s true)) -
          ψ (pairList (testsLift W inA hp β hpq a b l) j (testsLeft W inA hp β hpq a b s true)
              (testsRight W inA hp β hpq a b s false)) -
          derivation D (f j s) l))) ?_) ?_
  · rw [hσ]
    linear_combination c₁ * ψ (pairList (testsLift W inA hp β hpq a b l) j
      (testsLeft W inA hp β hpq a b s false) (testsRight W inA hp β hpq a b s true)) * hsq
  · rw [← zsmul_eq_mul, map_zsmul, h, smul_zero]

omit hn hcme hV hhidden hβ0 ha0 hb0 [DecidableEq ι]

/-- **The contraction is a primitive**: formal, symmetric in the letters, of degree `-1` and zero
on the dead coordinates. -/
theorem testsContraction_properties :
    testsContraction W inA hp β hpq a b V ∈
        formalFunctionals ((withTests W inA hp β).variables ι) StateRing ∧
      IsWordSymmetric (withTests W inA hp β) (testsContraction W inA hp β hpq a b V) ∧
      HasDegree (-1) (testsContraction W inA hp β hpq a b V) ∧
      ∀ l i (te : T × Bool), (∃ x ∈ l, x.1 = Sum.inl (inA te.1, i, Sum.inr te)) →
        testsContraction W inA hp β hpq a b V l = 0 := by
  set G := testsPairs W inA hp β hpq a b
  have hG := isStokesGaugeData_withTests W (inA := Sum.elim inA Sum.isRight)
    (hp := joinedBound hp (pairBound hpq))
    (isSmoothForm_joinedForms hβ (isSmoothForm_pairTestForms a b ha hb))
  have hψ : feynmanState V G P.orientation P.boundaryOrientation ∈
      formalFunctionals (G.variables ι) StateRing :=
    feynmanState_mem_formalFunctionals hG.deg_le (hG.feynmanStateConverges V)
  refine ⟨?_, fun pre post c u v x y q α => ?_, fun l hl => ?_, fun l i te h => ?_⟩
  · rw [show testsContraction W inA hp β hpq a b V = ∑ j, ∑ s,
        ((((pa s : ℤ) + 1).negOnePow : ℤ) : StateRing) •
        fun l => feynmanState V G P.orientation P.boundaryOrientation
          (pairList (testsLift W inA hp β hpq a b l) j (testsLeft W inA hp β hpq a b s false)
            (testsRight W inA hp β hpq a b s false)) by
      funext l; simp [testsContraction, Finset.sum_apply, G]]
    exact Submodule.sum_mem _ fun j _ => Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _
      (comp_includeTests_mem_formalFunctionals W hψ
        [residualPoint _ false j (testsRight W inA hp β hpq a b s false),
          residualPoint _ true j (testsLeft W inA hp β hpq a b s false)])
  · simp only [testsContraction, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun s _ => ?_
    rw [mul_left_comm]
    refine congrArg (_ * ·) ?_
    simp only [pairList, testsLift, List.map_append, List.map_cons]
    exact isWordSymmetric_feynmanState V G hG.deg_le P.orientation P.boundaryOrientation
      (residualPoint _ false j (testsRight W inA hp β hpq a b s false) ::
        residualPoint _ true j (testsLeft W inA hp β hpq a b s false) :: pre.map _)
      (post.map _) c u v x y q α
  · refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun s _ => mul_eq_zero_of_right _ ?_
    refine hasDegree_feynmanState P.orientation P.boundaryOrientation hG.deg_le _ fun h => hl ?_
    simp only [pairList, GradedSpace.listDegree, List.map_cons, List.sum_cons] at h
    rw [degree_testsRight W inA hp β hpq a b j s, degree_testsLeft W inA hp β hpq a b j s] at h
    have := listDegree_map_includeTests (inA' := Sum.isRight) (hp' := pairBound hpq)
      (β' := pairTestForms a b) W l
    simp only [GradedSpace.listDegree] at this h ⊢
    rw [← this]
    linarith [h]
  · refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun s _ => mul_eq_zero_of_right _ ?_
    obtain ⟨⟨z, w⟩, hx, hz⟩ := h
    obtain rfl := hz
    refine feynmanState_withTests_dead W V (i := i) (te := (Sum.inl te.1, te.2))
      ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hx)), ?_⟩
    rfl

end QuantisationTheory.BVBFV
