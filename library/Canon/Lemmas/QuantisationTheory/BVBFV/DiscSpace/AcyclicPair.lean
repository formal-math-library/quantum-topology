/-
An acyclic pair of coordinates added to cohomological residual fields.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.PrimitiveForms
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Forms
import Canon.Lemmas.FieldTheory.BVBFV.CohomologyPairing
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.SmoothPairForm
import Canon.Lemmas.FieldTheoryResults.BV.CrossPrimitive

/-!
# An acyclic pair of residual coordinates

Let `W` be a space of residual fields with zero differential, `α` a form of degree `p` vanishing on
`∂₁M` and `β` one of degree `n - p` vanishing on `∂₂M`, both orthogonal to the forms of `W`, with
`∫ β ∧ dα = 1`.  The forms `α`, `dα` and their duals `± dβ`, `β` added to those of `W` are again a
space of residual fields, of the same cohomology, whose differential is one from the first new
coordinate to the second: the propagator changes by a multiple of `α × β`.

## Main results

* `QuantisationTheory.BVBFV.AcyclicPair.exists_acyclicPair`: the larger space.

This file contains lemmas and auxiliary definitions only.
-/

open Set
open scoped Manifold ContDiff
open Manifold Manifold.LocalCohomology FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.AcyclicPair

open _root_.BVBFV

variable {n : ℕ} {P : PolarisedManifold n}

/-- The exterior derivative keeps Dirichlet conditions on a union of boundary components. -/
theorem extDeriv_mem_relativeForms {s : Set P.N} (hs : IsClopen s) {q : ℕ}
    (ν : relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl s q) :
    Manifold.extDeriv (𝓡∂ (n + 1)) ν.1 ∈ relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl s (q + 1) := by
  obtain ⟨hR, hR', hd, hb⟩ :=
    isClosed_image_and_boundary_eq P.incl_spec.2.1 P.incl_spec.1 s hs
  have hRb : P.incl '' s ⊆ (𝓡∂ (n + 1)).boundary P.M := hb ▸ subset_union_left
  have hRo := eventually_mem_of_boundary_eq_union hR' hd hb
  refine (mem_relativeForms_iff P.smooth_incl P.incl_spec.2.1.subset P.incl_spec.2.2 s).2
    fun x _ => ⟨ν.2.1.extDeriv.contDiffWithinAt x, ?_⟩
  exact isStableUnderExtDeriv_tangentialZero hRb hRo q univ isOpen_univ ν.1
    ((mem_relativeForms_iff P.smooth_incl P.incl_spec.2.1.subset P.incl_spec.2.2 s).1 ν.2) x
    (mem_univ x)

/-- Renaming the degree keeps Dirichlet conditions. -/
theorem castForm_mem_relativeForms {s : Set P.N} {i j : ℕ} (h : i = j)
    (ν : relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl s i) :
    castForm h ν.1 ∈ relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl s j := by
  subst h
  exact ν.2

/-- Renaming the degree of the first factor does not change the integral. -/
theorem wedgeIntegral_castForm_left {i i' j : ℕ} (h : i = i')
    (η : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin i]→L[ℝ] ℝ)
    (ζ : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin j]→L[ℝ] ℝ) :
    P.wedgeIntegral (castForm h η) ζ = P.wedgeIntegral η ζ := by
  subst h
  rfl

/-- The integral with first factor zero. -/
theorem wedgeIntegral_zero_left {i j : ℕ}
    (ζ : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin j]→L[ℝ] ℝ) :
    P.wedgeIntegral (0 : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin i]→L[ℝ] ℝ) ζ = 0 := by
  simpa [PolarisedManifold.wedgeIntegral] using
    integral_wedgeForms_smul_left P.orientation 0 (0 : (x : P.M) →
      TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin i]→L[ℝ] ℝ) ζ

/-- The integral with second factor zero. -/
theorem wedgeIntegral_zero_right {i j : ℕ}
    (η : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin i]→L[ℝ] ℝ) :
    P.wedgeIntegral η (0 : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin j]→L[ℝ] ℝ) = 0 := by
  simpa [PolarisedManifold.wedgeIntegral] using
    integral_wedgeForms_smul_right P.orientation 0 η (0 : (x : P.M) →
      TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin j]→L[ℝ] ℝ)

/-- Stokes' formula for forms with Dirichlet conditions on the two parts of the boundary. -/
theorem wedgeIntegral_extDeriv {i j : ℕ} (h : i + j = n)
    (β : relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.bPart i)
    (α : relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart j) :
    P.wedgeIntegral (Manifold.extDeriv (𝓡∂ (n + 1)) β.1) α.1 =
      -((-1 : ℝ) ^ i * P.wedgeIntegral β.1 (Manifold.extDeriv (𝓡∂ (n + 1)) α.1)) :=
  pairing_extDeriv_left P.isStokesPair
    (show i + j + 1 = Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) by
      rw [finrank_euclideanSpace_fin]; omega) isOpen_univ
    ((mem_relativeForms_iff P.smooth_incl P.incl_spec.2.1.subset P.incl_spec.2.2 _).1 β.2)
    ⟨(mem_relativeForms_iff P.smooth_incl P.incl_spec.2.1.subset P.incl_spec.2.2 _).1 α.2,
      univ, isCompact_univ, subset_rfl, fun x hx => absurd (mem_univ x) hx⟩

variable (W : ResidualSpace P)

/-- With zero differential the forms of the `A`-fields are closed. -/
theorem extDeriv_chi_of_zero (hD : ∀ r s, W.differential r s = 0) (r : W.Res) :
    Manifold.extDeriv (𝓡∂ (n + 1)) (W.chi r).1 = 0 :=
  funext fun x => ContinuousAlternatingMap.ext fun w =>
    (W.extDeriv_chi r x w).trans (Finset.sum_eq_zero fun s _ => by rw [hD r s, zero_mul])

/-- With zero differential the forms of the `B`-fields are closed. -/
theorem extDeriv_chiDual_of_zero (hD : ∀ r s, W.differential r s = 0) (r : W.Res) :
    Manifold.extDeriv (𝓡∂ (n + 1)) (W.chiDual r).1 = 0 :=
  funext fun x => ContinuousAlternatingMap.ext fun w =>
    (W.extDeriv_chiDual r x w).trans
      (Finset.sum_eq_zero fun s _ => by rw [hD s r, mul_zero, zero_mul])

variable {p : ℕ} (α : relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart p)
  (β : relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.bPart (n + 1 - (p + 1))) (hp : p ≤ n)

/-- The degrees with the new pair, `p` and `p + 1`. -/
def pairDeg (p : ℕ) : W.Res ⊕ Bool → ℕ
  | .inl r => W.deg r
  | .inr false => p
  | .inr true => p + 1

/-- The forms of the `A`-fields with the new pair, `α` and `dα`. -/
def pairChi : ∀ r, relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart (pairDeg W p r)
  | .inl r => W.chi r
  | .inr false => α
  | .inr true => ⟨_, extDeriv_mem_relativeForms P.isClopen_aPart α⟩

include hp in
/-- The degree of the dual of `α`. -/
theorem dual_degree : n + 1 - (p + 1) + 1 = n + 1 - p := by omega

/-- The forms of the `B`-fields with the new pair, `± dβ` and `β`. -/
def pairChiDual :
    ∀ r, relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.bPart (n + 1 - pairDeg W p r)
  | .inl r => W.chiDual r
  | .inr false => (-1 : ℝ) ^ (n + 1 + p) •
      ⟨_, castForm_mem_relativeForms (dual_degree hp)
        ⟨_, extDeriv_mem_relativeForms P.isClopen_aPart.compl β⟩⟩
  | .inr true => β

/-- The differential of the pair. -/
def acyclicDifferential : W.Res ⊕ Bool → W.Res ⊕ Bool → ℝ
  | .inr false, .inr true => 1
  | _, _ => 0

/-- The correction of the propagator. -/
def propagatorShift : P.PairForm n :=
  (-(-1 : ℝ) ^ (n + (n + 1) * (p + 1))) •
    castForm (show p + (n + 1 - (p + 1)) = n by omega) (externalWedge α.1 β.1)

/-- The value of a renamed multiple in a list of one form. -/
theorem wedgeValue_smul_castForm {i j : ℕ} (h : i = j) (c : ℝ)
    (η : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin i]→L[ℝ] ℝ) (x : P.M)
    (w : Fin i → EuclideanSpace ℝ (Fin (n + 1))) :
    wedgeValue [⟨j, (c • castForm h η) x⟩] w = c * η x w := by
  subst h
  exact wedgeValue_singleton_apply (V := EuclideanSpace ℝ (Fin (n + 1))) ((c • η) x) w

/-- Renaming the degree does not change the value on pairs. -/
theorem crossValue_castForm {i j j' N : ℕ} (h : j = j')
    (a : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin i]→L[ℝ] ℝ)
    (η : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin j]→L[ℝ] ℝ) (y : P.M)
    (w : Fin N → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) :
    crossValue a (castForm h η y) w = crossValue a (η y) w := by
  subst h
  rfl

/-- The value on pairs is homogeneous in the second factor. -/
theorem crossValue_smul {i j N : ℕ} (h : i + j = N) (c : ℝ)
    (a : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin i]→L[ℝ] ℝ)
    (b : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin j]→L[ℝ] ℝ) (x : P.M × P.M)
    (w : Fin N → TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) x) :
    crossValue (a x.1) ((c • b) x.2) w = c * crossValue (a x.1) (b x.2) w := by
  rw [crossValue_eq_externalWedge h, crossValue_eq_externalWedge h, externalWedge_smul_right,
    castForm_smul]
  rfl

/-- The value of a renamed sum. -/
theorem castForm_add_smul_eval {q₁ q m : ℕ} (h₁ : q₁ = q) (h : q = m) (h₂ : q₁ = m) (c : ℝ)
    (A : P.PairForm q₁) (B : P.PairForm q) (x : P.M × P.M)
    (v : Fin m → TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) x) :
    castForm h (castForm h₁ A + c • B) x v = castForm h₂ A x v + c * castForm h B x v := by
  subst h₁ h
  rfl

include hp in
/-- The derivative of the correction. -/
theorem extDeriv_propagatorShift (x : P.M × P.M)
    (w : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) :
    Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (propagatorShift α β hp) x w =
      -(-1 : ℝ) ^ (n + (n + 1) * (p + 1)) *
        (crossValue (Manifold.extDeriv (𝓡∂ (n + 1)) α.1 x.1) (β.1 x.2) w +
          (-1) ^ p * crossValue (α.1 x.1) (Manifold.extDeriv (𝓡∂ (n + 1)) β.1 x.2) w) := by
  rw [crossValue_eq_externalWedge (show p + 1 + (n + 1 - (p + 1)) = n + 1 by omega)
      (Manifold.extDeriv (𝓡∂ (n + 1)) α.1) β.1 x w,
    crossValue_eq_externalWedge (show p + (n + 1 - (p + 1) + 1) = n + 1 by omega)
      α.1 (Manifold.extDeriv (𝓡∂ (n + 1)) β.1) x w,
    propagatorShift, Manifold.extDeriv_smul, FieldTheoryResults.BV.extDeriv_castForm,
    extDeriv_externalWedge α.2.1 β.2.1]
  exact congrArg (-(-1 : ℝ) ^ (n + (n + 1) * (p + 1)) * ·)
    (castForm_add_smul_eval _ _ _ _ _ _ x w)

theorem isSmoothForm_propagatorShift :
    IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (propagatorShift α β hp) := by
  have h : ∀ {i j : ℕ} (e : i = j) {η : P.PairForm i},
      IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) η →
        IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (castForm e η) := by
    rintro i j rfl η hη
    exact hη
  exact (h _ (isSmoothForm_externalWedge α.2.1 β.2.1)).const_smul _

/-- The correction vanishes with the first point on `∂₁M`. -/
theorem propagatorShift_aPart (z : P.N) (hz : z ∈ P.aPart) (y : P.M)
    (u : Fin n → TangentSpace (𝓡 n) z) (w : Fin n → TangentSpace (𝓡∂ (n + 1)) y) :
    propagatorShift α β hp (P.incl z, y)
      (fun i => (mfderiv (𝓡 n) (𝓡∂ (n + 1)) P.incl z (u i), w i)) = 0 := by
  refine mul_eq_zero_of_right _ ((crossValue_eq_externalWedge _ α.1 β.1 _ _).symm.trans ?_)
  let A : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ]
      EuclideanSpace ℝ (Fin (n + 1)) :=
    (show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) from
      mfderiv (𝓡 n) (𝓡∂ (n + 1)) P.incl z).comp (ContinuousLinearMap.fst ℝ _ _)
  have hA : (show EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin p]→L[ℝ] ℝ from
      α.1 (P.incl z)).compContinuousLinearMap A = 0 :=
    ContinuousAlternatingMap.ext fun v => DFunLike.congr_fun (α.2.2 z hz) fun i => (v i).1
  exact crossValue_eq_zero_left _ (β.1 y) A (ContinuousLinearMap.snd ℝ _ _) hA
    fun i => (u i, w i)

/-- The correction vanishes with the second point on `∂₂M`. -/
theorem propagatorShift_bPart (z : P.N) (hz : z ∈ P.bPart) (x : P.M)
    (u : Fin n → TangentSpace (𝓡 n) z) (w : Fin n → TangentSpace (𝓡∂ (n + 1)) x) :
    propagatorShift α β hp (x, P.incl z)
      (fun i => (w i, mfderiv (𝓡 n) (𝓡∂ (n + 1)) P.incl z (u i))) = 0 := by
  refine mul_eq_zero_of_right _ ((crossValue_eq_externalWedge _ α.1 β.1 _ _).symm.trans ?_)
  let B : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin (n + 1)) :=
    (show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) from
      mfderiv (𝓡 n) (𝓡∂ (n + 1)) P.incl z).comp (ContinuousLinearMap.snd ℝ _ _)
  have hB : (show EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (n + 1 - (p + 1))]→L[ℝ] ℝ from
      β.1 (P.incl z)).compContinuousLinearMap B = 0 :=
    ContinuousAlternatingMap.ext fun v => DFunLike.congr_fun (β.2.2 z hz) fun i => (v i).2
  exact crossValue_eq_zero_right (α.1 x) _ (ContinuousLinearMap.fst ℝ _ _) B hB
    fun i => (w i, u i)

variable (hD : ∀ r s, W.differential r s = 0)
  (h1 : P.wedgeIntegral β.1 (Manifold.extDeriv (𝓡∂ (n + 1)) α.1) = 1)
  (h2 : ∀ r, W.deg r = p → P.wedgeIntegral (W.chiDual r).1 α.1 = 0)
  (h3 : ∀ s, W.deg s = p + 1 → P.wedgeIntegral β.1 (W.chi s).1 = 0)

include hD h1 h2 h3 in
/-- The new families are dual. -/
theorem pair_duality (r s : W.Res ⊕ Bool) (h : pairDeg W p r = pairDeg W p s) :
    (r = s → P.wedgeIntegral (pairChiDual W β hp r).1 (pairChi W α s).1 = 1) ∧
      (r ≠ s → P.wedgeIntegral (pairChiDual W β hp r).1 (pairChi W α s).1 = 0) := by
  have hzero : ∀ (c : ℝ) {j : ℕ}
      (ζ : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin j]→L[ℝ] ℝ),
      P.wedgeIntegral (c • castForm (dual_degree hp) (Manifold.extDeriv (𝓡∂ (n + 1)) β.1)) ζ =
        c * P.wedgeIntegral (Manifold.extDeriv (𝓡∂ (n + 1)) β.1) ζ := fun c j ζ =>
    (integral_wedgeForms_smul_left P.orientation c _ ζ).trans
      (congrArg (c * ·) (wedgeIntegral_castForm_left _ _ _))
  rcases r with r | (_ | _) <;> rcases s with s | (_ | _) <;> simp only [pairDeg] at h
  · exact ⟨fun e => (W.duality r s h).1 (Sum.inl.inj e),
      fun e => (W.duality r s h).2 fun e' => e (congrArg Sum.inl e')⟩
  · exact ⟨fun e => (Sum.inl_ne_inr e).elim, fun _ => h2 r h⟩
  · refine ⟨fun e => (Sum.inl_ne_inr e).elim, fun _ => ?_⟩
    have e := wedgeIntegral_extDeriv (show n + 1 - W.deg r + p = n by omega) (W.chiDual r) α
    rw [extDeriv_chiDual_of_zero W hD r, wedgeIntegral_zero_left] at e
    exact (mul_eq_zero.1 (neg_eq_zero.1 e.symm)).resolve_left (by simp)
  · refine ⟨fun e => (Sum.inr_ne_inl e).elim, fun _ => ?_⟩
    refine (hzero _ _).trans (mul_eq_zero_of_right _ ?_)
    show P.wedgeIntegral (Manifold.extDeriv (𝓡∂ (n + 1)) β.1) (W.chi s).1 = 0
    rw [wedgeIntegral_extDeriv (show n + 1 - (p + 1) + W.deg s = n by omega) β (W.chi s),
      extDeriv_chi_of_zero W hD s, wedgeIntegral_zero_right, mul_zero, neg_zero]
  · refine ⟨fun _ => ?_, fun e => absurd rfl e⟩
    refine (hzero _ _).trans ?_
    show _ * P.wedgeIntegral (Manifold.extDeriv (𝓡∂ (n + 1)) β.1) α.1 = 1
    rw [wedgeIntegral_extDeriv (show n + 1 - (p + 1) + p = n by omega) β α, h1, mul_one, mul_neg,
      ← pow_add, Odd.neg_one_pow (show Odd (n + 1 + p + (n + 1 - (p + 1))) from ⟨n, by omega⟩),
      neg_neg]
  · omega
  · exact ⟨fun e => (Sum.inr_ne_inl e).elim, fun _ => h3 s h.symm⟩
  · omega
  · exact ⟨fun _ => h1, fun e => absurd rfl e⟩

include hD in
/-- The forms of homogeneous coefficients are closed. -/
theorem formA_mem_ker {q : ℕ} {b : W.Res → ℝ} (hb : IsHomogeneous W q b) :
    formA W q b ∈ LinearMap.ker
      (relativeExtDerivLinear (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart q) := by
  have hbd : differentialA W b = 0 := funext fun s => by
    rw [differentialA_apply]
    exact Finset.sum_eq_zero fun r _ => by rw [hD r s, mul_zero]
  refine LinearMap.mem_ker.2 ?_
  rw [extDeriv_formA W q b hb, hbd, map_zero]
  rfl

include hD in
/-- With zero differential coefficients of the class zero vanish. -/
theorem eq_zero_of_classA_formA {q : ℕ} {b : W.Res → ℝ} (hb : IsHomogeneous W q b)
    (h0 : P.classA q ⟨formA W q b, formA_mem_ker W hD hb⟩ = 0) : b = 0 := by
  obtain ⟨c, hc⟩ := W.exists_primitive q b ⟨formA W q b, formA_mem_ker W hD hb⟩ hb
    (fun x w => formA_apply W q b x w) h0
  exact funext fun r =>
    (hc r).symm.trans (Finset.sum_eq_zero fun s _ => by rw [hD s r, mul_zero])

/-- The form of coefficients with the new pair, by parts. -/
theorem pair_sum (q : ℕ) (a : W.Res ⊕ Bool → ℝ) (x : P.M)
    (w : Fin q → EuclideanSpace ℝ (Fin (n + 1))) :
    ∑ r, a r * wedgeValue [⟨pairDeg W p r, (pairChi W α r).1 x⟩] w =
      (formA W q fun r => a (.inl r)).1 x w +
        (a (.inr false) *
            wedgeValue [⟨pairDeg W p (.inr false), (pairChi W α (.inr false)).1 x⟩] w +
          a (.inr true) *
            wedgeValue [⟨pairDeg W p (.inr true), (pairChi W α (.inr true)).1 x⟩] w) := by
  rw [Fintype.sum_sum_type, Fintype.sum_bool, formA_apply]
  exact congrArg₂ (· + ·) rfl (add_comm _ _)

include hD h1 in
/-- In degree `p` a closed combination of class zero is zero. -/
theorem pair_coefficients_self (a : W.Res ⊕ Bool → ℝ) (θ : P.closedA p)
    (ha : ∀ r, pairDeg W p r ≠ p → a r = 0)
    (hv : ∀ x (w : Fin p → EuclideanSpace ℝ (Fin (n + 1))),
      θ.1.1 x w = ∑ r, a r * wedgeValue [⟨pairDeg W p r, (pairChi W α r).1 x⟩] w)
    (h0 : P.classA p θ = 0) : a (.inr false) = 0 ∧ ∀ r, a (.inl r) = 0 := by
  have hb : IsHomogeneous W p fun r => a (.inl r) := fun r hr => ha (.inl r) hr
  have ht : a (.inr true) = 0 := ha (.inr true) (by simp [pairDeg])
  have e : θ.1 = formA W p (fun r => a (.inl r)) + a (.inr false) • α := by
    refine Subtype.ext (funext fun x => ContinuousAlternatingMap.ext
      fun w : Fin p → EuclideanSpace ℝ (Fin (n + 1)) => ?_)
    refine ((hv x w).trans (pair_sum W α p a x w)).trans ?_
    rw [ht, zero_mul, add_zero]
    exact congrArg (_ + _ * ·) (wedgeValue_singleton_apply _ w)
  have hθ : relativeExtDerivLinear (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart p θ.1 = 0 :=
    LinearMap.mem_ker.1 θ.2
  rw [e, map_add, map_smul, LinearMap.mem_ker.1 (formA_mem_ker W hD hb), zero_add] at hθ
  have h := (integral_wedgeForms_smul_right P.orientation (a (.inr false)) β.1
    (Manifold.extDeriv (𝓡∂ (n + 1)) α.1)).symm.trans (congrArg (P.wedgeIntegral β.1) hθ)
  rw [wedgeIntegral_zero_right] at h
  have hf : a (.inr false) = 0 :=
    (mul_eq_zero.1 h).resolve_right fun h' => one_ne_zero (h1.symm.trans h')
  refine ⟨hf, fun r => congrFun (eq_zero_of_classA_formA W hD hb ?_) r⟩
  rw [hf, zero_smul, add_zero] at e
  exact (congrArg _ (Subtype.ext e.symm)).trans h0

include hD in
/-- In another degree a combination of class zero has no old coordinate. -/
theorem pair_coefficients_ne {q : ℕ} (hq : p ≠ q) (a : W.Res ⊕ Bool → ℝ) (θ : P.closedA q)
    (ha : ∀ r, pairDeg W p r ≠ q → a r = 0)
    (hv : ∀ x (w : Fin q → EuclideanSpace ℝ (Fin (n + 1))),
      θ.1.1 x w = ∑ r, a r * wedgeValue [⟨pairDeg W p r, (pairChi W α r).1 x⟩] w)
    (h0 : P.classA q θ = 0) : a (.inr false) = 0 ∧ ∀ r, a (.inl r) = 0 := by
  have hb : IsHomogeneous W q fun r => a (.inl r) := fun r hr => ha (.inl r) hr
  have hf : a (.inr false) = 0 := ha (.inr false) hq
  refine ⟨hf, fun r => congrFun (eq_zero_of_classA_formA W hD hb ?_) r⟩
  refine ((Submodule.Quotient.eq _ (x := θ) (y := ⟨_, formA_mem_ker W hD hb⟩)).2 ?_).symm.trans h0
  show θ.1.1 - (formA W q fun r => a (.inl r)).1 ∈
    relativeExactForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart q
  by_cases hq' : p + 1 = q
  · subst hq'
    refine ⟨a (.inr true) • α, funext fun x => ContinuousAlternatingMap.ext
      fun w : Fin (p + 1) → EuclideanSpace ℝ (Fin (n + 1)) => ?_⟩
    refine Eq.symm (sub_eq_iff_eq_add'.2 (((hv x w).trans (pair_sum W α _ a x w)).trans ?_))
    rw [hf, zero_mul, zero_add, map_smul]
    exact congrArg (_ + _ * ·) (wedgeValue_singleton_apply _ w)
  · rw [show θ.1.1 - (formA W q fun r => a (.inl r)).1 = 0 from funext fun x =>
      ContinuousAlternatingMap.ext fun w => sub_eq_zero.2
        (((hv x w).trans (pair_sum W α q a x w)).trans (by
          rw [hf, ha (.inr true) hq', zero_mul, zero_mul, add_zero, add_zero]; rfl))]
    exact Submodule.zero_mem _

include hD h1 in
/-- A combination of class zero has neither `α` nor an old coordinate. -/
theorem pair_coefficients (q : ℕ) (a : W.Res ⊕ Bool → ℝ)
    (θ : P.closedA q) (ha : ∀ r, pairDeg W p r ≠ q → a r = 0)
    (hv : ∀ x (w : Fin q → EuclideanSpace ℝ (Fin (n + 1))),
      θ.1.1 x w = ∑ r, a r * wedgeValue [⟨pairDeg W p r, (pairChi W α r).1 x⟩] w)
    (h0 : P.classA q θ = 0) : a (.inr false) = 0 ∧ ∀ r, a (.inl r) = 0 := by
  by_cases hq : p = q
  · subst hq
    exact pair_coefficients_self W α β hD h1 a θ ha hv h0
  · exact pair_coefficients_ne W α hD hq a θ ha hv h0

/-- The space with the new pair. -/
def acyclicExtension : ResidualSpace P where
  Res := W.Res ⊕ Bool
  deg := pairDeg W p
  deg_le := by
    rintro (r | (_ | _))
    · exact W.deg_le r
    · show p ≤ n + 1; omega
    · show p + 1 ≤ n + 1; omega
  chi := pairChi W α
  chiDual := pairChiDual W β hp
  duality := pair_duality W α β hp hD h1 h2 h3
  differential := acyclicDifferential W
  differential_eq_zero := by
    rintro (r | (_ | _)) (s | (_ | _)) h <;> first | rfl | exact absurd rfl h
  extDeriv_chi := by
    rintro (r | (_ | _)) x w <;>
      simp only [Fintype.sum_sum_type, Fintype.sum_bool, acyclicDifferential, zero_mul,
        Finset.sum_const_zero, zero_add, add_zero, one_mul]
    · exact congrArg (fun f : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin _]→L[ℝ] ℝ => f w)
        (congrFun (extDeriv_chi_of_zero W hD r) x)
    · exact (wedgeValue_singleton_apply (V := EuclideanSpace ℝ (Fin (n + 1)))
        (Manifold.extDeriv (𝓡∂ (n + 1)) α.1 x) w).symm
    · exact congrArg (fun f : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin _]→L[ℝ] ℝ => f w)
        (congrFun (Manifold.extDeriv_extDeriv α.2.1) x)
  extDeriv_chiDual := by
    rintro (r | (_ | _)) x w <;>
      simp only [Fintype.sum_sum_type, Fintype.sum_bool, acyclicDifferential, zero_mul, mul_zero,
        Finset.sum_const_zero, zero_add, mul_one]
    · exact congrArg (fun f : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin _]→L[ℝ] ℝ => f w)
        (congrFun (extDeriv_chiDual_of_zero W hD r) x)
    · refine congrArg (fun f : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin _]→L[ℝ] ℝ => f w)
        (congrFun (?_ : Manifold.extDeriv (𝓡∂ (n + 1))
          ((-1 : ℝ) ^ (n + 1 + p) •
            castForm (dual_degree hp) (Manifold.extDeriv (𝓡∂ (n + 1)) β.1)) = 0) x)
      rw [Manifold.extDeriv_smul,
        (castForm_smooth_closed _ β.2.1.extDeriv (Manifold.extDeriv_extDeriv β.2.1)).2, smul_zero]
    · refine Eq.trans ?_ (congrArg ((-1 : ℝ) ^ (n + 1 + p) * ·)
        (wedgeValue_smul_castForm (dual_degree hp) ((-1 : ℝ) ^ (n + 1 + p))
          (Manifold.extDeriv (𝓡∂ (n + 1)) β.1) x w)).symm
      rw [← mul_assoc, ← pow_add, (Even.add_self _).neg_one_pow, one_mul]
      rfl
  exists_cycle q θ := by
    obtain ⟨a, ha, -, θ', hθ', hv⟩ := W.exists_cycle q θ
    refine ⟨Sum.elim a 0, ?_, ?_, θ', hθ', fun x w => ?_⟩
    · rintro (r | r) h
      · exact ha r h
      · rfl
    · intro s
      rw [Fintype.sum_sum_type]
      simp [acyclicDifferential]
    · rw [hv x w, Fintype.sum_sum_type]
      simp [pairChi, pairDeg]
  exists_primitive q a θ ha hv h0 := by
    obtain ⟨hf, hl⟩ := pair_coefficients W α β hD h1 q a θ ha hv h0
    refine ⟨Sum.elim 0 fun e => bif e then 0 else a (.inr true), ?_⟩
    rintro (s | (_ | _)) <;> rw [Fintype.sum_sum_type] <;> simp [acyclicDifferential, hf, hl]
  propagator := W.propagator - propagatorShift α β hp
  smooth_propagator := W.smooth_propagator.sub
    (isSmoothOnTwoPoints_of_isSmoothForm (isSmoothForm_propagatorShift α β hp))
  propagator_aPart z hz y hne u w :=
    (congrArg₂ (fun c d : ℝ => c - d) (W.propagator_aPart z hz y hne u w)
      (propagatorShift_aPart α β hp z hz y u w)).trans (sub_zero _)
  propagator_bPart z hz x hne u w :=
    (congrArg₂ (fun c d : ℝ => c - d) (W.propagator_bPart z hz x hne u w)
      (propagatorShift_bPart α β hp z hz x u w)).trans (sub_zero _)
  extDeriv_propagator x hx w := by
    have hoff : W.propagator ∈ smoothFormsOn (I := ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))) unrestricted
        {q : P.M × P.M | q.1 ≠ q.2} n :=
      fun q hq => ⟨W.smooth_propagator.contDiffWithinAt q hq, trivial⟩
    refine ((congrArg
      (fun f : (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)))
        [⋀^Fin (n + 1)]→L[ℝ] ℝ => f w)
      (extDeriv_sub_apply (P := unrestricted) hoff
        (IsSmoothForm.mem_smoothFormsOn_unrestricted (isSmoothForm_propagatorShift α β hp) _)
          hx)).trans
      (congrArg₂ (fun c d : ℝ => c - d) (W.extDeriv_propagator x hx w)
        (extDeriv_propagatorShift α β hp x w))).trans ?_
    rw [Fintype.sum_sum_type, Fintype.sum_bool]
    have hcross : crossValue (α.1 x.1) ((pairChiDual W β hp (.inr false)).1 x.2) w =
        (-1) ^ (n + 1 + p) *
          crossValue (α.1 x.1) (Manifold.extDeriv (𝓡∂ (n + 1)) β.1 x.2) w :=
      (crossValue_smul (show p + (n + 1 - p) = n + 1 by omega) _ α.1 _ x w).trans
        (congrArg (_ * ·) (crossValue_castForm _ _ _ _ w))
    have hsign : (-1 : ℝ) ^ (n + (n + 1) * (p + 1)) * (-1) ^ p =
        (-1) ^ (n + (n + 1) * p) * (-1) ^ (n + 1 + p) := by
      simp only [← pow_add, mul_add, mul_one]
      congr 1
      ring
    show _ - _ = ∑ r : W.Res, (-1 : ℝ) ^ (n + (n + 1) * W.deg r) *
        crossValue ((W.chi r).1 x.1) ((W.chiDual r).1 x.2) w +
      ((-1) ^ (n + (n + 1) * (p + 1)) *
          crossValue (Manifold.extDeriv (𝓡∂ (n + 1)) α.1 x.1) (β.1 x.2) w +
        (-1) ^ (n + (n + 1) * p) *
          crossValue (α.1 x.1) ((pairChiDual W β hp (.inr false)).1 x.2) w)
    rw [hcross, ← mul_assoc ((-1 : ℝ) ^ (n + (n + 1) * p)), ← hsign]
    ring
  propagator_sphere y hy := tendsto_integral_spherePair_sub W.smooth_propagator
    (isSmoothForm_propagatorShift α β hp) hy (W.propagator_sphere y hy)

include hp hD h1 h2 h3 in
/-- **An acyclic pair extends a space with zero differential**: a space of residual fields with
coordinates of degrees `p` and `p + 1`, the differential one from the first to the second. -/
theorem exists_acyclicPair :
    ∃ (W' : ResidualSpace P) (r s : W'.Res),
      W'.deg r = p ∧ W'.deg s = p + 1 ∧ W'.differential r s = 1 :=
  ⟨acyclicExtension W α β hp hD h1 h2 h3, .inr false, .inr true, rfl, rfl, rfl⟩

end QuantisationTheory.BVBFV.AcyclicPair

end
