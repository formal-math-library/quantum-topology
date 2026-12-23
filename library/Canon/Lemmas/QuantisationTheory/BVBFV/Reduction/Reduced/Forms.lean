/-
The representatives and the propagator of a reduced space of residual fields.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Existence
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Reduced.Kernel
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.SpaceDifference.Products
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.PrimitiveForms
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.Shift
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.BoundaryKernel

/-!
# The forms of a reduced space

Along a reduction the representatives of a larger space give representatives of the smaller
coordinates.  A kernel of the reduction gives a form on pairs whose differential takes the kernel
of the larger space to that of these representatives.

## Main definitions

* `QuantisationTheory.BVBFV.neighbourSum`: the form `Σ (-1) ^ (deg r + 1) K r r' A r × B r'`.
* `QuantisationTheory.BVBFV.kernelShift`: that of the representatives.

## Main results

* `QuantisationTheory.BVBFV.kernelShift_apply`: its values.
* `QuantisationTheory.BVBFV.crossValue_combinations`: products of combinations.
* `QuantisationTheory.BVBFV.extDeriv_neighbourSum`: the differential of a sum over neighbours.
* `QuantisationTheory.BVBFV.extDeriv_kernelShift`: its differential.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff Classical
open Manifold Manifold.LocalCohomology
open BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} (W : ResidualSpace P)

/-- A combination of forms of one degree as a product of one factor. -/
theorem wedgeValue_combination {κ : Type} [Fintype κ] {d : κ → ℕ} {p q : ℕ} {v : κ → ℝ}
    (hv : ∀ r, d r ≠ p → v r = 0)
    (ζ : ∀ r, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (d r)]→L[ℝ] ℝ)
    {θ : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin p]→L[ℝ] ℝ}
    (hθ : ∀ x (w : Fin p → EuclideanSpace ℝ (Fin (n + 1))),
      θ x w = ∑ r, v r * wedgeValue [⟨d r, ζ r x⟩] w)
    (x : P.M) (w : Fin q → EuclideanSpace ℝ (Fin (n + 1))) :
    wedgeValue [⟨p, θ x⟩] w = ∑ r, v r * wedgeValue [⟨d r, ζ r x⟩] w := by
  by_cases h : p = q
  · subst h
    exact (wedgeValue_singleton_apply (V := EuclideanSpace ℝ (Fin (n + 1))) _ w).trans (hθ x w)
  · refine (wedgeValue_singleton_of_ne h _ w).trans (Finset.sum_eq_zero fun r _ => ?_).symm
    by_cases hr : d r = p
    · exact mul_eq_zero_of_right _ (wedgeValue_singleton_of_ne (hr ▸ h) _ w)
    · rw [hv r hr, zero_mul]

/-- A combination of one degree as a product of one factor. -/
theorem wedgeValue_formA {p q : ℕ} {v : W.Res → ℝ} (hv : IsHomogeneous W p v) (x : P.M)
    (w : Fin q → EuclideanSpace ℝ (Fin (n + 1))) :
    wedgeValue [⟨p, (formA W p v).1 x⟩] w =
      ∑ r, v r * wedgeValue [⟨W.deg r, (W.chi r).1 x⟩] w :=
  wedgeValue_combination hv (fun r => (W.chi r).1) (formA_apply W p v) x w

/-- A combination of dual forms of one degree as a product of one factor. -/
theorem wedgeValue_formB {p q : ℕ} {v : W.Res → ℝ}
    (hv : ∀ r, n + 1 - W.deg r ≠ p → v r = 0) (x : P.M)
    (w : Fin q → EuclideanSpace ℝ (Fin (n + 1))) :
    wedgeValue [⟨p, (formB W p v).1 x⟩] w =
      ∑ r, v r * wedgeValue [⟨n + 1 - W.deg r, (W.chiDual r).1 x⟩] w :=
  wedgeValue_combination hv (fun r => (W.chiDual r).1) (formB_apply W p v) x w

variable (K : W.Res → W.Res → ℝ)

/-- The coordinate pairs of neighbouring form degrees. -/
abbrev NeighbourPair : Type := {s : W.Res × W.Res // W.deg s.2 = W.deg s.1 + 1}

/-- The sum `Σ (-1) ^ (deg r + 1) K r r' A r × B r'` for two families of forms. -/
abbrev neighbourSum
    (A : ∀ r, relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart (W.deg r))
    (B : ∀ r, relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.bPart (n + 1 - W.deg r)) :
    P.PairForm n :=
  productSum (fun s : NeighbourPair W => K s.1.1 s.1.2 * (-1) ^ (W.deg s.1.1 + 1))
    (fun s => A s.1.1) (fun s => B s.1.2) n

/-- `Σ (-1) ^ (deg r + 1) K r r' χ r × χ' r'`. -/
def kernelShift : P.PairForm n :=
  neighbourSum W K W.chi W.chiDual

/-- Its values. -/
theorem kernelShift_apply (x : P.M × P.M)
    (u : Fin n → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) :
    kernelShift W K x u = ∑ s : NeighbourPair W, K s.1.1 s.1.2 * (-1) ^ (W.deg s.1.1 + 1) *
      crossValue ((W.chi s.1.1).1 x.1) ((W.chiDual s.1.2).1 x.2) u :=
  productSum_apply _ _ _ n x u

/-- It is smooth. -/
theorem isSmoothForm_kernelShift :
    IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (kernelShift W K) :=
  isSmoothForm_productSum _ _ _ n

/-- It vanishes with the first point on `∂₁M`. -/
theorem kernelShift_aPart (z : P.N) (hz : z ∈ P.aPart) (y : P.M)
    (u : Fin n → TangentSpace (𝓡 n) z) (w : Fin n → TangentSpace (𝓡∂ (n + 1)) y) :
    kernelShift W K (P.incl z, y)
      (fun i => (mfderiv (𝓡 n) (𝓡∂ (n + 1)) P.incl z (u i), w i)) = 0 := by
  refine (kernelShift_apply W K _ _).trans (Finset.sum_eq_zero fun s _ => ?_)
  set A : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ]
      EuclideanSpace ℝ (Fin (n + 1)) :=
    (show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) from
      mfderiv (𝓡 n) (𝓡∂ (n + 1)) P.incl z).comp (ContinuousLinearMap.fst ℝ _ _)
  have h : (show EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (W.deg s.1.1)]→L[ℝ] ℝ from
      (W.chi s.1.1).1 (P.incl z)).compContinuousLinearMap A = 0 :=
    ContinuousAlternatingMap.ext fun v =>
      DFunLike.congr_fun ((W.chi s.1.1).2.2 z hz) fun i => (v i).1
  exact mul_eq_zero_of_right _ (crossValue_eq_zero_left _ ((W.chiDual s.1.2).1 y) A
    (ContinuousLinearMap.snd ℝ _ _) h fun i => (u i, w i))

/-- It vanishes with the second point on `∂₂M`. -/
theorem kernelShift_bPart (z : P.N) (hz : z ∈ P.bPart) (x : P.M)
    (u : Fin n → TangentSpace (𝓡 n) z) (w : Fin n → TangentSpace (𝓡∂ (n + 1)) x) :
    kernelShift W K (x, P.incl z)
      (fun i => (w i, mfderiv (𝓡 n) (𝓡∂ (n + 1)) P.incl z (u i))) = 0 := by
  refine (kernelShift_apply W K _ _).trans (Finset.sum_eq_zero fun s _ => ?_)
  set B : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin (n + 1)) :=
    (show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) from
      mfderiv (𝓡 n) (𝓡∂ (n + 1)) P.incl z).comp (ContinuousLinearMap.snd ℝ _ _)
  have h : (show EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (n + 1 - W.deg s.1.2)]→L[ℝ] ℝ from
      (W.chiDual s.1.2).1 (P.incl z)).compContinuousLinearMap B = 0 :=
    ContinuousAlternatingMap.ext fun v =>
      DFunLike.congr_fun ((W.chiDual s.1.2).2.2 z hz) fun i => (v i).2
  exact mul_eq_zero_of_right _ (crossValue_eq_zero_right ((W.chi s.1.1).1 x) _
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin (n + 1))) (EuclideanSpace ℝ (Fin n))) B h
    fun i => (w i, u i))

variable {W K} {W' : ResidualSpace P} {M : Bool → W'.Res → W.Res → ℝ}

/-- A sum over neighbours as a double sum. -/
theorem sum_neighbourPair (hK : ∀ r r', K r r' ≠ 0 → W.deg r' = W.deg r + 1)
    (f : W.Res → W.Res → ℝ) :
    ∑ s : NeighbourPair W, K s.1.1 s.1.2 * f s.1.1 s.1.2 = ∑ r, ∑ r', K r r' * f r r' := by
  rw [← Fintype.sum_prod_type']
  refine (Finset.sum_subtype (Finset.univ.filter fun s : W.Res × W.Res =>
    W.deg s.2 = W.deg s.1 + 1) (fun s => by simp) fun s => K s.1 s.2 * f s.1 s.2).symm.trans ?_
  exact Finset.sum_filter_of_ne fun s _ h => hK _ _ (left_ne_zero_of_mul h)

/-- **The homotopy equation on bilinear values**: whatever the values at pairs of coordinates,
those at the diagonal with the signs of the kernel, changed by the differential of the pairs of the
kernel, give those at the image. -/
theorem sum_reducedKernel_values (hM : IsResidualReduction W W' M)
    (hK : IsReducedKernel W W' M K) (X : W.Res → W.Res → ℝ) :
    ∑ r, (-1 : ℝ) ^ (n + (n + 1) * W.deg r) * X r r +
      ∑ a, ∑ b, ((∑ r, (-1) ^ (W.deg r + 1) * (W.differential r a * K r b)) -
        (-1) ^ (n + 1 + W.deg b) * ∑ r', K a r' * W.differential b r') * X a b =
      ∑ t, ∑ a, ∑ b, (-1) ^ (n + (n + 1) * W.deg a) * (M true t a * M false t b) * X a b := by
  have hD : ∑ r, (-1 : ℝ) ^ (n + (n + 1) * W.deg r) * X r r =
      ∑ a, ∑ b, (if a = b then (-1 : ℝ) ^ (n + (n + 1) * W.deg a) else 0) * X a b := by
    simp [ite_mul, Finset.sum_ite_eq]
  rw [hD, ← Finset.sum_add_distrib]
  refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) Finset.sum_comm
  rw [← Finset.sum_add_distrib]
  refine Eq.trans (Finset.sum_congr rfl fun b _ => ?_) Finset.sum_comm
  rw [← add_mul, ← Finset.sum_mul, ← Finset.mul_sum]
  refine congrArg (· * X a b) ?_
  by_cases hab : W.deg a = W.deg b
  · have h := hK.homotopy a b hab
    have h₁ : ∑ r, (-1 : ℝ) ^ (W.deg r + 1) * (W.differential r a * K r b) =
        (-1) ^ W.deg a * ∑ r, W.differential r a * K r b := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hr : W.deg a = W.deg r + 1
      · rw [hr]
      · simp [W.differential_eq_zero r a hr]
    have hσ : (-1 : ℝ) ^ W.deg a * pairingSign n (W.deg a) =
        -(-1) ^ (n + (n + 1) * W.deg a) := by
      rw [neg_eq_neg_one_mul ((-1 : ℝ) ^ _), ← pow_succ', pairingSign, koszulSign]
      simp only [← Int.cast_negOnePow_natCast, ← Int.cast_mul, ← Units.val_mul,
        ← Int.negOnePow_add]
      congr 2
      rw [Int.negOnePow_eq_iff]
      refine ⟨-(n : ℤ) * W.deg a, ?_⟩
      push_cast
      ring
    rw [h₁, ← hab]
    rw [show ((-1 : ℝ) ^ (n + 1 + W.deg a)) = -((-1) ^ W.deg a * (-1) ^ n) by
      rw [pow_add, pow_succ]; ring]
    by_cases e : a = b
    · rw [if_pos e] at h ⊢
      linear_combination ((-1 : ℝ) ^ W.deg a) * h + (1 - ∑ t, M true t a * M false t b) * hσ
    · rw [if_neg e] at h ⊢
      linear_combination ((-1 : ℝ) ^ W.deg a) * h - (∑ t, M true t a * M false t b) * hσ
  · obtain ⟨h₁, h₂⟩ := differential_mul_kernel_eq_zero hK.deg_eq hab
    have hz : ∀ r, W.differential r a * K r b = 0 := fun r => by
      by_cases hk : K r b = 0
      · rw [hk, mul_zero]
      · rw [W.differential_eq_zero r a fun e => hab (e.trans (hK.deg_eq r b hk).symm), zero_mul]
    have hm : ∀ t, M true t a * M false t b = 0 := fun t => by
      by_cases ht : W.deg a = W'.deg t
      · rw [hM.1 false t b (by omega), mul_zero]
      · rw [hM.1 true t a ht, zero_mul]
    rw [if_neg fun e => hab (by rw [e])]
    simp [hz, hm, h₂]

/-- A combination of forms as a sum of the forms read in its degree. -/
theorem eq_sum_smul_degreeCast {κ : Type} [Fintype κ] {d : κ → ℕ} {p : ℕ} {v : κ → ℝ}
    {ζ : ∀ r, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (d r)]→L[ℝ] ℝ}
    {θ : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin p]→L[ℝ] ℝ}
    (hθ : ∀ x (w : Fin p → EuclideanSpace ℝ (Fin (n + 1))),
      θ x w = ∑ r, v r * wedgeValue [⟨d r, ζ r x⟩] w) :
    θ = ∑ r, v r • degreeCast p (ζ r) :=
  funext fun x => ContinuousAlternatingMap.ext fun w => by
    refine (hθ x w).trans (Eq.trans ?_ (map_sum (formEval x w) _ _).symm)
    exact Finset.sum_congr rfl fun r _ => (congrArg (v r * ·) (degreeCast_apply (ζ r) x w)).symm

/-- **Products of combinations.** -/
theorem crossValue_combinations {p : ℕ} (hp : p ≤ n + 1) {u v : W.Res → ℝ}
    (hu : IsHomogeneous W p u)
    (A : ∀ r, relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart (W.deg r))
    (B : ∀ r, relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.bPart (n + 1 - W.deg r))
    {A' : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin p]→L[ℝ] ℝ}
    {B' : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - p)]→L[ℝ] ℝ}
    (hA' : ∀ x (w : Fin p → EuclideanSpace ℝ (Fin (n + 1))),
      A' x w = ∑ r, u r * wedgeValue [⟨W.deg r, (A r).1 x⟩] w)
    (hB' : ∀ x (w : Fin (n + 1 - p) → EuclideanSpace ℝ (Fin (n + 1))),
      B' x w = ∑ r, v r * wedgeValue [⟨n + 1 - W.deg r, (B r).1 x⟩] w)
    (x : P.M × P.M)
    (w : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) :
    crossValue (A' x.1) (B' x.2) w =
      ∑ a, ∑ b, u a * v b * crossValue ((A a).1 x.1) ((B b).1 x.2) w := by
  rw [eq_sum_smul_degreeCast hA', eq_sum_smul_degreeCast hB']
  refine (crossValue_sum_degreeCast_left u (fun r => (A r).1)
    (fun _ _ => Or.inl (Nat.add_sub_cancel' hp)) _ x.1 w).trans ?_
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : W.deg a = p
  · refine (congrArg (u a * ·) (crossValue_sum_degreeCast_right v (fun r => (B r).1)
      (fun _ _ => Or.inl (by omega)) _ x.2 w)).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => (mul_assoc _ _ _).symm
  · simp [hu a ha]

/-- **The differential of a sum over neighbours**, for forms with the differential of the space:
with their kernel it gives that of the combinations. -/
theorem extDeriv_neighbourSum (hM : IsResidualReduction W W' M) (hK : IsReducedKernel W W' M K)
    {A : ∀ r, relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart (W.deg r)}
    {B : ∀ r, relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.bPart (n + 1 - W.deg r)}
    (hA : ∀ r x (w : Fin (W.deg r + 1) → EuclideanSpace ℝ (Fin (n + 1))),
      Manifold.extDeriv (𝓡∂ (n + 1)) (A r).1 x w =
        ∑ s, W.differential r s * wedgeValue [⟨W.deg s, (A s).1 x⟩] w)
    (hB : ∀ s x (w : Fin (n + 1 - W.deg s + 1) → EuclideanSpace ℝ (Fin (n + 1))),
      Manifold.extDeriv (𝓡∂ (n + 1)) (B s).1 x w =
        ∑ r, dualSign W r * W.differential r s * wedgeValue [⟨n + 1 - W.deg r, (B r).1 x⟩] w)
    {A' : ∀ t, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (W'.deg t)]→L[ℝ] ℝ}
    {B' : ∀ t, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - W'.deg t)]→L[ℝ] ℝ}
    (hA' : ∀ t x (w : Fin (W'.deg t) → EuclideanSpace ℝ (Fin (n + 1))),
      A' t x w = ∑ r, M true t r * wedgeValue [⟨W.deg r, (A r).1 x⟩] w)
    (hB' : ∀ t x (w : Fin (n + 1 - W'.deg t) → EuclideanSpace ℝ (Fin (n + 1))),
      B' t x w = ∑ r, M false t r * wedgeValue [⟨n + 1 - W.deg r, (B r).1 x⟩] w)
    (x : P.M × P.M)
    (w : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) :
    ∑ r, (-1) ^ (n + (n + 1) * W.deg r) * crossValue ((A r).1 x.1) ((B r).1 x.2) w +
      Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (neighbourSum W K A B) x w =
      ∑ t, (-1) ^ (n + (n + 1) * W'.deg t) * crossValue (A' t x.1) (B' t x.2) w := by
  set X := fun a b : W.Res => crossValue ((A a).1 x.1) ((B b).1 x.2) w with hX
  have hd : Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (neighbourSum W K A B) x w =
      ∑ a, ∑ b, ((∑ r, (-1) ^ (W.deg r + 1) * (W.differential r a * K r b)) -
        (-1) ^ (n + 1 + W.deg b) * ∑ r', K a r' * W.differential b r') * X a b := by
    refine (extDeriv_productSum _ _ _ n x w).trans ?_
    refine (Finset.sum_congr rfl fun s _ => (congrArg ((K s.1.1 s.1.2 * _) * ·)
      (congrArg₂ (fun p q : ℝ => p + (-1) ^ W.deg s.1.1 * q)
        (crossValue_extDeriv_left W A hA s.1.1 _ x.1 w)
        (crossValue_extDeriv_right W B hB s.1.2 _ x.2 w))).trans (mul_assoc _ _ _)).trans ?_
    rw [sum_neighbourPair hK.deg_eq fun r r' => (-1) ^ (W.deg r + 1) *
      (∑ a, W.differential r a * X a r' +
        (-1) ^ W.deg r * ∑ b, dualSign W b * W.differential b r' * X r b)]
    simp only [mul_add, add_mul, sub_eq_add_neg, Finset.mul_sum, Finset.sum_mul,
      Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [Finset.sum_comm]
      refine Eq.trans ?_ Finset.sum_comm
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun r _ => by ring
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun r' _ => ?_
      have : ((-1 : ℝ) ^ W.deg a) * (-1) ^ W.deg a = 1 := by
        rw [← pow_add, Even.neg_one_pow ⟨_, rfl⟩]
      rw [pow_succ]
      linear_combination (-(K a r' * (-1) ^ (n + 1 + W.deg b) * W.differential b r' * X a b)) * this
  rw [hd, sum_reducedKernel_values hM hK X]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [crossValue_combinations (W'.deg_le t) (hM.1 true t) A B (hA' t) (hB' t) x w,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases ha : W.deg a = W'.deg t
  · rw [show (-1 : ℝ) ^ (n + (n + 1) * W'.deg t) = (-1) ^ (n + (n + 1) * W.deg a) by rw [ha]]
    simp only [hX]
    ring
  · simp [hM.1 true t a ha]

/-- **The differential of the shift**: with the kernel of the larger space it gives that of the
combinations. -/
theorem extDeriv_kernelShift (hM : IsResidualReduction W W' M) (hK : IsReducedKernel W W' M K)
    (x : P.M × P.M)
    (w : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) :
    ∑ r, (-1) ^ (n + (n + 1) * W.deg r) * crossValue ((W.chi r).1 x.1) ((W.chiDual r).1 x.2) w +
      Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (kernelShift W K) x w =
      ∑ t, (-1) ^ (n + (n + 1) * W'.deg t) *
        crossValue ((formA W (W'.deg t) (M true t)).1 x.1)
          ((formB W (n + 1 - W'.deg t) (M false t)).1 x.2) w :=
  extDeriv_neighbourSum hM hK W.extDeriv_chi W.extDeriv_chiDual
    (fun t => formA_apply W (W'.deg t) (M true t))
    (fun t => formB_apply W (n + 1 - W'.deg t) (M false t)) x w

end QuantisationTheory.BVBFV
