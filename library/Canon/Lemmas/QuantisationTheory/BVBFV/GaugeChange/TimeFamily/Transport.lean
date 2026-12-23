/-
Combinations of coefficients pulled back along a transport.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.PathExponential

/-!
# Combinations of coefficients pulled back along a transport

Let `Z` be an operator on families in the time of which the order `K` uses finitely many
coefficients of lower order.  A combination `c` of coefficients at time one has a pull back `φ`
along `dG/dt = Z G`, polynomial in the time: `d/dt φ(G) = φ(dG/dt - Z G)` and `φ = c` at time
one.  If `dM/dt = [Z, M]`, `c` kills the values of `M` and at every natural time
`dψ/dt - Z ψ` is such a value, then `c` takes one value on `ψ` and on the transport of its initial
value.  No inverse of the transport and no primitive that is polynomial in the time is used.

## Main definitions

* `QuantisationTheory.BVBFV.timeCoordinate`, `QuantisationTheory.BVBFV.timeRows`
* `QuantisationTheory.BVBFV.HasLowerRows`: the orders use finitely many lower coefficients.

## Main results

* `QuantisationTheory.BVBFV.exists_pullback`: the pull back.
* `QuantisationTheory.BVBFV.apply_eq_apply_flatSection`: **the value on the ends.**

This file contains lemmas and auxiliary definitions only.
-/

set_option maxSynthPendingDepth 3

universe u v

noncomputable section

namespace QuantisationTheory.BVBFV

open Polynomial _root_.BVBFV

variable {A : Type u} [CommRing A] {α : Type v}

/-- A coefficient of a family. -/
def timeCoordinate (p : α × ℕ) : (α → PowerSeries A[X]) →+ A[X] :=
  AddMonoidHom.mk' (fun G => PowerSeries.coeff p.2 (G p.1)) fun _ _ => map_add _ _ _

@[simp]
theorem timeCoordinate_apply (p : α × ℕ) (G : α → PowerSeries A[X]) :
    timeCoordinate p G = PowerSeries.coeff p.2 (G p.1) :=
  rfl

variable (A α) in
/-- The finite combinations of the coefficients of order below `N`. -/
def timeRows (N : ℕ) : Submodule A[X] ((α → PowerSeries A[X]) →+ A[X]) :=
  Submodule.span A[X] (timeCoordinate '' {p | p.2 < N})

theorem timeCoordinate_mem {p : α × ℕ} {N : ℕ} (h : p.2 < N) :
    timeCoordinate p ∈ timeRows A α N :=
  Submodule.subset_span ⟨p, h, rfl⟩

theorem timeRows_mono {N N' : ℕ} (h : N ≤ N') : timeRows A α N ≤ timeRows A α N' :=
  Submodule.span_mono (Set.image_mono fun _ hp => lt_of_lt_of_le hp h)

/-- A combination of the orders below `N` kills the families without these orders. -/
theorem apply_eq_zero_of_eqUpTo {N : ℕ} {φ : (α → PowerSeries A[X]) →+ A[X]}
    (hφ : φ ∈ timeRows A α N) {G : α → PowerSeries A[X]} (hG : EqUpTo N G 0) : φ G = 0 := by
  induction hφ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p, hp, rfl⟩ := hx
    exact (hG p.1 p.2 hp).trans (map_zero _)
  | zero => rfl
  | add x y _ _ hx hy => simp [hx, hy]
  | smul a x _ hx => simp [hx]

/-- Products with a series keep the combinations. -/
theorem coordinate_mul_mem (a : PowerSeries A[X]) (p : α × ℕ) :
    (timeCoordinate p).comp (AddMonoidHom.mk' (fun G => a • G) (smul_add a)) ∈
      timeRows A α (p.2 + 1) := by
  have h : (timeCoordinate p).comp (AddMonoidHom.mk' (fun G => a • G) (smul_add a)) =
      ∑ q ∈ Finset.antidiagonal p.2, PowerSeries.coeff q.1 a • timeCoordinate (p.1, q.2) :=
    AddMonoidHom.ext fun (G : α → PowerSeries A[X]) => by
      simp [AddMonoidHom.finsetSum_apply, PowerSeries.coeff_mul]
  rw [h]
  exact Submodule.sum_mem _ fun q hq => Submodule.smul_mem _ _ (timeCoordinate_mem (by
    have := Finset.mem_antidiagonal.1 hq
    show q.2 < p.2 + 1
    omega))

/-- A combination commutes with the polynomials in the time. -/
theorem map_C_smul {N : ℕ} {φ : (α → PowerSeries A[X]) →+ A[X]} (hφ : φ ∈ timeRows A α N)
    (b : A[X]) (G : α → PowerSeries A[X]) : φ (PowerSeries.C b • G) = b * φ G := by
  induction hφ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p, -, rfl⟩ := hx
    simp
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy, mul_add]
  | smul a x _ hx => simp [hx, mul_left_comm]

/-- The order `K` of the operator uses finitely many coefficients of lower order. -/
def HasLowerRows
    (Z : (α → PowerSeries A[X]) →ₗ[PowerSeries A[X]] (α → PowerSeries A[X])) : Prop :=
  ∀ p : α × ℕ, (timeCoordinate p).comp Z.toAddMonoidHom ∈ timeRows A α p.2

variable {Z : (α → PowerSeries A[X]) →ₗ[PowerSeries A[X]] (α → PowerSeries A[X])}

/-- Then it has no term of order zero. -/
theorem HasLowerRows.constantCoeff_eq_zero (hZ : HasLowerRows Z) (G : α → PowerSeries A[X])
    (l : α) : PowerSeries.constantCoeff (Z G l) = 0 :=
  (PowerSeries.coeff_zero_eq_constantCoeff_apply (Z G l)).symm.trans
  (apply_eq_zero_of_eqUpTo (φ := (timeCoordinate (l, 0)).comp Z.toAddMonoidHom) (G := G) (hZ (l, 0))
    fun _ _ h => absurd h (Nat.not_lt_zero _))

/-- Composed with it, combinations lose one order. -/
theorem HasLowerRows.comp_mem (hZ : HasLowerRows Z) {N : ℕ}
    {φ : (α → PowerSeries A[X]) →+ A[X]} (hφ : φ ∈ timeRows A α (N + 1)) :
    φ.comp Z.toAddMonoidHom ∈ timeRows A α N := by
  induction hφ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p, hp, rfl⟩ := hx
    exact timeRows_mono (Nat.lt_succ_iff.1 hp) (hZ p)
  | zero => simp
  | add x y _ _ hx hy => rw [AddMonoidHom.add_comp]; exact add_mem hx hy
  | smul a x _ hx =>
    have h : (a • x).comp Z.toAddMonoidHom = a • x.comp Z.toAddMonoidHom :=
      AddMonoidHom.ext fun _ => by simp only [AddMonoidHom.comp_apply, AddMonoidHom.smul_apply]
    rw [h]
    exact Submodule.smul_mem _ a hx

/-- A family and its value at one time differ by a multiple of `t - a`. -/
theorem exists_sub_constTime_eq_smul (a : A) (G : α → PowerSeries A[X]) :
    ∃ G' : α → PowerSeries A[X],
      G - constTime ∘ evalTime a ∘ G = PowerSeries.C (X - C a) • G' := by
  choose q hq using fun (l : α) (k : ℕ) =>
    X_sub_C_dvd_sub_C_eval (a := a) (p := PowerSeries.coeff k (G l))
  exact ⟨fun l => PowerSeries.mk (q l), funext fun l => PowerSeries.ext fun k => by
    rw [Pi.sub_apply, map_sub, Function.comp_apply, Function.comp_apply, coeff_constTime,
      coeff_evalTime, hq l k, Pi.smul_apply, smul_eq_mul, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_mk]⟩

/-- **A linear operator has a value at every time.** -/
theorem evalTime_map (L : (α → PowerSeries A[X]) →ₗ[PowerSeries A[X]] (α → PowerSeries A[X]))
    (a : A) (G : α → PowerSeries A[X]) :
    evalTime a ∘ L G = evalTime a ∘ L (constTime ∘ evalTime a ∘ G) := by
  obtain ⟨G', hG'⟩ := exists_sub_constTime_eq_smul a G
  funext l
  have h := congrFun (congrArg L hG') l
  rw [map_sub, map_smul] at h
  have h' := congrArg (evalTime a) h
  simp only [Pi.sub_apply, map_sub (evalTime a), Pi.smul_apply, smul_eq_mul, map_mul] at h'
  rw [show evalTime a (PowerSeries.C (X - C a)) = 0 by simp [evalTime], zero_mul, sub_eq_zero] at h'
  exact h'

/-- So has a combination of coefficients. -/
theorem eval_map {N : ℕ} {φ : (α → PowerSeries A[X]) →+ A[X]} (hφ : φ ∈ timeRows A α N) (a : A)
    (G : α → PowerSeries A[X]) :
    (φ G).eval a = (φ (constTime ∘ evalTime a ∘ G)).eval a := by
  obtain ⟨G', hG'⟩ := exists_sub_constTime_eq_smul a G
  have h := congrArg (fun G => (φ G).eval a) hG'
  simp only [map_sub φ, map_C_smul hφ, eval_sub, eval_mul, eval_X, eval_C, sub_self, zero_mul] at h
  exact sub_eq_zero.1 h

/-- So has a combination of the values of an operator. -/
theorem eval_comp_map {N : ℕ} {φ : (α → PowerSeries A[X]) →+ A[X]} (hφ : φ ∈ timeRows A α N)
    (L : (α → PowerSeries A[X]) →ₗ[PowerSeries A[X]] (α → PowerSeries A[X])) (a : A)
    (G : α → PowerSeries A[X]) :
    (φ (L G)).eval a = (φ (L (constTime ∘ evalTime a ∘ G))).eval a := by
  rw [eval_map hφ, evalTime_map, ← eval_map hφ]

section Rational

variable [Algebra ℚ A]

/-- The integral of a combination from time one. -/
theorem exists_timeIntegral_row {N : ℕ} {f : (α → PowerSeries A[X]) →+ A[X]}
    (hf : f ∈ timeRows A α N) :
    ∃ η ∈ timeRows A α N, (∀ G, derivative (η G) = f G + η (timeDeriv ∘ G)) ∧
      ∀ G, (η G).eval 1 = 0 := by
  obtain ⟨a, ha, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination A[X]).1 hf
  set b : α × ℕ → A[X] := fun p => polyIntegral (a p) - C ((polyIntegral (a p)).eval 1)
  refine ⟨∑ p ∈ a.support, b p • timeCoordinate p, Submodule.sum_mem _ fun p hp =>
    Submodule.smul_mem _ _ (timeCoordinate_mem (ha hp)), fun G => ?_, fun G => ?_⟩
  · simp only [Finsupp.linearCombination_apply, Finsupp.sum, AddMonoidHom.finsetSum_apply,
      AddMonoidHom.smul_apply, timeCoordinate_apply, smul_eq_mul, map_sum, derivative_mul,
      Function.comp_apply, coeff_timeDeriv, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by simp [b, derivative_polyIntegral]
  · simp [eval_finsetSum, b]

/-- **The pull back of a combination along the transport.** -/
theorem exists_pullback (hZ : HasLowerRows Z) {N : ℕ}
    {c : (α → PowerSeries A[X]) →+ A[X]} (hc : c ∈ timeRows A α N)
    (hconst : ∀ G, derivative (c G) = c (timeDeriv ∘ G)) :
    ∃ φ ∈ timeRows A α N, (∀ G, derivative (φ G) = φ (timeDeriv ∘ G - Z G)) ∧
      ∀ G, (φ G).eval 1 = (c G).eval 1 := by
  have key : ∀ N, ∀ f ∈ timeRows A α N, ∃ η ∈ timeRows A α N,
      (∀ G, derivative (η G) = f G + η (timeDeriv ∘ G - Z G)) ∧ ∀ G, (η G).eval 1 = 0 := by
    intro N
    induction N with
    | zero =>
      intro f hf
      refine ⟨0, zero_mem _, fun G => ?_, fun G => by simp⟩
      simp [apply_eq_zero_of_eqUpTo hf (G := G) fun _ _ h => absurd h (Nat.not_lt_zero _)]
    | succ N ih =>
      intro f hf
      obtain ⟨η₀, h₀, hd₀, he₀⟩ := exists_timeIntegral_row hf
      obtain ⟨η₁, h₁, hd₁, he₁⟩ := ih _ (neg_mem (hZ.comp_mem h₀))
      refine ⟨η₀ + η₁, add_mem h₀ (timeRows_mono N.le_succ h₁), fun G => ?_, fun G => ?_⟩
      · simp only [AddMonoidHom.add_apply, AddMonoidHom.neg_apply, map_add, hd₀, hd₁, map_sub,
          AddMonoidHom.comp_apply,
          LinearMap.toAddMonoidHom_coe]
        abel
      · simp [he₀, he₁]
  obtain ⟨η, hη, hd, he⟩ := key N (-(c.comp Z.toAddMonoidHom))
    (neg_mem (hZ.comp_mem (timeRows_mono N.le_succ hc)))
  refine ⟨c + η, add_mem hc hη, fun G => ?_, fun G => ?_⟩
  · simp only [AddMonoidHom.add_apply, map_add, hconst, hd, map_sub, AddMonoidHom.neg_apply,
      AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe]
    abel
  · simp [he]

end Rational

section Value

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] {ev : A →+ 𝕜}

/-- A linear value of a polynomial with no linear value of its derivative at natural times is
constant at them. -/
theorem value_eval_natCast_eq {p : A[X]} (h : ∀ r : ℕ, ev ((derivative p).eval (r : A)) = 0)
    (a b : ℕ) : ev (p.eval (a : A)) = ev (p.eval (b : A)) := by
  obtain ⟨q, hq⟩ : ∃ q : 𝕜[X], ∀ r : ℕ, ev (p.eval (r : A)) = q.eval (r : 𝕜) ∧
      ev ((derivative p).eval (r : A)) = (derivative q).eval (r : 𝕜) := by
    clear h
    induction p using Polynomial.induction_on' with
    | add p p' hp hp' =>
      obtain ⟨q, hq⟩ := hp
      obtain ⟨q', hq'⟩ := hp'
      exact ⟨q + q', fun r => by simp [hq r, hq' r]⟩
    | monomial i x =>
      refine ⟨monomial i (ev x), fun r => ?_⟩
      have hs : ∀ (j : ℕ) (y : A), ev (y * (r : A) ^ j) = ev y * (r : 𝕜) ^ j := fun j y => by
        rw [← Nat.cast_pow, ← Nat.cast_pow, ← nsmul_eq_mul', map_nsmul, nsmul_eq_mul']
      refine ⟨by simp [eval_monomial, hs], ?_⟩
      rw [derivative_monomial, derivative_monomial, eval_monomial, eval_monomial, hs,
        ← nsmul_eq_mul', map_nsmul, nsmul_eq_mul']
  have hq0 : derivative q = 0 := Polynomial.eq_zero_of_infinite_isRoot _
    (Set.infinite_of_injective_forall_mem Nat.cast_injective fun r => ((hq r).2.symm.trans (h r)))
  rw [(hq a).1, (hq b).1, eq_C_of_derivative_eq_zero hq0, eval_C, eval_C]

variable [Algebra ℚ A] (hZ : HasLowerRows Z)
  {M : (α → PowerSeries A[X]) →ₗ[PowerSeries A[X]] (α → PowerSeries A[X])}
  {S : ℕ → Set (α → PowerSeries A)} {N : ℕ} {c : (α → PowerSeries A[X]) →+ A[X]}
  (hS : ∀ j, ∀ x ∈ S j, ∀ r : ℕ, evalTime (r : A) ∘ Z (constTime ∘ x) ∈ S (j + 1))
  (hM : ∀ j, ∀ x ∈ S j, timeDeriv ∘ M (constTime ∘ x) =
    Z (M (constTime ∘ x)) - M (Z (constTime ∘ x)))
  (hkill : ∀ j, ∀ x ∈ S j, EqUpTo j x 0 → ev ((c (M (constTime ∘ x))).eval 1) = 0)

include hS hM hkill hZ in
omit [Algebra ℚ A] in
/-- The pull back kills the values of `M` at every natural time. -/
theorem value_pullback_master_eq_zero {φ : (α → PowerSeries A[X]) →+ A[X]}
    (hφ : φ ∈ timeRows A α N) (hd : ∀ G, derivative (φ G) = φ (timeDeriv ∘ G - Z G))
    (h₁ : ∀ G, (φ G).eval 1 = (c G).eval 1) {j : ℕ} {x : α → PowerSeries A} (hx : x ∈ S j)
    (hx₀ : EqUpTo j x 0) (r : ℕ) : ev ((φ (M (constTime ∘ x))).eval (r : A)) = 0 := by
  induction hk : N - j using Nat.strong_induction_on generalizing j x r with
  | _ k ih =>
  obtain ⟨x', rfl⟩ : ∃ x' : α → PowerSeries A, x = (PowerSeries.X ^ j : PowerSeries A) • x' :=
    ⟨fun l => PowerSeries.mk fun m => PowerSeries.coeff (m + j) (x l), funext fun l =>
      PowerSeries.ext fun m => by
        rw [Pi.smul_apply, smul_eq_mul, PowerSeries.coeff_X_pow_mul']
        split_ifs with h
        · simp [Nat.sub_add_cancel h]
        · simpa using hx₀ l m (by omega)⟩
  have hsmul : constTime ∘ ((PowerSeries.X ^ j : PowerSeries A) • x') =
      (PowerSeries.X ^ j : PowerSeries A[X]) • (constTime ∘ x') := funext fun l => by
    simp [constTime]
  by_cases hj : N ≤ j
  · have hzero : EqUpTo N (M (constTime ∘ ((PowerSeries.X ^ j : PowerSeries A) • x'))) 0 := by
      intro l m hm
      rw [hsmul, map_smul, Pi.smul_apply, smul_eq_mul, PowerSeries.coeff_X_pow_mul',
        if_neg (by omega), Pi.zero_apply, map_zero]
    simp [apply_eq_zero_of_eqUpTo hφ hzero]
  set x := (PowerSeries.X ^ j : PowerSeries A) • x'
  have hstep : ∀ s : ℕ, ev ((derivative (φ (M (constTime ∘ x)))).eval (s : A)) = 0 := by
    intro s
    have hlow : EqUpTo (j + 1) (evalTime (s : A) ∘ Z (constTime ∘ x)) 0 := by
      intro l m hm
      rw [Function.comp_apply, coeff_evalTime, hsmul, map_smul, Pi.smul_apply, smul_eq_mul,
        PowerSeries.coeff_X_pow_mul']
      split_ifs with h
      · rw [show m - j = 0 by omega, PowerSeries.coeff_zero_eq_constantCoeff_apply,
          hZ.constantCoeff_eq_zero, eval_zero, Pi.zero_apply, map_zero]
      · rw [eval_zero, Pi.zero_apply, map_zero]
    have h := ih (N - (j + 1)) (by omega) (hS j x hx s) hlow s rfl
    rw [hd, hM j x hx, sub_sub_cancel_left, map_neg, eval_neg, map_neg, neg_eq_zero]
    rw [← h]
    exact congrArg ev (eval_comp_map hφ M _ _)
  rw [value_eval_natCast_eq hstep r 1, Nat.cast_one, h₁]
  exact hkill j x hx hx₀

include hS hM hkill hZ in
/-- **A combination that kills the values of `M` takes one value on `ψ` at time one and on the
transport of its initial value.** -/
theorem apply_eq_apply_flatSection (hc : c ∈ timeRows A α N)
    (hconst : ∀ G, derivative (c G) = c (timeDeriv ∘ G)) {ψ : α → PowerSeries A[X]}
    (hψ : ∀ r : ℕ, ∃ ξ ∈ S 0, evalTime (r : A) ∘ (timeDeriv ∘ ψ - Z ψ) =
      evalTime (r : A) ∘ M (constTime ∘ ξ)) :
    ev ((c ψ).eval 1) = ev ((c (flatSection Z (evalTime 0 ∘ ψ))).eval 1) := by
  obtain ⟨φ, hφ, hd, h₁⟩ := exists_pullback hZ hc hconst
  set G := flatSection Z (evalTime 0 ∘ ψ)
  have hψd : ∀ r : ℕ, ev ((derivative (φ ψ)).eval (r : A)) = 0 := by
    intro r
    obtain ⟨ξ, hξ, he⟩ := hψ r
    rw [hd, eval_map hφ, he, ← eval_map hφ]
    exact value_pullback_master_eq_zero hZ hS hM hkill hφ hd h₁ hξ
      (fun _ _ h => absurd h (Nat.not_lt_zero _)) r
  have hGd : ∀ r : ℕ, ev ((derivative (φ G)).eval (r : A)) = 0 := fun r => by
    rw [hd, timeDeriv_flatSection hZ.constantCoeff_eq_zero, sub_self, map_zero, eval_zero,
      map_zero]
  have h0 : (φ ψ).eval ((0 : ℕ) : A) = (φ G).eval ((0 : ℕ) : A) := by
    rw [eval_map hφ, eval_map hφ _ G, Nat.cast_zero,
      evalTime_zero_flatSection hZ.constantCoeff_eq_zero]
  rw [← h₁, ← h₁, ← Nat.cast_one, value_eval_natCast_eq hψd 1 0,
    value_eval_natCast_eq hGd 1 0, h0]

end Value

end QuantisationTheory.BVBFV

end
