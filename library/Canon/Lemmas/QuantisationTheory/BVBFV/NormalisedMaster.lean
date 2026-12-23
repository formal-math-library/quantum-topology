/-
Without interaction the normalised state solves the master equation.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.MasterEquationFree
import Canon.Lemmas.QuantisationTheory.BVBFV.MasterSquare
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.Weights

/-!
# The master equation of the normalised state of abelian BF theory

Without monomials `ħ² Δ + Ω` is a finite sum on series in `ħ`, linear over them, so it kills the
state with the vertex variable set to one and times its torsion factor.

## Main results

* `QuantisationTheory.BVBFV.NormalisedMaster.isFormalImage_master_iff`: the operator on series.
* `QuantisationTheory.BVBFV.NormalisedMaster.isFormalImage_master_state`: `(ħ² Δ + Ω) ψ = 0`.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open _root_.BVBFV FieldTheoryResults.BVBFV QuantisationTheory.BVBFV.MasterSquare

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.NormalisedMaster

/-- A derivation commutes with an additive map of the values. -/
theorem derivation_comp {W : GradedSpace.{0}} {R S : Type*} [CommRing R] [Algebra ℝ R]
    [CommRing S] [Algebra ℝ S] {s : ℤ} (L : GradedMap W W s) (φ : R →+ S) (f : List W.Point → R) :
    derivation L (φ ∘ f) = φ ∘ derivation L f := by
  have hk : ∀ (a b : ℤ) (z : R), φ (koszulSign R a b * z) = koszulSign S a b * φ z := fun a b z => by
    simp only [koszulSign, ← zsmul_eq_mul, map_zsmul]
  funext l
  induction l generalizing f with
  | nil => simp [derivation_nil]
  | cons x l ih =>
    have hins : insertion x (φ ∘ f) = φ ∘ insertion x f := rfl
    simp only [Function.comp_apply, derivation_cons, map_add, hk, map_list_sum, List.map_map,
      hins, ih]
    rfl

variable {n : ℕ} {ι : Type} [Fintype ι] {P : PolarisedManifold n}
  (V : Interaction n P.M ι) [IsEmpty V.Monomial] (W : ResidualSpace P)

/-- The Laplacian of the residual fields on functionals with series as values. -/
def laplacian (F : List (W.gaugeData.variables ι).Point → LaurentSeries ℂ)
    (l : List (W.gaugeData.variables ι).Point) : LaurentSeries ℂ :=
  ∑ i : ι, ∑ r : W.Res, koszulSign (LaurentSeries ℂ) 1 (1 + (n : ℤ) * (1 - (W.deg r : ℤ))) *
    F (residualPoint W.gaugeData false i r :: residualPoint W.gaugeData true i r :: l)

/-- The part of order `e` of a series, as a constant. -/
def orderHom (e : ℤ) : LaurentSeries ℂ →+ StateRing where
  toFun z := constantCoefficient (z.coeff e) e
  map_zero' := by simp [constantCoefficient, hbarMonomial]
  map_add' x y := by simp [constantCoefficient, hbarMonomial, add_mul]

/-- The Laplacian commutes with taking the part of an order. -/
theorem residualLaplacian_orderPart (F : List (W.gaugeData.variables ι).Point → LaurentSeries ℂ)
    (e : ℤ) (l : List (W.gaugeData.variables ι).Point) :
    residualLaplacian W.gaugeData (orderPart F e) l = orderHom e (laplacian W F l) := by
  simp only [residualLaplacian, laplacian, map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => ?_
  simp only [koszulSign, ← zsmul_eq_mul, map_zsmul]
  rfl

/-- The coefficient of a monomial times a series. -/
theorem coeff_single_mul' (c : ℂ) (z : LaurentSeries ℂ) (f e : ℤ) :
    (HahnSeries.single f c * z).coeff e = c * z.coeff (e - f) := by
  simp [HahnSeries.coeff_single_mul]

/-- **Without interaction `ħ² Δ + Ω` on series in `ħ`**: `ħ²` times the Laplacian and
`(-1)^d i ħ` times the derivation by the differential. -/
theorem isFormalImage_master_iff
    (F F' : List (compositeSpace n P.N ι W.Res P.aPart W.deg).Point → LaurentSeries ℂ) :
    IsFormalImage (W.master V) F F' ↔ F' = fun l =>
      HahnSeries.single 2 1 * laplacian W F l +
        HahnSeries.single 1 ((-1) ^ (n + 1) * Complex.I) *
          derivation (differentialField W) F l := by
  classical
  set a : ℂ := (-1) ^ (n + 1) * Complex.I
  have hmul : ∀ (c z : ℂ) (f p : ℤ),
      constantCoefficient c f * constantCoefficient z p = constantCoefficient (c * z) (f + p) :=
    fun c z f p => by simp only [constantCoefficient, ← map_mul, hbarMonomial_mul]
  have hco : ∀ (z : ℂ) (f : ℤ) (K : ℕ) (e : ℤ),
      (PowerSeries.coeff K (constantCoefficient z f)).coeff e =
        if K = 0 ∧ f = e then z else 0 := fun z f K e => by
    rw [constantCoefficient, PowerSeries.coeff_C]
    by_cases hK : K = 0
    · rw [if_pos hK, hbarMonomial, ← LaurentPolynomial.single_eq_C_mul_T,
        AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      exact if_congr (by simp [hK]) rfl rfl
    · simp [hK]
  have hval : ∀ (l : List (compositeSpace n P.N ι W.Res P.aPart W.deg).Point) (e : ℤ) (p : ℤ × ℕ),
      (PowerSeries.coeff p.2 (W.master V (orderPart F p.1) l)).coeff e =
        (if p = (e - 2, 0) then (laplacian W F l).coeff (e - 2) else 0) +
          if p = (e - 1, 0) then a * (derivation (differentialField W) F l).coeff (e - 1)
            else 0 := by
    rintro l e ⟨q, K⟩
    rw [master_eq]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, residualLaplacian_orderPart]
    rw [show orderPart F q = orderHom q ∘ F from rfl, derivation_comp]
    simp only [Function.comp_apply, orderHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hmul, map_add,
      one_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hco, Prod.mk.injEq]
    congr 1
    · by_cases h : q = e - 2 ∧ K = 0
      · rw [if_pos h, if_pos ⟨h.2, by omega⟩, h.1]
      · rw [if_neg h, if_neg fun h' => h ⟨by omega, h'.1⟩]
    · by_cases h : q = e - 1 ∧ K = 0
      · rw [if_pos h, if_pos ⟨h.2, by omega⟩, h.1]
      · rw [if_neg h, if_neg fun h' => h ⟨by omega, h'.1⟩]
  have hsum : ∀ l e,
      {p : ℤ × ℕ | (PowerSeries.coeff p.2 (W.master V (orderPart F p.1) l)).coeff e ≠ 0}.Finite ∧
        ∑ᶠ p : ℤ × ℕ, (PowerSeries.coeff p.2 (W.master V (orderPart F p.1) l)).coeff e =
          (HahnSeries.single 2 1 * laplacian W F l + HahnSeries.single 1 a *
            derivation (differentialField W) F l).coeff e := by
    intro l e
    have hsupp : ∀ p : ℤ × ℕ, (PowerSeries.coeff p.2 (W.master V (orderPart F p.1) l)).coeff e ≠ 0 →
        p ∈ ({(e - 2, 0), (e - 1, 0)} : Finset (ℤ × ℕ)) := fun p hp => by
      rw [hval] at hp
      by_contra h
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
      simp [h.1, h.2] at hp
    refine ⟨(Finset.finite_toSet _).subset hsupp, ?_⟩
    rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_pair (by simp), hval l e (e - 2, 0),
      hval l e (e - 1, 0), HahnSeries.coeff_add, coeff_single_mul', coeff_single_mul', one_mul]
    simp [show e - 1 ≠ e - 2 by omega, show e - 2 ≠ e - 1 by omega]
  refine ⟨fun h => funext fun l => ?_, ?_⟩
  · ext e
    exact (h l e).2.trans (hsum l e).2
  · rintro rfl l e
    exact ⟨(hsum l e).1, (hsum l e).2.symm⟩

/-- **The master equation of the state:** on residual fields with zero differential every
normalised state of abelian BF theory is killed by `ħ² Δ + Ω`. -/
theorem isFormalImage_master_state [DecidableEq ι] (hd : ∀ r r', W.differential r r' = 0)
    {ψ : List (compositeSpace n P.N ι W.Res P.aPart W.deg).Point → LaurentSeries ℂ}
    (h : IsNormalisedState V W ψ) : IsFormalImage (W.master V) ψ 0 := by
  obtain ⟨κ, f, -, hf, rfl⟩ := h
  rw [isFormalImage_master_iff]
  have hv : ∀ l e, (f l).coeff e = (PowerSeries.coeff 0 (W.state V l)).coeff e := fun l e => by
    refine (hf l e).2.trans (finsum_eq_single _ 0 fun K hK => ?_)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hK
    rw [MasterEquationFree.state_eq_feynmanState V W hd, FreeModel.coeff_feynmanState_succ]
    rfl
  let c : ℤ → StateRing →+ ℂ := fun e =>
    ⟨⟨fun z => (PowerSeries.coeff 0 z).coeff e, by simp⟩, fun x y => by simp⟩
  let d : ℤ → LaurentSeries ℂ →+ ℂ := fun e => ⟨⟨fun z => z.coeff e, rfl⟩, fun x y => rfl⟩
  have hD : ∀ l e, (derivation (differentialField W) f l).coeff e =
      c e (derivation (differentialField W) (W.state V) l) := fun l e => by
    have h1 := congrFun (derivation_comp (differentialField W) (d e) f) l
    have h2 := congrFun (derivation_comp (differentialField W) (c e) (W.state V)) l
    rw [show (d e : LaurentSeries ℂ → ℂ) ∘ f = (c e : StateRing → ℂ) ∘ W.state V from
      funext fun l => hv l e] at h1
    exact h1.symm.trans h2
  have hΔ : ∀ l e, (laplacian W f l).coeff e =
      c e (residualLaplacian W.gaugeData (W.state V) l) := fun l e => by
    show d e (laplacian W f l) = _
    simp only [laplacian, residualLaplacian, map_sum, koszulSign, ← zsmul_eq_mul, map_zsmul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ =>
      congrArg _ (hv _ e)
  have hmono : ∀ (a : ℂ) (g : ℤ) (z : StateRing) (e : ℤ),
      (PowerSeries.coeff 0 (constantCoefficient a g * z)).coeff e = a * c (e - g) z :=
    fun a g z e => by
      rw [coeff_constantCoefficient_mul, hbarMonomial, ← LaurentPolynomial.single_eq_C_mul_T]
      exact AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff _ fun m _ => by omega
  funext l
  have h0 := congrFun (MasterEquationFree.master_state_eq_zero V W hd) l
  rw [master_eq, Pi.add_apply, Pi.smul_apply, Pi.smul_apply] at h0
  have hL : laplacian W (κ • f) l = κ * laplacian W f l := by
    simp only [laplacian, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => mul_left_comm _ κ _
  rw [hL, derivation_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm, mul_left_comm _ κ,
    ← mul_add, Pi.zero_apply]
  refine (mul_eq_zero_of_right κ (HahnSeries.ext (funext fun e => ?_))).symm
  have h := congrArg (fun z : StateRing => (PowerSeries.coeff 0 z).coeff e) h0
  simp only [smul_eq_mul, map_add, map_zero, Pi.zero_apply, AddMonoidAlgebra.coeff_add,
    AddMonoidAlgebra.coeff_zero, Finsupp.add_apply, Finsupp.coe_zero, hmono, one_mul] at h
  rw [HahnSeries.coeff_add, coeff_single_mul', coeff_single_mul', one_mul, hΔ, hD,
    HahnSeries.coeff_zero]
  exact h

end QuantisationTheory.BVBFV.NormalisedMaster

end
