/-
The sign of middle integrals for closed invariant forms with exact Lefschetz product.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.Adjoint
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.Contraction
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.PairingBounds
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.Semidefinite

/-!
# The sign of middle integrals

The part of a given degree of a global form is global and commutes with the exterior derivative,
so an exact form of degree `k + 1` is the derivative of a form of degree `k`.  With this the weak
Hodge theory gives the sign `(-1) ^ m` of the integral of the square of a closed invariant form of
degree `2 m` in dimension `2 m` whose product with the Kähler form is exact.

* `HodgeRiemann.ChartAtlas.exists_mem_globalGr_extD_eq`: primitives of pure degree.
* `HodgeRiemann.HodgeStar.MiddleCalculus.integral_mul_self_nonneg`: the sign.
* `HodgeRiemann.ChartAtlas.integral_mul_self_nonneg_of_point`: the case of dimension zero.
-/

open MeasureTheory
open scoped ContDiff

noncomputable section

namespace HodgeRiemann

theorem hodgeSign_two_mul (m : ℕ) : hodgeSign (2 * m) = (-1) ^ m := by
  rw [hodgeSign, show 2 * m * (2 * m + 1) = 2 * (m * (2 * m + 1)) by ring,
    Nat.mul_div_cancel_left _ two_pos, pow_mul']
  exact congrArg (· ^ m) (Odd.neg_one_pow ⟨m, rfl⟩)

namespace Form

variable {d e n : ℕ}

theorem gradeCLM_of_mem_ne {j : ℕ} {f : Form d} (hf : f ∈ gr d j) (h : j ≠ n) :
    gradeCLM d n f = 0 := by
  refine Form.ext fun s => ?_
  rw [gradeCLM_apply]
  split_ifs with hs
  · exact hf s (hs ▸ h.symm)
  · rfl

/-- Two linear maps that agree on forms of every pure degree agree. -/
theorem linearMap_ext_gr {M : Type*} [AddCommGroup M] [Module ℝ M] {G G' : Form d →ₗ[ℝ] M}
    (h : ∀ j, ∀ f ∈ gr d j, G f = G' f) : G = G' := by
  refine LinearMap.ext fun f => ?_
  rw [← sum_smul_monomial f, map_sum, map_sum]
  exact Finset.sum_congr rfl fun s _ => by rw [map_smul, map_smul, h _ _ (monomial_mem_gr s)]

/-- A pullback commutes with the projection to a degree. -/
theorem pullback_gradeCLM (g : (Fin d → ℂ) →ₗ[ℝ] (Fin e → ℂ)) (f : Form e) :
    pullback g (gradeCLM e n f) = gradeCLM d n (pullback g f) := by
  refine LinearMap.congr_fun (linearMap_ext_gr (G := (pullback g).toLinearMap ∘ₗ
    (gradeCLM e n).toLinearMap) (G' := (gradeCLM d n).toLinearMap ∘ₗ (pullback g).toLinearMap)
    fun j u hu => ?_) f
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, ContinuousLinearMap.coe_coe]
  rcases eq_or_ne j n with rfl | hj
  · rw [gradeCLM_of_mem hu, gradeCLM_of_mem (pullback_mem_gr g hu)]
  · rw [gradeCLM_of_mem_ne hu hj, gradeCLM_of_mem_ne (pullback_mem_gr g hu) hj, map_zero]

/-- The product with a coordinate covector raises the degree of a projection by one. -/
theorem gradeCLM_coordForm_mul (a : Coord d) (f : Form d) :
    gradeCLM d (n + 1) (coordForm a * f) = coordForm a * gradeCLM d n f := by
  refine LinearMap.congr_fun (linearMap_ext_gr (G := (gradeCLM d (n + 1)).toLinearMap ∘ₗ
    LinearMap.mulLeft ℝ (coordForm a)) (G' := LinearMap.mulLeft ℝ (coordForm a) ∘ₗ
    (gradeCLM d n).toLinearMap) fun j u hu => ?_) f
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, ContinuousLinearMap.coe_coe]
  have hau : coordForm a * u ∈ gr d (j + 1) := add_comm 1 j ▸ mul_mem_gr (coordForm_mem_gr a) hu
  rcases eq_or_ne j n with rfl | hj
  · rw [gradeCLM_of_mem hu, gradeCLM_of_mem hau]
  · rw [gradeCLM_of_mem_ne hu hj, gradeCLM_of_mem_ne hau (by omega), mul_zero]

/-- The exterior derivative commutes with the projection to a degree. -/
theorem extD_gradeCLM {f : (Fin d → ℂ) → Form d} {z : Fin d → ℂ} (hf : DifferentiableAt ℝ f z) :
    extD (fun w => gradeCLM d n (f w)) z = gradeCLM d (n + 1) (extD f z) := by
  simp only [extD, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [gradeCLM_coordForm_mul, show fderiv ℝ (fun w => gradeCLM d n (f w)) z = _ from
    ((gradeCLM d n).hasFDerivAt.comp z hf.hasFDerivAt).fderiv]
  rfl

end Form

namespace ChartAtlas

variable {ι : Type} [Fintype ι] {d : ℕ} (X : ChartAtlas ι d)

/-- An exact form of degree `k + 1` is the derivative of a global form of degree `k`. -/
theorem exists_mem_globalGr_extD_eq {β g : ι → (Fin d → ℂ) → Form d} (hβ : X.IsGlobal β)
    (hg : extD β = g) {k : ℕ} (hk : g ∈ gr (k + 1)) :
    ∃ b ∈ X.globalGr k, extD b = g := by
  refine ⟨fun σ z => Form.gradeCLM d k (β σ z), ⟨⟨fun σ => (Form.gradeCLM d k).contDiff.comp
    (hβ.1 σ), fun σ τ z hz => ?_⟩, fun σ z => Form.gradeCLM_mem_gr _⟩, ?_⟩
  · rw [Form.pullback_gradeCLM, hβ.2 σ τ z hz]
  · funext σ z
    change Form.extD (fun w => Form.gradeCLM d k (β σ w)) z = g σ z
    rw [Form.extD_gradeCLM ((hβ.1 σ).differentiable (by simp) z),
      show Form.extD (β σ) z = g σ z from congrFun (congrFun hg σ) z,
      Form.gradeCLM_of_mem (hk σ z)]

/-- In dimension zero the integral of a square is nonnegative. -/
theorem integral_mul_self_nonneg_of_point {ι : Type} [Fintype ι] (X : ChartAtlas ι 0)
    (a : ι → (Fin 0 → ℂ) → Form 0) : 0 ≤ X.integral (a * a) := by
  refine Finset.sum_nonneg fun σ _ => integral_nonneg fun z =>
    mul_nonneg (X.bump_nonneg σ σ z) ?_
  have h : a σ z = a σ z ∅ • (1 : Form 0) := by
    rw [← Form.monomial_empty]
    refine Form.ext fun s => ?_
    rw [Finset.eq_empty_of_forall_notMem fun a (_ : a ∈ s) => (ofLex a).1.elim0,
      Form.smul_apply, Form.monomial_apply, if_pos rfl, mul_one]
  rw [Pi.mul_apply, Pi.mul_apply, h, smul_mul_smul_comm, one_mul, map_smul, smul_eq_mul]
  exact mul_nonneg (mul_self_nonneg _) (le_of_eq_of_le rfl <| by
    rw [show Form.top 0 (1 : Form 0) = (1 : Form 0) ∅ from rfl, ← Form.monomial_empty,
      Form.monomial_apply, if_pos rfl]
    exact zero_le_one)

end ChartAtlas

namespace HodgeStar.MiddleCalculus

variable {ι : Type} [Fintype ι] {d : ℕ} {X : ChartAtlas ι d} {S : HodgeStar X} {k n : ℕ}

/-- A closed invariant middle form of degree `2 m` whose product with the Kähler form is exact
has a square of integral of sign `(-1) ^ m`. -/
theorem integral_mul_self_nonneg (K : S.MiddleCalculus k n) (happ : K.HasApproximation)
    {w : ι → (Fin d → ℂ) → Form d} {m : ℕ} (hn : n = 2 * m)
    (hdMid : ∀ x, S.toForm (n + 1) (K.dMid x) = ChartAtlas.extD (S.toForm n x))
    (hdAbove : ∀ x, S.toForm (n + 2) (K.dAbove x) = ChartAtlas.extD (S.toForm (n + 1) x))
    (hrot : ∀ x σ z, S.toForm n (K.rot x) σ z = Form.J d (S.toForm n x σ z))
    (hlef : ∀ x, S.toForm (n + 2) (K.lef x) = w * S.toForm n x)
    {a : ι → (Fin d → ℂ) → Form d} (ha : X.IsGlobal a) (hgr : a ∈ ChartAtlas.gr (2 * m))
    (hcl : ChartAtlas.extD a = 0) (hJ : ∀ σ z, Form.J d (a σ z) = a σ z)
    (hex : ∃ β, X.IsGlobal β ∧ ChartAtlas.extD β = w * a) :
    0 ≤ (-1) ^ m * X.integral (a * a) := by
  set y : S.Smooth n := S.ofForm a ⟨ha, hn ▸ hgr⟩
  have key := K.hodgeSign_mul_integral_nonneg happ (y := y) (S.toForm_injective ?_)
    (S.toForm_injective ?_) ?_
  · have hs : hodgeSign n = (-1) ^ m := hn ▸ hodgeSign_two_mul m
    rw [hs] at key
    exact key
  · rw [hdMid, map_zero]
    exact hcl
  · funext σ z
    rw [hrot]
    exact hJ σ z
  · obtain ⟨β, hβ, hβa⟩ := hex
    have hmem : w * a ∈ ChartAtlas.gr (n + 1 + 1) := hlef y ▸ (S.toForm_mem (K.lef y)).2
    obtain ⟨b, hb, hbeq⟩ := X.exists_mem_globalGr_extD_eq hβ hβa hmem
    refine ⟨S.ofForm b hb, S.toForm_injective ?_⟩
    rw [hlef, hdAbove]
    exact hbeq.symm

end HodgeStar.MiddleCalculus

end HodgeRiemann
