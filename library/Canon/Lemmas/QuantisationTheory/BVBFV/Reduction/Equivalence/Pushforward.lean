/-
The BV pushforward along a Lagrangian subspace as a linear map.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Lagrangian.Exact
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.LagrangianUnique

/-!
# The BV pushforward as a linear map

Let the exponential of the residual action have a fibre integral over the Lagrangian subspace `L`.
Then the fibre integral of `exp S · X` over `L` is `exp S'` times the restriction of the exponential
of a contraction applied to `X`.  The contraction is the same for all `X`, so this is linear in `X`,
and so is the constant factor.

## Main result

* `QuantisationTheory.BVBFV.exists_homotopyTensor_isFibreIntegral_iff`
-/

open scoped Manifold ContDiff Classical Matrix
open Module BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} [Fintype ι] {W W' : ResidualSpace P}
  {M : Bool → W'.Res → W.Res → ℝ}

/-- **The BV pushforward over a Lagrangian subspace is a linear map**: it takes `exp S · X` to
`exp S'` times the restriction of `Y`, the exponential of a contraction applied to `X`.  Here `X`
has boundedly many residual coordinates at each order, and without boundary fields its part of order
zero is one. -/
theorem exists_homotopyTensor_isFibreIntegral_iff (hM : IsResidualReduction W W' M)
    {L : Submodule ℝ (Bool × ι × W.Res → ℝ)}
    {Ψ₁ : List (W'.gaugeData.variables ι).Point → StateRing} {κ : LaurentSeries ℂ}
    (hL : IsFibreIntegral n P.aPart W.deg W'.deg (componentMatrix ι M) L
      (exp (W.residualAction : List (W.gaugeData.variables ι).Point → StateRing)) Ψ₁ κ) :
    ∃ c : Matrix (Bool × ι × W.Res) (Bool × ι × W.Res) ℝ, IsHomotopyTensor W W' M c ∧
      ∀ {X Y : List (W.gaugeData.variables ι).Point → StateRing},
        X ∈ formalFunctionals (W.gaugeData.variables ι) StateRing →
        (∀ K C, ∃ m, VanishesBeyond K C m X) →
        (∀ res : List (W.gaugeData.variables ι).Point,
          (∀ x ∈ res, CompositeIndex.block? x.1 = none) →
            PowerSeries.coeff 0 (X res) = if res = [] then 1 else 0) →
        EventuallyAgree variableWeight (fun _ => Y) (fun N => contractionExp c N X) →
        ∀ (Ψ : List (W'.gaugeData.variables ι).Point → StateRing) (κ' : LaurentSeries ℂ),
          IsFibreIntegral n P.aPart W.deg W'.deg (componentMatrix ι M) L
              (mul (exp W.residualAction) X) Ψ κ' ↔
            Ψ = mul (exp W'.residualAction) (comap (substitutionMap (componentMatrix ι M)) Y) ∧
              κ' = κ := by
  obtain ⟨m, de, e, f, σ, q, g, rfl, hdeg, horth, hdual, hspan, hpar, heven, hqq, hdet, hg, hg₂,
    hFg, hΨ, rfl⟩ := hL
  have he := fun r y => (hdeg r y).1
  have hq := fun r s => (hqq r s).2
  have hact := fun r s => actionValue_eq_exponent_of_factor (X := one) he hq hg₂
    (fun res _ => by by_cases h : res = [] <;> simp [one, h]) (by rw [mul_one', hFg]) r s
  refine ⟨contractionTensor e q, isHomotopyTensor_contractionTensor hM σ hdeg horth hdual hdet hq
    hact, fun {X Y} hX hXb hX₁ hY Ψ κ' => ?_⟩
  have hQ : (Matrix.of fun r s => actionValue W (e r) (e s)) = q := Matrix.ext hact
  obtain ⟨Ψ₀, h₀, hΨ₀⟩ := exists_isFibreIntegral_of_frame hM σ hdeg horth hdual hspan hpar heven
    (hQ ▸ hdet) (actionValue_image_eq_zero hM he fun r x => (horth r x).1) hX
    (fun y y' => (hX₁ _ (by simp [CompositeIndex.block?])).trans (if_neg (List.cons_ne_nil _ _)))
    (fun K l => by
      obtain ⟨B, hB⟩ := hXb K (l.map variableWeight).sum
      refine ⟨B, fun res hres => (hB _ l ?_ le_rfl (by simpa using hres.le) K le_rfl).trans
        (map_zero _)⟩
      intro x hx
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
      rfl)
  rw [hQ] at h₀ hΨ₀
  have hS := ((hY.comap (substitutionMap (componentMatrix ι M))
    (variableWeight_le_of_mem_apply_substitutionMap _)).mul (exp W'.residualAction)).apply
  have key : Ψ₀ = mul (exp W'.residualAction) (comap (substitutionMap (componentMatrix ι M)) Y) :=
    funext fun l => PowerSeries.ext fun K => by
      obtain ⟨N, h₁, h₂⟩ := ((eventually_coeff_truncatedExpectation hΨ₀ l K).and (hS l K)).exists
      rw [h₁, h₂, truncatedExpectation_mul_comap he
        (fun b => twist_exp (twist_residualAction W') b) hX]
  constructor
  · intro h
    have h0 : PowerSeries.coeff 0 (mul (exp W.residualAction) X []) ≠ 0 := by
      have h1 := hX₁ [] (by simp)
      simp [mul, splits, exp, pow, one, h1]
    obtain ⟨rfl, rfl⟩ :=
      isFibreIntegral_unique (mul_mem (exp_mem (residualAction_mem W)) hX) h0 h h₀
    exact ⟨key, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact key ▸ h₀

end QuantisationTheory.BVBFV
