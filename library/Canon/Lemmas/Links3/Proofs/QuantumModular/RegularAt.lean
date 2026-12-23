import Canon.Lemmas.EichlerIntegral.QuantumModular
import Canon.Lemmas.QuantumModular.Automorphy
import Canon.Published3.QuantumModular.VectorForm

/-!
# Quantum modularity of radial values at a point

The radial values of the partial theta series of a space of periodic functions are the coordinates
of one function on the rational numbers with values in the dual of the space. The defects of the
radial values are analytic at every point off the pole, for every matrix of a subgroup of finite
index, if and only if this function is a vector-valued quantum modular form in the official sense.

## Main results

* `Published3.Links.RegularAt.radialFunctional`: the function with values in the dual.
* `Published3.Links.RegularAt.isVectorQuantumModularForm_iff`: the two conditions.
* `Published3.Links.RegularAt.isVectorQuantumModularForm_radialFunctional`: both hold.
-/

noncomputable section

namespace Published3.Links.RegularAt

open Complex EichlerIntegral Filter Topology
open scoped MatrixGroups
open _root_.QuantumModular (automorphyFactor automorphyFactor_natCast_div_two)

variable {M : ℕ} [NeZero M] {j : ℕ} {u : ℤ}

/-- The radial value is additive in the function. -/
theorem radialValue_add (hj : j ≤ 1) (hM : Even M) (hu : (2 * M : ℤ) ∣ u ^ 2 - 1)
    {φ ψ : ZMod M → ℂ} (hφ : φ ∈ space M j u) (hψ : ψ ∈ space M j u) (x : ℚ) :
    radialValue j (φ + ψ) x = radialValue j φ x + radialValue j ψ x := by
  set τ : ℝ → ℂ := fun t => (x : ℂ) + t * I
  have him (t : ℝ) : (τ t).im = t := by simp [τ]
  have hτ : Tendsto τ (𝓝[>] (0 : ℝ)) (𝓝 (x : ℂ)) :=
    (Continuous.tendsto' (by fun_prop) _ _ (by simp [τ])).mono_left nhdsWithin_le_nhds
  have hc : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < (τ t).im ∧ ‖τ t - x‖ ≤ 2 * (τ t).im :=
    eventually_nhdsWithin_of_forall fun t (ht : (0 : ℝ) < t) => by
      rw [him, add_sub_cancel_left, norm_mul, norm_I, mul_one, norm_real,
        Real.norm_of_nonneg ht.le]
      exact ⟨ht, by linarith⟩
  refine tendsto_nhds_unique
    (tendsto_series_radialValue hj hM hu ((space M j u).add_mem hφ hψ) hτ hc) ?_
  refine ((tendsto_series_radialValue hj hM hu hφ hτ hc).add
    (tendsto_series_radialValue hj hM hu hψ hτ hc)).congr' ?_
  filter_upwards [hc] with t ht
  have h := series_sub (j := j) ht.1 (φ + ψ) ψ
  rw [add_sub_cancel_right] at h
  rw [h, sub_add_cancel]

/-- The radial values at a rational number, as a linear form. -/
def radialForm (hj : j ≤ 1) (hM : Even M) (hu : (2 * M : ℤ) ∣ u ^ 2 - 1) (x : ℚ) :
    space M j u →ₗ[ℂ] ℂ where
  toFun ψ := radialValue j (ψ : ZMod M → ℂ) x
  map_add' φ ψ := by rw [Submodule.coe_add, radialValue_add hj hM hu φ.2 ψ.2]
  map_smul' c ψ := by
    rw [Submodule.coe_smul, radialValue_smul hj hM hu ψ.2, RingHom.id_apply, smul_eq_mul]

/-- **The radial values at a rational number**, as a functional on the space of functions. -/
def radialFunctional (hj : j ≤ 1) (hM : Even M) (hu : (2 * M : ℤ) ∣ u ^ 2 - 1) (x : ℚ) :
    space M j u →L[ℂ] ℂ :=
  (radialForm hj hM hu x).toContinuousLinearMap

/-- The operator of a matrix, as an automorphism of the space. -/
def automorphism {γ : SL(2, ℤ)} {L : (ZMod M → ℂ) →ₗ[ℂ] (ZMod M → ℂ)}
    (h : IsTransform j u γ L) : space M j u ≃L[ℂ] space M j u :=
  (LinearEquiv.ofInjectiveEndo (L.restrict h.mem) fun φ ψ hφψ => by
    have hdet : LinearMap.det L ≠ 0 := fun h0 => by
      have := h.det_fin
      rw [h0] at this
      exact this.isUnit.ne_zero rfl
    exact Subtype.ext ((LinearMap.equivOfDetNeZero L hdet).injective
      (congrArg Subtype.val hφψ))).toContinuousLinearEquiv

/-- The transpose of the operator of a matrix. -/
def transpose {γ : SL(2, ℤ)} {L : (ZMod M → ℂ) →ₗ[ℂ] (ZMod M → ℂ)}
    (h : IsTransform j u γ L) : (space M j u →L[ℂ] ℂ) ≃L[ℂ] (space M j u →L[ℂ] ℂ) :=
  (automorphism h).symm.arrowCongr (ContinuousLinearEquiv.refl ℂ ℂ)

/-- The transpose of the operator `L` composes a functional with `L`. -/
theorem transpose_apply {γ : SL(2, ℤ)} {L : (ZMod M → ℂ) →ₗ[ℂ] (ZMod M → ℂ)}
    (h : IsTransform j u γ L) (l : space M j u →L[ℂ] ℂ) (ψ : space M j u) :
    transpose h l ψ = l ⟨L ψ, h.mem ψ ψ.2⟩ :=
  rfl

/-- The transposed operators of the matrices of a subgroup form a multiplier system. -/
theorem transpose_mul {A B : SL(2, ℤ)} {LA LB LAB : (ZMod M → ℂ) →ₗ[ℂ] (ZMod M → ℂ)}
    (hA : IsTransform j u A LA) (hB : IsTransform j u B LB) (hAB : IsTransform j u (A * B) LAB)
    {x : ℝ} (hx : moebDen B x ≠ 0) (hx' : moebDen (A * B) x ≠ 0) (l : space M j u →L[ℂ] ℂ) :
    automorphyFactor (((2 * j + 1 : ℕ) : ℝ) / 2) (A * B) x • transpose hAB l =
      (automorphyFactor (((2 * j + 1 : ℕ) : ℝ) / 2) A (moeb B x) *
        automorphyFactor (((2 * j + 1 : ℕ) : ℝ) / 2) B x) • transpose hB (transpose hA l) := by
  obtain ⟨σ, hσ, hmul⟩ := exists_halfWeight_mul A B
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> ring
  have hσpow : σ ^ (2 * j + 1) = σ := by rw [pow_succ, pow_mul, sq, hσ2, one_pow, one_mul]
  have hxA : moebDen A (moeb B x) ≠ 0 := fun h0 => hx' (by rw [moebDen_mul A B x hx, h0, zero_mul])
  rw [automorphyFactor_natCast_div_two _ _ hx', automorphyFactor_natCast_div_two _ _ hx,
    automorphyFactor_natCast_div_two _ _ hxA]
  ext ψ
  have hL : (⟨LAB ψ, hAB.mem ψ ψ.2⟩ : space M j u) =
      σ • (⟨LA (LB ψ), hA.mem _ (hB.mem ψ ψ.2)⟩ : space M j u) :=
    Subtype.ext (hAB.eqOn (hA.mul hB hσ hmul) ψ.2)
  simp only [smul_apply, transpose_apply, smul_eq_mul]
  rw [hL, map_smul, smul_eq_mul, hmul (x : ℂ) (by simp)
    (by rw [← moebDen_ofReal]; exact ofReal_ne_zero.2 hx)
    (by rw [← moebDen_ofReal]; exact ofReal_ne_zero.2 hx'), mul_pow, mul_pow, hσpow, moeb_ofReal]
  linear_combination (halfWeight A (moeb B (x : ℂ)) ^ (2 * j + 1) *
    halfWeight B (x : ℂ) ^ (2 * j + 1) * l ⟨LA (LB ψ), hA.mem _ (hB.mem ψ ψ.2)⟩) * hσ2

/-- **Quantum modularity of the radial values.**  The defects of the radial values are analytic at
every point off the pole, for every matrix of a subgroup of finite index, exactly when the
functional is a vector-valued quantum modular form. -/
theorem isVectorQuantumModularForm_iff (hj : j ≤ 1) (hM : Even M) (hu : (2 * M : ℤ) ∣ u ^ 2 - 1)
    (Γ : Subgroup SL(2, ℤ)) [hΓ : Γ.FiniteIndex] {L : Γ → (ZMod M → ℂ) →ₗ[ℂ] (ZMod M → ℂ)}
    (hL : ∀ γ : Γ, IsTransform j u γ.1 (L γ)) :
    (∀ (γ : Γ) (x₀ : ℝ), moebDen γ.1 x₀ ≠ 0 → IsRegularAt j u γ.1 (L γ) x₀) ↔
      QuantumModular.IsVectorQuantumModularForm (((2 * j + 1 : ℕ) : ℝ) / 2) Γ
        (fun γ => transpose (hL γ)) (radialFunctional hj hM hu) := by
  -- the defect at a rational number, evaluated at a function of the space
  have hval (γ : Γ) (x : ℚ) (hx : moebDen γ.1 (x : ℝ) ≠ 0) (ψ : space M j u) :
      (radialFunctional hj hM hu x -
        automorphyFactor (((2 * j + 1 : ℕ) : ℝ) / 2) γ.1 x •
          transpose (hL γ) (radialFunctional hj hM hu (moeb γ.1 x))) ψ =
        radialValue j (ψ : ZMod M → ℂ) x - halfWeight γ.1 ((x : ℝ) : ℂ) ^ (2 * j + 1) *
          radialValue j (L γ ψ) (moeb γ.1 x) := by
    rw [automorphyFactor_natCast_div_two _ γ.1 hx]
    rfl
  constructor
  · intro h
    refine ⟨hΓ, fun γ δ x hx hx' l => transpose_mul (hL γ) (hL δ) (hL (γ * δ)) hx hx' l,
      fun γ => ?_⟩
    have hψ (ψ : space M j u) := exists_analyticOnNhd_of_local (U := {y | moebDen γ.1 y ≠ 0})
      (D := fun x : ℚ => radialValue j (ψ : ZMod M → ℂ) x -
        halfWeight γ.1 ((x : ℝ) : ℂ) ^ (2 * j + 1) * radialValue j (L γ ψ) (moeb γ.1 x))
      fun x₀ hx₀ => by
        obtain ⟨g, hg, hev⟩ := h γ x₀ hx₀ ψ ψ.2
        exact ⟨g, hg, hev.mono fun y hy x hxy => by rw [← hy x hxy, hxy]⟩
    choose g hg hge using hψ
    let b := Module.finBasis ℂ (space M j u)
    refine ⟨fun y => ∑ i, g (b i) y • (b.coord i).toContinuousLinearMap, fun y hy => ?_,
      fun x hx => ?_⟩
    · refine Finset.analyticAt_fun_sum _ fun i _ => ?_
      have h := ContinuousLinearMap.analyticAt (𝕜 := ℂ) (ContinuousLinearMap.toSpanSingleton ℂ
        (b.coord i).toContinuousLinearMap) (g (b i) y)
      exact (h.restrictScalars (𝕜 := ℝ)).comp (hg (b i) y hy)
    · have hx' : moebDen γ.1 (x : ℝ) ≠ 0 := by
        rw [← moebDen_ratCast]
        exact_mod_cast hx
      refine ContinuousLinearMap.coe_injective (b.ext fun k => ?_)
      trans g (b k) x
      · simp [Finsupp.single_apply]
      · rw [← hge (b k) x hx']
        exact (hval γ x hx' (b k)).symm
  · rintro ⟨-, -, h⟩ γ x₀ hx₀ ψ hψ
    obtain ⟨g, hg, he⟩ := h γ
    refine ⟨fun y => g y ⟨ψ, hψ⟩, ?_, ?_⟩
    · exact (((ContinuousLinearMap.apply ℂ ℂ (⟨ψ, hψ⟩ : space M j u)).restrictScalars
        ℝ).analyticAt _).comp (hg x₀ hx₀)
    · have hden : ∀ᶠ y : ℝ in 𝓝 x₀, moebDen γ.1 y ≠ 0 :=
        ContinuousAt.eventually_ne (by unfold moebDen; fun_prop) hx₀
      filter_upwards [hden] with y hy x hxy
      subst hxy
      have hx : moebDen γ.1 x ≠ 0 := by
        rw [← moebDen_ratCast] at hy
        exact_mod_cast hy
      exact (hval γ x hy ⟨ψ, hψ⟩).symm.trans (congrArg (· ⟨ψ, hψ⟩) (he x hx).symm)

/-- **The radial values form a vector-valued quantum modular form**, for the operators of the
matrices of a subgroup of finite index. -/
theorem isVectorQuantumModularForm_radialFunctional (hj : j ≤ 1) (hM : Even M)
    (hu : (2 * M : ℤ) ∣ u ^ 2 - 1) (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex]
    {L : Γ → (ZMod M → ℂ) →ₗ[ℂ] (ZMod M → ℂ)} (hL : ∀ γ : Γ, IsTransform j u γ.1 (L γ)) :
    QuantumModular.IsVectorQuantumModularForm (((2 * j + 1 : ℕ) : ℝ) / 2) Γ
      (fun γ => transpose (hL γ)) (radialFunctional hj hM hu) :=
  (isVectorQuantumModularForm_iff hj hM hu Γ hL).1 fun γ x₀ hx₀ ψ hψ => by
    obtain ⟨L', h', hreg⟩ := exists_isTransform_isRegularAt (u := u) hj hM hu γ.1 x₀ hx₀
    rw [(hL γ).eqOn h' hψ]
    exact hreg ψ hψ

end Published3.Links.RegularAt
