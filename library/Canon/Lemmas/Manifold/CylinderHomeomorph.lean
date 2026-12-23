/-
Reparametrising a cylinder so that a given map has no longer an invertible derivative.
-/
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Homeomorphisms of a cylinder that spoil a derivative

A homeomorphism of the unit interval can have a vanishing derivative at any given point, as
`s ↦ s³` has at `0`.  Applied to the second coordinate of a cylinder `M × [0, 1]` it takes a map
into the cylinder to one whose derivative at a given point is not surjective.

## Main results

* `unitInterval.exists_homeomorph_hasDerivAt_zero`
* `Manifold.exists_homeomorph_prod_not_basis_mfderiv`
-/

open Set Manifold
open scoped Manifold ContDiff

/-- The unit interval has a homeomorphism whose derivative vanishes at a given point. -/
theorem unitInterval.exists_homeomorph_hasDerivAt_zero (s₀ : unitInterval) :
    ∃ (γ : ℝ → ℝ) (φ : unitInterval ≃ₜ unitInterval),
      (∀ s, (φ s : ℝ) = γ s) ∧ HasDerivAt γ 0 s₀ := by
  obtain ⟨a, ha⟩ := s₀
  have hc : 0 < (1 - a) ^ 3 + a ^ 3 := by
    rcases ha.1.eq_or_lt with rfl | h
    · norm_num
    · exact add_pos_of_nonneg_of_pos (pow_nonneg (sub_nonneg.2 ha.2) 3) (pow_pos h 3)
  let γ : ℝ → ℝ := fun s => ((s - a) ^ 3 + a ^ 3) / ((1 - a) ^ 3 + a ^ 3)
  have hmono : StrictMono γ := fun s t hst => by
    have h : (s - a) ^ 3 < (t - a) ^ 3 := (Odd.strictMono_pow (by decide)) (by linarith)
    exact div_lt_div_of_pos_right (by linarith) hc
  have h0 : γ 0 = 0 := by simp only [γ]; ring
  have h1 : γ 1 = 1 := div_self hc.ne'
  have hcont : Continuous γ := by fun_prop
  have hmem (s : unitInterval) : γ s ∈ unitInterval :=
    ⟨h0 ▸ hmono.monotone s.2.1, h1 ▸ hmono.monotone s.2.2⟩
  have hbij : Function.Bijective fun s : unitInterval => (⟨γ s, hmem s⟩ : unitInterval) := by
    refine ⟨fun s t h => Subtype.ext (hmono.injective (congrArg Subtype.val h)), fun t => ?_⟩
    obtain ⟨s, hs, hst⟩ := intermediate_value_Icc zero_le_one hcont.continuousOn
      (show (t : ℝ) ∈ Icc (γ 0) (γ 1) by rw [h0, h1]; exact t.2)
    exact ⟨⟨s, hs⟩, Subtype.ext hst⟩
  refine ⟨γ, Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hbij)
    (by exact (hcont.comp continuous_subtype_val).subtype_mk _), fun _ => rfl, ?_⟩
  have h := ((((hasDerivAt_id a).sub_const a).pow 3).add_const (a ^ 3)).div_const
    ((1 - a) ^ 3 + a ^ 3)
  simpa using h

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Let `f` be a map from a vector space to the cylinder `M × [0, 1]`, and `v` a nonempty family
of vectors.  For some homeomorphism `φ` of the cylinder the derivative of `φ ∘ f` at `t` does not
take `v` to a basis of the tangent space. -/
theorem exists_homeomorph_prod_not_basis_mfderiv {ι : Type*} [Nonempty ι]
    (f : F → M × Icc (0 : ℝ) 1) (t : F) (v : ι → F) :
    ∃ φ : M × Icc (0 : ℝ) 1 ≃ₜ M × Icc (0 : ℝ) 1,
      ¬ ∃ b : Module.Basis ι ℝ (TangentSpace (I.prod (𝓡∂ 1)) (φ (f t))),
        ∀ i, b i = mfderiv 𝓘(ℝ, F) (I.prod (𝓡∂ 1)) (φ ∘ f) t (v i) := by
  by_cases hf : MDifferentiableAt 𝓘(ℝ, F) (I.prod (𝓡∂ 1)) f t
  · obtain ⟨γ, ψ, hψ, hγ⟩ := unitInterval.exists_homeomorph_hasDerivAt_zero (f t).2
    let φ : M × Icc (0 : ℝ) 1 ≃ₜ M × Icc (0 : ℝ) 1 := (Homeomorph.refl M).prodCongr ψ
    refine ⟨φ, fun ⟨b, hb⟩ => ?_⟩
    have hφ : MDifferentiableAt 𝓘(ℝ, F) (I.prod (𝓡∂ 1)) (φ ∘ f) t := by
      by_contra h
      obtain ⟨i⟩ := ‹Nonempty ι›
      refine b.ne_zero i ((hb i).trans ?_)
      rw [mfderiv_zero_of_not_mdifferentiableAt h]
      rfl
    let p : M × Icc (0 : ℝ) 1 → ℝ := fun x => x.2
    have hp (x) : MDifferentiableAt (I.prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) p x :=
      (contMDiff_subtypeVal_Icc.comp contMDiff_snd).mdifferentiableAt one_ne_zero
    have h₁ := (hp (φ (f t))).hasMFDerivAt.comp t hφ.hasMFDerivAt
    have h₂ := (hγ.hasFDerivAt.hasMFDerivAt (f' := _)).comp t ((hp (f t)).comp t hf).hasMFDerivAt
    have h₃ : p ∘ φ ∘ f = γ ∘ p ∘ f := funext fun x => hψ (f x).2
    rw [h₃] at h₁
    have h₄ := hasMFDerivAt_unique h₁ h₂
    have h₅ (i) : mfderiv (I.prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) p (φ (f t)) (b i) = 0 := by
      rw [hb i]
      refine (congrArg (fun L => L (v i)) h₄).trans ?_
      rw [ContinuousLinearMap.toSpanSingleton_zero]
      rfl
    have h₆ : (mfderiv (I.prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) p (φ (f t))).toLinearMap = 0 := b.ext h₅
    have h₇ : MDifferentiableAt (𝓡∂ 1) (I.prod (𝓡∂ 1)) (fun s => ((φ (f t)).1, s)) (φ (f t)).2 :=
      (contMDiff_const.prodMk contMDiff_id).mdifferentiableAt one_ne_zero
    have h₈ := mfderiv_comp (φ (f t)).2 (hp (φ (f t))) h₇
    have h₉ := mfderiv_subtypeVal_Icc_one (φ (f t)).2
    exact one_ne_zero (α := ℝ) (h₉.symm.trans ((congrArg (fun L => L 1) h₈).trans
      (LinearMap.congr_fun h₆ (mfderiv (𝓡∂ 1) (I.prod (𝓡∂ 1)) (fun s => ((φ (f t)).1, s))
        (φ (f t)).2 1))))
  · refine ⟨Homeomorph.refl _, fun ⟨b, hb⟩ => ?_⟩
    obtain ⟨i⟩ := ‹Nonempty ι›
    refine b.ne_zero i ((hb i).trans ?_)
    have h := mfderiv_zero_of_not_mdifferentiableAt hf
    exact congrArg (fun L => L (v i)) h

end Manifold
