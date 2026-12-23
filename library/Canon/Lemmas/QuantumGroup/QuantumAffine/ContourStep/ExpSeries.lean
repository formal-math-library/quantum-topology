import Canon.Lemmas.QuantumGroup.GTL.Tensor.RationalProduct
import Canon.Lemmas.QuantumGroup.GTL.Tensor.RationalValue

/-!
# Exponentials of series with commuting coefficients

For commuting elements `a₁, a₂, …` of a finite-dimensional algebra, such that the exponential of
`∑ a m x ^ m` is the expansion of a rational function, the series converges near `0`, and the sum of
the exponential series is the exponential of the sum.

## Main results

* `QuantumGroup.QuantumAffine.ContourStep.exists_hasSum_exp`
* `QuantumGroup.QuantumAffine.ContourStep.hasDerivAt_exp_of_commute`: the derivative of `exp (G x)`.
* `QuantumGroup.QuantumAffine.ContourStep.eventuallyEq_of_exp`: a logarithm near `1` is unique.
-/

noncomputable section

open Filter Topology Finset Polynomial LinearRecurrence

universe u

namespace QuantumGroup.QuantumAffine.ContourStep

variable {A : Type u} [NormedRing A] [NormedAlgebra ℂ A]

/-- Commuting elements lie in a commutative algebra. -/
theorem exists_normedCommRing [FiniteDimensional ℂ A] {a : ℕ → A}
    (ha : ∀ i j, Commute (a i) (a j)) :
    ∃ (R : Type u) (_ : NormedCommRing R) (_ : NormedAlgebra ℂ R) (_ : FiniteDimensional ℂ R)
      (ι : R →ₐ[ℂ] A) (e : ℕ → R), (∀ x, ‖ι x‖ = ‖x‖) ∧ ∀ n, ι (e n) = a n := by
  set s : Set A := Set.range a
  have hs : ∀ x ∈ s, ∀ y ∈ s, x * y = y * x := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact ha i j
  let iR : NormedCommRing (Algebra.adjoin ℂ s) :=
    { (inferInstance : NormedRing (Algebra.adjoin ℂ s)) with
      mul_comm := fun x y => Subtype.ext (Algebra.commute_of_mem_adjoin_of_forall_mem_commute y.2
        fun z hz => (Algebra.commute_of_mem_adjoin_of_forall_mem_commute x.2
          fun w hw => hs z hz w hw).symm) }
  exact ⟨Algebra.adjoin ℂ s, iR, inferInstance, inferInstance, (Algebra.adjoin ℂ s).val,
    fun n => ⟨a n, Algebra.subset_adjoin ⟨n, rfl⟩⟩, fun x => rfl, fun n => rfl⟩

/-- **The exponential of a series with commuting coefficients.** -/
theorem exists_hasSum_exp [FiniteDimensional ℂ A] {a : ℕ → A} (ha : ∀ i j, Commute (a i) (a j))
    (h : ∃ g : ℂ[X], g ≠ 0 ∧ IsGeneratingPoly g fun n => expCoeff a (n + 1)) :
    ∃ G : ℂ → A, AnalyticAt ℂ G 0 ∧ G 0 = 0 ∧ (∀ x y, Commute (G x) (G y)) ∧
      ∀ᶠ x in 𝓝 0, HasSum (fun m => x ^ (m + 1) • a (m + 1)) (G x) ∧
        HasSum (fun n => x ^ n • expCoeff a n) (NormedSpace.exp (G x)) := by
  obtain ⟨R, _, _, _, ι, e, hι, he⟩ := exists_normedCommRing ha
  have hc : Continuous ι := (AddMonoidHomClass.isometry_of_norm ι hι).continuous
  have hinj : Function.Injective ι := (AddMonoidHomClass.isometry_of_norm ι hι).injective
  have hexp : GTL.IsRationalExp e :=
    GTL.isRationalExp_of_algHom ι hinj (AlgHom.id ℂ A) he h
  obtain ⟨D, ρ, hD, hρ, hb⟩ := hexp.exists_norm_le
  let : NormedAlgebra ℚ R := NormedAlgebra.restrictScalars ℚ ℂ R
  let : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  set G : ℂ → A := fun x => ∑' m, x ^ (m + 1) • a (m + 1)
  have hsmall : ∀ᶠ x : ℂ in 𝓝 0, 2 * ρ * ‖x‖ < 1 :=
    (((continuous_norm.tendsto' (0 : ℂ) 0 norm_zero).const_mul (2 * ρ)).eventually_lt_const
      (by simp))
  have hsum : ∀ x : ℂ, 2 * ρ * ‖x‖ < 1 → Summable fun m => x ^ (m + 1) • e (m + 1) := fun x hx => by
    refine .of_norm_bounded ((summable_nat_add_iff 1).2 ((summable_geometric_of_lt_one
      (mul_nonneg (by linarith) (norm_nonneg x)) (?_ : ρ * ‖x‖ < 1)).mul_left D)) fun m => ?_
    · nlinarith [norm_nonneg x]
    · rw [norm_smul, norm_pow, mul_pow, mul_comm (ρ ^ _), mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hb _) (by positivity)
  have key : ∀ᶠ x in 𝓝 0, HasSum (fun m => x ^ (m + 1) • a (m + 1)) (G x) ∧
      HasSum (fun n => x ^ n • expCoeff a n) (NormedSpace.exp (G x)) := by
    filter_upwards [hsmall] with x hx
    have h1 := (hsum x hx).hasSum.map ι hc
    simp only [Function.comp_def, map_smul, he] at h1
    have hG : G x = ι (∑' m, x ^ (m + 1) • e (m + 1)) := h1.tsum_eq
    refine ⟨hG ▸ h1, ?_⟩
    have h2 := (GTL.hasSum_exp hD (by linarith) hb hx).map ι hc
    rw [NormedSpace.map_exp ι hc, ← hG] at h2
    simpa only [Function.comp_def, map_smul, map_expCoeff, he] using h2
  refine ⟨G, ?_, by simp [G], fun x y => ?_, key⟩
  · refine ⟨fun n => ContinuousMultilinearMap.mkPiRing ℂ (Fin n) (if n = 0 then 0 else a n),
      hasFPowerSeriesAt_iff.2 ?_⟩
    filter_upwards [key] with x hx
    refine ((hasSum_nat_add_iff' 1).1 ?_)
    simpa [FormalMultilinearSeries.coeff] using hx.1
  · exact Commute.tsum_right _ fun i => Commute.tsum_left _ fun j =>
      ((ha _ _).smul_left _).smul_right _

variable [CompleteSpace A]

/-- The derivative of the exponential of a curve whose values commute. -/
theorem hasDerivAt_exp_of_commute {G : ℂ → A} {G' : A} {x : ℂ} (hG : HasDerivAt G G' x)
    (hc : ∀ᶠ y in 𝓝 x, Commute (G x) (G y)) :
    HasDerivAt (fun y => NormedSpace.exp (G y)) (NormedSpace.exp (G x) * G') x := by
  let : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  have h : HasDerivAt (fun y => NormedSpace.exp (G y - G x)) G' x := by
    have h0 : HasFDerivAt (NormedSpace.exp : A → A) (1 : A →L[ℂ] A) (G x - G x) := by
      rw [sub_self]
      exact hasFDerivAt_exp_zero
    exact h0.comp_hasDerivAt x (hG.sub_const (G x))
  refine (h.const_mul (NormedSpace.exp (G x))).congr_of_eventuallyEq (hc.mono fun y hy => ?_)
  dsimp only
  rw [← NormedSpace.exp_add_of_commute (hy.sub_right (Commute.refl _)), add_sub_cancel]

/-- **Logarithms near one are unique**: two functions that tend to `0` and have the same exponential
are equal near the point. -/
theorem eventuallyEq_of_exp {X : Type*} {l : Filter X} {G H : X → A} (hG : Tendsto G l (𝓝 0))
    (hH : Tendsto H l (𝓝 0))
    (h : (fun x => NormedSpace.exp (G x)) =ᶠ[l] fun x => NormedSpace.exp (H x)) : G =ᶠ[l] H := by
  have hs : HasStrictFDerivAt (NormedSpace.exp : A → A)
      ((ContinuousLinearEquiv.refl ℂ A : A ≃L[ℂ] A) : A →L[ℂ] A) 0 := hasStrictFDerivAt_exp_zero
  have hsource := hs.toOpenPartialHomeomorph.open_source.mem_nhds
    hs.mem_toOpenPartialHomeomorph_source
  filter_upwards [h, hG hsource, hH hsource] with x hx hGx hHx
  exact hs.toOpenPartialHomeomorph.injOn hGx hHx hx

end QuantumGroup.QuantumAffine.ContourStep
