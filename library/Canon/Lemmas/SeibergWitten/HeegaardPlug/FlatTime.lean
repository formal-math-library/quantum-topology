/-
The time of a Heegaard plug in the flat balls about its zeros.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ChangedZeros
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DistinctZeros
import Canon.Lemmas.SeibergWitten.HeegaardPlug.MildZeros
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlugTime

/-!
# The time of a plug near its zeros

The winding of a Heegaard plug has the length one in the flat balls about the zeros, and its phase
is the time, in units of the long period. If the time of the plug grows along the field in the
handles, too, then it increases along the linear field in these balls.

## Main result

* `SeibergWitten.HeegaardPlug.PlugField.exists_time`: the time in a flat ball.
-/

open Complex Manifold Set
open scoped ContDiff Manifold Real

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}

/-- The time of the plug in the flat balls about the zeros. -/
theorem PlugField.exists_time (F : PlugField o ι a b c thin T L) (hD : IsPlugDiagram a b c T)
    (hF : F.HasTime) (j : Fin g ⊕ Fin g) :
    let f := Sum.elim F.lower F.upper j
    ∃ τ : ℂ × ℝ → ℝ, ContDiffOn ℝ ∞ τ f.source ∧ τ 0 = (3 - zeroSign j) / 2 ∧ ∀ p ∈ f.source,
      F.winding (f p) = exp (2 * π / T * (τ p * I)) ∧
      (∀ v : ℂ × ℝ, T / (2 * π) * ((show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) F.winding (f p)
        (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f p v)) / F.winding (f p)).im = fderiv ℝ τ p v) ∧
      (p ≠ 0 → 0 < zeroSign j * fderiv ℝ τ p (p.1, -2 * p.2)) := by
  intro f
  have hT : 0 < T := by linarith [hD.lt]
  have hf : F.IsFlatZero (zeroSign j) F.scale f := F.isFlatZero j
  have h1 {p : ℂ × ℝ} (hp : p ∈ f.source) : f p ∈ F.handles := F.target_subset j (f.map_source hp)
  -- the logarithm of the winding
  have h2 {t : ℝ} (ht : t ∈ Ioo (3 / 4 : ℝ) (9 / 4)) :
      exp (2 * π / T * (t * I)) ∈ slitPlane ∧
        T / (2 * π) * (log (exp (2 * π / T * (t * I)))).im = t := by
    have h3 : (2 * π / T * (t * I) : ℂ) = (2 * π / T * t : ℝ) * I := by
      push_cast
      ring
    have h4 : 2 * π / T * t < π := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hT]
      nlinarith [Real.pi_pos, hD.lt, ht.2]
    have h5 : 0 < 2 * π / T * t := mul_pos (by positivity) (by linarith [ht.1])
    rw [h3, log_exp (by simp; linarith [Real.pi_pos]) (by simpa using h4.le), mem_slitPlane_iff,
      exp_ofReal_mul_I_im, im_ofReal_mul, I_im]
    refine ⟨.inr (Real.sin_pos_of_pos_of_lt_pi h5 h4).ne', ?_⟩
    field_simp
  have h3 {p : ℂ × ℝ} (hp : p ∈ f.source) : F.winding (f p) ∈ slitPlane ∧
      F.winding (f p) = exp (2 * π / T * ((T / (2 * π) * (log (F.winding (f p))).im : ℝ) * I)) := by
    obtain ⟨t, ht, h⟩ := F.winding_handles _ (h1 hp)
    rw [h, (h2 ht).2]
    exact ⟨(h2 ht).1, rfl⟩
  have h4 {p : ℂ × ℝ} (hp : p ∈ f.source) (v : ℂ × ℝ) :
      T / (2 * π) * ((show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) F.winding (f p)
        (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f p v)) / F.winding (f p)).im =
      fderiv ℝ (fun p => T / (2 * π) * (log (F.winding (f p))).im) p v := by
    have h5 := ((F.contMDiff_winding.mdifferentiableAt (by simp)).hasMFDerivAt.comp p
      (hf.isSmoothChart.mdifferentiable.mdifferentiableAt hp).hasMFDerivAt).hasFDerivAt
    have h6 := (imCLM.hasFDerivAt.comp p (((hasDerivAt_log (h3 hp).1).hasFDerivAt.restrictScalars
      ℝ).comp p h5)).const_mul (T / (2 * π))
    exact (congrArg (fun z : ℂ => T / (2 * π) * z.im) (div_eq_mul_inv _ _)).trans
      (congrArg (fun A : ℂ × ℝ →L[ℝ] ℝ => A v) h6.fderiv).symm
  refine ⟨fun p => T / (2 * π) * (log (F.winding (f p))).im, fun p hp => ?_, ?_,
    fun p hp => ⟨(h3 hp).2, h4 hp, fun hp0 => ?_⟩⟩
  · have h5 := (F.contMDiff_winding.comp_contMDiffOn hf.isSmoothChart.contMDiffOn).contDiffOn
    have h6 := ((contDiffAt_log (n := ∞) (h3 hp).1).restrict_scalars ℝ).comp_contDiffWithinAt
      (f := F.winding ∘ f) p (h5 p hp)
    exact contDiffWithinAt_const.mul (imCLM.contDiff.contDiffAt.comp_contDiffWithinAt p h6)
  · have h5 := F.winding_zero hD j
    change T / (2 * π) * (log (F.winding (Sum.elim F.lower F.upper j 0))).im = _
    rw [h5, (h2 _).2]
    cases j <;> norm_num [zeroSign]
  · have h5 := hf.field_ne_zero (by cases j <;> simp [zeroSign]) hp hp0
    have h6 := hF _ h5 (slitPlane_ne_zero (h3 hp).1)
    rw [timeSpeed, hf.mfderiv_field F.scale_pos.ne' hp, h4 hp, map_smul, smul_eq_mul,
      div_mul_eq_mul_div] at h6
    exact (div_pos_iff_of_pos_right (mul_pos two_pos F.scale_pos)).1 h6

end SeibergWitten.HeegaardPlug
