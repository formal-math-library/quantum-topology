import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# A regular function as the first coordinate of the plane

At a point of the plane where a smooth function has non-zero derivative some smooth change of
coordinates has the function as its first coordinate.
-/

noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace Canon

/-- A smooth function of the plane with non-zero derivative at a point is the first coordinate of
a smooth change of coordinates near that point. -/
theorem exists_coordinateChange_of_fderiv_ne_zero {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U)
    (hg : ContDiffOn ℝ ∞ g U) {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ U)
    (hd : fderiv ℝ g p ≠ 0) :
    ∃ φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)),
      p ∈ φ.source ∧ φ.source ⊆ U ∧
      ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target ∧
      ∀ q ∈ φ.source, φ q 0 = g q := by
  obtain ⟨j, hj⟩ : ∃ j, ∀ v : (EuclideanSpace ℝ (Fin 2)), fderiv ℝ g p v = 0 → v j = 0 → v = 0 := by
    by_contra! hall
    obtain ⟨v, hv, hv0, hvne⟩ := hall 0
    obtain ⟨w, hw, hw1, hwne⟩ := hall 1
    refine hd (ContinuousLinearMap.ext fun u => ?_)
    have hv' : v = v 1 • EuclideanSpace.single 1 (1 : ℝ) := by
      ext i; fin_cases i <;> simp [hv0]
    have hw' : w = w 0 • EuclideanSpace.single 0 (1 : ℝ) := by
      ext i; fin_cases i <;> simp [hw1]
    rw [hv', map_smul, smul_eq_mul, mul_eq_zero] at hv
    rw [hw', map_smul, smul_eq_mul, mul_eq_zero] at hw
    have h1 := hv.resolve_left fun h => hvne (by rw [hv', h, zero_smul])
    have h0 := hw.resolve_left fun h => hwne (by rw [hw', h, zero_smul])
    have hu : u = u 0 • EuclideanSpace.single 0 (1 : ℝ) + u 1 • EuclideanSpace.single 1 1 := by
      ext i; fin_cases i <;> simp
    rw [hu, map_add, map_smul, map_smul, h0, h1]
    simp
  let Ψ : (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2)) := fun q => !₂[g q, q j]
  have hΨ : ContDiffOn ℝ ∞ Ψ U := contDiffOn_euclidean.2 fun i => by
    fin_cases i
    · simpa [Ψ] using hg
    · simpa [Ψ] using (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffOn
  have hdΨ : Function.Injective (fderiv ℝ Ψ p) := by
    have hgp : HasFDerivAt g (fderiv ℝ g p) p :=
      ((hg.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hp)).hasFDerivAt
    have hΨp : HasFDerivAt Ψ (fderiv ℝ Ψ p) p :=
      ((hΨ.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hp)).hasFDerivAt
    refine (injective_iff_map_eq_zero _).2 fun v hv => hj v ?_ ?_
    · have h0 := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp p
        hΨp).congr_of_eventuallyEq
        (f₁ := g) (Eventually.of_forall fun q => by simp [Ψ])
      rw [hgp.unique h0]
      simp [hv]
    · have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp p
        hΨp).congr_of_eventuallyEq
        (f₁ := EuclideanSpace.proj (𝕜 := ℝ) j) (Eventually.of_forall fun q => by simp [Ψ])
      have := DFunLike.congr_fun ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.unique h1) v
      simpa [hv] using this
  let A : (EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] (EuclideanSpace ℝ (Fin 2)) :=
    (LinearEquiv.ofInjectiveEndo (fderiv ℝ Ψ p).toLinearMap hdΨ).toContinuousLinearEquiv
  have hA : HasFDerivAt Ψ (A : (EuclideanSpace ℝ (Fin 2)) →L[ℝ] (EuclideanSpace ℝ (Fin 2))) p := by
    have h : HasFDerivAt Ψ (fderiv ℝ Ψ p) p :=
      ((hΨ.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hp)).hasFDerivAt
    exact h.congr_fderiv (ContinuousLinearMap.ext fun v => rfl)
  have hat : ContDiffAt ℝ ∞ Ψ p := hΨ.contDiffAt (hU.mem_nhds hp)
  set φ₀ := hat.toOpenPartialHomeomorph Ψ hA (by simp)
  let O : Set (EuclideanSpace ℝ (Fin 2)) := U ∩ fderiv ℝ Ψ ⁻¹' range
    ((↑) : ((EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] (EuclideanSpace ℝ (Fin 2))) →
      (EuclideanSpace ℝ (Fin 2)) →L[ℝ] (EuclideanSpace ℝ (Fin 2)))
  have hO : IsOpen O :=
    (hΨ.continuousOn_fderiv_of_isOpen hU (by simp)).isOpen_inter_preimage hU
      ContinuousLinearEquiv.isOpen
  refine ⟨φ₀.restrOpen O hO, ⟨ContDiffAt.mem_toOpenPartialHomeomorph_source hat hA _, hp, A,
    hA.fderiv.symm⟩, fun q hq => hq.2.1, hΨ.mono fun q hq => hq.2.1, fun q hq => ?_,
    fun q _ => by simp [φ₀, Ψ]⟩
  obtain ⟨hqO, A', hA'⟩ := hq.2
  have hq' : HasFDerivAt Ψ (A' : (EuclideanSpace ℝ (Fin 2)) →L[ℝ] (EuclideanSpace ℝ (Fin 2)))
      (φ₀.symm q) := hA' ▸
    ((hΨ.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hqO)).hasFDerivAt
  exact (φ₀.contDiffAt_symm hq.1 hq' (hΨ.contDiffAt (hU.mem_nhds hqO))).contDiffWithinAt

end Canon
