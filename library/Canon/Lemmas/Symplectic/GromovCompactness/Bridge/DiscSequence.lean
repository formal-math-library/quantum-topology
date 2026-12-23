/-
Sequences of discs in a symplectic manifold and their root components.
-/
import Canon.Lemmas.Symplectic.GromovCompactness.Bridge.ComponentConvergence
import Canon.Lemmas.Symplectic.GromovCompactness.Root.Reading

/-!
# Discs as a sequence of readings, and the disc at the root

Holomorphic discs of bounded area, composed with the Cayley map, are a sequence of discs in the
sense of the readings on the half plane, of energy their area.  A root limit of such readings
closes up to a holomorphic disc whose area is its energy, and the discs, reparametrised by the
change of the half plane read on the disc, converge to it in `C^∞` off the images of the points.

## Main results

* `isDiscSequence_of_isDisc`: the sequence.
* `IsRootLimit.isDisc`: the disc at the root.
* `IsRootLimit.tendstoSmoothlyOn_disc`: the convergence to it.
-/

open Set Metric Filter JHolomorphic FloerAnalysis
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace Symplectic.GromovCompactness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] {σ : SymplecticForm 𝓘(ℝ, E) M}
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {L : Set M} {e : M → W}
  {Ω : M → W →L[ℝ] W →L[ℝ] ℝ}
  {J : Option ℕ → ∀ x : M, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {u : ℕ → ℂ → M} {κ : ℕ → ℕ}

omit [TopologicalSpace M] in
/-- A reading of the composite with a transformation is a reading of the map. -/
theorem halfReading_reparametrise (u : ℂ → M) (g A : Matrix.GeneralLinearGroup (Fin 2) ℂ) :
    halfReading (fun x => reparametrise u g x) A =
      fun z => reparametrise u (g * A) (planePoint z) := by
  funext z
  simp only [halfReading, reparametrise, mul_smul]

/-- The Cayley map after a transformation of the half sphere carries it onto the disc. -/
theorem PreservesHalfSphere.mapsHalfSphere {A : Matrix.GeneralLinearGroup (Fin 2) ℂ}
    (hA : PreservesHalfSphere A) : MapsHalfSphere (cayleyGL * A) := fun x => by
  rw [mul_smul, cayleyGL_smul_mem_closedDisc, hA]

/-- **Discs of bounded area** are a sequence of discs of bounded energy. -/
theorem isDiscSequence_of_isDisc (h : IsCurveSetting L e Ω J)
    (hΩσ : ∀ (x : M) (ξ η : TangentSpace 𝓘(ℝ, E) x),
      Ω x (pushTangent e x ξ) (pushTangent e x η) = σ.toFun x ![ξ, η])
    (hκ : Tendsto κ atTop atTop) (hσ : ∀ n, σ.IsTamed (J (some (κ n))))
    (hu : ∀ n, IsDisc (J (some (κ n))) L (u n)) {C : ℝ}
    (hC : ∀ n, σ.area (u n) (closedBall 0 1) ≤ C) :
    IsDiscSequence L e Ω J κ (fun n x => reparametrise (u n) cayleyGL x)
      (fun n => σ.area (u n) (closedBall 0 1)) C where
  index := hκ
  holomorphic n A hA := by
    rw [halfReading_reparametrise]
    exact isHolomorphicOn_discReading (hu n) (h.sq_apply _) hA.mapsHalfSphere
  energy_eq n A hA := by
    rw [halfReading_reparametrise]
    exact (energyOn_discReading_univ h.target.contMDiff h.continuous_form h.form_self hΩσ (hσ n)
      (hu n) (h.sq_apply _) hA.mapsHalfSphere).1
  nonneg n := (energyOn_discReading_univ h.target.contMDiff h.continuous_form h.form_self hΩσ (hσ n)
    (hu n) (h.sq_apply _) mapsHalfSphere_cayleyGL).2
  le := hC

variable [FiniteDimensional ℝ E] {F : ℕ → OnePoint ℂ → M} {E₀ : ℕ → ℝ} {C ħ : ℝ}
  {w w' : ℝ × ℝ → M} {B : Finset (ℝ × ℝ)} {mass : ℝ × ℝ → ℝ}

/-- **The disc at the root**: it is holomorphic and its area is the energy of the limit. -/
theorem IsRootLimit.isDisc (hR : IsRootLimit L e Ω (J none) ħ F E₀ w w' B mass)
    (h : IsCurveSetting L e Ω J) (hJ : IsAlmostComplexStructure (J none))
    (hσ : σ.IsTamed (J none))
    (hΩσ : ∀ (x : M) (ξ η : TangentSpace 𝓘(ℝ, E) x),
      Ω x (pushTangent e x ξ) (pushTangent e x η) = σ.toFun x ![ξ, η]) :
    IsDisc (J none) L (discOfHalfPlane w (w' 0)) ∧
      (energyOn Ω e halfPlane w univ).toReal =
        σ.area (discOfHalfPlane w (w' 0)) (closedBall 0 1) := by
  have hd := isDisc_discOfHalfPlane hJ hR.holomorphic hR.holomorphic_inv hR.inv_eq
  obtain ⟨hen, hnn⟩ := h.energyOn_eq_area_discOfHalfPlane (v := w) hσ hΩσ hd
  exact ⟨hd, by rw [hen, ENNReal.toReal_ofReal hnn]⟩

/-- **Convergence at the root**, on the disc less the images of the points. -/
theorem IsRootLimit.tendstoSmoothlyOn_disc [FiniteDimensional ℝ W]
    (hR : IsRootLimit L e Ω (J none) ħ F E₀ w w' B mass) (h : IsCurveSetting L e Ω J)
    (hF : IsDiscSequence L e Ω J κ F E₀ C) :
    Manifold.TendstoSmoothlyOn 𝓘(ℝ, E) (fun n (z : ℂ) => F n (cayleyGL • (z : OnePoint ℂ)))
      (discOfHalfPlane w (w' 0)) atTop
      {z : ℂ | z ∈ closedBall (0 : ℂ) 1 ∧
        ∀ b ∈ B, (z : OnePoint ℂ) ≠ cayleyGL • planePoint b} := by
  have hsm : ∀ {A : Matrix.GeneralLinearGroup (Fin 2) ℂ}, PreservesHalfSphere A → ∀ n,
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ (halfReading (F n) A) halfPlane := fun hA n =>
    (hF.holomorphic n _ hA).contMDiffOn.mono (subset_inter (subset_univ _) subset_rfl)
  have hinfty : cayleyGL • ((-1 : ℂ) : OnePoint ℂ) = OnePoint.infty := by
    rw [← cayleyGL_smul_infty, cayleyGL_smul_smul]
  exact hR.tendsto.disc_closed h.target (f := fun n x => F n (cayleyGL • x))
    (hR.holomorphic.contMDiffOn.mono (subset_inter (subset_univ _) subset_rfl))
    (hsm preservesHalfSphere_one) hR.tendsto_inv
    (hR.holomorphic_inv.contMDiffOn.mono (subset_inter (subset_univ _) subset_rfl))
    (hsm preservesHalfSphere_invGL)
    (fun n z _ => by simp [halfReading, cayleyGL_smul_smul])
    (fun n x hx => by simpa using halfReading_mul_invGL_apply (F n) 1 hx)
    (fun n => by simp [halfReading, hinfty, invGL_smul_planePoint_zero])
    hR.inv_eq

end Symplectic.GromovCompactness
