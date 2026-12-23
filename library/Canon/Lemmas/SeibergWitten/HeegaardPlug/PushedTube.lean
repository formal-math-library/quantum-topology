/-
Tubes about closed orbits that are carried by charts.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PushedFrame
import Canon.Lemmas.SeibergWitten.VortexLine.Tube

/-!
# Tubes carried by charts

* `SeibergWitten.HeegaardPlug.exists_pushedTube`: a tube is carried by a chart.
* `SeibergWitten.HeegaardPlug.exists_tube_congr`: a tube belongs to all frames that agree in it.
-/

open Complex Manifold Module Set Topology SeibergWitten.VortexLine
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M X : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]

/-- **A tube belongs to all frames that agree in it.** -/
theorem exists_tube_congr {e e' : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} (R : LinearTube e)
    (h : ∀ p : ℝ × ℂ, ‖p.2‖ < R.radius → ∀ k, e k (R p) = e' k (R p)) :
    ∃ R' : LinearTube e', R'.period = R.period ∧ R'.radius = R.radius ∧ R'.rotation = R.rotation ∧
      R'.shear = R.shear ∧ ∀ p, R' p = R p :=
  ⟨{ period := R.period
     radius := R.radius
     rotation := R.rotation
     shear := R.shear
     toFun := R.toFun
     period_pos := R.period_pos
     radius_pos := R.radius_pos
     contDiff_rotation := R.contDiff_rotation
     contDiff_shear := R.contDiff_shear
     rotation_add := R.rotation_add
     shear_add := R.shear_add
     contMDiffOn := R.contMDiffOn
     eq_iff := R.eq_iff
     mfderiv_line := fun p hp => (R.mfderiv_line p hp).trans (h p hp 0)
     mfderiv_one := fun p hp => (R.mfderiv_one p hp).trans (h p hp 1)
     mfderiv_I := fun p hp => (R.mfderiv_I p hp).trans (h p hp 2) },
    rfl, rfl, rfl, rfl, fun _ => rfl⟩

/-- **A tube is carried by a chart.** -/
theorem exists_pushedTube {e : Fin 3 → (x : X) → TangentSpace (𝓡 3) x} (R : LinearTube e)
    {φ : OpenPartialHomeomorph X M} (hφ : IsSmoothChart (𝓡 3) (𝓡 3) φ) {r : ℝ} (hr : 0 < r)
    (hrR : r ≤ R.radius) (hs : R.image r ⊆ φ.source) :
    ∃ R' : LinearTube (pushedFrame (𝓡 3) (𝓡 3) φ e), R'.period = R.period ∧ R'.radius = r ∧
      R'.rotation = R.rotation ∧ R'.shear = R.shear ∧ ∀ p, R' p = φ (R p) := by
  have hs' (p : ℝ × ℂ) (hp : ‖p.2‖ < r) : R p ∈ φ.source := hs ⟨p, hp, rfl⟩
  have hm (p v : ℝ × ℂ) (hp : ‖p.2‖ < r) : mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (fun p => φ (R p)) p v =
      mfderiv (𝓡 3) (𝓡 3) φ (R p) (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) R p v) := by
    have h1 : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) R p :=
      (R.contMDiffOn.contMDiffAt ((isOpen_lt (by fun_prop) continuous_const).mem_nhds
        (hp.trans_le hrR))).mdifferentiableAt (by simp)
    exact congrArg (fun A => A v)
      (mfderiv_comp p (hφ.mdifferentiable.mdifferentiableAt (hs' p hp)) h1)
  refine ⟨{ period := R.period
            radius := r
            rotation := R.rotation
            shear := R.shear
            toFun := fun p => φ (R p)
            period_pos := R.period_pos
            radius_pos := hr
            contDiff_rotation := R.contDiff_rotation
            contDiff_shear := R.contDiff_shear
            rotation_add := R.rotation_add
            shear_add := R.shear_add
            contMDiffOn := hφ.contMDiffOn.comp
              (R.contMDiffOn.mono fun p hp => lt_of_lt_of_le hp hrR) hs'
            eq_iff := fun p p' hp hp' => ?_
            mfderiv_line := fun p hp => ?_
            mfderiv_one := fun p hp => ?_
            mfderiv_I := fun p hp => ?_ }, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  · rw [φ.injOn.eq_iff (hs' p hp) (hs' p' hp')]
    exact R.eq_iff p p' (hp.trans_le hrR) (hp'.trans_le hrR)
  · rw [hm p _ hp, pushedFrame_apply (hs' p hp), R.mfderiv_line p (hp.trans_le hrR)]
  · rw [hm p _ hp, pushedFrame_apply (hs' p hp), R.mfderiv_one p (hp.trans_le hrR)]
  · rw [hm p _ hp, pushedFrame_apply (hs' p hp), R.mfderiv_I p (hp.trans_le hrR)]

end SeibergWitten.HeegaardPlug
