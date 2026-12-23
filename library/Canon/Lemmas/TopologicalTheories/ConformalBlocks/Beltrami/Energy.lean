/-
The energies of the two parts of a closed one-form on a compact Riemann surface.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Energy
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.HolomorphicForms

/-!
# The energies of the parts of a closed form

A closed one-form of a compact Riemann surface has parts `a = ∂u + h` and `b = ∂̄u + k̄` of the two
types, with `h` and `k` holomorphic, and their energies are those of the parts of `du` plus those
of `h` and of `k`.  So they are equal when `h` and `k` have the same energy: the reflection of one
part to the other is then an isometry.

## Main results

* `FarTopology.Beltrami.formEnergy_del_add`, `FarTopology.Beltrami.formEnergy_dbar_add_conj`:
  the energies of the parts of a closed form.
-/

namespace FarTopology.Beltrami

open Complex StableMappingClass.Moduli RiemannSurface Set
open scoped ComplexConjugate

noncomputable section

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]

omit [RiemannSurface X] [CompactSpace X] in
/-- The conjugate of `∂u` is `∂̄` of the conjugate of `u`. -/
theorem dbar_conj {u : X → ℂ} (hu : IsSmoothFunction u) :
    (dbar fun x => conj (u x)) = fun e z => conj (del u e z) := by
  funext e z
  by_cases hz : z ∈ e.1.target
  · simp only [del, dbar, indicator_of_mem hz, Function.comp_def]
    exact (wirtinger_conj (hu.differentiableAt e hz)).2
  · simp [del, dbar, indicator_of_notMem hz]

/-- The energy of a sum which is orthogonal: its value is the sum of the energies. -/
theorem formEnergy_add_of_pairing_eq_zero {σ τ : atlas ℂ X → ℂ → ℂ}
    (hσ : σ ∈ zeroOneForms X) (hτ : τ ∈ zeroOneForms X)
    (h : (formPairing σ fun e z => conj (τ e z)).re = 0) :
    formEnergy (σ + τ) = formEnergy σ + formEnergy τ := by
  have hm : IsDensity fun e z => σ e z * conj (τ e z) :=
    isDensity_mul (fun e => (hσ e e).1.continuousOn)
      (fun e => continuous_conj.comp_continuousOn (hτ e e).1.continuousOn)
      (fun e e' => (hσ e e').2.2) fun e e' z hz => by simp [(hτ e e').2.2 z hz]
  have hm' : IsDensity fun e z => conj (σ e z) * τ e z := by
    have := isDensity_mul (fun e => (hτ e e).1.continuousOn)
      (fun e => continuous_conj.comp_continuousOn (hσ e e).1.continuousOn)
      (fun e e' => (hτ e e').2.2) fun e e' z hz => by simp [(hσ e e').2.2 z hz]
    simpa only [mul_comm, Function.comp_def] using this
  have hadd : IsDensity ((fun e z => σ e z * conj (τ e z)) + fun e z => conj (σ e z) * τ e z) :=
    fun e e' => ⟨(hm e e).1.add (hm' e e).1, fun z hz => by
      simp only [Pi.add_apply, (hm e e').2 z hz, (hm' e e').2 z hz]; ring⟩
  have hsq : IsDensity ((fun e z => (normSq (σ e z) : ℂ)) + fun e z => (normSq (τ e z) : ℂ)) :=
    fun e e' => ⟨(isDensity_normSq_of_mem hσ e e).1.add (isDensity_normSq_of_mem hτ e e).1,
      fun z hz => by
        simp only [Pi.add_apply, (isDensity_normSq_of_mem hσ e e').2 z hz,
          (isDensity_normSq_of_mem hτ e e').2 z hz]
        ring⟩
  have hconj : integralForm (fun e z => conj (σ e z) * τ e z) =
      conj (formPairing σ fun e z => conj (τ e z)) := by
    obtain ⟨C, hC⟩ : ∃ C : Cutoffs X, ∀ D, integralForm D = C.integral D := ⟨_, fun _ => rfl⟩
    simp only [formPairing, hC, Cutoffs.integral, map_sum, ← integral_conj]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    funext z
    obtain ⟨t, -, ht⟩ := C.nonneg j ((C.chart j).1.symm z)
    simp [ht]
  have hsplit : (fun e z => (normSq ((σ + τ) e z) : ℂ)) =
      ((fun e z => (normSq (σ e z) : ℂ)) + fun e z => (normSq (τ e z) : ℂ)) +
        ((fun e z => σ e z * conj (τ e z)) + fun e z => conj (σ e z) * τ e z) := by
    funext e z
    simp only [Pi.add_apply, normSq_eq_conj_mul_self, map_add]
    ring
  rw [formEnergy, hsplit, integralForm_add hsq hadd,
    integralForm_add (isDensity_normSq_of_mem hσ) (isDensity_normSq_of_mem hτ),
    integralForm_add hm hm', hconj]
  simp only [formPairing] at h
  simp [formEnergy, formPairing, h]

/-- A form and its conjugate have the same energy. -/
theorem formEnergy_conj (τ : atlas ℂ X → ℂ → ℂ) :
    formEnergy (fun e z => conj (τ e z)) = formEnergy τ := by
  simp [formEnergy, normSq_conj]

/-- The energy of the `(0, 1)` part `∂̄u + k̄` of a closed form. -/
theorem formEnergy_dbar_add_conj {u : X → ℂ} (hu : IsSmoothFunction u)
    {k : atlas ℂ X → ℂ → ℂ} (hk : k ∈ holomorphicOneForms X) :
    formEnergy (dbar u + fun e z => conj (k e z)) = formEnergy (dbar u) + formEnergy k := by
  rw [formEnergy_add_of_pairing_eq_zero (dbar_mem hu) (conjForm_mem hk), formEnergy_conj]
  have h := formPairing_dbar_eq_zero hu hk
  simp only [conj_conj]
  simp [h]

/-- The energy of the `(1, 0)` part `∂u + h` of a closed form. -/
theorem formEnergy_del_add {u : X → ℂ} (hu : IsSmoothFunction u)
    {h : atlas ℂ X → ℂ → ℂ} (hh : h ∈ holomorphicOneForms X) :
    formEnergy (del u + h) = formEnergy (dbar u) + formEnergy h := by
  have e1 := formEnergy_dbar_add_conj hu.conj hh
  rw [dbar_conj hu] at e1
  rw [← formEnergy_conj (del u + h)]
  have hE : formEnergy (fun e z => conj (del u e z)) = formEnergy (dbar u) := by
    rw [formEnergy_conj, formEnergy, formEnergy, integralForm_normSq_del_eq hu]
  rw [← hE, ← e1]
  congr 1
  funext e z
  simp

end

end FarTopology.Beltrami
