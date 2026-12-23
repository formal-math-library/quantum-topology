/-
The change of parameters in linear coordinates.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Model.Coordinates
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Comp

/-!
# The change of parameters in linear coordinates

A change of parameters of the model curves, holomorphic near the origin, which fixes each parameter
at the origin of the second variable, keeps the nodes of `C` and has injective derivative in the
second variable, has the same properties in linear coordinates.

## Main definitions

* `CoverDiscs.coordinateMap`.

## Main results

* `CoverDiscs.coordinateMap_spec`.
-/

open Set Filter Topology

noncomputable section

namespace StableMappingClass.Moduli.CoverDiscs

variable {g n r : ℕ} {C : StableNodalCurve g n} (F : CoverDiscs C) {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- A change of parameters read in linear coordinates. -/
def coordinateMap (eV : (Fin r → ℂ) ≃L[ℂ] V)
    (Λ : Param F.crit C.nodes n × V → Param F.crit C.nodes n)
    (q : (Fin F.paramDim → ℂ) × (Fin r → ℂ)) : Fin F.paramDim → ℂ :=
  F.paramEquiv.symm (Λ (F.paramEquiv q.1, eV q.2))

/-- **The coordinate map of a change of parameters** is holomorphic near the origin, fixes the
parameters, is injective to first order in the extra ones and moves no smoothing parameter. -/
theorem coordinateMap_spec (eV : (Fin r → ℂ) ≃L[ℂ] V)
    {Λ : Param F.crit C.nodes n × V → Param F.crit C.nodes n}
    {N : Set (Param F.crit C.nodes n × V)} (hN : IsOpen N)
    (h0 : (0 : Param F.crit C.nodes n × V) ∈ N) (hd : DifferentiableOn ℂ Λ N)
    (hfix : ∀ w, (w, (0 : V)) ∈ N → Λ (w, 0) = w)
    (hnode : ∀ v, ((0 : Param F.crit C.nodes n), v) ∈ N → ∀ k, ((Λ (0, v)).2.1 k).2 = 0)
    (hinj : ∀ v, fderiv ℂ Λ 0 (0, v) = 0 → v = 0) :
    (∃ W : Set ((Fin F.paramDim → ℂ) × (Fin r → ℂ)), IsOpen W ∧ 0 ∈ W ∧
      DifferentiableOn ℂ (F.coordinateMap eV Λ) W) ∧
    (∀ᶠ a in 𝓝 (0 : Fin F.paramDim → ℂ), F.coordinateMap eV Λ (a, 0) = a) ∧
    (∀ v, fderiv ℂ (F.coordinateMap eV Λ) 0 (0, v) = 0 → v = 0) ∧
    ∀ k v, F.smoothing k (fderiv ℂ (F.coordinateMap eV Λ) 0 (0, v)) = 0 := by
  obtain ⟨j, hj⟩ : ∃ j : ((Fin F.paramDim → ℂ) × (Fin r → ℂ)) →L[ℂ]
      (Param F.crit C.nodes n × V), ∀ q, j q = (F.paramEquiv q.1, eV q.2) :=
    ⟨(F.paramEquiv : (Fin F.paramDim → ℂ) →L[ℂ] _).prodMap (eV : (Fin r → ℂ) →L[ℂ] V),
      fun _ => rfl⟩
  have hmap : F.coordinateMap eV Λ = F.paramEquiv.symm ∘ Λ ∘ j :=
    funext fun q => by simp [coordinateMap, hj]
  have hW : j ⁻¹' N ∈ 𝓝 0 := (hN.preimage j.continuous).mem_nhds (by simpa using h0)
  have hΛ : DifferentiableAt ℂ Λ (j 0) := by
    rw [map_zero]
    exact hd.differentiableAt (hN.mem_nhds h0)
  have hderiv : fderiv ℂ (F.coordinateMap eV Λ) 0 =
      (F.paramEquiv.symm : Param F.crit C.nodes n →L[ℂ] _).comp ((fderiv ℂ Λ (j 0)).comp j) := by
    rw [hmap]
    exact (F.paramEquiv.symm.hasFDerivAt.comp 0 (hΛ.hasFDerivAt.comp 0 j.hasFDerivAt)).fderiv
  refine ⟨⟨j ⁻¹' N, hN.preimage j.continuous, by simpa using h0, hmap ▸
    F.paramEquiv.symm.differentiable.comp_differentiableOn
      (hd.comp j.differentiable.differentiableOn fun q hq => hq)⟩, ?_, fun v hv => ?_,
    fun k v => ?_⟩
  · have hpair : Tendsto (fun a : Fin F.paramDim → ℂ => (a, (0 : Fin r → ℂ))) (𝓝 0) (𝓝 0) :=
      (continuous_id.prodMk continuous_const).tendsto' 0 0 rfl
    filter_upwards [hpair.eventually hW] with a ha
    replace ha : j (a, 0) ∈ N := ha
    rw [hj, map_zero] at ha
    simp [coordinateMap, hfix _ ha]
  · rw [hderiv] at hv
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      EmbeddingLike.map_eq_zero_iff, hj, map_zero, Prod.fst_zero, Prod.snd_zero,
      Prod.mk_zero_zero] at hv
    exact (EmbeddingLike.map_eq_zero_iff).1 (hinj _ hv)
  · -- the smoothing parameters vanish along the second variable
    have hev : (fun v : Fin r → ℂ => F.smoothing k (F.coordinateMap eV Λ (0, v))) =ᶠ[𝓝 0]
        fun _ => (0 : ℂ) := by
      have hpair : Tendsto (fun v : Fin r → ℂ => ((0 : Fin F.paramDim → ℂ), v)) (𝓝 0) (𝓝 0) :=
        (continuous_const.prodMk continuous_id).tendsto' 0 0 rfl
      filter_upwards [hpair.eventually hW] with u hu
      replace hu : j (0, u) ∈ N := hu
      rw [hj, map_zero] at hu
      simp [coordinateMap, hnode _ hu k]
    have hd' : DifferentiableAt ℂ (F.coordinateMap eV Λ) 0 := by
      rw [hmap]
      exact F.paramEquiv.symm.differentiableAt.comp 0 (hΛ.comp 0 j.differentiableAt)
    have hcomp := (F.smoothing k).hasFDerivAt.comp (0 : Fin r → ℂ)
      ((show HasFDerivAt (F.coordinateMap eV Λ) (fderiv ℂ (F.coordinateMap eV Λ) 0)
        (ContinuousLinearMap.inr ℂ (Fin F.paramDim → ℂ) (Fin r → ℂ) 0) by
          rw [map_zero]; exact hd'.hasFDerivAt).comp (0 : Fin r → ℂ)
        (ContinuousLinearMap.inr ℂ (Fin F.paramDim → ℂ) (Fin r → ℂ)).hasFDerivAt)
    exact DFunLike.congr_fun (hcomp.unique ((hasFDerivAt_const (0 : ℂ) (0 : Fin r → ℂ)
      ).congr_of_eventuallyEq hev)) v

end StableMappingClass.Moduli.CoverDiscs
