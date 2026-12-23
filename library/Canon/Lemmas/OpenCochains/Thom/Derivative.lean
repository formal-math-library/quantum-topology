/-
Maps with an invertible complex derivative and the class of the origin.
-/
import Canon.Lemmas.OpenCochains.Thom.Linear
import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Maps with an invertible derivative

A continuous map of a complex vector space to itself whose only zero is the origin, and which has an
invertible complex derivative there, is homotopic to the derivative by maps whose only zero is the
origin.  So it acts trivially on the cohomology relative to the vectors other than zero.

## Main results

* `OpenCochains.map_eq_of_hasFDerivAt`.
-/

open AlgebraicTopology Asymptotics Filter Set Topology

namespace OpenCochains

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {f : C(V, V)} {L : V →L[ℂ] V}

/-- The values on small multiples, divided by the factor, converge to the derivative. -/
theorem continuous_inv_smul_comp_smul (hf : HasFDerivAt f L 0) (h0 : f 0 = 0) :
    Continuous fun q : ℂ × V => L q.2 + q.1⁻¹ • (f (q.1 • q.2) - L (q.1 • q.2)) := by
  refine (L.continuous.comp continuous_snd).add (continuous_iff_continuousAt.2 fun ⟨s, v⟩ => ?_)
  rcases eq_or_ne s 0 with rfl | hs
  · have h1 : (fun w => f w - L w) =o[𝓝 0] fun w => w := by
      simpa [h0] using hf.isLittleO
    have h2 : Tendsto (fun q : ℂ × V => q.1 • q.2) (𝓝 (0, v)) (𝓝 0) := by
      simpa using (continuous_smul (M := ℂ) (X := V)).tendsto (0, v)
    have h3 : (fun q : ℂ × V => q.1⁻¹ • q.1 • q.2) =O[𝓝 (0, v)] fun q => q.2 := by
      refine .of_bound 1 (Eventually.of_forall fun q => ?_)
      rcases eq_or_ne q.1 0 with h | h
      · simp [h]
      · rw [inv_smul_smul₀ h, one_mul]
    have h4 := (((isBigO_refl (fun q : ℂ × V => q.1⁻¹) _).smul_isLittleO
      (h1.comp_tendsto h2)).trans_isBigO h3).trans_isBigO
        (continuousAt_snd.tendsto.isBigO_one ℝ)
    rw [ContinuousAt, inv_zero, zero_smul]
    exact (isLittleO_one_iff ℝ).1 h4
  · exact (continuousAt_fst.inv₀ hs).smul (by fun_prop)

/-- **A map with an invertible derivative acts trivially.** -/
theorem map_eq_of_hasFDerivAt (R : Type) [CommRing R] [FiniteDimensional ℂ V]
    (hf : HasFDerivAt f L 0) (hL : Function.Injective L) (h0 : f 0 = 0)
    (h : MapsTo f ({0}ᶜ : Set V) ({0}ᶜ : Set V)) {n : ℕ}
    (c : relativeCohomology R V R ({0}ᶜ : Set V) n) : relativeCohomology.map R R n f h c = c := by
  have hc : Continuous fun q : unitInterval × V => ((q.1 : ℝ) : ℂ) := by fun_prop
  refine (LinearMap.congr_fun (relativeCohomology.map_eq_of_homotopy R R n
    (mapsTo_linear_compl_zero hL) h ⟨_, (continuous_inv_smul_comp_smul hf h0).comp
      (hc.prodMk continuous_snd)⟩ (fun z => by simp) (fun z => by simp)
      fun t v hv => ?_) c).symm.trans (map_linear_eq R hL _ c)
  change L v + ((t : ℝ) : ℂ)⁻¹ • (f (((t : ℝ) : ℂ) • v) - L (((t : ℝ) : ℂ) • v)) ≠ 0
  rcases eq_or_ne ((t : ℝ) : ℂ) 0 with ht | ht
  · rw [ht, inv_zero, zero_smul, add_zero]
    exact mapsTo_linear_compl_zero hL hv
  · rw [map_smul L, smul_sub, inv_smul_smul₀ ht, add_sub_cancel]
    exact smul_ne_zero (inv_ne_zero ht) (h (smul_ne_zero ht hv))

end OpenCochains
