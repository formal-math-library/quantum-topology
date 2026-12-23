/-
A holomorphic form that vanishes near one point of a connected surface is zero.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Covers.OrderFiniteness

/-!
# The identity theorem for holomorphic forms

## Main results

* `StableMappingClass.Moduli.eq_zero_of_formOrder_eq_top`: a form of infinite order at a point is
  zero.
-/

open Filter Set Module
open scoped Manifold ContDiff Topology

namespace StableMappingClass.Moduli

section Connected

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [ConnectedSpace X]

/-- A holomorphic form which is zero near one point of a connected surface is zero. -/
theorem eq_zero_of_formOrder_eq_top {θ : atlas ℂ X → ℂ → ℂ}
    (hθ : θ ∈ RiemannSurface.holomorphicOneForms X) {x₀ : X} (h : formOrder θ x₀ = ⊤) : θ = 0 := by
  have hfam := isMeromorphicFamily_of_mem hθ
  have htop : ∀ x, formOrder θ x = ⊤ := fun x => by
    by_contra hx
    exact hfam.formOrder_ne_top hx x₀ h
  funext e z
  by_cases hz : z ∈ e.1.target
  · have hzs : z ∈ (e.1.symm.trans (chartMem (e.1.symm z)).1).source := by simp [hz]
    have h0 : meromorphicOrderAt (θ e) z = ⊤ :=
      ((meromorphicOrderAt_coefficient hθ (chartMem (e.1.symm z)) e hzs).trans (by
        exact htop (e.1.symm z)))
    exact tendsto_nhds_unique ((analyticAt_coefficient hθ e hz).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := {z}ᶜ)))
      ((tendsto_const_nhds (x := (0 : ℂ))).congr' ((meromorphicOrderAt_eq_top_iff.1 h0).mono
        fun w hw => hw.symm))
  · exact (hθ e e).2.1 hz

end Connected

end StableMappingClass.Moduli
