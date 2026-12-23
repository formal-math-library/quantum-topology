/-
The zeros of a section on a surface are isolated.
-/
import Canon.Lemmas.SeibergWitten.SpinorFlow.CrossingMap
import Canon.Lemmas.SeibergWitten.SpinorFlow.VortexSet
import Canon.Lemmas.SeibergWitten.VortexLine.TubeFields

/-!
# Zeros of a section on a surface

## Main results

* `SeibergWitten.SpinorFlow.finite_zeros_of_crossingSign`: there are finitely many regular zeros.
* `SeibergWitten.SpinorFlow.eventually_ne_zero_of_isEnd`: there are none near an end.
-/

open Complex EmbeddedContact Filter Manifold Manifold3 Module Set Topology
open InstantonFloer.Closed (OrientedFrame)
open SeibergWitten.VortexLine (LinearTube)
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.SpinorFlow

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y}
  {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ} {v n : Y → Fin 3 → ℝ}
  {ψ : (y : Y) → TangentSpace (𝓡 3) y} {u : Parametrisation Y} {b : ℝ × Y → ℍ[ℝ]}

/-- The zeros of a section on a surface, if they are regular and not near the punctures. -/
theorem finite_zeros_of_crossingSign (hu : IsFramedSurface α ψ u)
    (hb : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ b)
    (hbP : ∀ z ∈ u.punctures, ∀ᶠ y in 𝓝[≠] z, b (u.map y) ≠ 0)
    (hbu : ∀ z ∈ u.interior, b (u.map z) = 0 → crossingSign n b u z ≠ 0) :
    {z ∈ u.interior | b (u.map z) = 0}.Finite := by
  obtain ⟨hm, hcomp, ht2, hus, -⟩ := hu
  by_contra h
  obtain ⟨z, hz⟩ := Set.Infinite.exists_accPt_principal h
  have h1 := accPt_iff_frequently_nhdsNE.1 hz
  refine h1 ?_
  by_cases hzi : z ∈ u.interior
  · have hint := u.isOpen_interior
    have hgd : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) u.map z :=
      (hus.contMDiffAt (hint.mem_nhds hzi)).mdifferentiableAt (by simp)
    by_cases h0 : b (u.map z) = 0
    · have h2 := hbu z hzi h0
      let D : ℂ →L[ℝ] ℍ[ℝ] := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℍ[ℝ]) (fun y => b (u.map y)) z
      have hD : Function.Injective D := injective_of_im_spinorInner_ne_zero
        (n := n (u.map z).2) fun h3 => h2 ((congrArg (fun x : ℝ => (SignType.sign x : ℤ)) h3).trans
          (by simp))
      obtain ⟨C, -, hC⟩ := (D : ℂ →ₗ[ℝ] ℍ[ℝ]).injective_iff_antilipschitz.1 hD
      have h3 := (hasFDerivAt_comp_chartAt_symm (((hb _).mdifferentiableAt (by simp)).comp z
        hgd)).eventually_ne (c := 0) ⟨C, hC⟩
      have hs : ∀ᶠ y in 𝓝[≠] z, y ∈ (chartAt ℂ z).source :=
        nhdsWithin_le_nhds ((chartAt ℂ z).open_source.mem_nhds (mem_chart_source ℂ z))
      have h4 : Tendsto (fun y => chartAt ℂ z y - chartAt ℂ z z) (𝓝[≠] z) (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have h5 := ((chartAt ℂ z).continuousAt (mem_chart_source ℂ z)).tendsto.sub_const
            (chartAt ℂ z z)
          rw [sub_self] at h5
          exact h5.mono_left nhdsWithin_le_nhds
        · filter_upwards [hs, self_mem_nhdsWithin] with y hy hyz
          exact sub_ne_zero.2 ((chartAt ℂ z).injOn.ne hy (mem_chart_source ℂ z) hyz)
      filter_upwards [h4.eventually h3, hs] with y hy hys hy'
      refine hy ?_
      rw [add_sub_cancel, (chartAt ℂ z).left_inv hys]
      exact hy'.2
    · filter_upwards [nhdsWithin_le_nhds ((hb.continuous.continuousAt.comp
        hgd.continuousAt).eventually_ne h0)] with y hy hy' using hy hy'.2
  · filter_upwards [hbP z (not_not.1 hzi)] with y hy hy' using hy hy'.2

/-- Near an end a section has no zeros if it has none near the orbit. -/
theorem eventually_ne_zero_of_isEnd [T2Space Y] (e : OrientedFrame o) (hα : IsContactForm o α)
    {T : LinearTube e.toFun}
    (hbT : ∀ p, ‖p.2‖ ≤ T.radius / 2 → ∀ s : ℝ, 1 ≤ |s| → b (s, T p) ≠ 0) {z : u.Domain} {σ : ℤˣ}
    {m : ℕ} (h : u.IsEnd α z σ T.orbit m) : ∀ᶠ y in 𝓝[≠] z, b (u.map y) ≠ 0 := by
  have h1 := h.tendsToEnd hα
  have h2 : T.image (T.radius / 2) ∈ 𝓝ˢ T.orbit := by
    refine (VortexLine.LinearTube.isOpen_image T e.isFrame ?_).mem_nhdsSet.2 ?_
    · linarith [T.radius_pos]
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨p, by simpa [show p.2 = 0 from hp] using half_pos T.radius_pos, rfl⟩
  filter_upwards [h1.height 1, h1.near h2] with y hy hy'
  obtain ⟨p, hp, hpy⟩ := hy' 0 ⟨le_rfl, zero_le_one⟩
  have h3 := hy 0 ⟨le_rfl, zero_le_one⟩
  have h4 : (1 : ℝ) ≤ |(u.map y).1| := by
    have h5 := h3.le.trans (le_abs_self _)
    rwa [abs_mul, show |((σ : ℤ) : ℝ)| = 1 by rcases Int.units_eq_one_or σ with h | h <;> simp [h],
      one_mul] at h5
  have h5 := hbT p (le_of_lt hp) _ h4
  rwa [hpy] at h5

end SeibergWitten.SpinorFlow
