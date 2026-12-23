/-
The normal fields of the two clocks of a page.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlaneClocks
import Canon.Lemmas.SeibergWitten.MovingPath.ComplexClocks

/-!
# The normal fields of the clocks of a page

Two clocks measure the complex time of the planes outside a plug. Their densities along such a plane
are complex linear, and so are the normal fields of the clocks.

## Main result

* `SeibergWitten.HeegaardPlug.PlugField.clockNormal_eq_neg_mul`
-/

open Complex EmbeddedContact Filter Manifold Set Topology
open SeibergWitten.DiscSurface SeibergWitten.LargeField SeibergWitten.MovingPath
open SeibergWitten.VortexPosition SeibergWitten.VortexSurface
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ} (F : PlugField o ι a b c thin T L)
  {σ₀ : ℂ} [T2Space M] [CompactSpace M] {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : M) → TangentSpace (𝓡 3) y} {v : ℝ → M → Fin 3 → ℝ} {Ω : Set (ℝ × M)}
  {σ P B : ℝ → M → ℍ[ℝ]} {d : ℝ} {foot : ℝ × M → ℝ × M} {R : ℝ → M → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}

/-- **The normal fields of two clocks** with complex linear densities along a plane outside the
plug, at a point `p` of this plane. -/
theorem PlugField.clockNormal_eq_neg_mul (hσ₀ : σ₀.im ∈ Ioo (5 / 2) (T + 1 / 2)) (hT : 6 < T)
    (hS : IsCurveSetting he u v Ω σ P B d foot R) {w w' : ℝ → ℝ} {G G' k : M → ℝ}
    (hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G) (hG' : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G')
    (hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k) {p : ℝ × M} (hp : p ∈ F.plane σ₀)
    (h0 : ∀ᶠ x in 𝓝 p, (x ∈ F.plane σ₀ → x ∈ Ω ∧ σ x.1 x.2 = 0) ∧ v x.1 x.2 = F.field x.2 ∧
      ∀ k, e k x.2 = F.frame k x.2)
    (h : ∀ z, clockDensity (F.planeMap σ₀) w' G' k z = I * clockDensity (F.planeMap σ₀) w G k z) :
    clockNormal he u v σ w' (gradientForm e G' k) p.1 p.2 =
      -(clockNormal he u v σ w (gradientForm e G k) p.1 p.2 * imQ (direction he u p.2)) := by
  have hN := F.isComplexChart_planeMap (σ₀ := σ₀)
  set N : Set (ℂ × ℂ) := {x | (x.1, (σ₀ + x.2).im) ∈ F.back.source ∩ F.back ⁻¹' F.handlesᶜ}
  have hN0 (z : ℂ) : (z, 0) ∈ N := by
    change (z, (σ₀ + 0).im) ∈ F.back.source ∩ F.back ⁻¹' F.handlesᶜ
    rw [add_zero]
    exact F.mem_back_source_of_mem hσ₀ hT z
  have hpl (z : ℂ) : F.planeMap σ₀ (z, 0) ∈ F.plane σ₀ := by
    rw [F.planeMap_zero, plane_eq_range hT hσ₀]
    exact mem_range_self z
  obtain ⟨z, hz⟩ := (plane_eq_range hT hσ₀).le hp
  obtain rfl : F.planeMap σ₀ (z, 0) = p := (F.planeMap_zero z).trans hz
  let O := interior {x : ℝ × M | v x.1 x.2 = F.field x.2 ∧ ∀ k, e k x.2 = F.frame k x.2}
  have hN' : IsComplexChart he v (N ∩ F.planeMap σ₀ ⁻¹' O) (F.planeMap σ₀)
      fun _ => I • ContinuousLinearMap.id ℝ (ℂ × ℂ) := by
    refine ⟨hN.contMDiffOn.continuousOn.isOpen_inter_preimage hN.isOpen isOpen_interior,
      hN.contMDiffOn.mono inter_subset_left, contDiffOn_const, fun x hx a => ?_⟩
    obtain ⟨h2, h3⟩ := interior_subset hx.2
    rw [EmbeddedContact.Flat.leftMul_congr (he := F.isFrame) h3 h2]
    exact hN.leftMul_apply x hx.1 a
  have hc : Continuous fun z : ℂ => F.planeMap σ₀ (z, 0) :=
    (hN.contMDiffOn.continuousOn.comp_continuous (by fun_prop) hN0 :)
  exact MovingPath.clockNormal_eq_neg_mul hS hN' hG hG' hk w w'
    ⟨hN0 z, mem_interior_iff_mem_nhds.2 (h0.mono fun x hx => hx.2)⟩ (fun a c => by simp)
    (boxQuaternion_injective (F.isBox_planeMap.injective_boxDeriv _ (hN0 z)))
    ((hc.continuousAt.eventually h0).mono fun x hx => hx.1 (hpl x)) (h z)

end SeibergWitten.HeegaardPlug
