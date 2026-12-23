/-
Clocks whose densities are complex linear.
-/
import Canon.Lemmas.SeibergWitten.MovingPath.ClockDensity

/-!
# Clocks with complex linear densities

The density of one clock along a holomorphic curve may be `I` times the density of another one.
Then the normal fields of the two clocks belong together for the complex structure of the normal
bundle.

## Main result

* `SeibergWitten.MovingPath.clockNormal_eq_neg_mul`: the normal fields.
-/

open Complex EmbeddedContact Filter Manifold Set Topology
open SeibergWitten.LargeField SeibergWitten.VortexPosition SeibergWitten.VortexSurface
open scoped ContDiff Manifold Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.MovingPath

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [T2Space Y]
  [CompactSpace Y] [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]} {d : ℝ} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
  {N : Set (ℂ × ℂ)} {Ψ : ℂ × ℂ → ℝ × Y} {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ}

/-- **The normal fields of clocks with complex linear densities**, at a point of a curve. -/
theorem clockNormal_eq_neg_mul (hS : IsCurveSetting he u v Ω σ P B d foot R)
    (hΨ : IsComplexChart he v N Ψ J) {G G' g : Y → ℝ} (hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G)
    (hG' : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G') (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) (b b' : ℝ → ℝ) {z : ℂ}
    (hz : (z, 0) ∈ N) (hJ : ∀ a c, J (z, 0) (a, c) = (I * a, I * c))
    (hi : Function.Injective (boxQuaternion he Ψ (z, 0)))
    (h0 : ∀ᶠ x in 𝓝 z, Ψ (x, 0) ∈ Ω ∧ σ (Ψ (x, 0)).1 (Ψ (x, 0)).2 = 0)
    (h : clockDensity Ψ b' G' g z = I * clockDensity Ψ b G g z) :
    clockNormal he u v σ b' (gradientForm e G' g) (Ψ (z, 0)).1 (Ψ (z, 0)).2 =
      -(clockNormal he u v σ b (gradientForm e G g) (Ψ (z, 0)).1 (Ψ (z, 0)).2 *
        imQ (direction he u (Ψ (z, 0)).2)) := by
  have hn := contMDiff_direction he u hS.contMDiff_field hS.field_ne_zero
  have hn1 (y : Y) := dotProduct_direction_self he u (hS.field_ne_zero y)
  obtain ⟨h1, h2⟩ := h0.self_of_nhds
  have hJ1 : J (z, 0) (1, 0) = (I, 0) := (hJ 1 0).trans (by simp)
  have hL : boxQuaternion he Ψ (z, 0) (1, 0) ≠ 0 := fun h =>
    one_ne_zero (congrArg Prod.fst (hi (h.trans (map_zero _).symm)))
  have hs : Function.Surjective (boxQuaternion he Ψ (z, 0)) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (boxQuaternion he Ψ (z, 0)).toLinearMap) (by simp [Quaternion.finrank_eq_four])).1 hi
  have h3 := inner_clockNormal hS hΨ hG hg b hz hJ1 h0
  have h4 := inner_clockNormal hS hΨ hG' hg b' hz hJ1 h0
  have h5 (b : ℝ → ℝ) (η : Y → Fin 3 → ℝ) : ∃ w, clockNormal he u v σ b η (Ψ (z, 0)).1
      (Ψ (z, 0)).2 = derivMap e σ (Ψ (z, 0)) w := ⟨-(b (Ψ (z, 0)).1 • _), by
    rw [map_neg, map_smul]
    exact hS.isNormalSection.clockNormal_eq h1 h2 hn hn1 hS.contMDiff hS.dotProduct_self⟩
  obtain ⟨w, hw⟩ := h5 b (gradientForm e G g)
  obtain ⟨w', hw'⟩ := h5 b' (gradientForm e G' g)
  have hI := hS.isNormalSection.derivMap_imQ_mul hn hn1 hS.contMDiff hS.dotProduct_self h2 h1
  have hI' := hS.isNormalSection.imQ_mul_derivMap hn hS.contMDiff h2
  set q := clockNormal he u v σ b (gradientForm e G g) (Ψ (z, 0)).1 (Ψ (z, 0)).2
  set q' := clockNormal he u v σ b' (gradientForm e G' g) (Ψ (z, 0)).1 (Ψ (z, 0)).2
  have h7 (x : ℍ[ℝ]) : ⟪q' + q * imQ (direction he u (Ψ (z, 0)).2),
      derivMap e σ (Ψ (z, 0)) x⟫ = 0 := by
    obtain ⟨⟨a, c⟩, rfl⟩ := hs x
    have h8 := h3 (I * a) (I * c)
    rw [← hJ, hΨ.boxQuaternion_apply hz, hI, hI', inner_neg_right, ← inner_mul_imQ] at h8
    have h9 := h4 a c
    have h10 : ⟪clockDensity Ψ b' G' g z, c⟫ + ⟪clockDensity Ψ b G g z, I * c⟫ = 0 := by
      rw [h, Complex.inner, Complex.inner]
      simp
    rw [← h8, ← h9, ← add_mul, ← inner_add_left] at h10
    exact (mul_eq_zero.1 h10).resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.2 hL))
  have h8 := h7 (w' - imQ (v (Ψ (z, 0)).1 (Ψ (z, 0)).2) * w)
  rw [map_sub, hI, sub_neg_eq_add, hI', ← hw, ← hw'] at h8
  exact eq_neg_of_add_eq_zero_left (inner_self_eq_zero.1 h8)

end SeibergWitten.MovingPath
