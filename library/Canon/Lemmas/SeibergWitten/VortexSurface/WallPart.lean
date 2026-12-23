/-
The linearised equation along walls of a holomorphic surface without edges.
-/
import Canon.Lemmas.SeibergWitten.DiscSurface.PlaneWall
import Canon.Lemmas.SeibergWitten.VortexSurface.ChartProducts
import Canon.Lemmas.SeibergWitten.VortexSurface.DualErrors
import Canon.Lemmas.SeibergWitten.VortexSurface.DualSolution
import Canon.Lemmas.SeibergWitten.VortexSurface.InvertiblePart
import Canon.Lemmas.SeibergWitten.VortexSurface.SolvableParts

/-!
# Walls of a surface

A wall of a surface is a strip along which the linearised equation has a large antilinear part. The
linearised equation and its adjoint can be solved along the wall, up to an error that is small if
the wall is wide.

## Main result

* `SeibergWitten.VortexSurface.exists_isInvertiblePart_of_wall`
-/

open Complex Manifold SeibergWitten.DiscSurface Set
open scoped ContDiff Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexSurface

/-- **Walls** without edges: if the antilinear part of the linearised equation is large, the
equation and its adjoint can be solved along the wall. -/
theorem exists_isInvertiblePart_of_wall (Y : Type*) [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
    [BorelSpace Y] [T2Space Y] [CompactSpace Y] : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
      {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
      {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {X : Set (ℝ × Y)}
      {τ m₀ r x₀ x₁ : ℝ} {m : ℝ → ℝ} {F : ℂ → ℝ × Y} {E : ℂ → ℂ →L[ℝ] ℍ[ℝ]}, |τ| = 1 → 1 ≤ m₀ →
      0 < r → ContDiff ℝ ∞ m → (∀ x ∈ Ioo x₀ x₁, m₀ ≤ m x) →
      IsSurfaceChart he v 2 {z | z.re ∈ Ioo x₀ x₁} F E (fun _ => .mul ℝ ℂ I)
        (fun _ => τ • .id ℝ ℂ) (fun z => -m z.re • (ContinuousLinearMap.mul ℝ ℂ I).comp
          (conjCLE : ℂ →L[ℝ] ℂ)) →
      (∀ z : ℂ, z.re ∈ Ioo x₀ x₁ → (F z).1 = z.im ∧ F z ∈ X) →
      IsInvertiblePart he u v X (F '' {z | z.re ∈ Ioo (x₀ + 2 * r) (x₁ - 2 * r)}) C
        (C / (m₀ * r)) := by
  obtain ⟨C, hC, hwall⟩ := exists_isPlaneSolvable_of_wall
  refine ⟨2 ^ 6 * C, by positivity, ?_⟩
  intro e he u v X τ m₀ r x₀ x₁ m F E hτ hm₀ hr hm hmm hE hFX Ω Z σ P B d foot R hS hZ hΩ hXZ
  have h0 (z : ℂ) (hz : z ∈ {z : ℂ | z.re ∈ Ioo x₀ x₁}) :
      F z ∈ interior Ω ∧ σ (F z).1 (F z).2 = 0 := (hXZ _ (hFX z hz).2).imp_left fun h => hΩ h
  obtain ⟨k', hF, hk'⟩ := hE.exists_isCurveChart hS.contMDiff_field hS.field_ne_zero hS.contMDiff
    hS.dotProduct_self hS.isNormalSection hS.isRetraction hS.exists_norm_le one_le_two h0
  obtain ⟨α, hα⟩ := hE.exists_isDualChart hS.contMDiff_field hS.field_ne_zero hS.contMDiff
    hS.exists_norm_pathDerivs_le hS.dotProduct_self hS.isNormalSection hS.isRetraction
    hS.exists_norm_le one_le_two h0 hk'
  set Q : ℂ → ℂ →L[ℝ] ℂ := fun z => -m z.re • (ContinuousLinearMap.mul ℝ ℂ I).comp
    (conjCLE : ℂ →L[ℝ] ℂ)
  have hQ : ContDiff ℝ ∞ Q := (hm.comp reCLM.contDiff).neg.smul contDiff_const
  -- the closed wall
  have hU {x : ℝ} (hx : x ∈ Icc (x₀ + r) (x₁ - r)) : x ∈ Ioo x₀ x₁ :=
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have h1 := hwall (A := fun _ => .mul ℝ ℂ I) (A' := fun _ => τ • .id ℝ ℂ) (Q := Q) hτ
    (one_pos.trans_le hm₀) hr hm (fun x hx => hmm x (hU hx)) fun z b => by simp [Q]
  have hX : {z : ℂ | z.re ∈ Icc (x₀ + r + r) (x₁ - r - r)} ⊆
      {z | z.re ∈ Icc (x₀ + r) (x₁ - r)} :=
    fun z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hXr (s : ℝ) : ∃ s', ∀ z : ℂ, z.re ∈ Icc (x₀ + r + r) (x₁ - r - r) → |(F z).1| ≤ s →
      ‖z‖ ≤ s' := by
    refine ⟨max |x₀| |x₁| + s, fun z hz hs => (norm_le_abs_re_add_abs_im z).trans
      (add_le_add ?_ ((hFX z (hU (hX hz))).1 ▸ hs))⟩
    exact abs_le_max_abs_abs (hU (hX hz)).1.le (hU (hX hz)).2.le
  have h2 : ∀ f ∈ ({0} : Set (ℂ → ℂ)), IsPlaneTest {z : ℂ | z.re ∈ Ioo x₀ x₁} f := by
    rintro _ rfl
    exact ⟨contDiff_const, .zero, by simp [tsupport]⟩
  have hev (p : ℝ × Y) (hp : p ∈ F '' {z | z.re ∈ Ioo (x₀ + 2 * r) (x₁ - 2 * r)}) :
      ∀ᶠ x : ℝ × Y in 𝓝 p, σ x.1 x.2 = 0 →
        x ∈ F '' {z | z.re ∈ Ioo (x₀ + 2 * r) (x₁ - 2 * r)} := by
    obtain ⟨z, hz, rfl⟩ := hp
    exact hE.eventually_mem_image hS h0 (z := z) ⟨by linarith [hz.1], by linarith [hz.2]⟩
      ((isOpen_Ioo.preimage continuous_re).mem_nhds hz)
  have hZX {Z' : Set (ℝ × Y)} (hZE : ∀ p ∈ Z', σ p.1 p.2 = 0 →
      p ∈ F '' {z | z.re ∈ Ioo (x₀ + 2 * r) (x₁ - 2 * r)}) (p : ℝ × Y) (hp : p ∈ Z')
      (hp0 : σ p.1 p.2 = 0) : ∃ z ∈ {z : ℂ | z.re ∈ Icc (x₀ + r + r) (x₁ - r - r)}, F z = p := by
    obtain ⟨z, hz, hzp⟩ := hZE p hp hp0
    exact ⟨z, ⟨by linarith [hz.1], by linarith [hz.2]⟩, hzp⟩
  have hK : 0 ≤ 2 ^ 6 * (C / m₀) ∧ 2 ^ 6 * (C / m₀) ≤ 2 ^ 6 * C :=
    ⟨by positivity, by gcongr; exact div_le_self hC hm₀⟩
  have hδ : 2 ^ 6 * (C / (m₀ * r)) = 2 ^ 6 * C / (m₀ * r) := (mul_div_assoc ..).symm
  have hδ0 : 0 ≤ 2 ^ 6 * C / (m₀ * r) := by positivity
  refine ⟨⟨hev, fun Z' hZ' hZZ hZE => ?_⟩, fun _ _ hs => ⟨hev, fun Z' hZ' hZZ hZE => ?_⟩⟩
  · refine ((hF.isNearlySolvable hS.isRetraction (by norm_num) (h1 _ (.inl rfl)) isOpen_univ
      continuousOn_const continuousOn_const hQ.continuous.continuousOn
      (isClosed_Icc.preimage continuous_re) hX (fun z hz => hU hz) (subset_univ _) h2 (hZX hZE) hXr
      fun z hz => (hXZ _ (hFX z (hU hz)).2).1).mono hK.1 hK.2 (hδ ▸ hδ0) hδ.le
        subset_rfl).isSolvable_of_eq_zero hS ⟨hZ', hZZ.trans hΩ⟩ ⟨hZ, hΩ⟩ ⟨by positivity, hδ0⟩ ?_
    rintro s ⟨hs, -, f, rfl, hs0, -⟩
    exact ⟨hs, fun t y h0 => hs0 t y h0 (by simp [tsupport])⟩
  · refine ((hα.isNearlyDualSolvable hF hS.isRetraction (by norm_num) (by positivity)
      (h1 _ (.inr rfl)) isOpen_univ contDiffOn_const contDiffOn_const hQ.contDiffOn
      (isClosed_Icc.preimage continuous_re) hX (fun z hz => hU hz) (subset_univ _) h2
      ⟨hZ, hΩ.trans interior_subset⟩ (hZX hZE) hXr fun z hz => (hXZ _ (hFX z (hU hz)).2).1).mono
        hK.1 hK.2 hδ.le subset_rfl).isDualSolvable_of_eq_zero hS ⟨hZ, hΩ⟩ ⟨hZ', hZZ.trans hΩ⟩
          ⟨hZ, hΩ⟩ ⟨by positivity, hδ0⟩ hs ?_
    rintro s ⟨hs, -, f, rfl, hs0, -⟩
    exact ⟨hs, fun t y h0 => hs0 t y h0 (by simp [tsupport])⟩

end SeibergWitten.VortexSurface
