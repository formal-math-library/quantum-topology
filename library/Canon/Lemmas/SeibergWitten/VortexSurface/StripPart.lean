/-
The linearised equation along strips of a holomorphic surface with walls behind both edges.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.HalfStrip
import Canon.Lemmas.SeibergWitten.VortexSurface.InvertiblePart
import Canon.Lemmas.SeibergWitten.VortexSurface.WalledStrip

/-!
# Strips of a surface

A strip of a surface lies between two edges with different directions. If there are walls with
barriers behind both edges, the linearised equation and its adjoint can be solved along the strip.

## Main result

* `SeibergWitten.VortexSurface.exists_isInvertiblePart_of_strip`
-/

open Complex Manifold SeibergWitten.DiscSurface Set
open scoped ContDiff Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

/-- The same operator on a smaller set. -/
private theorem isWallOperator_of_subset {K κ ℓ r τ : ℝ} {p q : ℂ} {V V' : Set ℂ} {B : Set ℝ}
    {m c : ℂ → ℝ} {A A' C : ℂ → ℂ →L[ℝ] ℂ} (h : IsWallOperator K κ ℓ r τ p q V B m c A A' C)
    (hV : V' ⊆ V) : IsWallOperator K κ ℓ r τ p q V' B m c A A' C := by
  obtain ⟨M, N, S, hM, hN, hS, hw, h1⟩ := h.exists_factors
  exact ⟨h.abs_sign, M, N, S, hM.mono hV, hN.mono hV, hS.mono hV,
    { hw with
      contDiffOn_mass := hw.contDiffOn_mass.mono hV
      contDiffOn_shear := hw.contDiffOn_shear.mono hV
      continuousOn := hw.continuousOn.mono hV
      page := fun z hz => hw.page z (hV hz)
      layer := fun z hz => hw.layer z (hV hz)
      mass := fun z hz => hw.mass z (hV hz)
      left := fun z hz => hw.left z (hV hz)
      right := fun z hz => hw.right z (hV hz) }, fun z hz => h1 z (hV hz)⟩

/-- **Strips** between two edges with different directions: if there are walls with barriers behind
both edges, the linearised equation and its adjoint can be solved along the strip. -/
theorem exists_isInvertiblePart_of_strip (Y : Type*) [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
    [BorelSpace Y] [T2Space Y] [CompactSpace Y] {K θ δ : ℝ} (hK : 1 ≤ K) (hθ : 0 < θ)
    (hδ : 0 < δ) : ∃ κ > 0, ∃ C α r₀ : ℝ, 0 ≤ C ∧ 0 ≤ α ∧ 0 < r₀ ∧
    ∀ {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
      {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
      {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {X : Set (ℝ × Y)}
      {r y₀ y₁ y₂ y₃ : ℝ} {p : ℂ} {S : Set ℝ} {m c : ℂ → ℝ} {A A' Q : ℂ → ℂ →L[ℝ] ℂ} {F : ℂ → ℝ × Y}
      {E : ℂ → ℂ →L[ℝ] ℍ[ℝ]}, 0 < r → r ≤ r₀ → θ ≤ ‖1 - p‖ →
      IsWalledStrip he v K κ α r p F E S m c A A' Q y₀ y₁ y₂ y₃ →
      (∀ z : ℂ, z.re ∈ Ioo (y₁ - 2 * r) (1 - y₂ + 2 * r) →
        F z ∈ X ∧ |z.im| ≤ 2 * |(F z).1| + 1) →
      IsInvertiblePart he u v X (F '' {z | z.re ∈ Ioo y₀ (1 - y₃)}) C δ := by
  obtain ⟨κ, hκ, C, L, a, r₀, ha, hr₀, h⟩ :=
    exists_isSolvablePart_of_halfStrip (Y := Y) hK hθ (half_pos hδ)
  refine ⟨κ, hκ, 2 * |C|, a, r₀, by positivity, ha, hr₀, ?_⟩
  intro e he u v X r y₀ y₁ y₂ y₃ p S m c A A' Q F E hr hrr hp hF hFX
  -- the first coordinate is the time also off the domain of the chart
  set U : Set ℂ := {z | z.re ∈ Ioo (y₁ - 2 * r) (1 - y₂ + 2 * r)}
  let G (z : ℂ) : ℝ × Y := open Classical in if z ∈ U then F z else (z.im, (F z).2)
  have hG {z : ℂ} (hz : z ∈ U) : G z = F z := if_pos hz
  have hGt (z : ℂ) : |z.im| ≤ 2 * |(G z).1| + 1 := by
    by_cases hz : z ∈ U
    · exact hG hz ▸ (hFX z hz).2
    · rw [show G z = _ from if_neg hz]
      linarith [abs_nonneg z.im]
  have hW : {z : ℂ | z.re ∈ Ioo y₀ (1 - y₃)} ⊆ U := fun z hz =>
    ⟨by linarith [hz.1, hF.left.le], by linarith [hz.2, hF.right.le]⟩
  -- both half strips
  have key {ς : ℝ} (hς : ς = 1 ∨ ς = -1) : IsInvertiblePart he u v X
      (F '' {z | -1 < ς * z.im ∧ z.re ∈ Ioo y₀ (1 - y₃)}) |C| (δ / 2) := by
    intro Ω Z σ P B d foot R hS hZ hΩ hXZ
    have hb {S' : Set ℝ} {m' : ℂ → ℝ} {x x' : ℝ} (h : IsBarrier a r univ S' m' x x') :
        IsBarrier a r {z | -1 - L < ς * z.im} S' m' x x' :=
      ⟨h.le, h.nonpos, h.disjoint, fun z _ => h.le_integral z trivial,
        fun z _ => h.log_le_integral z trivial⟩
    have hV : IsOpen {z : ℂ | -1 - L < ς * z.im} := isOpen_lt continuous_const (by fun_prop)
    have h1 := h hS hZ hΩ hς hr hrr (isWallOperator_of_subset hF.isWallOperator (subset_univ _)) hp
      (hb hF.left) (hb hF.right) ((hF.isSurfaceChart.congr (F' := G) fun z hz =>
        ⟨hG hz, rfl, rfl, rfl, rfl⟩).mono (hV.inter (isOpen_Ioo.preimage continuous_re))
          (fun z hz => hz.2) le_rfl) (fun z _ => hGt z) fun z _ hz => hG hz ▸ hXZ _ (hFX z hz).1
    have h2 : G '' {z | -1 - L + L < ς * z.im ∧ z.re ∈ Ioo y₀ (1 - y₃)} =
        F '' {z | -1 < ς * z.im ∧ z.re ∈ Ioo y₀ (1 - y₃)} := by
      rw [sub_add_cancel]
      exact image_congr fun z hz => hG (hW hz.2)
    rw [h2] at h1
    refine ⟨⟨h1.1.1, fun Z' hZ' hZZ hZE => ?_⟩,
      fun _ _ hs => ⟨(h1.2 hs).1, fun Z' hZ' hZZ hZE => ?_⟩⟩
    · simpa only [IsSolvable, sq_abs] using h1.1.2 Z' hZ' hZZ hZE
    · simpa only [IsDualSolvable, sq_abs] using (h1.2 hs).2 Z' hZ' hZZ hZE
  have h1 : F '' {z | z.re ∈ Ioo y₀ (1 - y₃)} =
      ⋃ b : Bool, F '' {z | -1 < cond b 1 (-1) * z.im ∧ z.re ∈ Ioo y₀ (1 - y₃)} := by
    rw [← image_iUnion]
    congr 1
    ext z
    simp only [mem_iUnion, mem_ofPred_eq, Bool.exists_bool, cond_true, cond_false, ← or_and_right]
    refine (and_iff_right ((le_total 0 z.im).elim (fun h => .inr ?_) fun h => .inl ?_)).symm <;>
      linarith
  intro Ω Z σ P B d foot R hS hZ hΩ hXZ
  have h2 := IsInvertiblePart.iUnion (fun _ : Bool => ⟨abs_nonneg C, (half_pos hδ).le⟩)
    (fun b => @key (cond b 1 (-1)) (by cases b <;> simp)) hS hZ hΩ hXZ
  rwa [Fintype.sum_bool, Fintype.sum_bool, ← two_mul, add_halves, ← h1] at h2

end SeibergWitten.VortexSurface
