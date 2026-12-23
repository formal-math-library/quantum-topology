/-
The limit of monopoles along an end flat up to a rotation of the frame.
-/
import Canon.Lemmas.SeibergWitten.ClosedFormsFrameChange
import Canon.Lemmas.SeibergWitten.Cylinder.NeckBridge.End
import Canon.Lemmas.SeibergWitten.FrameRotation.Quaternion

/-!
# The limit along an end

Let `Φ` map the half space `0 < y 2` onto an end flat up to rotation with discrete periods of
irrational slope, and let the perturbation there be `r ⋆` the direction of the field.  A monopole
whose spinor differs from the constant one by a square integrable function has, far out,
`|α|²` close to `4 r` and `|β|²` close to zero.

## Main results

* `SeibergWitten.twoForm_apply_rotation`: the components of a two-form in a rotated frame.
* `SeibergWitten.Cylinder.exists_forall_close_of_end`: the limit.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter Quaternion Manifold MeasureTheory

noncomputable section

namespace SeibergWitten

/-- The components of a two-form in a rotated frame are the rotated components. -/
theorem twoForm_apply_rotation {W : Type*} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    (β : W [⋀^Fin 2]→L[ℝ] ℝ) (v : Fin 3 → W) {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A * A.transpose = 1) (hdet : A.det = 1) (k : Fin 3) :
    β ![∑ a, A (k + 1) a • v a, ∑ c, A (k + 2) c • v c] =
      ∑ i, A k i * β ![v (i + 1), v (i + 2)] := by
  rw [apply_sum_smul_sum_smul β v]
  refine sum_mul_mul_of_rotation hA hdet (fun a c => ?_) k
  have h1 := β.map_swap ![v a, v c] (i := 0) (j := 1) (by decide)
  have h2 : ![v a, v c] ∘ (Equiv.swap (0 : Fin 2) 1) = ![v c, v a] := by
    funext i
    fin_cases i <;> simp
  rwa [h2] at h1

namespace Cylinder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] [BoundarylessManifold I M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}

/-- **Along an end a monopole tends to the constant solution**, in whatever gauge: `|α|²` to
`4 r` and `|β|²` to zero, for the direction of the field. -/
theorem exists_forall_close_of_end {r : ℝ} (hr : 0 < r)
    (A : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) (hA : ∀ y, A y 2 = y 2) {R : ℝ}
    {L : Set (Fin 3 → ℝ)} (hL : ∀ l ∈ L, l 2 = 0) {ρ : ℝ} (hρ : 0 < ρ)
    (hdisc : ∀ l ∈ L, ‖l‖ < ρ → l = 0)
    (hAL : ∀ i : Fin 3, i ≠ 2 → A (Pi.single i 1) ∈ L)
    (hbox : ∀ x : Fin 3 → ℝ, ∃ l ∈ L, |(x + l) 0| ≤ R ∧ |(x + l) 1| ≤ R)
    (hdense : Dense ((fun l : Fin 3 → ℝ => l 1) '' L))
    {u : (x : M) → TangentSpace I x} {U : Set M} (hU : IsRotatedFlatRegion he u U)
    (hu : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ fun x => (⟨x, u x⟩ : TangentBundle I M))
    (hu0 : ∀ x, u x ≠ 0) {Φ : (Fin 3 → ℝ) → M}
    (hΦ : ContMDiffOn 𝓘(ℝ, Fin 3 → ℝ) I ∞ Φ {y | 0 < y 2})
    (hΦU : MapsTo Φ {y | 0 < y 2} U)
    (hΦd : ∀ y : Fin 3 → ℝ, 0 < y 2 → ∀ k,
      mfderiv 𝓘(ℝ, Fin 3 → ℝ) I Φ y (Pi.single k 1) = flatField he u k (Φ y))
    (hper : ∀ l ∈ L, ∀ y : Fin 3 → ℝ, 0 < y 2 → Φ (y + l) = Φ y)
    (hinj : ∀ y : Fin 3 → ℝ, 0 < y 2 → ∀ z : Fin 3 → ℝ, 0 < z 2 → Φ y = Φ z → z - y ∈ L)
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : ∀ x ∈ U, ∀ k, η x ![e (k + 1) x, e (k + 2) x] = r * direction he u x k)
    {v : M → ℍ[ℝ] × (Fin 3 → ℝ)} (hv : ContMDiffOn I 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) ∞ v U)
    (hsol : ∀ x ∈ U, seibergWittenAt he u η x (v x, fun i => frameDeriv e i v x) = 0)
    (hint : IntegrableOn (fun x => ‖(v x).1 - ((2 * √r : ℝ) : ℍ[ℝ])‖ ^ 2) U (frameVolume e))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℝ, ∀ y : Fin 3 → ℝ, D ≤ y 2 →
      |‖(v (Φ y)).1‖ ^ 2 - normalBetaSq (direction he u (Φ y)) (v (Φ y)).1 - 4 * r| ≤ ε ∧
        normalBetaSq (direction he u (Φ y)) (v (Φ y)).1 ≤ ε := by
  obtain ⟨N, hN⟩ := exists_nat_horizontal hL hρ hdisc
  have hflat : ∀ x ∈ U, ∀ k, η x ![flatField he u (k + 1) x, flatField he u (k + 2) x] =
      r * (Pi.single 0 1 : Fin 3 → ℝ) k := fun x hx k => by
    obtain ⟨hB, hdet⟩ := axisTurn_orthogonal (hU.direction_two x hx) (hU.sum_direction_sq x hx)
    refine (twoForm_apply_rotation (η x) (fun a => e a x) hB hdet k).trans ?_
    simp only [hη x hx]
    calc ∑ i, axisTurn (direction he u x) k i * (r * direction he u x i)
        = r * (axisTurn (direction he u x)).mulVec (direction he u x) k := by
          simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_left_comm]
      _ = _ := by rw [axisTurn_mulVec (hU.direction_two x hx) (hU.sum_direction_sq x hx)]
  set η₀ := frameTwoForm isLocalFrameOn_stdFrame fun (_ : Fin 3 → ℝ) =>
    r • (Pi.single 0 1 : Fin 3 → ℝ)
  have hη₀ : ∀ y k, η₀ y ![stdFrame (k + 1) y, stdFrame (k + 2) y] =
      r * (Pi.single 0 1 : Fin 3 → ℝ) k := fun y k => by
    rw [frameTwoForm_apply_succ]
    rfl
  obtain ⟨δ, θ, B, hδ, -, -, -, hmain⟩ :=
    exists_neckEnergy_le_of_end (I := I) (M := M) hr A hA hL hAL hbox hdense
  set m := √(4 * r + 112)
  obtain ⟨D, hD⟩ := hmain (min ε δ) (lt_min hε hδ) (min_le_right _ _)
    (((m + 2 * √r) ^ 2 * (9 / 16)) * (((N + 1 : ℝ) ^ 2) *
      ∫ x in U, ‖(v x).1 - ((2 * √r : ℝ) : ℍ[ℝ])‖ ^ 2 ∂frameVolume e))
  have h4 := hD e he u U hU hu hu0 Φ hΦ hΦU hΦd hper η hflat η₀ hη₀ v hv hsol
    fun hm p q z z' hz hzz' => hU.setIntegral_box_curvature_sq_le_of_spinor
      (isOpen_lt continuous_const (continuous_apply 2)) hΦ hΦU hΦd
      (fun y hy z hz hyz h0 h1 => sub_eq_zero.1 (hN _ (hinj y hy z hz hyz) h0 h1))
      (fun y hy => lt_of_lt_of_le (show (0 : ℝ) < z by linarith) (by simpa using hy.1 2))
      hr.le (fun y hy => by
        rw [← Real.sqrt_sq (norm_nonneg (v (Φ y)).1)]
        exact Real.sqrt_le_sqrt (hm y (lt_of_lt_of_le hz (by simpa using hy.1 2))))
      hint hv
  refine ⟨max D 1, fun y hy => ?_⟩
  have hx : Φ y ∈ U := hΦU (lt_of_lt_of_le one_pos ((le_max_right _ _).trans hy))
  obtain ⟨ha, hb, -⟩ := h4.1 y ((le_max_left _ _).trans hy)
  have hn := hU.norm_sq_flatReading v hx
  rw [← alphaSq_add_betaSq] at hn
  have hb' : betaSq (flatReading he u v (Φ y)).1 =
      normalBetaSq (direction he u (Φ y)) (v (Φ y)).1 :=
    betaSq_rotQ_axisTurn (hU.direction_two _ hx) (hU.sum_direction_sq _ hx) (v (Φ y)).1
  exact ⟨by rw [← hn, ← hb', add_sub_cancel_right]; exact ha.trans (min_le_left _ _),
    hb' ▸ hb.trans (min_le_left _ _)⟩

end Cylinder

end SeibergWitten

end
