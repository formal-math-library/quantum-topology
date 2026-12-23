/-
Where the functions on the strip of a static end live.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EndPaths
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FieldData
import Canon.Lemmas.SeibergWitten.HeegaardPlug.MildSegment

/-!
# The places of a static end

The reference curve of a static end has more zeros than those over its strip. On a leg that begins
at the end, the spinors are large off a certain set. But they are small at the zeros over the strip,
so these lie in this set.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.IsEndCurve.mem_interior`
-/

open Filter HeegaardFloer Manifold MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.VortexSurface
open scoped ContDiff Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {E : AnalyticDiagram o} {or : E.Orientations}
  {c : OpenPartialHomeomorph E.Surface ℂ} {thin : Set (E.Surface × ℝ)} {T L w d : ℝ}
  {F : PlugField (-o) E.inclusion E.upper E.lower c thin T L} {A : Set Y} {H : Handle w d}
  {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ δ₀ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B} {Ω : StripSigns E or P ν δ₀} {s : FineScale w d}
  {m : Y → Fin 3 → ℝ} {k₀ : ℕ} {e : StopEnd E} {X : EndCurve Y (E.genus + 1 - 1)}

/-- **The zeros over the strip** of a static end lie in each set off which the spinors are large on
a leg that begins at this end. -/
theorem AlignedField.IsEndCurve.mem_interior (hX : N.IsEndCurve Ω s k₀ m e X)
    {Z : StripSize (E.genus + 1 - 1)} (hZ : N.IsStripSize s Z)
    (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1)
    {D : ℝ → ExactField (-o)} (hD : IsMildPath D) (hf : (D 0).frame = e.1.frame)
    (hF : (D 0).field = e.1.field) {ε₁ : ℝ} (hε₁ : F.IsFine ε₁) {B₀ B : Set Y}
    (h : F.HasNearPaths m ε₁ e.2.1.1 e.2.2 D B₀ B) {y : Y} (hy : X.curve.σ 0 y = 0)
    (hs : X.curve.IsOverStrip Z (0, y)) : y ∈ interior B₀ := by
  -- the bounds of the strip may be larger
  let b : StripBounds :=
    { Z.toStripBounds with
      K := max Z.K k₀
      κ := max Z.κ k₀
      A := max Z.A k₀
      inner := max Z.inner k₀
      ends := max Z.ends k₀
      exchange := max Z.exchange k₀
      K_pos := lt_max_of_lt_left Z.K_pos
      κ_pos := lt_max_of_lt_left Z.κ_pos
      A_nonneg := le_max_of_le_left Z.A_nonneg
      inner_nonneg := le_max_of_le_left Z.inner_nonneg
      ends_nonneg := le_max_of_le_left Z.ends_nonneg }
  obtain ⟨Λ, hΛ, -, hc, -, hn⟩ := hX.exists_line (Z := { Z with toStripBounds := b }) { hZ with }
    ⟨le_max_right _ _, le_max_right _ _, le_max_right _ _, le_max_right _ _, le_max_right _ _,
      le_max_right _ _⟩
  obtain ⟨c₁, C, hc₁, h⟩ := hX.exists_nearPaths hf hF hε₁ h
  obtain ⟨_, _, -, -, h⟩ := h hn
  obtain ⟨_, _, τ, -, -, hτ, hn⟩ := hn
  obtain ⟨_, _, Start, K, hS, -, -, hstart⟩ := Λ.hasLine.exists_start
  rw [← hc] at hy hs
  obtain ⟨j, -, hj, -⟩ := hs
  have hΩ : (0, y) ∈ Λ.curve.Ω := Λ.hasLine.isWide.mem_of_weight_pos 0 y
    (by linarith [Λ.hasLine.isWide.le_weight 0 y hy j (by rwa [hΛ.region_eq])])
  -- at the zero the explicit spinors are bounded
  obtain ⟨M, hM⟩ : ∃ M, ∀ ρ, ‖√(Λ.curve.μ 0 y) •
      vortexSpinor (1 / 2) vortexProfile ρ Λ.curve.σ Λ.curve.B 0 y‖ ≤ M := by
    refine ⟨‖√(Λ.curve.μ 0 y) •
      vortexSpinor (1 / 2) vortexProfile 0 Λ.curve.σ Λ.curve.B 0 y‖, fun ρ => le_of_eq ?_⟩
    simp only [vortexSpinor, hy, norm_zero, mul_zero, zero_mul, smul_zero, zero_add]
  by_contra hy'
  have hpow : ∀ᶠ ρ : ℝ in atTop, M + K / ρ + ρ ^ (1 / 2 + τ) < √c₁ * ρ := by
    filter_upwards [eventually_ge_atTop 1, (tendsto_rpow_atTop (by norm_num :
      (0 : ℝ) < 1 / 4)).eventually_ge_atTop ((|M| + |K| + 2) / √c₁)] with ρ h1 h2
    rw [div_le_iff₀ (Real.sqrt_pos.2 hc₁)] at h2
    have h3 : ρ ^ (1 / 2 + τ) ≤ ρ ^ (3 / 4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
    have h4 : ρ ^ (1 / 4 : ℝ) * ρ ^ (3 / 4 : ℝ) = ρ := by
      rw [← Real.rpow_add (by linarith)]
      norm_num
    have h5 : 1 ≤ ρ ^ (3 / 4 : ℝ) := Real.one_le_rpow h1 (by norm_num)
    have h6 : K / ρ ≤ |K| := (div_le_div_of_nonneg_right (le_abs_self K) (by linarith)).trans
      (div_le_self (abs_nonneg K) h1)
    have h7 := mul_le_mul_of_nonneg_right h2 (zero_le_one.trans h5)
    have h8 := mul_le_mul_of_nonneg_left h5 (add_nonneg (abs_nonneg M) (abs_nonneg K))
    have h9 : ρ ^ (1 / 4 : ℝ) * √c₁ * ρ ^ (3 / 4 : ℝ) = √c₁ * ρ := by linear_combination √c₁ * h4
    linarith [le_abs_self M]
  obtain ⟨r, ⟨_, _, -, -, h⟩, ⟨⟨_, _, V, -, -, hV⟩, hstart, hpow⟩, hr⟩ := (h.and
    ((Real.tendsto_sqrt_atTop.eventually (hn.and (hstart.and hpow))).and
      (eventually_ge_atTop 0))).exists
  obtain ⟨Q, hQf, hQm, hQr⟩ := ExactField.exists_dataPath hD.isFrameFamily
    hD.isSmoothFunctionFamily_field hm (fun y h => by simpa [h] using hm1 y) r
  obtain ⟨z, U, h0, -, -, h⟩ := h Q id hQm contDiff_id hQf fun t _ => hQr t
  have h1 := ((h 0 (left_mem_Icc.2 zero_le_one)).2 y hy').2.1
  have h2 : Λ.start.φ √r 0 y + (V y).snd = (X.monopole (√r ^ 2)).2 y := hV.spinor_eq y
  rw [Real.sq_sqrt hr] at h2
  have h3 := ((hS.isNear hstart).norm_sub_le (0, y) hΩ).2
  have h4 : ‖(X.monopole r).2 y‖ ≤ M + K / √r + √r ^ (1 / 2 + τ) := by
    rw [← h2]
    refine (norm_add_le _ _).trans (add_le_add ?_ ((WithLp.norm_snd_le _ _).trans (hV.norm_le y)))
    linarith [norm_sub_norm_le (Λ.start.φ √r 0 y) (√(Λ.curve.μ 0 y) •
      vortexSpinor (1 / 2) vortexProfile √r Λ.curve.σ Λ.curve.B 0 y), hM √r]
  rw [h0] at h1
  have h5 : (√c₁ * √r) ^ 2 ≤ ‖(X.monopole r).2 y‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hc₁.le]
    exact le_trans (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => norm_nonneg _)) h1
  exact ((abs_le_of_sq_le_sq' h5 (norm_nonneg _)).2.trans h4).not_gt hpow

end SeibergWitten.HeegaardPlug
