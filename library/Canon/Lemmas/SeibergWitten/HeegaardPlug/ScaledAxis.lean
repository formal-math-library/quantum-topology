/-
Charts of holomorphic curves along the axis of a small handle.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.AxisOperator
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ScaledCurve

/-!
# The axis of a small handle

The product of the axis of a small handle and the line of times is a holomorphic curve. We give it
coordinates, the first of which runs along the axis and leaves the center, and compute the
linearised equation in them.

## Main result

* `SeibergWitten.HeegaardPlug.Handle.exists_isSurfaceChart_axis`: the coordinates.
-/

open Complex Metric Set SeibergWitten.VortexSurface
open scoped ComplexConjugate ContDiff Manifold Quaternion Topology

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- Tangent vectors in the coordinates near the axis of a handle. -/
private theorem mfderiv_axis {γ : ℝ → ℝ} {E : ℝ → ℂ →L[ℝ] ℂ} (hγ : ContDiff ℝ ∞ γ)
    (hE : ContDiff ℝ ∞ E) {G : ℂ × ℂ → ℝ × EuclideanSpace ℝ (Fin 3)}
    (hG : G = fun x => (x.1.im,
      spacePoint (γ x.1.re + (E x.1.re x.2).re * I, (E x.1.re x.2).im))) (x a : ℂ × ℂ) :
    (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G x a : ℝ × EuclideanSpace ℝ (Fin 3)).1 = a.1.im ∧
      ∀ z b : ℂ, (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G (z, 0) ((0 : ℂ), b) :
        ℝ × EuclideanSpace ℝ (Fin 3)) =
          (0, spacePoint ((E z.re b).re * I, (E z.re b).im)) := by
  have h1 : G = axisMap γ E := hG.trans <| funext fun x => by
    rw [axisMap, crossVector_apply, ← isBoundedLinearMap_spacePoint.map_add]
    simp
  rw [h1]
  refine ⟨by rw [mfderiv_axisMap hγ hE, fderiv_axisMap hγ hE], fun z b => ?_⟩
  rw [mfderiv_axisMap hγ hE, fderiv_axisMap hγ hE, ← crossVector_apply]
  simp [show spacePoint (0, 0) = 0 from isBoundedLinearMap_spacePoint.map_zero]
  rfl

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- **The axis of a small handle**: coordinates of its product with the line of times, and the
linearised equation in them. The path `γ` along the axis and the bound `K` hold for all raised
handles `H'` and for all sizes `μ`, and the path also for both signs `σ`. -/
theorem Handle.exists_isSurfaceChart_axis {w d : ℝ} (H : Handle w d) (hw : 0 < w) (hd : 0 < d)
    {a₀ a b : ℝ} (ha₀ : 1 ≤ a₀) (ha : a₀ < a) (hab : a < b)
    (hb : b + 1 ≤ H.tubeLength) (hH : ∀ t ≥ a₀, H.speed t = 1) :
    ∃ (T : ℝ) (γ : ℝ → ℝ), 0 < T ∧ ContDiff ℝ ∞ γ ∧ (∀ t, 0 < deriv γ t) ∧
      (∀ t ≥ 0, γ t = H.radius t) ∧ (∀ t ≤ -T, γ t = H.tubeLength - 1 / 2 + (t + T)) ∧
      ∀ {σ : ℝ}, |σ| = 1 → ∃ K : ℝ, 1 ≤ K ∧
      ∀ H' : Handle w d, H.IsRaised H' a b → ∃ (E₀ : ℝ → ℂ →L[ℝ] ℂ) (m c : ℝ → ℝ),
        ContDiff ℝ ∞ m ∧ ContDiff ℝ ∞ c ∧ (∀ t ∈ Ico 0 d, m t = 0 ∧ c t = 0 ∧ ∀ y, E₀ t y =
          2 * Real.pi * H.radius t / w * y.re + σ * w / (Real.pi * H.radius t ^ 2) * y.im * I) ∧
        (∀ t ∈ Icc (-T) 0, |m t| ≤ K ∧ |c t| ≤ K) ∧
        (∀ t ≤ -T, m t = H'.rate (γ t) ∧ c t = 0 ∧ ∀ y, E₀ t y = y.re + σ * y.im * I) ∧
        ∀ {N : ExactField o} {φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) M}
          {μ B s D : ℝ} {v : ℝ → M → Fin 3 → ℝ} {U : Set ℂ} {τ : ℂ → ℝ} {F : ℂ → ℝ × M},
          N.IsScaled H'.toExactField σ μ B φ → 0 < μ → s ∈ Icc (1 / 2) 1 → IsOpen U →
          (∀ z, τ z = (D + s * z.re) / μ) →
          (∀ z, F z = (s * z.im, φ (spacePoint (γ (τ z), 0)))) →
          (∀ z ∈ U, τ z < d ∧ a₀ < γ (τ z) ∧ γ (τ z) < B ∧ ∀ᶠ x : ℝ × M in 𝓝 (F z),
            v x.1 x.2 = (√(N.field x.2 ⬝ᵥ N.field x.2))⁻¹ • N.field x.2) →
          ∃ (E : ℂ → ℂ →L[ℝ] ℍ[ℝ]) (A A' C : ℂ → ℂ →L[ℝ] ℂ),
            IsSurfaceChart N.isFrame v K U F E A A' C ∧ ∀ z ∈ U, ∀ y : ℂ,
              A z y = I * y ∧ A' z y = σ * y ∧ C z y =
                (s / μ : ℝ) * (c (τ z) * (y - conj y) - m (τ z) * I * conj y) ∧
              tangentVector N.frame (F z) (E z y) = let y' := E₀ (τ z) ((μ⁻¹ : ℝ) * y)
                ((0, mfderiv (𝓡 3) (𝓡 3) φ (spacePoint (γ (τ z), 0))
                  (spacePoint (y'.re * I, y'.im))) : ℝ × EuclideanSpace ℝ (Fin 3)) := by
  obtain ⟨T, γ, hT, hγ, hγ', hγ0, hγT, hax⟩ := H.exists_axis hw hd ha₀ ha hab hb hH
  refine ⟨T, γ, hT, hγ, hγ', hγ0, hγT, fun {σ} hσ => ?_⟩
  obtain ⟨K₀, hax⟩ := hax hσ
  have hK : K₀ ≤ 4 * |K₀| + 1 := by linarith [le_abs_self K₀, abs_nonneg K₀]
  refine ⟨4 * |K₀| + 1, by linarith [abs_nonneg K₀], fun H' hH' => ?_⟩
  obtain ⟨ε, E, m, c, J, hε, hE, hm, hc, h1, h2, h3, hG, h4⟩ := hax H' hH'
  refine ⟨E, m, c, hm, hc, h1, fun t ht => ⟨(h2 t ht).1.trans hK, (h2 t ht).2.trans hK⟩, h3,
    fun {N φ μ B s D v U τ F} hN hμ hs hU hτ hF hUF => ?_⟩
  have hs0 : 0 < s := one_half_pos.trans_le hs.1
  obtain ⟨G, hGG⟩ : ∃ G : ℂ × ℂ → ℝ × EuclideanSpace ℝ (Fin 3), G = fun x => (x.1.im,
    spacePoint (γ x.1.re + (E x.1.re x.2).re * I, (E x.1.re x.2).im)) := ⟨_, rfl⟩
  rw [← hGG] at hG h4
  obtain ⟨L, hL⟩ : ∃ L : ℂ × ℂ → ℂ × ℂ, ∀ x, L x = (((D / μ : ℝ) : ℂ) + (s / μ : ℝ) * x.1,
    ((μ⁻¹ : ℝ) : ℂ) * x.2) := ⟨_, fun _ => rfl⟩
  obtain ⟨l, hl⟩ : ∃ l : ℂ → ℂ, ∀ z, l z = ((D / μ : ℝ) : ℂ) + (s / μ : ℝ) * z := ⟨_, fun _ => rfl⟩
  have hLl (z : ℂ) : L (z, 0) = (l z, 0) := by rw [hL, hl, mul_zero]
  have hlre (z : ℂ) : (l z).re = τ z := by
    rw [hl, hτ]
    simp
    ring
  have hlim (z : ℂ) : (l z).im = s / μ * z.im := by simp [hl]
  have hGL (z : ℂ) : G (L (z, 0)) = (s / μ * z.im, spacePoint (γ (τ z), 0)) := by
    rw [hLl, hGG]
    simp [hlre, hlim]
  have hlV (z) (hz : z ∈ U) : l z ∈ {z : ℂ | z.re < d ∧ a₀ < γ z.re} := by
    obtain ⟨h5, h6, -⟩ := hUF z hz
    exact ⟨(hlre z).trans_lt h5, (hlre z).symm ▸ h6⟩
  have hball (z) (hz : z ∈ U) : spacePoint (γ (τ z), 0) ∈ ball 0 B := by
    obtain ⟨-, h6, h7, -⟩ := hUF z hz
    have h8 : ‖spacePoint (γ (τ z), 0)‖ ^ 2 = γ (τ z) ^ 2 := by simp [norm_spacePoint_sq]
    rw [mem_ball_zero_iff, (pow_left_inj₀ (norm_nonneg _) (by linarith) two_ne_zero).1 h8]
    exact h7
  have hFG (z : ℂ) : F z = (μ * (G (L (z, 0))).1, φ (G (L (z, 0))).2) := by
    rw [hGL, hF]
    exact Prod.ext (by field_simp) rfl
  have hFi : InjOn F U := fun z hz z' hz' h => by
    rw [hF, hF, Prod.mk.injEq] at h
    have h5 := φ.injOn (hN.source_eq ▸ hball z hz) (hN.source_eq ▸ hball z' hz') h.2
    have h6 : γ (τ z) = γ (τ z') := by simpa [spacePoint] using congrArg (fun p => p 0) h5
    have h7 := (strictMono_of_deriv_pos hγ').injective h6
    rw [hτ, hτ] at h7
    refine Complex.ext ?_ (mul_left_cancel₀ hs0.ne' h.1)
    field_simp at h7
    exact mul_left_cancel₀ hs0.ne' (add_left_cancel h7)
  have hGK (z) (hz : z ∈ U) (a : ℂ × ℂ) (r : ℝ) (u : Fin 3 → ℝ)
      (hu : (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G (L (z, 0)) a :
        ℝ × EuclideanSpace ℝ (Fin 3)) = (r, H'.vector u (G (L (z, 0))).2)) :
      ‖a‖ ^ 2 ≤ K₀ * (r ^ 2 + u ⬝ᵥ u) ∧ r ^ 2 + u ⬝ᵥ u ≤ K₀ * ‖a‖ ^ 2 := by
    have h5 : r = a.1.im := (congrArg Prod.fst hu).symm.trans (mfderiv_axis hγ hE hGG _ _).1
    rw [h5]
    refine (h4 _ (hlV z hz)).2 a.1 a.2 u ?_
    rw [← h5, ← hLl]
    exact hu
  obtain ⟨E', A, A', C, hA, hA'⟩ := hN.exists_isSurfaceChart hσ hμ hG hU hs hL hGK (F := F) (v := v)
    (fun z hz => ⟨hLl z ▸ ⟨hlV z hz, by simpa using hε⟩, hGL z ▸ hball z hz, hFG z,
      (hUF z hz).2.2.2⟩) hFi
  refine ⟨E', A, A', C, hA, fun z hz y => ?_⟩
  obtain ⟨h5, h6, h7, h8⟩ := hA' z hz y
  obtain ⟨h9, h10, h11⟩ := (h4 _ (hlV z hz)).1 y
  rw [hLl] at h5 h6 h7
  refine ⟨h5.trans h9, h6.trans h10, h7.trans (by rw [h11, hlre]), h8.trans ?_⟩
  have h12 := (mfderiv_axis hγ hE hGG (z, 0) (z, 0)).2 (l z) (((μ⁻¹ : ℝ) : ℂ) * y)
  rw [hlre, ← hLl] at h12
  exact (congrArg₂ (fun (p : EuclideanSpace ℝ (Fin 3)) (w : ℝ × EuclideanSpace ℝ (Fin 3)) =>
    ((μ * w.1, mfderiv (𝓡 3) (𝓡 3) φ p w.2) : ℝ × EuclideanSpace ℝ (Fin 3)))
      (congrArg Prod.snd (hGL z)) h12).trans (Prod.ext (mul_zero μ) rfl)

end SeibergWitten.HeegaardPlug
