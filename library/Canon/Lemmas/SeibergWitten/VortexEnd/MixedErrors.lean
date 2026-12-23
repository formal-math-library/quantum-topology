/-
The errors of pairs that are joined where they are close to each other.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.Patches
import Canon.Lemmas.SeibergWitten.VortexSurface.ErrorContinuity
import Canon.Lemmas.SeibergWitten.VortexSurface.NearbyUnique

/-!
# Errors of joined pairs

Two pairs of a connection and a spinor may be joined where they are close to each other. Then the
new pair solves the Seiberg-Witten equations on the product nearly as well as the old ones.

## Main result

* `SeibergWitten.VortexEnd.exists_norm_pathError_joined_le`
-/

open Filter Manifold SeibergWitten.VortexSurface Set Topology
open scoped ContDiff Quaternion

noncomputable section

namespace SeibergWitten.VortexEnd

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

/-- **The error of a joined pair.** The pair `A'`, `φ'` takes the place of `A`, `φ` where `χ` is
one, and both are close where `χ` changes. The error of `A'`, `φ'` matters only where `χ` is not
zero. -/
theorem exists_norm_pathError_joined_le
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) {χ : Y → ℝ}
    (hχ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ χ) (hχI : ∀ y, χ y ∈ Icc 0 1) :
    ∃ K : ℝ, ∀ {w : ℝ → Y → Fin 3 → ℝ} {A φ A' φ' : ℝ → Y → ℍ[ℝ]} {d : ℝ},
      (Continuous fun p : ℝ × Y => w p.1 p.2) →
      (∀ f ∈ ({A, φ, A', φ'} : Set (ℝ → Y → ℍ[ℝ])),
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => f p.1 p.2) → d ∈ Icc 0 1 →
      (∀ y, (∀ᶠ z in 𝓝 y, χ z = 0) ∨ (∀ᶠ z in 𝓝 y, χ z = 1) ∨
        ∀ t, ‖A' t y - A t y‖ ≤ d ∧ ‖φ' t y - φ t y‖ ≤ d) →
      let E := pathError he u w (fun t y => A t y + χ y • (A' t y - A t y))
        fun t y => φ t y + χ y • (φ' t y - φ t y)
      (∀ t y, ‖E t y‖ ≤ ‖pathError he u w A φ t y‖ + ‖χ y • pathError he u w A' φ' t y‖ + K * d) ∧
      ∀ s, windowMean e E s ≤ windowMean e (pathError he u w A φ) s +
        windowMean e (fun t y => χ y • pathError he u w A' φ' t y) s + K * d := by
  have hχ' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => χ p.2 :=
    hχ.comp contMDiff_snd
  obtain ⟨L, hL⟩ := (hasBoundedDerivs_const he hχ).exists_norm_pathGradient_le
  obtain ⟨V, hV0, hV⟩ : ∃ V, V = √((frameVolume e).real univ) ∧ 0 ≤ V :=
    ⟨_, rfl, Real.sqrt_nonneg _⟩
  refine ⟨(8 * |L| + 4) * (1 + V), ?_⟩
  intro w A φ A' φ' d hw hs hd h E
  have hA := hs A (by simp)
  have hφ := hs φ (by simp)
  have hA' := hs A' (by simp)
  have hφ' := hs φ' (by simp)
  have hL0 := abs_nonneg L
  have hc : 0 ≤ 8 * |L| + 4 := by positivity
  have h2 (t : ℝ) (y : Y) : ‖E t y‖ ≤
      ‖pathError he u w A φ t y‖ + ‖χ y • pathError he u w A' φ' t y‖ + (8 * |L| + 4) * d := by
    have h3 : 0 ≤ (8 * |L| + 4) * d := mul_nonneg hc hd.1
    have hsnd : Tendsto (Prod.snd : ℝ × Y → Y) (𝓝 (t, y)) (𝓝 y) := continuousAt_snd
    rw [norm_smul, Real.norm_of_nonneg (hχI y).1]
    obtain h0 | h0 | h0 := h y
    · have h4 : E t y = pathError he u w A φ t y := pathError_congr
        ((hsnd.eventually h0).mono fun p hp => by simp [hp])
        ((hsnd.eventually h0).mono fun p hp => by simp [hp])
      rw [h4, h0.self_of_nhds]
      linarith
    · have h4 : E t y = pathError he u w A' φ' t y := pathError_congr
        ((hsnd.eventually h0).mono fun p hp => by simp [hp])
        ((hsnd.eventually h0).mono fun p hp => by simp [hp])
      rw [h4, h0.self_of_nhds]
      linarith [norm_nonneg (pathError he u w A φ t y)]
    · have h4 := norm_pathError_add_smul_le (he := he) (u := u) (w := w) (χ := fun _ => χ) hn1
        (hχ'.mdifferentiableAt (by simp)) (hA.mdifferentiableAt (x := (t, y)) (by simp))
        (hA'.mdifferentiableAt (by simp)) (hφ.mdifferentiableAt (by simp))
        (hφ'.mdifferentiableAt (by simp)) (hχI y) rfl
      obtain ⟨h5, h6⟩ := h0 t
      have h8 : (1 - χ y) * ‖pathError he u w A φ t y‖ ≤ ‖pathError he u w A φ t y‖ :=
        mul_le_of_le_one_left (norm_nonneg _) (by linarith [(hχI y).1])
      have h9 : ‖pathGradient e (fun _ => χ) t y‖ ≤ |L| := (hL t y).trans (le_abs_self L)
      have h10 : ‖A' t y - A t y‖ + ‖φ' t y - φ t y‖ ≤ 2 * d := by linarith
      have h11 : 0 ≤ ‖A' t y - A t y‖ + ‖φ' t y - φ t y‖ := by positivity
      have h12 : 4 * ‖pathGradient e (fun _ => χ) t y‖ * (‖A' t y - A t y‖ + ‖φ' t y - φ t y‖) ≤
          4 * |L| * (2 * d) := by gcongr
      have h13 : (‖A' t y - A t y‖ + ‖φ' t y - φ t y‖) ^ 2 ≤ (2 * d) ^ 2 := by gcongr
      have h14 : d ^ 2 ≤ d := by nlinarith [hd.1, hd.2]
      refine h4.trans ?_
      nlinarith
  have h3 (t : ℝ) (y : Y) : (8 * |L| + 4) * d ≤ (8 * |L| + 4) * (1 + V) * d := by
    have := mul_nonneg (mul_nonneg hc hV) hd.1
    linarith
  refine ⟨fun t y => (h2 t y).trans (by linarith [h3 t y]), fun s => ?_⟩
  have hj {f f' : ℝ → Y → ℍ[ℝ]}
      (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => f p.1 p.2)
      (hf' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => f' p.1 p.2) :
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
        fun p : ℝ × Y => f p.1 p.2 + χ p.2 • (f' p.1 p.2 - f p.1 p.2) :=
    hf.add (hχ'.smul (hf'.sub hf))
  have h4 := continuous_pathError hn hw hA hφ
  have h5 : Continuous fun p : ℝ × Y => χ p.2 • pathError he u w A' φ' p.1 p.2 :=
    hχ'.continuous.smul (continuous_pathError hn hw hA' hφ')
  have h6 := continuous_pathError (A := fun t y => A t y + χ y • (A' t y - A t y))
    (φ := fun t y => φ t y + χ y • (φ' t y - φ t y)) (he := he) (u := u) hn hw (hj hA hA')
    (hj hφ hφ')
  have h7 : Continuous fun p : ℝ × Y =>
      ‖pathError he u w A φ p.1 p.2‖ + ‖χ p.2 • pathError he u w A' φ' p.1 p.2‖ :=
    h4.norm.add h5.norm
  have h8 := windowMean_le_add he (f := fun t y => ‖pathError he u w A φ t y‖ +
      ‖χ y • pathError he u w A' φ' t y‖) (g := fun _ _ => (8 * |L| + 4) * d) h7 continuous_const h6
    zero_le_one zero_le_one (fun t y => by
      rw [one_mul, one_mul, Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (mul_nonneg hc hd.1)]
      exact h2 t y) s
  have h9 := windowMean_le_add he (h := fun t y => ‖pathError he u w A φ t y‖ +
      ‖χ y • pathError he u w A' φ' t y‖)
      (g := fun t y => χ y • pathError he u w A' φ' t y) h4 h5 h7 zero_le_one zero_le_one
    (fun t y => by rw [one_mul, one_mul, Real.norm_of_nonneg (by positivity)]) s
  have h10 := windowMean_le_mul he (f := fun (_ : ℝ) (_ : Y) => (8 * |L| + 4) * d) (s := s)
    (mul_nonneg hc hd.1) fun t _ y => (Real.norm_of_nonneg (mul_nonneg hc hd.1)).le
  rw [← hV0] at h10
  have h11 := mul_nonneg hc hd.1
  linarith

end SeibergWitten.VortexEnd
