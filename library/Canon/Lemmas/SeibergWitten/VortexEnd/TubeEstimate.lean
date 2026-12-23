/-
The linear estimates near ends with many sheets, on the product with the three-manifold.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.HessianEstimate
import Canon.Lemmas.SeibergWitten.VortexEnd.SlowChange
import Canon.Lemmas.SeibergWitten.VortexEnd.TubePath
import Canon.Lemmas.SeibergWitten.VortexSurface.UniformRules

/-!
# The linear estimates near ends with many sheets

On the product of the line with the three-manifold the adjoint of the linearised Seiberg-Witten
equations is bounded below near the ends at elliptic orbits, with one constant for all small widths
of the vortices. The same holds near cylinders with multiplicity. The linearised equations are
bounded below, too, if the rate at which the sheets decay is no resonance.

## Main results

* `SeibergWitten.VortexEnd.IsSheets.exists_pathMean_le`: ends with many sheets.
* `SeibergWitten.VortexEnd.exists_pathMean_le_of_cylinder`: cylinders with multiplicity.
-/

open Complex Filter Manifold MeasureTheory MonopoleFloer Polynomial FurtherProofs.MonopoleKnot
open SeibergWitten.PlaneVortex SeibergWitten.VortexLine SeibergWitten.VortexSurface Set
open scoped ContDiff Quaternion

noncomputable section

namespace SeibergWitten.VortexEnd

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v b₀ : Y → Fin 3 → ℝ} {T : LinearTube e} {κ ν : ℝ}

/-- Estimates for squares are estimates for the norms. -/
private theorem le_sqrt_mul {ρ K a b : ℝ} (hρ : 0 < ρ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ρ ^ 2 * a ^ 2 ≤ K * (ρ ^ 2 * b ^ 2)) : a ≤ √K * b := by
  rw [mul_left_comm] at h
  rw [← Real.sqrt_sq ha]
  refine (Real.sqrt_le_sqrt (le_of_mul_le_mul_left h (by positivity))).trans_eq ?_
  rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq hb]

/-- **The estimate near an end with many sheets**, for the linearised equations if the rate of the
sheets is no resonance, and for their adjoint. -/
theorem IsSheets.exists_pathMean_le (hT : T.IsAdapted he u v b₀)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (hν : ∀ t, T.rotation t = ν)
    (hμ : ∀ t, T.shear t = 0) {σ S : ℝ} {m : ℕ} {a : Fin m → ℂ → ℂ} (hσ : σ = 1 ∨ σ = -1)
    (ha : IsSheets T.period (σ * ν * T.period) S a) (hκ : 0 < κ)
    (hi : Irrational (ν * T.period / (2 * Real.pi))) {ς : ℝ} (hς : ς = 1 ∨ ς = -1)
    (hr : ς = 1 → IsNonresonant T.period (σ * ν * T.period) S a) : ∃ K ε S' : ℝ, 0 < ε ∧ S ≤ S' ∧
      ∀ (ρ R k d : ℝ) (g : ℂ → ℂ → ℝ) (A φ : ℝ → Y → ℍ[ℝ]) (V : ℝ → Y → SpinorPair), 1 ≤ ρ →
        S' ≤ R → d ≤ T.radius → exp (k * T.period * I) = exp (m * ν * T.period * I) →
        IsNearPotential κ ρ T.period (σ * ν * T.period) R ε (sheetPolynomial ρ a) g →
        (∀ s p, R < σ * s → ‖p.2‖ < d →
          A s (T p) = tubeForm ν k ρ (fun b => g (σ * b)) s p ∧
          φ s (T p) = tubeSpinor κ ν k ρ (fun b => sheetPolynomial ρ a (σ * b))
            (fun b => g (σ * b)) s p) →
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ (fun q : ℝ × Y => V q.1 q.2) →
        HasCompactSupport (fun q : ℝ × Y => V q.1 q.2) →
        tsupport (fun q : ℝ × Y => V q.1 q.2) ⊆ {q | R < σ * q.1 ∧ q.2 ∈ T.image d} →
          pathMean e V ≤ K * pathMean e (pathHessian he u ς A φ V) := by
  have hi' : Irrational (σ * ν * T.period / (2 * Real.pi)) := by
    rcases hσ with rfl | rfl
    · rwa [one_mul]
    · rw [neg_one_mul, neg_mul, neg_div]
      exact hi.neg
  rcases hς with rfl | rfl
  · obtain ⟨μ, n, -, hμn, hr⟩ := hr rfl
    obtain ⟨K, ε, S', hε, hS, hK⟩ := ha.exists_endIntegral_le_hessian hκ T.period_pos hμn hr
    refine ⟨√K, ε, S', hε, hS, fun ρ R k d g A φ V hρ hR hd hk hg hAφ hV hc hs => ?_⟩
    obtain ⟨x, y, hx, hy, h1, -, h2⟩ := exists_sq_mul_pathMean_sq hT hn hν hμ hσ
      (one_pos.trans_le hρ) hd hk ((ha.mono (hS.trans hR)).isEndPair hg) hAφ hV hc hs
    exact le_sqrt_mul (one_pos.trans_le hρ) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      (h1 ▸ h2 ▸ hK ρ R g x y hρ hR hg hx hy)
  · obtain ⟨K, ε, S', hε, hS, hK⟩ := ha.exists_endIntegral_le hκ T.period_pos hi'
    refine ⟨√K, ε, S', hε, hS, fun ρ R k d g A φ V hρ hR hd hk hg hAφ hV hc hs => ?_⟩
    obtain ⟨x, y, hx, hy, h1, h2, -⟩ := exists_sq_mul_pathMean_sq hT hn hν hμ hσ
      (one_pos.trans_le hρ) hd hk ((ha.mono (hS.trans hR)).isEndPair hg) hAφ hV hc hs
    exact le_sqrt_mul (one_pos.trans_le hρ) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      (h1 ▸ h2 ▸ hK ρ R g x y hρ hR hg hx hy)

/-- Sheets that are zero have no resonance with an irrational rotation. -/
private theorem isNonresonant_zero {τ φ : ℝ} (hφ : Irrational (φ / (2 * Real.pi))) (S : ℝ) (m : ℕ) :
    IsNonresonant τ φ S fun (_ : Fin m) (_ : ℂ) => (0 : ℂ) := by
  refine ⟨1, 0, one_pos, ⟨∅, 0, rfl, by simp, by simp⟩, fun k _ x _ N h => ?_⟩
  have h1 : (k + 1 : ℝ) * (φ / (2 * Real.pi)) = (-N : ℤ) := by
    have h2 : (k + 1 : ℝ) * φ = -(2 * Real.pi * N) := by
      simp only [zero_le, inf_of_le_right, Nat.cast_zero, zero_mul, mul_zero] at h
      linarith
    rw [← mul_div_assoc, h2, Int.cast_neg]
    field_simp
  have h3 := hφ.natCast_mul (Nat.succ_ne_zero k)
  rw [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one, h1] at h3
  exact h3.ne_int _ rfl

/-- The estimate near a cylinder with multiplicity, for the linearised equations and their
adjoint. -/
theorem exists_pathMean_le_of_cylinder (hT : T.IsAdapted he u v b₀)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (hν : ∀ t, T.rotation t = ν)
    (hμ : ∀ t, T.shear t = 0) (m : ℕ) (hκ : 0 < κ)
    (hi : Irrational (ν * T.period / (2 * Real.pi))) {ς : ℝ} (hς : ς = 1 ∨ ς = -1) :
    ∃ K ε : ℝ, 0 < ε ∧ ∀ (ρ k d S : ℝ) (g : ℂ → ℂ → ℝ) (A φ : ℝ → Y → ℍ[ℝ])
      (V : ℝ → Y → SpinorPair), 1 ≤ ρ → d ≤ T.radius →
        exp (k * T.period * I) = exp (m * ν * T.period * I) →
        IsNearPotential κ ρ T.period (ν * T.period) S ε (fun _ => X ^ m) g →
        (∀ s p, S < s → ‖p.2‖ < d → A s (T p) = tubeForm ν k ρ g s p ∧
          φ s (T p) = tubeSpinor κ ν k ρ (fun _ => X ^ m) g s p) →
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ (fun q : ℝ × Y => V q.1 q.2) →
        HasCompactSupport (fun q : ℝ × Y => V q.1 q.2) →
        tsupport (fun q : ℝ × Y => V q.1 q.2) ⊆ {q | S < q.1 ∧ q.2 ∈ T.image d} →
          pathMean e V ≤ K * pathMean e (pathHessian he u ς A φ V) := by
  have ha : IsSheets T.period (1 * ν * T.period) 0 fun (_ : Fin m) (_ : ℂ) => (0 : ℂ) := by
    exact ⟨fun _ => differentiableOn_const 0, ⟨1, by simp⟩, fun _ => tendsto_const_nhds, 1, one_pos,
      by simp⟩
  obtain ⟨K, ε, S', hε, -, hK⟩ := ha.exists_pathMean_le hT hn hν hμ (.inl rfl) hκ hi hς fun _ =>
    isNonresonant_zero (by rwa [one_mul]) 0 m
  have hP (ρ : ℝ) : sheetPolynomial ρ (fun (_ : Fin m) (_ : ℂ) => (0 : ℂ)) = fun _ => X ^ m := by
    funext b
    simp [sheetPolynomial]
  refine ⟨K, ε, hε, fun ρ k d S g A φ V hρ hd hk hg hAφ hV hc hs => ?_⟩
  set c : ℝ := S - S' with hc'
  have h1 (s : ℝ) : pathHessian he u ς (fun s => A (c + s)) (fun s => φ (c + s))
      (fun s => V (c + s)) s = pathHessian he u ς A φ V (c + s) := by
    funext y
    rw [pathHessian_eq, pathHessian_eq, deriv_comp_const_add fun s => V s y]
  have h2 (s : ℝ) (p : ℝ × ℂ) : flatPoint ν ρ (c + s) p =
      (c + (flatPoint ν ρ s p).1, (flatPoint ν ρ s p).2) := by
    refine Prod.ext (Complex.ext ?_ ?_) rfl <;> simp [flatPoint]
  have h3 : IsNearPotential κ ρ T.period (1 * ν * T.period) S' ε
      (sheetPolynomial ρ fun (_ : Fin m) (_ : ℂ) => (0 : ℂ)) fun b => g (c + b) := by
    have h3 {b : ℂ} (hb : S' < b.re) : S < (c + b).re := by
      rw [add_re, ofReal_re]
      linarith
    have hρ0 : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.2 (one_pos.trans_le hρ).ne'
    rw [hP, one_mul]
    refine ⟨hg.contDiffOn.comp (f := fun p : ℂ × ℂ => (c + p.1, p.2))
      ((contDiff_const.add contDiff_fst).prodMk contDiff_snd).contDiffOn fun p hp => h3 hp,
      fun b z hb => ?_, fun n b z hn hb => ?_⟩
    · rw [← add_assoc, hg.apply_add _ _ (h3 hb)]
    · have h4 := iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := fun p : ℂ × ℂ =>
        g (p.1 / ρ) p.2 - potential κ (X ^ m) p.2) n (ρ * c, 0) (ρ * b, z)
      have h5 (p : ℂ × ℂ) : (((ρ * c, 0) : ℂ × ℂ) + p).1 / ρ = c + p.1 / ρ := by
        rw [Prod.fst_add]
        field_simp
      simp only [h5, Prod.snd_add, zero_add, Prod.mk_add_mk, ← mul_add] at h4
      rw [h4]
      exact hg.norm_le n _ z hn (h3 hb)
  refine le_of_eq_of_le ?_ ((hK ρ S' k d (fun b => g (c + b)) (fun s => A (c + s))
    (fun s => φ (c + s)) (fun s => V (c + s)) hρ le_rfl hd hk h3 (fun s p hs hp => ?_) ?_ ?_
      ?_).trans_eq ?_)
  · exact (pathMean_comp_add he c V).symm
  · have h4 := hAφ (c + s) p (by linarith) hp
    rw [h4.1, h4.2, hP]
    simp only [ofReal_one, one_mul, tubeForm, tubeSpinor, h2, realConnection, endSection,
      (wirtinger_comp_add_left (fun b => (g b (flatPoint ν ρ s p).2 : ℂ)) c _).2]
    exact ⟨rfl, trivial⟩
  · exact hV.comp (f := fun q : ℝ × Y => (c + q.1, q.2))
      (((contDiff_const.add contDiff_id).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  · exact hc.comp_homeomorph ((Homeomorph.addLeft c).prodCongr (.refl Y))
  · have h4 := tsupport_comp_eq_preimage (fun q : ℝ × Y => V q.1 q.2)
      ((Homeomorph.addLeft c).prodCongr (.refl Y))
    refine (le_of_eq h4).trans fun q hq => ?_
    have h5 : S < c + q.1 ∧ q.2 ∈ T.image d := hs hq
    exact ⟨by linarith [h5.1], h5.2⟩
  · simp only [funext h1, pathMean_comp_add he c]

end SeibergWitten.VortexEnd
