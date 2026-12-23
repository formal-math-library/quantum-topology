/-
Decay of monopoles close to the constant solution on a flat neck, without a choice of gauge.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.EndDecayUnitary
import Canon.Lemmas.SeibergWitten.Cylinder.UnitaryGauge

/-!
# Monopoles close to the constant solution on a neck

A periodic monopole for which `|α|²` is close to `4 r` and `|β|²` and the covariant derivatives of
`α` are at most `ε` on a neck has, in the unitary gauge, energy at most `B θ ^ k ε` at distance
`2 k` from both ends, whatever the length of the neck.
The closeness is invariant under gauge transformations; nothing is asked of the gauge.

## Main result

* `SeibergWitten.Cylinder.exists_neckEnergy_le_of_close`: the closeness and the decay.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter Quaternion Manifold MeasureTheory Real

noncomputable section

namespace SeibergWitten.Cylinder

variable (A : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ))

/-- A periodic field on three-space which is the given configuration in the unitary gauge on a
neck where the part `α` has no zero. -/
theorem exists_unitary_representative (r : ℝ) {ψ : (Fin 3 → ℝ) → ℍ[ℝ]}
    {a : (Fin 3 → ℝ) → Fin 3 → ℝ} (hψ : ContDiff ℝ 3 ψ) (ha : ContDiff ℝ 2 a)
    (hper : ∀ i : Fin 3, i ≠ 2 → ∀ x, ψ (x + A (Pi.single i 1)) = ψ x ∧
      a (x + A (Pi.single i 1)) = a x) {c N : ℝ}
    (hne : ∀ y : Fin 3 → ℝ, |y 2 - c| ≤ N + 1 → alphaSq (ψ (A y)) ≠ 0) :
    ∃ w : (Fin 3 → ℝ) → ℍ[ℝ] × (Fin 3 → ℝ), ContDiff ℝ 2 w ∧
      (∀ i : Fin 3, i ≠ 2 → ∀ x, w (x + A (Pi.single i 1)) = w x) ∧
      ∀ y : Fin 3 → ℝ, |y 2 - c| < N → w =ᶠ[𝓝 (A y)] unitaryField r ψ a := by
  set ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj 2).comp (A.symm : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ)
  have hℓA : ∀ y, ℓ (A y) = y 2 := fun y => by simp [ℓ]
  set χ : (Fin 3 → ℝ) → ℝ := fun x => neckCutoff (N + 1) (ℓ x - c)
  have hχ : ContDiff ℝ 2 χ :=
    (smoothTransition.contDiff.comp (contDiff_const.sub (ℓ.contDiff.sub contDiff_const))).mul
      (smoothTransition.contDiff.comp (contDiff_const.add (ℓ.contDiff.sub contDiff_const)))
  refine ⟨fun x => χ x • unitaryField r ψ a x, contDiff_iff_contDiffAt.2 fun x => ?_,
    fun i hi x => ?_, fun y hy => ?_⟩
  · by_cases hx : |ℓ x - c| ≤ N + 1
    · have h0 : alphaSq (ψ x) ≠ 0 := by
        have := hne (A.symm x) hx
        rwa [ContinuousLinearEquiv.apply_symm_apply] at this
      exact hχ.contDiffAt.smul (contDiffAt_unitaryField hψ ha h0)
    · refine (contDiffAt_const (c := (0 : ℍ[ℝ] × (Fin 3 → ℝ)))).congr_of_eventuallyEq ?_
      have hopen : IsOpen {z : Fin 3 → ℝ | N + 1 < |ℓ z - c|} :=
        isOpen_lt continuous_const (by fun_prop)
      filter_upwards [hopen.mem_nhds (lt_of_not_ge hx)] with z hz
      simp [χ, ((neckCutoff_properties (N + 1) (ℓ z - c)).2.2.2 hz.le).1]
  · have hl : ℓ (A (Pi.single i 1)) = 0 := by rw [hℓA]; simp [Pi.single_eq_of_ne hi.symm]
    simp only [χ, map_add, hl, add_zero]
    rw [unitaryField_periodic (fun z => (hper i hi z).1) (fun z => (hper i hi z).2)]
  · have hopen : IsOpen {z : Fin 3 → ℝ | |ℓ z - c| < N} :=
      isOpen_lt (by fun_prop) continuous_const
    filter_upwards [hopen.mem_nhds (show |ℓ (A y) - c| < N by rwa [hℓA])] with z hz
    simp [χ, ((neckCutoff_properties (N + 1) (ℓ z - c)).2.2.1
      (by linarith [show |ℓ z - c| < N from hz])).1]

/-- **Decay of a monopole close to the constant solution**: in the unitary gauge its energy at
distance at least `2 k ≥ 2` from the ends of the neck is at most `B θ ^ k` times the closeness,
whatever the length of the neck. -/
theorem exists_neckEnergy_le_of_close {r : ℝ} (hr : 0 < r) :
    ∃ δ θ B : ℝ, 0 < δ ∧ 0 < θ ∧ θ < 1 ∧ 0 ≤ B ∧
      ∀ A : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ), (∀ y, A y 2 = y 2) →
      ∀ η : (x : Fin 3 → ℝ) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x [⋀^Fin 2]→L[ℝ] ℝ,
      (∀ x k, η x ![stdFrame (k + 1) x, stdFrame (k + 2) x] =
        r * (Pi.single 0 1 : Fin 3 → ℝ) k) →
      ∀ (ψ : (Fin 3 → ℝ) → ℍ[ℝ]) (a : (Fin 3 → ℝ) → Fin 3 → ℝ),
      ContDiff ℝ 3 ψ → ContDiff ℝ 2 a →
      (∀ i : Fin 3, i ≠ 2 → ∀ x, ψ (x + A (Pi.single i 1)) = ψ x ∧
        a (x + A (Pi.single i 1)) = a x) →
      ∀ (c : ℝ) (N : ℕ), ∀ ε ≤ δ,
      (∀ y : Fin 3 → ℝ, |y 2 - c| ≤ N + 1 →
        |alphaSq (ψ (A y)) - 4 * r| ≤ ε ∧ betaSq (ψ (A y)) ≤ ε ∧
        (∀ k, alphaSq (covDeriv (a (A y) k) (ψ (A y))
          (fderiv ℝ ψ (A y) (Pi.single k 1))) ≤ ε) ∧
        seibergWittenAt isLocalFrameOn_stdFrame (stdFrame 0) η (A y)
          ((ψ (A y), a (A y)), fun i => (fderiv ℝ ψ (A y) (Pi.single i 1),
            fderiv ℝ a (A y) (Pi.single i 1))) = 0) →
      ∃ w : (Fin 3 → ℝ) → ℍ[ℝ] × (Fin 3 → ℝ), ContDiff ℝ 2 w ∧
        (∀ i : Fin 3, i ≠ 2 → ∀ x, w (x + A (Pi.single i 1)) = w x) ∧
        (∀ y : Fin 3 → ℝ, |y 2 - c| < N → w =ᶠ[𝓝 (A y)] unitaryField r ψ a ∧
          (w (A y)).1.imI = 0 ∧ pairing (w (A y)) (w (A y)) ≤ (5 + 12 / r) * ε ∧
          (∑ j, (fderiv ℝ w (A y) (Pi.single j 1)).1.re ^ 2) ≤ (5 + 12 / r) * ε ∧
          seibergWittenAt isLocalFrameOn_stdFrame (stdFrame 0) η (A y)
            ((((2 * √r : ℝ) : ℍ[ℝ]) + (w (A y)).1, (w (A y)).2),
              fun i => ((fderiv ℝ w (A y) (Pi.single i 1)).1,
                (fderiv ℝ w (A y) (Pi.single i 1)).2)) = 0) ∧
        ∀ k : ℕ, 1 ≤ k → 2 * k ≤ N → neckEnergy A w (c - (N - 2 * k)) (c + (N - 2 * k)) ≤
          B * θ ^ k * ε := by
  obtain ⟨δ, θ, B, hδ, hθ, hθ1, hB, hdec⟩ := exists_neckEnergy_le_of_unitary hr
  set M : ℝ := 5 + 12 / r with hM_def
  have hM : 0 < M := by positivity
  refine ⟨min r (δ / M), θ, B * M, lt_min hr (by positivity), hθ, hθ1, by positivity,
    fun A hA η hη ψ a hψ ha hper c N ε hεδ h => ?_⟩
  have hεr : ε ≤ r := hεδ.trans (min_le_left _ _)
  have hε : M * ε ≤ δ := by
    rw [mul_comm]
    exact (le_div_iff₀ hM).1 (hεδ.trans (min_le_right _ _))
  have hα : ∀ y : Fin 3 → ℝ, |y 2 - c| ≤ N + 1 → r ≤ alphaSq (ψ (A y)) := fun y hy => by
    linarith [(abs_le.1 ((h y hy).1.trans hεr)).1]
  obtain ⟨w, hw, hwper, hweq⟩ := exists_unitary_representative A r hψ ha hper
    fun y hy => (hr.trans_le (hα y hy)).ne'
  suffices hin : ∀ y : Fin 3 → ℝ, |y 2 - c| < N → (w (A y)).1.imI = 0 ∧
      pairing (w (A y)) (w (A y)) ≤ M * ε ∧
      (∑ j, (fderiv ℝ w (A y) (Pi.single j 1)).1.re ^ 2) ≤ M * ε ∧
      seibergWittenAt isLocalFrameOn_stdFrame (stdFrame 0) η (A y)
        ((((2 * √r : ℝ) : ℍ[ℝ]) + (w (A y)).1, (w (A y)).2),
          fun i => ((fderiv ℝ w (A y) (Pi.single i 1)).1,
            (fderiv ℝ w (A y) (Pi.single i 1)).2)) = 0 from
    ⟨w, hw, hwper, fun y hy => ⟨hweq y hy, hin y hy⟩, fun k hk hkN =>
      (hdec A hA η hη w hw hwper c N (M * ε) hε hin k hk hkN).trans_eq (by ring)⟩
  intro y hy
  have hy1 : |y 2 - c| ≤ N + 1 := by linarith
  obtain ⟨h1, h2, h3, hsw⟩ := h y hy1
  have he := hweq y hy
  rw [he.fderiv_eq, he.eq_of_nhds]
  have hne := (hr.trans_le (hα y hy1)).ne'
  obtain ⟨hI, heq⟩ := seibergWittenAt_unitaryField (hψ.of_le (by norm_num))
    (ha.of_le (by norm_num)) (hη _) hne hsw
  have hε0 : 0 ≤ ε := le_trans (abs_nonneg _) h1
  refine ⟨hI, (pairing_unitaryField_le hr (hψ.of_le (by norm_num)) (hα y hy1)).trans ?_,
    (Finset.sum_le_sum fun j _ => (sq_fderiv_unitaryField_re_le hψ ha hne j).trans (h3 j)).trans ?_,
    heq⟩
  · have e1 : (alphaSq (ψ (A y)) - 4 * r) ^ 2 / (4 * r) ≤ ε := by
      rw [div_le_iff₀ (by positivity), ← sq_abs]
      nlinarith [abs_nonneg (alphaSq (ψ (A y)) - 4 * r)]
    have e3 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => h3 k)
      (show 0 ≤ 4 / r by positivity)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at e3
    calc _ ≤ ε + ε + 4 / r * ((3 : ℕ) * ε) := add_le_add (add_le_add e1 h2) e3
      _ ≤ M * ε := by
          rw [hM_def, show (12 : ℝ) / r = 4 / r * 3 by ring]
          push_cast
          nlinarith
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    nlinarith [show 0 ≤ 12 / r by positivity]

end SeibergWitten.Cylinder
