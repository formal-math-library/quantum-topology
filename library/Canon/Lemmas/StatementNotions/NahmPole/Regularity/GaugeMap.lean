/-
The gauge that puts a perturbed triple on the slice.
-/
import Canon.Gauge.Connection
import Canon.Lemmas.StatementNotions.NahmPole.Regularity.SliceMap

/-!
# The algebraic gauge at a regular triple

For a group `G` in a finite-dimensional algebra whose Lie algebra contains a triple `t` with
injective Casimir, a small perturbation `t + ψ` in the Lie algebra is carried to the slice
`∑ [tₐ, qₐ] = 0` by `k = exp ξ(ψ)` with inverse `h = exp (-ξ(ψ))`, both within a multiple of `ψ`
of one.

## Main definitions

* `KapustinWitten.StatementNotions.IsGaugeMap`: the data of such a gauge.

## Main results

* `KapustinWitten.StatementNotions.exists_gaugeMap`: existence.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace KapustinWitten.StatementNotions

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸} {t : Fin 3 → 𝔸}

/-- A gauge to the slice on a ball of perturbations, with the left inverse of the operators of
the triples that it produces. -/
structure IsGaugeMap (G : Submonoid (𝔸)) (t : Fin 3 → 𝔸) (δ C : ℝ)
    (k h : (Fin 3 → 𝔸) → 𝔸) (U K : Set (Fin 3 → 𝔸))
    (R : (Fin 3 → 𝔸) → 𝔸 →L[ℝ] 𝔸) : Prop where
  pos : 0 < δ
  smooth : ContDiffOn ℝ ∞ k (Metric.ball 0 δ) ∧ ContDiffOn ℝ ∞ h (Metric.ball 0 δ)
  isOpen : IsOpen U
  isCompact : IsCompact K
  subset : K ⊆ U
  smoothInverse : ContDiffOn ℝ ∞ R U
  leftInverse : ∀ q ∈ K, ∀ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
    R q (sliceOperator t q X) = X
  spec : ∀ ψ ∈ Metric.ball (0 : Fin 3 → 𝔸) δ,
    (∀ a, ψ a ∈ Submodule.span ℝ (Gauge.lieAlgebra G)) →
      (k ψ ∈ G ∧ h ψ ∈ G ∧ h ψ * k ψ = 1 ∧ k ψ * h ψ = 1) ∧
      (∀ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
        k ψ * X * h ψ ∈ Submodule.span ℝ (Gauge.lieAlgebra G)) ∧
      (‖k ψ - 1‖ ≤ C * ‖ψ‖ ∧ ‖h ψ - 1‖ ≤ C * ‖ψ‖) ∧
      ∑ a, (t a * (k ψ * (t a + ψ a) * h ψ) - k ψ * (t a + ψ a) * h ψ * t a) = 0 ∧
      (fun a => k ψ * (t a + ψ a) * h ψ) ∈ K

/-- **The gauge to the slice.** -/
theorem exists_gaugeMap [FiniteDimensional ℝ 𝔸] (hbr : ∀ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
      ∀ Y ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
        X * Y - Y * X ∈ Submodule.span ℝ (Gauge.lieAlgebra G))
    (htL : ∀ a, t a ∈ Submodule.span ℝ (Gauge.lieAlgebra G))
    (hinj : ∀ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G), sliceOperator t t X = 0 → X = 0)
    (hexpG : ∀ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G), NormedSpace.exp X ∈ G)
    (hAd : ∀ ξ ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
      ∀ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
        NormedSpace.exp ξ * X * NormedSpace.exp (-ξ) ∈ Submodule.span ℝ (Gauge.lieAlgebra G)) :
    ∃ δ C k h U K R, IsGaugeMap G t δ C k h U K R := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ _
  have : CompleteSpace 𝔸 := FiniteDimensional.complete ℝ 𝔸
  have : FiniteDimensional ℝ (Fin 3 → 𝔸) := inferInstance
  obtain ⟨δ₁, C₁, ξ, hδ₁, hξ, hspec⟩ := exists_sliceRotation hbr htL hinj hAd
  obtain ⟨δ₂, R, hδ₂, hR, hRinv⟩ := exists_sliceInverse hbr htL hinj
  have hexp : ContDiff ℝ ∞ (NormedSpace.exp : 𝔸 → 𝔸) :=
    contDiff_iff_contDiffAt.2 fun x =>
      (NormedSpace.exp_analytic (𝕂 := ℝ) x).contDiffAt
  obtain ⟨M, V, hV, hlip⟩ := (hexp.contDiffAt (x := 0)).of_le
    (by exact_mod_cast le_top : (1 : WithTop ℕ∞) ≤ ∞) |>.exists_lipschitzOnWith
  obtain ⟨ρ, hρ, hρV⟩ := Metric.mem_nhds_iff.1 hV
  set C := (M : ℝ) * |C₁| with hC
  set D := (1 + C) * ((1 + C) + 1) * (∑ a, ‖t a‖ + 1) with hD
  have hC0 : 0 ≤ C := by positivity
  have hD0 : 0 < D := by positivity
  set δ := min (min δ₁ (ρ / (|C₁| + 1))) (min 1 (δ₂ / 2 / D)) with hδdef
  have hδ : 0 < δ := lt_min (lt_min hδ₁ (by positivity)) (lt_min one_pos (by positivity))
  refine ⟨δ, C, fun ψ => NormedSpace.exp (ξ ψ), fun ψ => NormedSpace.exp (-ξ ψ),
    Metric.ball t δ₂, Metric.closedBall t (δ₂ / 2), R, hδ, ?_, Metric.isOpen_ball,
    isCompact_closedBall _ _, Metric.closedBall_subset_ball (by linarith), hR,
    fun q hq => hRinv q (Metric.closedBall_subset_ball (by linarith) hq), fun ψ hψ hψL => ?_⟩
  · have hξ' : ContDiffOn ℝ ∞ ξ (Metric.ball 0 δ) :=
      hξ.mono (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)))
    exact ⟨hexp.comp_contDiffOn hξ', hexp.comp_contDiffOn hξ'.neg⟩
  rw [mem_ball_zero_iff] at hψ
  obtain ⟨hξL, hξn, hslice⟩ := hspec ψ
    (mem_ball_zero_iff.2 (hψ.trans_le ((min_le_left _ _).trans (min_le_left _ _)))) hψL
  have hξρ : ‖ξ ψ‖ < ρ := by
    have h1 : ‖ψ‖ < ρ / (|C₁| + 1) := hψ.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    rw [lt_div_iff₀ (by positivity)] at h1
    nlinarith [le_abs_self C₁, norm_nonneg ψ]
  have hmem : ∀ X : 𝔸, ‖X‖ < ρ → ‖NormedSpace.exp X - 1‖ ≤ M * ‖X‖ := fun X hX => by
    simpa [NormedSpace.exp_zero] using hlip.norm_sub_le (hρV (mem_ball_zero_iff.2 hX))
      (mem_of_mem_nhds hV)
  have hb : ∀ X : 𝔸, ‖X‖ = ‖ξ ψ‖ → ‖NormedSpace.exp X - 1‖ ≤ C * ‖ψ‖ := fun X hX => by
    refine (hmem X (hX ▸ hξρ)).trans ?_
    rw [hX, hC, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hξn.trans (mul_le_mul_of_nonneg_right (le_abs_self C₁)
      (norm_nonneg _))) M.2
  have hinv : ∀ X : 𝔸, NormedSpace.exp (-X) * NormedSpace.exp X = 1 := fun X => by
    rw [← NormedSpace.exp_add_of_commute (Commute.refl X).neg_left, neg_add_cancel,
      NormedSpace.exp_zero]
  refine ⟨⟨hexpG _ hξL, hexpG _ (neg_mem hξL), hinv _, by simpa using hinv (-ξ ψ)⟩,
    fun X hX => hAd _ hξL X hX, ⟨hb _ rfl, hb _ (norm_neg _)⟩, hslice, ?_⟩
  set k := NormedSpace.exp (ξ ψ)
  set h := NormedSpace.exp (-ξ ψ)
  have hk : ‖k - 1‖ ≤ C * ‖ψ‖ := hb _ rfl
  have hh : ‖h - 1‖ ≤ C * ‖ψ‖ := hb _ (norm_neg _)
  have hψ1 : ‖ψ‖ ≤ 1 := (hψ.trans_le ((min_le_right _ _).trans (min_le_left _ _))).le
  have hψD : D * ‖ψ‖ ≤ δ₂ / 2 := by
    have h1 : ‖ψ‖ < δ₂ / 2 / D := hψ.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    rw [lt_div_iff₀ hD0] at h1
    linarith
  rw [Metric.mem_closedBall, dist_eq_norm]
  refine ((pi_norm_le_iff_of_nonneg (mul_nonneg hD0.le (norm_nonneg ψ))).2 fun a => ?_).trans hψD
  have hψa : ‖ψ a‖ ≤ ‖ψ‖ := norm_le_pi_norm ψ a
  set T := ∑ a, ‖t a‖ + 1 with hT
  have hta : ‖t a + ψ a‖ ≤ T := (norm_add_le _ _).trans (add_le_add
    (Finset.single_le_sum (f := fun a => ‖t a‖) (fun b _ => norm_nonneg _) (Finset.mem_univ a))
    (hψa.trans hψ1))
  have hT1 : 1 ≤ T := le_add_of_nonneg_left (Finset.sum_nonneg fun b _ => norm_nonneg _)
  have e1 : k * (t a + ψ a) * h - t a =
      (k - 1) * (t a + ψ a) + ψ a + (k - 1) * (t a + ψ a) * (h - 1) + (t a + ψ a) * (h - 1) := by
    simp only [sub_mul, mul_sub, one_mul, mul_one]
    abel
  simp only [Pi.sub_apply, e1]
  have p1 : ‖(k - 1) * (t a + ψ a)‖ ≤ C * T * ‖ψ‖ := (norm_mul_le _ _).trans
    ((mul_le_mul hk hta (norm_nonneg _) (by positivity)).trans_eq (by ring))
  have p2 : ‖(k - 1) * (t a + ψ a) * (h - 1)‖ ≤ C * T * (C * ‖ψ‖) := (norm_mul_le _ _).trans
    (mul_le_mul (p1.trans (mul_le_of_le_one_right (by positivity) hψ1)) hh (norm_nonneg _)
      (by positivity))
  have p3 : ‖(t a + ψ a) * (h - 1)‖ ≤ T * (C * ‖ψ‖) := (norm_mul_le _ _).trans
    (mul_le_mul hta hh (norm_nonneg _) (by positivity))
  refine ((norm_add₃_le).trans (add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl)).trans ?_
  refine (add_le_add (add_le_add (add_le_add p1 hψa) p2) p3).trans ?_
  have h5 := mul_le_mul_of_nonneg_right hT1 (norm_nonneg ψ)
  rw [hD]
  have h6 : 0 ≤ T * ‖ψ‖ := (mul_nonneg zero_le_one (norm_nonneg ψ)).trans h5
  have h7 : 0 ≤ C * (T * ‖ψ‖) := mul_nonneg hC0 h6
  linarith

end KapustinWitten.StatementNotions

end
