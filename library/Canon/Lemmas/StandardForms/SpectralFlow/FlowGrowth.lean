/-
The growth in time of the Lieb–Robinson bound of the spectral flow.
-/
import Canon.Lemmas.LatticeDynamics.FlowLocality

/-!
# Growth in time of the commutators under the spectral flow

The bound of `LatticeDynamics.exists_norm_commutator_flow_le` has a constant in place of the
dependence on time. Here the dependence is kept: for disjoint regions the commutator grows like
`exp (κ |t - s|) - 1`, in general like `exp (κ |t - s|)`, and it never exceeds the trivial bound.

* `StandardForms.SpectralFlow.exists_norm_commutator_flow_le_min`: the bound.
* `StandardForms.SpectralFlow.exp_mul_sub_one_le`: linear growth at short times.
-/

open MeasureTheory Real Finset
open LatticeDynamics

namespace StandardForms.SpectralFlow

/-- `exp (κ r) - 1` grows at most linearly in `r` on `[0, 1]`. -/
theorem exp_mul_sub_one_le {κ r : ℝ} (hκ : 0 ≤ κ) (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    exp (κ * r) - 1 ≤ κ * exp κ * r := by
  have h : exp (κ * r) * exp (-(κ * r)) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  have hle : exp (κ * r) ≤ exp κ := exp_le_exp.2 (mul_le_of_le_one_right hκ hr1)
  nlinarith [add_one_le_exp (-(κ * r)), exp_pos (κ * r),
    mul_le_mul_of_nonneg_left hle (mul_nonneg hκ hr)]

variable {V : Type*} [DecidableEq V] (G : SiteGeometry V)

/-- **Lieb–Robinson bound of the spectral flow with its growth in time.** The constants depend only
on the geometry, the range, the number of terms at a site, their bound and the weight. -/
theorem exists_norm_commutator_flow_le_min (R Q : ℕ) {M : ℝ} (hM : 0 ≤ M) {W : ℝ → ℝ} {K η : ℝ}
    (hη : 0 < η) (hW : Integrable W)
    (hdec : ∀ t, |W t| ≤ K * exp (-(η * logDampedExponent |t|))) :
    ∃ c C κ : ℝ, 0 < c ∧ 0 < C ∧ 0 < κ ∧
      ∀ {A : Type*} [CStarAlgebra A] {P : Finset V → StarSubalgebra ℂ A},
      IsLocalNet P → ∀ {ι : Type*} [Fintype ι] (S : ι → Finset V) (anchor : ι → V)
      (h a : ι → ℝ → A) (Λ : Finset V),
      (∀ i, S i ⊆ G.ball (anchor i) R) → (∀ i, S i ⊆ Λ) → (∀ i, anchor i ∈ Λ) →
      (∀ x, (univ.filter fun i => anchor i = x).card ≤ Q) →
      (∀ i r, h i r ∈ P (S i)) → (∀ i r, IsSelfAdjoint (h i r)) → (∀ i r, ‖h i r‖ ≤ M) →
      (∀ i r, a i r ∈ P (S i)) → (∀ i r, IsSelfAdjoint (a i r)) → (∀ i r, ‖a i r‖ ≤ M) →
      (∀ i, Continuous (h i)) → (∀ i, Continuous (a i)) →
      ∀ (U : ℝ → A) (s : ℝ), U s = 1 → (∀ r, U r ∈ unitary A) →
      (∀ r, HasDerivAt U (generatorField
        (fun r => smearedEvolution W (∑ i, h i r) (∑ i, a i r)) r (U r)) r) →
      ∀ (X Y : Finset V), ∀ b ∈ P X, ∀ B ∈ P Y, ∀ t,
        ‖(star (U t) * b * U t) * B - B * (star (U t) * b * U t)‖ ≤ 2 * ‖b‖ * ‖B‖ *
          min 1 ((if Disjoint X Y then C * (exp (κ * |t - s|) - 1) else C * exp (κ * |t - s|)) *
            ∑ x ∈ X, ∑ y ∈ Y, exp (-(c * logDampedExponent (G.dist x y)))) := by
  obtain ⟨v, Cp, hv, hCp, hpiece⟩ := exists_norm_generatorPiece_le G R Q hM hW
  obtain ⟨c₁, C₁, hc₁, hC₁, hdecay⟩ := exists_pieceBound_le_exp hη hv hW hdec
  obtain ⟨c, Kp, hc, hKp, hpair⟩ := exists_sum_ball_pair_le G hc₁ (mul_nonneg hCp.le hC₁.le)
  obtain ⟨Cv, hCv, hconv⟩ := exists_sum_weight_mul_weight_le G.growth_nonneg G.card_le
    (le_refl (G.dim + 2)) hc.le G.dist_comm G.dist_triangle
  refine ⟨c, Cv⁻¹ + 1, 2 * Kp * Cv, hc, by positivity, by positivity, ?_⟩
  intro A _ P hP ι _ S anchor h a Λ hS hSΛ hanc hQ hmem hsa hnorm hamem hasa hanorm hhc hac
    U s hU1 hUu hU X Y b hb B hB t
  set E := ∑ x ∈ X, ∑ y ∈ Y, exp (-(c * logDampedExponent (G.dist x y))) with hE
  have htriv : ‖(star (U t) * b * U t) * B - B * (star (U t) * b * U t)‖ ≤ 2 * ‖b‖ * ‖B‖ := by
    refine (norm_commutator_le _ _).trans ?_
    gcongr
    exact norm_star_mul_mul_le (hUu t) b
  rw [mul_min_of_nonneg _ _ (by positivity), mul_one]
  refine le_min htriv ?_
  by_cases hXY : Disjoint X Y
  swap
  · obtain ⟨x, hx, hxY⟩ := not_disjoint_iff.1 hXY
    have h1 : exp (-(c * logDampedExponent (G.dist x x))) ≤ E :=
      (single_le_sum (f := fun y => exp (-(c * logDampedExponent (G.dist x y))))
        (fun _ _ => (exp_pos _).le) hxY).trans
        (single_le_sum (f := fun x => ∑ y ∈ Y, exp (-(c * logDampedExponent (G.dist x y))))
          (fun _ _ => sum_nonneg fun _ _ => (exp_pos _).le) hx)
    have h2 : 1 ≤ E := le_of_eq_of_le (by simp [G.dist_self, logDampedExponent]) h1
    rw [if_neg hXY]
    refine htriv.trans (le_mul_of_one_le_right (by positivity) ?_)
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (le_add_of_nonneg_left (by positivity)) (one_le_exp (by positivity))) h2
  obtain ⟨N, hN⟩ : ∃ N, ∀ x ∈ Λ, Λ ⊆ G.ball x N :=
    ⟨Λ.sup fun x => Λ.sup (G.dist x), fun x hx z hz => (G.mem_ball _ _ _).2
      ((le_sup (f := G.dist x) hz).trans (le_sup (f := fun x => Λ.sup (G.dist x)) hx))⟩
  have hHsa : ∀ r, IsSelfAdjoint (∑ i, h i r) := fun r => by
    simp [isSelfAdjoint_iff, star_sum, (hsa _ r).star_eq]
  have hHc : Continuous fun r => ∑ i, h i r := continuous_finsetSum _ fun i _ => hhc i
  set Φ : Λ × Fin (N + 1) → ℝ → A := fun i r =>
    generatorPiece G hP W Λ anchor (∑ j, h j r) (fun j => a j r) i.1 i.2 with hΦ
  have hgen : ∀ r, ∑ i, Φ i r = smearedEvolution W (∑ i, h i r) (∑ i, a i r) := fun r => by
    rw [← sum_generatorPiece G (hP := hP) hW (hHsa r) (a := fun j => a j r) hanc hN,
      Fintype.sum_prod_type, ← sum_coe_sort Λ]
    exact sum_congr rfl fun x _ => Fin.sum_univ_eq_sum_range
      (fun n => generatorPiece G hP W Λ anchor (∑ j, h j r) (fun j => a j r) x n) _
  have hΦc : ∀ i, Continuous (Φ i) := by
    rintro ⟨x, m⟩
    simp only [hΦ, generatorPiece]
    refine continuous_finsetSum _ fun j _ => ?_
    have hs := continuous_smearedEvolution hW hHc hHsa (hac j)
    generalize (m : ℕ) = k
    cases k with
    | zero => exact (hP.expect _).continuous.comp hs
    | succ n => exact ((hP.expect _).continuous.comp hs).sub ((hP.expect _).continuous.comp hs)
  refine (norm_commutator_evolution_le hP.commute (S := fun i => Λ ∩ G.ball i.1 i.2) (Φ := Φ)
    (fun i r => generatorPiece_mem G hW (hHsa r)
      (sum_mem fun j _ => hP.mono (hSΛ j) (hmem j r))
      (fun j => hP.mono (hSΛ j) (hamem j r)) _ _)
    (fun i r => isSelfAdjoint_generatorPiece G (hHsa r) (fun j => hasa j r) _ _) hΦc
    (b := fun i => Cp * C₁ * exp (-(c₁ * logDampedExponent ((i.2 : ℕ) : ℝ))))
    (fun i r => (hpiece hP S anchor (fun j => h j r) (fun j => a j r) Λ hS hQ (fun j => hmem j r)
      (fun j => hsa j r) (fun j => hnorm j r) (fun j => hamem j r) (fun j => hanorm j r) _ _).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hdecay _) hCp.le))
    hU1 hUu (fun r => by simpa only [hgen] using hU r)
    (F := flowWeight G c) (fun _ _ => by unfold flowWeight; positivity) hCv hconv hKp.le
    (fun x y => hpair Λ N x y) hXY hb hB t).trans ?_
  rw [if_pos hXY]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hgrow : 0 ≤ exp (2 * Kp * Cv * |t - s|) - 1 :=
    sub_nonneg.2 (one_le_exp (by positivity))
  refine mul_le_mul ?_ (sum_le_sum fun x _ => sum_le_sum fun y _ =>
    div_le_self (exp_pos _).le (one_le_pow₀ (by simp)))
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by unfold flowWeight; positivity)
    (by positivity)
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hgrow

end StandardForms.SpectralFlow
