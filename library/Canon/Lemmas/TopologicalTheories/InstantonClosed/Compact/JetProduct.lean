/-
Sublinear products, absorption and quotients in the jet norms along a frame.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Compact.Algebra

/-!
# Products that can be absorbed

In every order `k ≥ 1` a product is bounded by the order `k` of the first factor and the order `k`
and a sublinear power of the order `k + 1` of the second, so a term of that kind in an elliptic
estimate can be absorbed.  Division by a function that is bounded below costs one order of that
function and is linear in the product.

* `FarTopology.InstantonClosed.exists_jetNorm_bilin_le_interp`: the product.
* `FarTopology.InstantonClosed.le_of_le_add_mul_rpow`: absorption.
* `FarTopology.InstantonClosed.exists_jetNorm_le_smul`: division.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal
open Set Filter MeasureTheory Manifold Module

noncomputable section

namespace FarTopology.InstantonClosed

/-- The interpolated order lies below the higher order. -/
theorem rpow_mul_rpow_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    x ^ (1 / 4 : ℝ) * y ^ (3 / 4 : ℝ) ≤ y := by
  refine (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hx hxy (by norm_num))
    (Real.rpow_nonneg (hx.trans hxy) _)).trans_eq ?_
  rw [← Real.rpow_add_of_nonneg (hx.trans hxy) (by norm_num) (by norm_num)]
  norm_num

/-- A sublinear term is absorbed. -/
theorem le_of_le_add_mul_rpow {X a b : ℝ} (hX : 0 ≤ X) (hb : 0 ≤ b)
    (h : X ≤ a + b * X ^ (3 / 4 : ℝ)) : X ≤ 4 * a + b ^ 4 := by
  have hg := Real.geom_mean_le_arith_mean2_weighted (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (by norm_num : (0 : ℝ) ≤ 3 / 4) (pow_nonneg hb 4) hX (by norm_num)
  rw [← Real.rpow_natCast b 4, ← Real.rpow_mul hb] at hg
  norm_num at hg
  linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [CompactSpace M] [T2Space M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V']
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A product in square mean, by one order of the first factor and an interpolated order of the
second. -/
theorem exists_meanNorm_bilin_le_interp (he : IsLocalFrameOn I E ∞ e univ) (hE : finrank ℝ E = 3)
    (β : V →L[ℝ] V' →L[ℝ] W) : ∃ C : ℝ, 0 ≤ C ∧ ∀ f : M → V, ContMDiff I 𝓘(ℝ, V) ∞ f →
      ∀ g : M → V', ContMDiff I 𝓘(ℝ, V') ∞ g → meanNorm e (fun x => β (f x) (g x)) ≤
        C * (jetNorm e 1 f * (meanNorm e g ^ (1 / 4 : ℝ) * jetNorm e 1 g ^ (3 / 4 : ℝ))) := by
  obtain ⟨C, hC0, hC⟩ := exists_l4Norm_le (V := V) he hE
  obtain ⟨C', hC0', hC'⟩ := exists_l4Norm_le (V := V') he hE
  refine ⟨‖β‖ * (C * C'), by positivity, fun f hf g hg => ?_⟩
  refine (meanNorm_bilin_le_four he β hf.continuous hg.continuous).trans ?_
  rw [mul_assoc, mul_mul_mul_comm C C']
  exact mul_le_mul_of_nonneg_left (mul_le_mul (hC f hf).1 (hC' g hg).2 (l4Norm_nonneg _)
    (mul_nonneg hC0 (jetNorm_nonneg _ _))) (norm_nonneg β)

/-- **A product in every order from the first on**, with a sublinear power of the next order of
the second factor. -/
theorem exists_jetNorm_bilin_le_interp [ConnectedSpace M] (he : IsLocalFrameOn I E ∞ e univ)
    (hE : finrank ℝ E = 3) (β : V →L[ℝ] V' →L[ℝ] W) {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : M → V, ContMDiff I 𝓘(ℝ, V) ∞ f →
      ∀ g : M → V', ContMDiff I 𝓘(ℝ, V') ∞ g → jetNorm e k (fun x => β (f x) (g x)) ≤
        C * (jetNorm e k f * (jetNorm e k g +
          jetNorm e k g ^ (1 / 4 : ℝ) * jetNorm e (k + 1) g ^ (3 / 4 : ℝ))) := by
  have hnn : ∀ (k : ℕ) (g : M → V'),
      0 ≤ jetNorm e k g ^ (1 / 4 : ℝ) * jetNorm e (k + 1) g ^ (3 / 4 : ℝ) := fun k g =>
    mul_nonneg (Real.rpow_nonneg (jetNorm_nonneg _ _) _) (Real.rpow_nonneg (jetNorm_nonneg _ _) _)
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  swap
  · obtain ⟨C, hC0, hC⟩ := exists_jetNorm_bilin_le he hE β k hk2
    exact ⟨C, hC0, fun f hf g hg => (hC f hf g hg).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hnn k g)) (jetNorm_nonneg _ _)) hC0)⟩
  obtain rfl : k = 1 := by omega
  obtain ⟨S, hS0, hS⟩ := exists_l4Norm_le (V := V) he hE
  obtain ⟨S', hS0', hS'⟩ := exists_l4Norm_le (V := V') he hE
  obtain ⟨D', hD0', hD'⟩ := exists_l4Norm_deriv_le (V := V') he hE
  obtain ⟨N, hN0, hN⟩ := exists_norm_le_four (V := V') he hE
  set n : ℝ := (Fintype.card ι : ℝ)
  refine ⟨‖β‖ * (S * S' + n * (N * (1 + n * D') + S * D')), by positivity,
    fun f hf g hg => ?_⟩
  set F := jetNorm e 1 f with hFdef
  set G := jetNorm e 1 g with hGdef
  set P := jetNorm e 1 g ^ (1 / 4 : ℝ) * jetNorm e 2 g ^ (3 / 4 : ℝ) with hPdef
  have hF : 0 ≤ F := jetNorm_nonneg _ _
  have hG : 0 ≤ G := jetNorm_nonneg _ _
  have hP : 0 ≤ P := hnn 1 g
  have hd : ∀ i, l4Norm e (frameDeriv e i g) ≤ D' * P := fun i => hD' g hg i
  have hsup : ∀ x, ‖g x‖ ≤ N * (1 + n * D') * (G + P) := fun x => by
    refine (hN g hg x).trans ((mul_le_mul_of_nonneg_left (add_le_add (meanNorm_le_jetNorm 1 g)
      ((Finset.sum_le_sum fun i _ => hd i).trans_eq
        (by simp [n] : ∑ _i : ι, D' * P = n * (D' * P)))) hN0).trans ?_)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hN0
    have hn : 0 ≤ n := Nat.cast_nonneg _
    nlinarith [mul_nonneg (mul_nonneg hn hD0') hG]
  have hlg : l4Norm e g ≤ S' * (G + P) :=
    (hS' g hg).1.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hP) hS0')
  change meanNorm e _ + ∑ i, meanNorm e (frameDeriv e i _) ≤ _
  refine (add_le_add ((meanNorm_bilin_le_four he β hf.continuous hg.continuous).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul (hS f hf).1 hlg (l4Norm_nonneg _)
      (mul_nonneg hS0 hF)) (norm_nonneg β))) (Finset.sum_le_sum (g := fun _ => ‖β‖ *
        ((N * (1 + n * D') + S * D') * (F * (G + P)))) fun i _ => ?_)).trans_eq (by simp [n]; ring)
  have hi := contMDiff_frameDeriv' he i hf
  have hi' := contMDiff_frameDeriv' he i hg
  rw [frameDeriv_bilin' β hf hg]
  refine (meanNorm_add_le he ((β.continuous.comp hi.continuous).clm_apply hg.continuous)
    ((β.continuous.comp hf.continuous).clm_apply hi'.continuous)).trans ?_
  rw [add_mul, mul_add]
  refine add_le_add ?_ ?_
  · refine (meanNorm_bilin_le_sup he β.flip hi.continuous hsup (by positivity)).trans ?_
    rw [ContinuousLinearMap.opNorm_flip, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg β)
    rw [mul_comm F, ← mul_assoc (N * (1 + n * D'))]
    exact mul_le_mul_of_nonneg_left (jetNorm_frameDeriv_le 0 f i) (by positivity)
  · refine (meanNorm_bilin_le_four he β hf.continuous hi'.continuous).trans
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg β))
    refine (mul_le_mul (hS f hf).1 (hd i) (l4Norm_nonneg _) (mul_nonneg hS0 hF)).trans ?_
    rw [mul_mul_mul_comm]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hG) hF)
      (by positivity)

/-- A product is bounded by the next order of the second factor. -/
theorem exists_jetNorm_bilin_le_succ [ConnectedSpace M] (he : IsLocalFrameOn I E ∞ e univ)
    (hE : finrank ℝ E = 3) (β : V →L[ℝ] V' →L[ℝ] W) {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : M → V, ContMDiff I 𝓘(ℝ, V) ∞ f →
      ∀ g : M → V', ContMDiff I 𝓘(ℝ, V') ∞ g →
        jetNorm e k (fun x => β (f x) (g x)) ≤ C * (jetNorm e k f * jetNorm e (k + 1) g) := by
  obtain ⟨C, hC0, hC⟩ := exists_jetNorm_bilin_le_interp he hE β hk
  refine ⟨2 * C, by positivity, fun f hf g hg => (hC f hf g hg).trans ?_⟩
  rw [mul_comm 2 C, mul_assoc, mul_left_comm 2]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (jetNorm_nonneg _ _)) hC0
  rw [two_mul]
  exact add_le_add (jetNorm_mono k.le_succ g)
    (rpow_mul_rpow_le (jetNorm_nonneg _ _) (jetNorm_mono k.le_succ g))

/-- **Division** by a function that is at least one half. -/
theorem exists_jetNorm_le_smul [ConnectedSpace M] (he : IsLocalFrameOn I E ∞ e univ)
    (hE : finrank ℝ E = 3) : ∀ (k : ℕ) (R : ℝ), ∃ c : ℝ, 0 ≤ c ∧
      ∀ ρ : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ → (∀ x, 1 / 2 ≤ ρ x) → jetNorm e (k + 1) ρ ≤ R →
        ∀ f : M → V, ContMDiff I 𝓘(ℝ, V) ∞ f →
          jetNorm e k f ≤ c * jetNorm e k (fun x => ρ x • f x)
  | 0, _ => ⟨2, zero_le_two, fun ρ hρ hlow _ f hf =>
      meanNorm_le_mul he (hρ.continuous.smul hf.continuous) zero_le_two fun x => by
        rw [Pi.smul_apply', norm_smul, Real.norm_of_nonneg (by linarith [hlow x])]
        nlinarith [hlow x, norm_nonneg (f x)]⟩
  | k + 1, R => by
    obtain ⟨c, hc0, hc⟩ := exists_jetNorm_le_smul he hE k R
    set β : ℝ →L[ℝ] V →L[ℝ] V := ContinuousLinearMap.lsmul ℝ ℝ
    -- the product with the derivative of the divisor
    have hprod : ∃ Q : ℝ, 0 ≤ Q ∧ ∀ ρ : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ → (∀ x, 1 / 2 ≤ ρ x) →
        jetNorm e (k + 2) ρ ≤ R → ∀ f : M → V, ContMDiff I 𝓘(ℝ, V) ∞ f → ∀ i,
          jetNorm e k (fun x => frameDeriv e i ρ x • f x) ≤
            Q * jetNorm e (k + 1) (fun x => ρ x • f x) := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · obtain ⟨S, hS0, hS⟩ := exists_l4Norm_le (V := ℝ) he hE
        obtain ⟨S', hS0', hS'⟩ := exists_l4Norm_le (V := V) he hE
        refine ⟨‖β‖ * (S * |R| * (2 * S')), by positivity, fun ρ hρ hlow hR f hf i => ?_⟩
        have hi := contMDiff_frameDeriv' he i hρ
        refine (meanNorm_bilin_le_four he β hi.continuous hf.continuous).trans ?_
        rw [mul_assoc ‖β‖, mul_assoc (S * |R|)]
        refine mul_le_mul_of_nonneg_left (mul_le_mul ((hS _ hi).1.trans
          (mul_le_mul_of_nonneg_left ?_ hS0)) ?_ (l4Norm_nonneg _) (by positivity)) (norm_nonneg β)
        · exact ((jetNorm_frameDeriv_le 1 ρ i).trans hR).trans (le_abs_self R)
        have hs := hS' _ (hρ.smul hf)
        have h2 : l4Norm e f ≤ 2 * l4Norm e (fun x => ρ x • f x) := by
          have := isLocallyFiniteMeasure_frameVolume he
          have hm : MemLp (fun x => ρ x • f x) 4 (frameVolume e) :=
            (hρ.continuous.smul hf.continuous).memLp_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
          refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm.eLpNorm_ne_top)
            (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := 2) (g := fun x => ρ x • f x)
              (ae_of_all _ fun x => ?_) 4)).trans_eq ?_
          · rw [norm_smul, Real.norm_of_nonneg (by linarith [hlow x])]
            nlinarith [hlow x, norm_nonneg (f x)]
          · rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal zero_le_two]
            rfl
        refine h2.trans ?_
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hs.1 zero_le_two
      · obtain ⟨C, hC0, hC⟩ := exists_jetNorm_bilin_le_succ he hE β.flip hk
        refine ⟨C * c * |R|, by positivity, fun ρ hρ hlow hR f hf i => ?_⟩
        refine (hC f hf _ (contMDiff_frameDeriv' he i hρ)).trans ?_
        rw [mul_assoc C, mul_assoc C]
        refine mul_le_mul_of_nonneg_left ?_ hC0
        refine (mul_le_mul (hc ρ hρ hlow ((jetNorm_mono (Nat.le_succ _) ρ).trans hR) f hf)
          ((jetNorm_frameDeriv_le (k + 1) ρ i).trans (hR.trans (le_abs_self R)))
          (jetNorm_nonneg _ _) (mul_nonneg hc0 (jetNorm_nonneg _ _))).trans ?_
        rw [mul_right_comm]
        exact mul_le_mul_of_nonneg_left (jetNorm_mono k.le_succ _) (by positivity)
    obtain ⟨Q, hQ0, hQ⟩ := hprod
    refine ⟨2 + ∑ _i : ι, c * (1 + Q), by positivity, fun ρ hρ hlow hR f hf => ?_⟩
    set Y := jetNorm e (k + 1) (fun x => ρ x • f x) with hY
    rw [add_mul, Finset.sum_mul]
    change meanNorm e f + ∑ i, jetNorm e k (frameDeriv e i f) ≤ _
    refine add_le_add ?_ (Finset.sum_le_sum fun i _ => ?_)
    · refine le_trans (meanNorm_le_mul he (hρ.continuous.smul hf.continuous) zero_le_two fun x => ?_)
        (mul_le_mul_of_nonneg_left (meanNorm_le_jetNorm _ _) zero_le_two)
      rw [Pi.smul_apply', norm_smul, Real.norm_of_nonneg (by linarith [hlow x])]
      nlinarith [hlow x, norm_nonneg (f x)]
    · have hi := contMDiff_frameDeriv' he i hf
      refine (hc ρ hρ hlow ((jetNorm_mono (Nat.le_succ _) ρ).trans hR) _ hi).trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hc0
      have he' : (fun x => ρ x • frameDeriv e i f x) =
          frameDeriv e i (fun x => ρ x • f x) - fun x => frameDeriv e i ρ x • f x := by
        rw [show frameDeriv e i (fun x => ρ x • f x) = _ from frameDeriv_bilin' β hρ hf i]
        funext x
        simp [β]
      rw [he']
      refine (jetNorm_sub_le he k (contMDiff_frameDeriv' he i (hρ.smul hf))
        ((contMDiff_frameDeriv' he i hρ).smul hf)).trans ?_
      rw [add_mul, one_mul]
      exact add_le_add (jetNorm_frameDeriv_le k _ i) (hQ ρ hρ hlow hR f hf i)

end FarTopology.InstantonClosed

end
