/-
Products in the jet norms along a frame.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Compact.Embedding

/-!
# Products

From the second order on the jet norms are those of an algebra.  The first order of a product is
bounded by the first and a sublinear power of the second order of the factors, so by an
arbitrarily small multiple of the second order and a constant.

* `FarTopology.InstantonClosed.exists_jetNorm_bilin_le`: the algebra.
* `FarTopology.InstantonClosed.exists_jetNorm_one_bilin_le`: the first order of a product.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal
open Set Filter MeasureTheory Manifold Module

noncomputable section

namespace FarTopology.InstantonClosed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [CompactSpace M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V']
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

omit [BoundarylessManifold I M] in
/-- A product is square integrable by the supremum of the first factor. -/
theorem meanNorm_bilin_le_sup (he : IsLocalFrameOn I E ∞ e univ) (β : V →L[ℝ] V' →L[ℝ] W)
    {f : M → V} {g : M → V'} (hg : Continuous g) {B : ℝ} (hB : ∀ x, ‖f x‖ ≤ B) (hB0 : 0 ≤ B) :
    meanNorm e (fun x => β (f x) (g x)) ≤ ‖β‖ * B * meanNorm e g := by
  refine meanNorm_le_mul he hg (by positivity) fun x => ?_
  exact (β.le_opNorm₂ _ _).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hB x) (norm_nonneg β)) (norm_nonneg _))

omit [BoundarylessManifold I M] in
/-- A product is square integrable by the norms of `L⁴`. -/
theorem meanNorm_bilin_le_four (he : IsLocalFrameOn I E ∞ e univ) (β : V →L[ℝ] V' →L[ℝ] W)
    {f : M → V} {g : M → V'} (hf : Continuous f) (hg : Continuous g) :
    meanNorm e (fun x => β (f x) (g x)) ≤ ‖β‖ * (l4Norm e f * l4Norm e g) := by
  have := isLocallyFiniteMeasure_frameVolume he
  have h4 := (hf.memLp_of_hasCompactSupport (p := 4) (μ := frameVolume e)
    (HasCompactSupport.of_compactSpace _)).eLpNorm_ne_top
  have h4' := (hg.memLp_of_hasCompactSupport (p := 4) (μ := frameVolume e)
    (HasCompactSupport.of_compactSpace _)).eLpNorm_ne_top
  have h := SobolevEmbedding.eLpNorm_bilin_coeff_le (ν := frameVolume e) (B := fun _ => β)
    (C := ‖β‖) (fun _ => le_rfl) (memLp_two_of_continuous he hf).1 (memLp_two_of_continuous he hg).1
  have h' := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top h4) h4') h
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal,
    Real.coe_toNNReal _ (norm_nonneg β), mul_assoc] at h'
  exact h'

omit [BoundarylessManifold I M] [CompactSpace M] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M] [FiniteDimensional ℝ E] [Fintype ι] [IsManifold I ∞ M] in
/-- The rule of Leibniz. -/
theorem frameDeriv_bilin' (β : V →L[ℝ] V' →L[ℝ] W) {f : M → V} {g : M → V'}
    (hf : ContMDiff I 𝓘(ℝ, V) ∞ f) (hg : ContMDiff I 𝓘(ℝ, V') ∞ g) (i : ι) :
    frameDeriv e i (fun x => β (f x) (g x)) =
      (fun x => β (frameDeriv e i f x) (g x)) + fun x => β (f x) (frameDeriv e i g x) :=
  funext fun _ => frameDeriv_fun_bilin e i β (hf.mdifferentiableAt (by simp))
    (hg.mdifferentiableAt (by simp))

variable [T2Space M] [FiniteDimensional ℝ V] [FiniteDimensional ℝ V']

omit [BoundarylessManifold I M] [T2Space M] [FiniteDimensional ℝ V] [FiniteDimensional ℝ V'] in
/-- The first order of a product, by the norms of `L⁴`. -/
theorem jetNorm_one_bilin_le (he : IsLocalFrameOn I E ∞ e univ) (β : V →L[ℝ] V' →L[ℝ] W)
    {f : M → V} {g : M → V'} (hf : ContMDiff I 𝓘(ℝ, V) ∞ f) (hg : ContMDiff I 𝓘(ℝ, V') ∞ g) :
    jetNorm e 1 (fun x => β (f x) (g x)) ≤ ‖β‖ * (l4Norm e f * l4Norm e g +
      ∑ i, (l4Norm e (frameDeriv e i f) * l4Norm e g +
        l4Norm e f * l4Norm e (frameDeriv e i g))) := by
  rw [mul_add, Finset.mul_sum]
  refine add_le_add (meanNorm_bilin_le_four he β hf.continuous hg.continuous)
    (Finset.sum_le_sum fun i _ => ?_)
  rw [show jetNorm e 0 (frameDeriv e i fun x => β (f x) (g x)) =
    meanNorm e (frameDeriv e i fun x => β (f x) (g x)) from rfl, frameDeriv_bilin' β hf hg, mul_add]
  have hi := (contMDiff_frameDeriv' he i hf).continuous
  have hi' := (contMDiff_frameDeriv' he i hg).continuous
  exact (meanNorm_add_le he ((β.continuous.comp hi).clm_apply hg.continuous)
    ((β.continuous.comp hf.continuous).clm_apply hi')).trans
      (add_le_add (meanNorm_bilin_le_four he β hi hg.continuous)
        (meanNorm_bilin_le_four he β hf.continuous hi'))

/-- **The first order of a product** is an arbitrarily small multiple of the second order of the
factors and a constant, as long as their first order is bounded. -/
theorem exists_jetNorm_one_bilin_le (he : IsLocalFrameOn I E ∞ e univ) (hE : finrank ℝ E = 3)
    (β : V →L[ℝ] V' →L[ℝ] W) (R : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    ∃ C : ℝ, ∀ f : M → V, ContMDiff I 𝓘(ℝ, V) ∞ f → ∀ g : M → V', ContMDiff I 𝓘(ℝ, V') ∞ g →
      jetNorm e 1 f ≤ R → jetNorm e 1 g ≤ R →
      jetNorm e 1 (fun x => β (f x) (g x)) ≤ τ * (jetNorm e 2 f + jetNorm e 2 g) + C := by
  obtain ⟨C, hC0, hC⟩ := exists_l4Norm_le (V := V) he hE
  obtain ⟨C', hC0', hC'⟩ := exists_l4Norm_le (V := V') he hE
  obtain ⟨D, hD0, hD⟩ := exists_l4Norm_deriv_le (V := V) he hE
  obtain ⟨D', hD0', hD'⟩ := exists_l4Norm_deriv_le (V := V') he hE
  set K : ℝ := ‖β‖ * Fintype.card ι * (D * C' + C * D') * |R| + 1
  have hK : 0 < K := by positivity
  set τ' : ℝ := τ / K
  have hτ' : 0 < τ' := div_pos hτ hK
  refine ⟨‖β‖ * (C * C' * |R| ^ 2) + K * (2 * |R| / τ' ^ 3), fun f hf g hg hfR hgR => ?_⟩
  have hf1 : jetNorm e 1 f ≤ |R| := hfR.trans (le_abs_self R)
  have hg1 : jetNorm e 1 g ≤ |R| := hgR.trans (le_abs_self R)
  have young : ∀ {a b : ℝ}, 0 ≤ a → a ≤ |R| → 0 ≤ b →
      a ^ (1 / 4 : ℝ) * b ^ (3 / 4 : ℝ) ≤ |R| / τ' ^ 3 + τ' * b := by
    intro a b ha haR hb
    have h := Real.geom_mean_le_arith_mean2_weighted (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by norm_num : (0 : ℝ) ≤ 3 / 4) (show 0 ≤ a / τ' ^ 3 by positivity)
      (mul_nonneg hτ'.le hb) (by norm_num)
    have h1 : (a / τ' ^ 3) ^ (1 / 4 : ℝ) * (τ' * b) ^ (3 / 4 : ℝ) =
        a ^ (1 / 4 : ℝ) * b ^ (3 / 4 : ℝ) := by
      rw [Real.div_rpow ha (by positivity), Real.mul_rpow hτ'.le hb, ← Real.rpow_natCast τ' 3,
        ← Real.rpow_mul hτ'.le]
      have := (Real.rpow_pos_of_pos hτ' (3 / 4 : ℝ)).ne'
      norm_num
      field_simp
    rw [h1] at h
    refine h.trans ?_
    have h2 : a / τ' ^ 3 ≤ |R| / τ' ^ 3 := by gcongr
    have h3 : 0 ≤ a / τ' ^ 3 := by positivity
    nlinarith [mul_nonneg hτ'.le hb]
  have a1 := (hC f hf).1.trans (mul_le_mul_of_nonneg_left hf1 hC0)
  have b1 := (hC' g hg).1.trans (mul_le_mul_of_nonneg_left hg1 hC0')
  have a2 := fun i => (hD f hf i).trans
    (mul_le_mul_of_nonneg_left (young (jetNorm_nonneg 1 f) hf1 (jetNorm_nonneg 2 f)) hD0)
  have b2 := fun i => (hD' g hg i).trans
    (mul_le_mul_of_nonneg_left (young (jetNorm_nonneg 1 g) hg1 (jetNorm_nonneg 2 g)) hD0')
  refine (jetNorm_one_bilin_le he β hf hg).trans ?_
  set X := |R| / τ' ^ 3 + τ' * jetNorm e 2 f
  set Y := |R| / τ' ^ 3 + τ' * jetNorm e 2 g
  have hX : 0 ≤ X := add_nonneg (by positivity) (mul_nonneg hτ'.le (jetNorm_nonneg 2 f))
  have hY : 0 ≤ Y := add_nonneg (by positivity) (mul_nonneg hτ'.le (jetNorm_nonneg 2 g))
  calc ‖β‖ * (l4Norm e f * l4Norm e g + ∑ i, (l4Norm e (frameDeriv e i f) * l4Norm e g +
        l4Norm e f * l4Norm e (frameDeriv e i g)))
      ≤ ‖β‖ * (C * |R| * (C' * |R|) + ∑ _i : ι, (D * X * (C' * |R|) + C * |R| * (D' * Y))) := by
        refine mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul a1 b1 (l4Norm_nonneg _) (by positivity))
          (Finset.sum_le_sum fun i _ => add_le_add
            (mul_le_mul (a2 i) b1 (l4Norm_nonneg _) (by positivity))
            (mul_le_mul a1 (b2 i) (l4Norm_nonneg _) (by positivity)))) (norm_nonneg β)
    _ ≤ ‖β‖ * (C * C' * |R| ^ 2) + K * (X + Y) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [mul_add]
        refine add_le_add (le_of_eq (by ring)) ?_
        have h1 : 0 ≤ ‖β‖ * Fintype.card ι * |R| := by positivity
        nlinarith [mul_nonneg (mul_nonneg h1 (mul_nonneg hD0 hC0')) hY,
          mul_nonneg (mul_nonneg h1 (mul_nonneg hC0 hD0')) hX]
    _ = _ := by
        simp only [X, Y]
        have : K * τ' = τ := mul_div_cancel₀ τ hK.ne'
        rw [← this]
        ring

/-- **From the second order on the norms are those of an algebra.** -/
theorem exists_jetNorm_bilin_le [ConnectedSpace M] (he : IsLocalFrameOn I E ∞ e univ)
    (hE : finrank ℝ E = 3) (β : V →L[ℝ] V' →L[ℝ] W) :
    ∀ k : ℕ, 2 ≤ k → ∃ C : ℝ, 0 ≤ C ∧ ∀ f : M → V, ContMDiff I 𝓘(ℝ, V) ∞ f →
      ∀ g : M → V', ContMDiff I 𝓘(ℝ, V') ∞ g →
        jetNorm e k (fun x => β (f x) (g x)) ≤ C * (jetNorm e k f * jetNorm e k g)
  | 0, h => absurd h (by omega)
  | 1, h => absurd h (by omega)
  | 2, _ => by
    obtain ⟨S, hS0, hS⟩ := exists_norm_le_jetNorm (V := V) he hE
    obtain ⟨S', hS0', hS'⟩ := exists_norm_le_jetNorm (V := V') he hE
    obtain ⟨F, hF0, hF⟩ := exists_l4Norm_le (V := V) he hE
    obtain ⟨F', hF0', hF'⟩ := exists_l4Norm_le (V := V') he hE
    set A := S + S' + F * F' with hA
    have hA0 : 0 ≤ A := by positivity
    set n : ℝ := (Fintype.card ι : ℝ) with hn
    refine ⟨‖β‖ * A * (1 + 2 * n + 4 * n ^ 2), by positivity, fun f hf g hg => ?_⟩
    set P := jetNorm e 2 f * jetNorm e 2 g
    have hP : 0 ≤ P := mul_nonneg (jetNorm_nonneg 2 f) (jetNorm_nonneg 2 g)
    set Q := ‖β‖ * A * P
    have hQ : 0 ≤ Q := by positivity
    -- the three products of square mean
    have hsupl : ∀ u : M → V', Continuous u → meanNorm e u ≤ jetNorm e 2 g →
        meanNorm e (fun x => β (f x) (u x)) ≤ Q := fun u hu hle => by
      refine (meanNorm_bilin_le_sup he β hu (hS f hf)
        (mul_nonneg hS0 (jetNorm_nonneg 2 f))).trans ?_
      refine le_trans (mul_le_mul_of_nonneg_left hle (by
        have := jetNorm_nonneg (e := e) 2 f; positivity)) ?_
      simp only [Q, P]
      nlinarith [mul_nonneg (norm_nonneg β) hP, mul_nonneg hF0 hF0']
    have hsupr : ∀ u : M → V, Continuous u → meanNorm e u ≤ jetNorm e 2 f →
        meanNorm e (fun x => β (u x) (g x)) ≤ Q := fun u hu hle => by
      refine (meanNorm_bilin_le_sup he β.flip hu (hS' g hg)
        (mul_nonneg hS0' (jetNorm_nonneg 2 g))).trans ?_
      rw [ContinuousLinearMap.opNorm_flip]
      refine le_trans (mul_le_mul_of_nonneg_left hle (by
        have := jetNorm_nonneg (e := e) 2 g; positivity)) ?_
      simp only [Q, P]
      nlinarith [mul_nonneg (norm_nonneg β) hP, mul_nonneg hF0 hF0']
    have hmid : ∀ i j, meanNorm e (fun x => β (frameDeriv e i f x) (frameDeriv e j g x)) ≤ Q := by
      intro i j
      have hfi := contMDiff_frameDeriv' he i hf
      have hgj := contMDiff_frameDeriv' he j hg
      refine (meanNorm_bilin_le_four he β hfi.continuous hgj.continuous).trans ?_
      have h := mul_le_mul ((hF _ hfi).1.trans (mul_le_mul_of_nonneg_left (jetNorm_frameDeriv_le 1 f i) hF0))
        ((hF' _ hgj).1.trans (mul_le_mul_of_nonneg_left (jetNorm_frameDeriv_le 1 g j) hF0'))
        (l4Norm_nonneg _) (mul_nonneg hF0 (jetNorm_nonneg 2 f))
      refine (mul_le_mul_of_nonneg_left h (norm_nonneg β)).trans ?_
      simp only [Q, P]
      nlinarith [mul_nonneg (norm_nonneg β) hP]
    have hd1 : ∀ i, meanNorm e (frameDeriv e i g) ≤ jetNorm e 2 g := fun i =>
      (jetNorm_frameDeriv_le 0 g i).trans (jetNorm_mono one_le_two g)
    have hd1' : ∀ i, meanNorm e (frameDeriv e i f) ≤ jetNorm e 2 f := fun i =>
      (jetNorm_frameDeriv_le 0 f i).trans (jetNorm_mono one_le_two f)
    have hd2 : ∀ i j, meanNorm e (frameDeriv e j (frameDeriv e i g)) ≤ jetNorm e 2 g := fun i j =>
      (jetNorm_frameDeriv_le 0 _ j).trans (jetNorm_frameDeriv_le 1 g i)
    have hd2' : ∀ i j, meanNorm e (frameDeriv e j (frameDeriv e i f)) ≤ jetNorm e 2 f := fun i j =>
      (jetNorm_frameDeriv_le 0 _ j).trans (jetNorm_frameDeriv_le 1 f i)
    have htwo : ∀ i, jetNorm e 1 (frameDeriv e i fun x => β (f x) (g x)) ≤ 2 * Q + n * (4 * Q) := by
      intro i
      have hfi := contMDiff_frameDeriv' he i hf
      have hgi := contMDiff_frameDeriv' he i hg
      rw [frameDeriv_bilin' β hf hg]
      refine (jetNorm_add_le he 1 (Manifold.contMDiff_bilin β hfi hg) (Manifold.contMDiff_bilin β hf hgi)).trans ?_
      have h1 : jetNorm e 1 (fun x => β (frameDeriv e i f x) (g x)) ≤ Q + n * (2 * Q) := by
        refine add_le_add (hsupr _ hfi.continuous (hd1' i)) ?_
        refine (Finset.sum_le_sum (g := fun _ => 2 * Q) fun j _ => ?_).trans_eq (by simp [n])
        rw [show jetNorm e 0 (frameDeriv e j fun x => β (frameDeriv e i f x) (g x)) =
          meanNorm e (frameDeriv e j fun x => β (frameDeriv e i f x) (g x)) from rfl,
          frameDeriv_bilin' β hfi hg]
        refine (meanNorm_add_le he (Manifold.contMDiff_bilin β (contMDiff_frameDeriv' he j hfi) hg).continuous
          (Manifold.contMDiff_bilin β hfi (contMDiff_frameDeriv' he j hg)).continuous).trans ?_
        linarith [hsupr _ (contMDiff_frameDeriv' he j hfi).continuous (hd2' i j), hmid i j]
      have h2 : jetNorm e 1 (fun x => β (f x) (frameDeriv e i g x)) ≤ Q + n * (2 * Q) := by
        refine add_le_add (hsupl _ hgi.continuous (hd1 i)) ?_
        refine (Finset.sum_le_sum (g := fun _ => 2 * Q) fun j _ => ?_).trans_eq (by simp [n])
        rw [show jetNorm e 0 (frameDeriv e j fun x => β (f x) (frameDeriv e i g x)) =
          meanNorm e (frameDeriv e j fun x => β (f x) (frameDeriv e i g x)) from rfl,
          frameDeriv_bilin' β hf hgi]
        refine (meanNorm_add_le he (Manifold.contMDiff_bilin β (contMDiff_frameDeriv' he j hf) hgi).continuous
          (Manifold.contMDiff_bilin β hf (contMDiff_frameDeriv' he j hgi)).continuous).trans ?_
        linarith [hsupl _ (contMDiff_frameDeriv' he j hgi).continuous (hd2 i j), hmid j i]
      linarith
    refine (add_le_add (hsupl g hg.continuous (jetNorm_mono (Nat.zero_le 2) g))
      (Finset.sum_le_sum fun i _ => htwo i)).trans_eq ?_
    simp [n, Q]
    ring
  | k + 3, _ => by
    obtain ⟨C, hC0, hC⟩ := exists_jetNorm_bilin_le he hE β (k + 2) (by omega)
    refine ⟨C + Fintype.card ι * (2 * C), by positivity, fun f hf g hg => ?_⟩
    set P := jetNorm e (k + 3) f * jetNorm e (k + 3) g
    have h0 : jetNorm e (k + 2) (fun x => β (f x) (g x)) ≤ C * P :=
      (hC f hf g hg).trans (mul_le_mul_of_nonneg_left (mul_le_mul (jetNorm_mono (Nat.le_succ _) f)
        (jetNorm_mono (Nat.le_succ _) g) (jetNorm_nonneg _ _) (jetNorm_nonneg _ _)) hC0)
    have h1 : ∀ i, jetNorm e (k + 2) (frameDeriv e i fun x => β (f x) (g x)) ≤ 2 * C * P := by
      intro i
      have hfi := contMDiff_frameDeriv' he i hf
      have hgi := contMDiff_frameDeriv' he i hg
      rw [frameDeriv_bilin' β hf hg]
      refine (jetNorm_add_le he _ (Manifold.contMDiff_bilin β hfi hg) (Manifold.contMDiff_bilin β hf hgi)).trans ?_
      have h2 := (hC _ hfi g hg).trans (mul_le_mul_of_nonneg_left (mul_le_mul
        (jetNorm_frameDeriv_le _ f i) (jetNorm_mono (Nat.le_succ _) g) (jetNorm_nonneg _ _)
        (jetNorm_nonneg _ _)) hC0)
      have h3 := (hC f hf _ hgi).trans (mul_le_mul_of_nonneg_left (mul_le_mul
        (jetNorm_mono (Nat.le_succ _) f) (jetNorm_frameDeriv_le _ g i) (jetNorm_nonneg _ _)
        (jetNorm_nonneg _ _)) hC0)
      linarith
    refine (add_le_add ((meanNorm_le_jetNorm (k + 2) _).trans h0)
      (Finset.sum_le_sum fun i _ => h1 i)).trans_eq ?_
    simp
    ring

end FarTopology.InstantonClosed

end
