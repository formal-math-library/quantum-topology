/-
Columns which the exchange of two copies of a manifold carries to each other.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.LinearColumns
import Canon.Lemmas.SeibergWitten.VortexSurface.DeformedMultiples
import Canon.Lemmas.SeibergWitten.VortexSurface.PartnerCopies
import Canon.Lemmas.SeibergWitten.VortexSurface.WideEquations

/-!
# Columns which belong together for an exchange

At a holomorphic curve and its partner two copies of a manifold are exchanged in the cores, and off
the cores the fields are turned. We consider two fields over the first copy which are nearly zero in
the cores, and of which the second one is nearly the first one turned. The exchange carries one of
them to the other one, up to a small error.

## Main result

* `SeibergWitten.VortexSurface.WideCurve.HasPartner.eventually_areLinearColumns`
-/

open Filter FloerAnalysis Manifold MeasureTheory FurtherProofs.InstantonKnot
open FurtherProofs.MonopoleKnot Set
open scoped ContDiff Matrix Quaternion RealInnerProductSpace Topology
open private norm_add_eq_pathMean from Canon.Lemmas.SeibergWitten.VortexSurface.WideEquations

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface

/-- Functions on disjoint parts have a common continuation. -/
private theorem exists_eq_of_disjoint {ι X Y W : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [Zero W] {H : ι → OpenPartialHomeomorph X Y}
    (hd : Pairwise fun i j => Disjoint (H i).target (H j).target) (F : ι → X → W) :
    ∃ f : Y → W, ∀ i, ∀ x ∈ (H i).source, f (H i x) = F i x := by
  classical
  refine ⟨fun y => if h : ∃ i, y ∈ (H i).target then F h.choose ((H h.choose).symm y) else 0,
    fun i x hx => ?_⟩
  have h1 : ∃ j, H i x ∈ (H j).target := ⟨i, (H i).map_source hx⟩
  have h2 : h1.choose = i := by
    by_contra h3
    exact disjoint_left.1 (hd h3) h1.choose_spec ((H i).map_source hx)
  change (if h : ∃ j, H i x ∈ (H j).target then F h.choose ((H h.choose).symm (H i x)) else 0) = _
  rw [dif_pos h1, h2, (H i).left_inv hx]

/-- An isometry carries the path `a` in the second space to `b` and `b'` in the second and the
fourth one. If `b` is nearly `a'`, and nearly as long as `a`, then `b'` is small. -/
private theorem norm_sub_compLpL_le {H₁ H₂ H₃ H₄ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    [NormedAddCommGroup H₃] [InnerProductSpace ℝ H₃] [NormedAddCommGroup H₄]
    [InnerProductSpace ℝ H₄]
    {J : WithLp 2 (WithLp 2 (H₁ × H₂) × WithLp 2 (H₃ × H₄)) →L[ℝ]
      WithLp 2 (WithLp 2 (H₁ × H₂) × WithLp 2 (H₃ × H₄))} (hJ : ∀ x, ‖J x‖ = ‖x‖)
    {a b a' : SquarePaths H₂} {b' : SquarePaths H₄}
    (h : J.compLpL 2 volume ((lpPairs H₁ H₂ H₃ H₄).symm ((0, a), 0, 0)) =
      (lpPairs H₁ H₂ H₃ H₄).symm ((0, b), 0, b')) {ε : ℝ} (hε : 0 ≤ ε) (h1 : ‖a' - b‖ ≤ ε)
    (h2 : ‖a‖ ^ 2 ≤ ε ^ 2 + ‖b‖ ^ 2) :
    ‖(lpPairs H₁ H₂ H₃ H₄).symm ((0, a'), 0, 0) -
      J.compLpL 2 volume ((lpPairs H₁ H₂ H₃ H₄).symm ((0, a), 0, 0))‖ ≤ 2 * ε := by
  have h3 := (J.compLpL 2 volume).le_of_opNorm_le (J.norm_compLpL_le.trans
    (J.opNorm_le_bound zero_le_one fun x => by rw [hJ, one_mul]))
      ((lpPairs H₁ H₂ H₃ H₄).symm ((0, a), 0, 0))
  rw [h, one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_lpPairs,
    norm_sq_lpPairs] at h3
  simp only [ContinuousLinearEquiv.apply_symm_apply, norm_zero] at h3
  rw [h, ← map_sub, ← sq_le_sq₀ (norm_nonneg _) (by positivity), norm_sq_lpPairs]
  simp only [ContinuousLinearEquiv.apply_symm_apply, Prod.fst_sub, Prod.snd_sub, sub_self,
    norm_zero, zero_sub, norm_neg]
  have h4 := (sq_le_sq₀ (norm_nonneg _) hε).2 h1
  nlinarith

/-- The path of the function zero. -/
private theorem isPlanePath_zero {d : ℕ} {α β : ℝ} :
    IsPlanePath (d := d) (α := α) (β := β) 0 0 := by
  filter_upwards [Lp.coeFn_zero (IntervalFunctions d α β) 2 (volume : Measure ℝ)] with t h1
  rw [h1]
  exact Lp.coeFn_zero _ _ _

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {g : ℕ}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}

include he in
/-- The squares of the means of two parts of a path. -/
private theorem pathMean_sq_add_sq {c s : Y → ℝ} (hc : Continuous c)
    (hcs : ∀ y, c y ^ 2 + s y ^ 2 = 1) {V U : ℝ → Y → SpinorPair} (hV : IsCompactPath V)
    (hU : IsCompactPath U) (h : ∀ t y, ‖U t y‖ = ‖s y‖ * ‖V t y‖) :
    pathMean e V ^ 2 = pathMean e (fun t y => c y • V t y) ^ 2 + pathMean e U ^ 2 := by
  have h1 : IsCompactPath fun t y => c y • V t y :=
    hV.of_eq_zero ((hc.comp continuous_snd).smul hV.1) fun t y h => by rw [h, smul_zero]
  rw [pathMean_sq, pathMean_sq, pathMean_sq, ← integral_add
    ((h1.memLp he 2).integrable_norm_pow two_ne_zero)
    ((hU.memLp he 2).integrable_norm_pow two_ne_zero)]
  refine integral_congr_ae (.of_forall fun p => ?_)
  simp only [h, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [← add_mul, hcs, one_mul]

/-- The fields `V 0` and `V 1` belong together for the exchange, if `V 0` is turned to `V 1` and
nothing of it is exchanged, up to a small error. -/
private theorem Partner.IsCopy.areLinearColumns {v : ℝ → Y → Fin 3 → ℝ}
    {u : (y : Y) → TangentSpace (𝓡 3) y} {Z : StripSize g} {f : ℂ → ℝ} {η : Fin g → ℝ → ℝ} {ρ : ℝ}
    {H H' : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']
    {ι : (ℝ → Y → SpinorPair) → SquarePaths H} {R : PathOperator H}
    {ι' : (ℝ → Y → SpinorPair) → SquarePaths H'} {R' : PathOperator H'}
    {s : CoupledEnd (IntervalFunctions g Z.α Z.β) H'} {B J C} {Q : Partner Y g}
    (h : Q.IsCopy v he u Z f η ρ ι R ι' R' s B J C)
    (hι : ∀ V V', IsTestField univ V → IsTestField univ V' →
      ⟪ι V, ι V'⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, V' p.1 p.2⟫ ∂(volume.prod (frameVolume e)))
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
    (hv1 : ∀ t y, Q.first.sine y ≠ 0 → v t y ⬝ᵥ v t y = 1)
    (hc : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ Q.first.cosine) (hs : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ Q.first.sine)
    (hcs : ∀ y, Q.first.cosine y ^ 2 + Q.first.sine y ^ 2 = 1)
    (hd : Pairwise fun a b : Fin g × Bool =>
      Disjoint (Q.handle a.1 a.2).target (Q.handle b.1 b.2).target)
    {V : Fin 2 → ℝ → Y → SpinorPair} (hV : ∀ i, IsTestField univ (V i)) {ε : ℝ}
    (h1 : pathMean e (fun t y => Q.first.cosine y • V 0 t y) ≤ ε)
    (h2 : pathMean e (fun t y =>
      Q.first.sine y • turnPair (v t y) (direction he u y) (V 0 t y) - V 1 t y) ≤ ε) :
    AreLinearColumns J (4 * ε) fun i => (lpPairs _ H _ H').symm ((0, ι (V i)), 0, 0) := by
  have hn1 (y : Y) := dotProduct_direction_self he u (hu0 y)
  have h0 : IsTestField univ fun (_ : ℝ) (_ : Y) => (0 : SpinorPair) :=
    (hV 0).of_eq_zero contMDiff_const fun _ _ _ => rfl
  have h4 (Q' : ExchangeSide Y g) (B' : Bool → Matrix (Fin g) (Fin g) ℝ) :
      Q'.turnStrip B' 0 0 = 0 := by
    funext z
    simp [ExchangeSide.turnStrip]
    rfl
  have h5 := isPlanePath_zero (d := g) (α := Z.α) (β := Z.β)
  -- the turned field
  obtain ⟨U, hU⟩ : ∃ U : ℝ → Y → SpinorPair, U = fun t y =>
      Q.first.sine y • turnPair (v t y) (direction he u y) (V 0 t y) := ⟨_, rfl⟩
  have hVt := (hV 0).turnPair (he := he) hu hu0 hv
  have hUt : IsTestField univ U := hU ▸ hVt.of_eq_zero ((hs.comp contMDiff_snd).smul hVt.1)
    fun t y h => by rw [h, smul_zero]
  choose W hW using fun t => exists_eq_of_disjoint (H := fun a : Fin g × Bool => Q.handle a.1 a.2)
    hd fun a x => ∑ j, (B a.2)ᵀ a.1 j • V 0 t (Q.first.handle j a.2 x)
  have h3 := h.apply_eq (V := V 0) (V' := fun _ _ => 0) (U := U) (U' := fun t y =>
    Q.sine y • turnPair (Q.turn t y) (direction Q.isFrame Q.field y) 0 - Q.cosine y • W t y)
    (a := 0) (a' := 0) (x := 0) (x' := 0) (y := 0) (y' := 0) (hV 0) h0
    (fun t => ⟨0, fun i s x hx => by simp, fun y => by simp [hU]⟩)
    (fun t => ⟨W t, fun i s x hx => hW t (i, s) x hx, fun y => rfl⟩) h5 h5 ((h4 _ _).symm ▸ h5)
    ((h4 _ _).symm ▸ h5)
  generalize (fun t y => Q.sine y • turnPair (Q.turn t y) (direction Q.isFrame Q.field y) 0 -
    Q.cosine y • W t y) = U' at h3
  have h6 : ι' (fun _ _ => 0) = 0 := by
    rw [← norm_eq_zero, norm_eq_pathMean_of_inner (fun _ _ hV hV' => h.inner_eq hV hV') h0]
    simp [pathMean]
  rw [h6, map_zero] at h3
  -- the fields of the first copy
  have hUn : IsTestField univ fun t y => -U t y :=
    hUt.of_eq_zero hUt.1.neg fun t y h => by rw [h, neg_zero]
  have h7 : ι (fun t y => -U t y) = -ι U := by
    rw [← add_eq_zero_iff_eq_neg', ← norm_eq_zero, norm_add_eq_pathMean (he := he) hι hUt hUn]
    simp [pathMean]
  have h8 : ‖ι (V 1) - ι U‖ ≤ ε := by
    rw [sub_eq_add_neg, ← h7, norm_add_eq_pathMean (he := he) hι (hV 1) hUn]
    refine le_of_eq_of_le ?_ h2
    simp only [pathMean, ← sub_eq_add_neg, norm_sub_rev (V 1 _ _), hU]
  -- those of the second one
  have h9 := pathMean_sq_add_sq (he := he) hc.continuous hcs (hV 0).isCompactPath hUt.isCompactPath
    fun t y => by
      rw [hU, norm_smul]
      obtain h0 | h0 := eq_or_ne (Q.first.sine y) 0
      · rw [h0, norm_zero, zero_mul, zero_mul]
      · rw [norm_turnPair (hv1 t y h0) (hn1 y)]
  have h10 : ‖ι (V 0)‖ ^ 2 ≤ ε ^ 2 + ‖ι U‖ ^ 2 := by
    rw [norm_eq_pathMean_of_inner hι (hV 0), norm_eq_pathMean_of_inner hι hUt, h9]
    exact add_le_add_left (pow_le_pow_left₀ (pathMean_nonneg _) h1 2) _
  have h11 := norm_sub_compLpL_le h.norm_apply h3 ((pathMean_nonneg _).trans h1) h8 h10
  have h12 : ‖J‖ ≤ 1 := J.opNorm_le_bound zero_le_one fun x => by rw [h.norm_apply, one_mul]
  refine (h.isComplexFor.areLinearColumns (c := fun i =>
    (lpPairs _ H _ H').symm ((0, ι (V i)), 0, 0)) h11).mono ?_
  nlinarith [(pathMean_nonneg _).trans h1]

/-- **Columns at clocks off the cores** belong together for the exchange. Here the field `G 1` is
nearly `G 0` turned backwards, and `G 0` is small off a set `K` where nothing is exchanged and the
fields are turned backwards, too. -/
theorem WideCurve.HasPartner.eventually_areLinearColumns [T2Space Y] {n : ℕ}
    {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {Z : StripSize g} {f : ℂ → ℝ}
    {θ : ℝ → Y → ℝ} {G : Fin 2 → ℝ → ℝ → Y → SpinorPair} {W : ℝ → Fin n → ℝ → Y → SpinorPair}
    {A φ : ℝ → ℝ → Y → ℍ[ℝ]} {z : ℝ → ℝ → MonopoleFloer.Field Y} {X : WideCurve Y g}
    {Q : Partner Y g} (h : X.HasPartner he u v Z f θ G A φ Q) (hX : X.HasLine he u Z f θ G W A φ z)
    (hG : ∀ᶠ ρ in atTop, ∀ i, IsTestField univ (G i ρ))
    (h1 : Tendsto (fun ρ => pathMean e fun t y =>
      turnPair (v t y) (direction he u y) (G 0 ρ t y) + G 1 ρ t y) atTop (𝓝 0)) {K : Set Y}
    (h2 : ∀ {β : ℝ → Y → ℝ}, HasBoundedDerivs e β → (∀ t, ∀ y ∈ K, β t y = 0) →
      Tendsto (fun ρ => pathMean e fun t y => β t y • G 0 ρ t y) atTop (𝓝 0))
    (hK : ∀ y ∈ K, Q.first.cosine y = 0 ∧ Q.first.sine y = -1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ ρ in atTop, ∀ {H H' : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']
      {ι : (ℝ → Y → SpinorPair) → SquarePaths H} {R : PathOperator H}
      {ι' : (ℝ → Y → SpinorPair) → SquarePaths H'} {R' : PathOperator H'} {η : Fin g → ℝ → ℝ}
      {s : CoupledEnd (IntervalFunctions g Z.α Z.β) H'} {B J C},
      (∀ V V', IsTestField univ V → IsTestField univ V' →
        ⟪ι V, ι V'⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, V' p.1 p.2⟫ ∂(volume.prod (frameVolume e))) →
      Q.IsCopy v he u Z f η ρ ι R ι' R' s B J C →
        AreLinearColumns J ε fun i => (lpPairs _ H _ H').symm ((0, ι (G i ρ)), 0, 0) := by
  have hS := hX.isWide.isCurveSetting
  have hE := h.isExchangeable
  have hv : IsSteady e v := hE.isSteady_turn
  -- turned fields
  obtain ⟨D, hD0, hD⟩ : ∃ D, 0 < D ∧ ∀ t y V, ‖turnPair (v t y) (direction he u y) V‖ ≤
      D * ‖V‖ := by
    obtain ⟨C, hC⟩ := hv.exists_norm_le []
    refine ⟨1 + ‖imQCLM‖ * |C|, by positivity, fun t y V => ?_⟩
    have k1 : ‖imQ (v t y)‖ ≤ ‖imQCLM‖ * |C| :=
      (imQCLM.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((hC t y).trans (le_abs_self C))
        (norm_nonneg _))
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2, mul_add]
    change ‖V.fst * imQ (v t y)‖ ^ 2 + ‖V.snd * imQ (direction he u y)‖ ^ 2 ≤ _
    rw [norm_mul, norm_mul, LargeField.norm_imQ (dotProduct_direction_self he u
      (hS.field_ne_zero y)), mul_one, mul_pow, mul_comm]
    have k2 : 0 ≤ ‖imQCLM‖ * |C| := by positivity
    have k3 : ‖imQ (v t y)‖ ^ 2 ≤ (1 + ‖imQCLM‖ * |C|) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (k1.trans (by linarith)) 2
    refine add_le_add (mul_le_mul_of_nonneg_right k3 (sq_nonneg _))
      (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (by linarith)))
  have hc : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ Q.first.cosine := hE.contMDiff_cosine
  have hs : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ Q.first.sine := hE.contMDiff_sine
  have h3 := h2 (hasBoundedDerivs_const he hc) fun _ y hy => (hK y hy).1
  have h4 := h2 (hasBoundedDerivs_const he (hs.add contMDiff_const)) fun _ y hy => by
    change Q.first.sine y + 1 = 0
    rw [(hK y hy).2, neg_add_cancel]
  filter_upwards [hG, h1.eventually_le_const (show 0 < ε / 8 by positivity),
    h3.eventually_le_const (show 0 < ε / 4 by positivity),
    h4.eventually_le_const (show 0 < ε / 8 / D by positivity)] with ρ hG h1 h3 h4
  intro H H' _ _ _ _ _ _ ι R ι' R' η s B J C hι hQ
  have h5 : pathMean e (fun t y => Q.first.sine y • turnPair (v t y) (direction he u y)
      (G 0 ρ t y) - G 1 ρ t y) ≤ ε / 4 := by
    have h6 := ((hG 0).turnPair (he := he) hS.contMDiff_field hS.field_ne_zero
      hv.contMDiff).isCompactPath
    have h7 : IsCompactPath fun t y => (Q.first.sine y + 1) • G 0 ρ t y :=
      (hG 0).isCompactPath.of_eq_zero (((hs.continuous.add continuous_const).comp
        continuous_snd).smul (hG 0).1.continuous) fun t y h => by rw [h, smul_zero]
    refine (h7.norm_le_add he (h6.add (hG 1).isCompactPath) hD0.le zero_le_one
      fun t y => ?_).1.trans ((add_le_add ((le_div_iff₀' hD0).1 h4) (by rwa [one_mul])).trans_eq
        (show ε / 8 + ε / 8 = ε / 4 by ring))
    rw [one_mul, norm_smul, mul_left_comm]
    refine le_trans ?_ (add_le_add_left (mul_le_mul_of_nonneg_left (hD t y (G 0 ρ t y))
      (norm_nonneg _)) _)
    rw [← norm_smul]
    refine (congrArg norm ?_).trans_le (norm_sub_le _ _)
    module
  exact (hQ.areLinearColumns hι hS.contMDiff_field hS.field_ne_zero hv.contMDiff
    (fun t y h0 => (hE.dotProduct_self h0 t).2) hc hs hE.sq_add_sq h.isExchangeable'.disjoint hG h3
      h5).mono (by linarith)

end SeibergWitten.VortexSurface
