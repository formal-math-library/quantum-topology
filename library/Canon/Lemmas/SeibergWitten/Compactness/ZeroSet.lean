/-
Compactness of the bounded sets of zeros of the equations along a family of frames.
-/
import Canon.Lemmas.Manifold.SobolevEmbedding.CompactProduct
import Canon.Lemmas.SeibergWitten.Compactness.SliceEstimate
import Canon.Lemmas.SeibergWitten.FrameTransport.Family
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Compactness of bounded sets of zeros

A family `L t x + N (t, x)` with `L` continuous in the norm, each `L t` bounded below modulo a
compact operator and `N` compact has compact sets of bounded zeros.  By the estimate in the slice
and the compactness of the Sobolev multiplication this applies to the Seiberg-Witten equations
along a family of frames.

## Main results

* `SeibergWitten.isCompact_setOf_zero`: the abstract statement.
* `SeibergWitten.tendsto_sub_apply_apply`: a smooth family of bilinear maps is continuous on
  bounded sets, uniformly.
* `SeibergWitten.isCompact_monopoleFamily_zeros`: the zeros in the slice of norm at most `R`, for
  parameters in a compact set, form a compact set.
-/

open scoped Manifold ContDiff Topology
open Set Quaternion Manifold MeasureTheory Module Filter Metric

noncomputable section

namespace SeibergWitten

/-- **Compactness of bounded zeros.** -/
theorem isCompact_setOf_zero {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] {S : Set ℝ} (hS : IsCompact S) {D : Set X} (hD : IsClosed D)
    (hsub : ∀ x ∈ D, ∀ x' ∈ D, x - x' ∈ D) {L : ℝ → X →L[ℝ] Y} (hL : Continuous L)
    {N : ℝ × X → Y} (hN : Continuous N) {R : ℝ}
    (hNc : ∀ (t : ℕ → ℝ) (x : ℕ → X) (t₀ : ℝ), Tendsto t atTop (𝓝 t₀) → (∀ n, ‖x n‖ ≤ R) →
      ∃ (φ : ℕ → ℕ) (z : Y), StrictMono φ ∧ Tendsto (fun n => N (t (φ n), x (φ n))) atTop (𝓝 z))
    {K : X →L[ℝ] Z} (hK : IsCompactOperator K)
    (hest : ∀ t ∈ S, ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ D, ‖x‖ ≤ C * (‖L t x‖ + ‖K x‖)) :
    IsCompact {z : ℝ × X | z.1 ∈ S ∧ z.2 ∈ D ∧ ‖z.2‖ ≤ R ∧ L z.1 z.2 + N z = 0} := by
  refine IsSeqCompact.isCompact fun u hu => ?_
  obtain ⟨t₀, ht₀, φ₁, hφ₁, ht⟩ := hS.tendsto_subseq (x := fun n => (u n).1) fun n => (hu n).1
  obtain ⟨B, hB, hKB⟩ := hK.image_closedBall_subset_compact R
  obtain ⟨k, -, φ₂, hφ₂, hk⟩ := hB.tendsto_subseq (x := fun n => K (u (φ₁ n)).2) fun n =>
    hKB ⟨(u (φ₁ n)).2, mem_closedBall_zero_iff.2 (hu _).2.2.1, rfl⟩
  obtain ⟨φ₃, z, hφ₃, hz⟩ := hNc (fun n => (u (φ₁ (φ₂ n))).1) (fun n => (u (φ₁ (φ₂ n))).2) t₀
    (ht.comp hφ₂.tendsto_atTop) fun n => (hu _).2.2.1
  set φ := φ₁ ∘ φ₂ ∘ φ₃
  set t : ℕ → ℝ := fun n => (u (φ n)).1
  set x : ℕ → X := fun n => (u (φ n)).2
  have hR : ∀ n, ‖x n‖ ≤ R := fun n => (hu _).2.2.1
  have htn : Tendsto t atTop (𝓝 t₀) := ht.comp (hφ₂.comp hφ₃).tendsto_atTop
  have hLx : Tendsto (fun n => L t₀ (x n)) atTop (𝓝 (-z)) := by
    have h0 : Tendsto (fun n => (L t₀ - L (t n)) (x n)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n => ((L t₀ - L (t n)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hR n) (norm_nonneg _))) ?_
      have h := (tendsto_const_nhds (x := L t₀) (f := atTop (α := ℕ))).sub
        (((hL.tendsto t₀).comp htn))
      simpa using h.norm.mul_const R
    refine ((h0.add hz.neg).congr fun n => ?_).trans (by simp)
    have hzero : L (t n) (x n) + N (t n, x n) = 0 := (hu (φ n)).2.2.2
    rw [sub_apply, eq_neg_of_add_eq_zero_left hzero]
    simp only [t, x, φ, Function.comp_apply]
    abel
  obtain ⟨C, hC0, hC⟩ := hest t₀ ht₀
  have hcau : CauchySeq x := by
    have h1 := hLx.cauchySeq
    have h2 := (hk.comp hφ₃.tendsto_atTop).cauchySeq
    rw [Metric.cauchySeq_iff] at h1 h2 ⊢
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := h1 (ε / (2 * C + 1)) (by positivity)
    obtain ⟨N₂, hN₂⟩ := h2 (ε / (2 * C + 1)) (by positivity)
    refine ⟨max N₁ N₂, fun m hm n hn => ?_⟩
    have e1 := hN₁ m (le_trans (le_max_left _ _) hm) n (le_trans (le_max_left _ _) hn)
    have e2 := hN₂ m (le_trans (le_max_right _ _) hm) n (le_trans (le_max_right _ _) hn)
    have h := hC (x m - x n) (hsub _ (hu _).2.1 _ (hu _).2.1)
    rw [map_sub, map_sub] at h
    simp only [dist_eq_norm, Function.comp_apply] at e1 e2 ⊢
    calc ‖x m - x n‖ ≤ C * (ε / (2 * C + 1) + ε / (2 * C + 1)) :=
          h.trans (mul_le_mul_of_nonneg_left (add_le_add e1.le e2.le) hC0)
      _ < ε := by
          rw [← two_mul, ← mul_assoc, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
          nlinarith
  obtain ⟨x₀, hx₀⟩ := cauchySeq_tendsto_of_complete hcau
  refine ⟨(t₀, x₀), ⟨ht₀, hD.mem_of_tendsto hx₀ (Eventually.of_forall fun n => (hu _).2.1),
    le_of_tendsto' hx₀.norm hR, ?_⟩, φ, hφ₁.comp (hφ₂.comp hφ₃), htn.prodMk_nhds hx₀⟩
  have hlim : Tendsto (fun n => L (t n) (x n) + N (t n, x n)) atTop
      (𝓝 (L t₀ x₀ + N (t₀, x₀))) :=
    ((isBoundedBilinearMap_apply.continuous.tendsto (L t₀, x₀)).comp
      (((hL.tendsto t₀).comp htn).prodMk_nhds hx₀)).add
      ((hN.tendsto (t₀, x₀)).comp (htn.prodMk_nhds hx₀))
  exact tendsto_nhds_unique hlim
    (tendsto_const_nhds.congr fun n => ((hu (φ n)).2.2.2).symm)

/-- A family of bilinear maps with smooth evaluation is uniformly continuous in the parameter on
bounded sets. -/
theorem tendsto_sub_apply_apply {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {Q : ℝ → X →L[ℝ] X →L[ℝ] Y}
    (hQ : ContDiff ℝ ∞ fun p : ℝ × X × X => Q p.1 p.2.1 p.2.2) {t : ℕ → ℝ} {t₀ : ℝ}
    (ht : Tendsto t atTop (𝓝 t₀)) {x y : ℕ → X} {R : ℝ} (hx : ∀ n, ‖x n‖ ≤ R)
    (hy : ∀ n, ‖y n‖ ≤ R) :
    Tendsto (fun n => Q (t n) (x n) (y n) - Q t₀ (x n) (y n)) atTop (𝓝 0) := by
  set G := fun p : ℝ × X × X => Q p.1 p.2.1 p.2.2
  set d := fun p : ℝ × X × X => fderiv ℝ G p (1, 0)
  have hd : Continuous d := (hQ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hderiv : ∀ (x y : X) (s : ℝ), HasDerivAt (fun s => Q s x y) (d (s, x, y)) s := fun x y s =>
    ((hQ.differentiable (by simp)) (s, x, y)).hasFDerivAt.comp_hasDerivAt (f := fun s => (s, x, y))
      s ((hasDerivAt_id s).prodMk (hasDerivAt_const s (x, y)))
  have h00 : d (t₀, 0, 0) = 0 := by
    have h := hderiv 0 0 t₀
    simp only [map_zero] at h
    exact h.unique (hasDerivAt_const t₀ (0 : Y))
  have hev : ∀ᶠ p in 𝓝 (t₀, (0 : X), (0 : X)), ‖d p‖ ≤ 1 := by
    have := hd.norm.tendsto (t₀, 0, 0)
    rw [h00, norm_zero] at this
    exact this.eventually (eventually_le_nhds zero_lt_one)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hlip : ∀ x y : X, ‖x‖ < δ → ‖y‖ < δ → ∀ s ∈ ball t₀ δ,
      ‖Q s x y - Q t₀ x y‖ ≤ |s - t₀| := fun x y hx hy s hs => by
    have h := (convex_ball t₀ δ).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 1)
      (fun r _ => (hderiv x y r).hasDerivWithinAt) (fun r hr => hball (by
        simp only [Prod.dist_eq, dist_zero_right, max_lt_iff]
        exact ⟨hr, hx, hy⟩)) (mem_ball_self hδ) hs
    simpa [Real.norm_eq_abs] using h
  set c := δ / (|R| + 1)
  have hR1 : 0 < |R| + 1 := by positivity
  have hc : 0 < c := div_pos hδ hR1
  have hsmall : ∀ v : X, ‖v‖ ≤ R → ‖c • v‖ < δ := fun v hv => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc, div_mul_eq_mul_div, div_lt_iff₀ hR1]
    exact mul_lt_mul_of_pos_left (hv.trans_lt ((le_abs_self R).trans_lt (lt_add_one _))) hδ
  refine squeeze_zero_norm' (a := fun n => (c * c)⁻¹ * |t n - t₀|) ?_ ?_
  · filter_upwards [ht.eventually (ball_mem_nhds t₀ hδ)] with n hn
    have h := hlip (c • x n) (c • y n) (hsmall _ (hx n)) (hsmall _ (hy n)) (t n) hn
    simp only [map_smul, smul_apply, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hc] at h
    rw [le_inv_mul_iff₀ (by positivity), mul_assoc]
    exact h
  · simpa using ((ht.sub_const t₀).abs).const_mul ((c * c)⁻¹)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

omit [T2Space M] [CompactSpace M] in
/-- The co-closed configurations form a closed set. -/
theorem isClosed_setOf_coclosed (he : IsLocalFrameOn I E ∞ e univ) :
    IsClosed {f : Configuration he | ∀ᵐ x ∂frameVolume e,
      ∑ i, (((f.1 x).2 i).2 i + frameDivergence he i x * (f.1 x).1.2 i) = 0} := by
  refine IsSeqClosed.isClosed fun f f₀ hf hlim => ?_
  have h1 : Tendsto (fun n => (f n).1) atTop (𝓝 f₀.1) :=
    (continuous_subtype_val.tendsto f₀).comp hlim
  obtain ⟨φ, -, hφ⟩ := (tendstoInMeasure_of_tendsto_Lp h1).exists_seq_tendsto_ae
  have hall : ∀ᵐ x ∂frameVolume e, ∀ n,
      ∑ i, ((((f n).1 x).2 i).2 i + frameDivergence he i x * ((f n).1 x).1.2 i) = 0 :=
    ae_all_iff.2 hf
  filter_upwards [hφ, hall] with x hx h0
  have hc : Continuous fun J : (ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ)) =>
      ∑ i, ((J.2 i).2 i + frameDivergence he i x * J.1.2 i) := by fun_prop
  exact tendsto_nhds_unique ((hc.tendsto _).comp hx)
    (tendsto_const_nhds.congr fun n => (h0 (φ n)).symm)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [CompactSpace M] in
/-- The bilinear part at a fixed frame as a continuous field. -/
theorem exists_continuous_transportQuadratic (he : IsLocalFrameOn I E ∞ e univ)
    {e' : Fin 3 → (x : M) → TangentSpace I x} (he' : IsLocalFrameOn I E ∞ e' univ)
    {n : M → Fin 3 → ℝ} (hn : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ n) :
    ∃ B : M → (ℍ[ℝ] × (Fin 3 → ℝ)) →L[ℝ] (ℍ[ℝ] × (Fin 3 → ℝ)) →L[ℝ] ℍ[ℝ] × (Fin 3 → ℝ),
      Continuous B ∧ ∀ x p q, B x p q = transportQuadratic he e' (n x) x p q := by
  refine ⟨fun x => LinearMap.toContinuousBilinearMap (transportQuadratic he e' (n x) x),
    SobolevEmbedding.continuous_toContinuousLinearMap fun p =>
      SobolevEmbedding.continuous_toContinuousLinearMap fun q => ?_, fun x p q => rfl⟩
  have hA : ∀ i j, Continuous fun x => frameMatrix he e' x i j := fun i j =>
    (contMDiff_frameMatrix he he' i j).continuous
  have hr := (contMDiff_frameRatio he he').continuous
  have hnc := hn.continuous
  have hI : Continuous imQ := continuous_imQ
  simp only [LinearMap.toContinuousBilinearMap_apply, transportQuadratic, LinearMap.mk₂_apply,
    quadraticPolar_im, spinorInner_im_eq_inner, spinorSMul_I, clifford]
  fun_prop

/-- **Compactness of the bounded zeros in the slice**, for the family of equations along frames
`e' t`, with fields `u' t` of the direction of `u` and a continuous constant term. -/
theorem isCompact_monopoleFamily_zeros (hE : finrank ℝ E = 3) (he : IsLocalFrameOn I E ∞ e univ)
    {e' : ℝ → Fin 3 → (x : M) → TangentSpace I x}
    (he' : ∀ t, IsLocalFrameOn I E ∞ (e' t) univ)
    {u : (x : M) → TangentSpace I x}
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)))
    (hu0 : ∀ x, u x ≠ 0) {u' : ℝ → (x : M) → TangentSpace I x}
    (hdir : ∀ t, direction (he' t) (u' t) = direction he u)
    {L : ℝ → Configuration he →L[ℝ] Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e)}
    (hL : Continuous L) (hLe : ∀ t c, ⇑(L t c) =ᵐ[frameVolume e]
      fun x => transportLinear he (he' t) (u' t) x (c.1 x))
    {Q : ℝ → Configuration he →L[ℝ] Configuration he →L[ℝ]
      Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e)}
    (hQ : ContDiff ℝ ∞ fun p : ℝ × Configuration he × Configuration he => Q p.1 p.2.1 p.2.2)
    (hQe : ∀ t c h, ⇑(Q t c h) =ᵐ[frameVolume e]
      fun x => transportQuadratic he (e' t) (direction he u x) x (c.1 x).1 (h.1 x).1)
    {F₀ : ℝ → Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e)} (hF₀ : Continuous F₀)
    {S : Set ℝ} (hS : IsCompact S) (R : ℝ) :
    IsCompact {z : ℝ × Configuration he | z.1 ∈ S ∧
      (∀ᵐ x ∂frameVolume e,
        ∑ i, (((z.2.1 x).2 i).2 i + frameDivergence he i x * (z.2.1 x).1.2 i) = 0) ∧
      ‖z.2‖ ≤ R ∧ F₀ z.1 + L z.1 z.2 + Q z.1 z.2 z.2 = 0} := by
  have hdirc := contMDiff_direction he u hu hu0
  set N : ℝ × Configuration he → Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e) :=
    fun z => F₀ z.1 + Q z.1 z.2 z.2
  have hN : Continuous N := (hF₀.comp continuous_fst).add
    (hQ.continuous.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_snd)))
  have hNc : ∀ (t : ℕ → ℝ) (x : ℕ → Configuration he) (t₀ : ℝ), Tendsto t atTop (𝓝 t₀) →
      (∀ n, ‖x n‖ ≤ R) → ∃ (φ : ℕ → ℕ) (z : Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e)),
        StrictMono φ ∧ Tendsto (fun n => N (t (φ n), x (φ n))) atTop (𝓝 z) := by
    intro t x t₀ ht hx
    obtain ⟨B, hB, hBe⟩ := exists_continuous_transportQuadratic he (he' t₀) hdirc
    obtain ⟨φ, l, hφ, hl⟩ := SobolevEmbedding.exists_subseq_tendsto_bilin hE he (B := B) hB
      (T := Q t₀) (fun J K => (hQe t₀ J K).trans (ae_of_all _ fun y => (hBe y _ _).symm))
      (J := x) (K := x) hx hx
    refine ⟨φ, F₀ t₀ + l, hφ, ?_⟩
    have h := (tendsto_sub_apply_apply hQ (ht.comp hφ.tendsto_atTop) (fun n => hx (φ n))
      (fun n => hx (φ n))).add hl
    simp only [zero_add] at h
    refine ((hF₀.tendsto t₀).comp (ht.comp hφ.tendsto_atTop)).add (h.congr fun n => ?_)
    simp
  have hest : ∀ t ∈ S, ∃ C : ℝ, 0 ≤ C ∧ ∀ f ∈ {f : Configuration he | ∀ᵐ x ∂frameVolume e,
      ∑ i, (((f.1 x).2 i).2 i + frameDivergence he i x * (f.1 x).1.2 i) = 0},
      ‖f‖ ≤ C * (‖L t f‖ + ‖jetValue he (ℍ[ℝ] × (Fin 3 → ℝ)) f‖) := fun t _ => by
    obtain ⟨C, hC0, hC⟩ := exists_norm_le_transportLinear he (he' t) (u' := u' t)
      (by rw [hdir t]; exact hdirc)
    exact ⟨C, hC0, fun f hf => hC f (L t f) (hLe t f) hf⟩
  have hsub : ∀ f ∈ {f : Configuration he | ∀ᵐ x ∂frameVolume e,
      ∑ i, (((f.1 x).2 i).2 i + frameDivergence he i x * (f.1 x).1.2 i) = 0},
      ∀ g ∈ {f : Configuration he | ∀ᵐ x ∂frameVolume e,
        ∑ i, (((f.1 x).2 i).2 i + frameDivergence he i x * (f.1 x).1.2 i) = 0},
      f - g ∈ {f : Configuration he | ∀ᵐ x ∂frameVolume e,
        ∑ i, (((f.1 x).2 i).2 i + frameDivergence he i x * (f.1 x).1.2 i) = 0} := by
    intro f hf g hg
    filter_upwards [hf, hg, Lp.coeFn_sub f.1 g.1] with x h1 h2 h3
    rw [show (f - g).1 x = f.1 x - g.1 x from h3]
    simp only [Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, mul_sub]
    rw [Finset.sum_congr rfl fun i _ => (sub_add_sub_comm _ _ _ _), Finset.sum_sub_distrib, h1, h2,
      sub_self]
  have := completeSpace_frameSobolevJets (V := ℍ[ℝ] × (Fin 3 → ℝ)) he
  convert isCompact_setOf_zero hS (isClosed_setOf_coclosed he) hsub hL hN hNc
    (isCompactOperator_jetValue he) hest (R := R) using 1
  ext z
  simp only [N, mem_ofPred_eq, add_assoc, add_left_comm (F₀ z.1)]

end SeibergWitten
