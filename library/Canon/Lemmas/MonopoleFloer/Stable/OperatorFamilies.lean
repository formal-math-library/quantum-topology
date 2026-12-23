/-
Zeros of semilinear equations whose operator of first order moves.
-/
import Canon.Lemmas.MonopoleFloer.Push.NearbyZeros

/-!
# Moving operators

Let the operators `L t` lower every order of the scale of a solvable operator `T = L 0` by one,
smoothly in `t`, and let a shift of each of them be invertible.  The quotient of the shifts of `T`
and of `L t` keeps every order and is smooth in `t`.  So regular zeros of `T + N 0` belong to
families of zeros of `L t + N t`, which are continuous in every order.

## Main definition and results

* `MonopoleFloer.IsSmoothOperatorFamily hT L`: the operators.
* `MonopoleFloer.IsSmoothOperatorFamily.exists_quotient`: the quotients of the shifts.
* `MonopoleFloer.IsSmoothOperatorFamily.exists_zeros`: the families of zeros.
-/

open Module Filter Topology UniformSpace Function
open SpectralFlow (SolvableOperator)
open FurtherProofs.InstantonKnot (HasSmoothCore)
open scoped ContDiff

noncomputable section

set_option maxSynthPendingDepth 3

namespace MonopoleFloer

variable {S P : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : End ℝ S}
  [NormedAddCommGroup P] [NormedSpace ℝ P] {hT : SolvableOperator T}

/-- The zeros of a family are **continuous in every order** near a regular one. -/
theorem IsSmoothFamilyTerm.exists_continuous_zeros [CompleteSpace P] (hc : HasSmoothCore hT)
    {N : P → S → S} (hN : IsSmoothFamilyTerm hT N) (hd : ∀ t w v, ∃ v', HasDerivAt
      (fun s : ℝ => hT.embed 2 (N t (w + s • v))) (hT.embed 2 v') 0) {z₀ : S}
    (h0 : T z₀ + N 0 z₀ = 0) (hi : ∀ v v', HasDerivAt
      (fun s : ℝ => hT.embed 2 (N 0 (z₀ + s • v))) (hT.embed 2 v') 0 → T v + v' = 0 → v = 0) :
    ∃ z : P → S, z 0 = z₀ ∧
      (∀ᶠ t in 𝓝 0, ∀ n, ContinuousAt (fun s => hT.embed n (z s)) t) ∧
      ∀ᶠ t in 𝓝 0, T (z t) + N t (z t) = 0 ∧ ∀ v v', HasDerivAt
        (fun s : ℝ => hT.embed 2 (N t (z t + s • v))) (hT.embed 2 v') 0 → T v + v' = 0 → v = 0 := by
  choose D hD using hd
  obtain ⟨z, hz, hz0, hzu⟩ := hN.exists_zeros hc h0 (hD 0 z₀) fun v => hi v _ (hD 0 z₀ v)
  have hlim : Tendsto (fun t => (t, hT.embed 2 (z t))) (𝓝 0) (𝓝 ((0 : P), hT.embed 2 z₀)) :=
    tendsto_id.prodMk_nhds (hz 2)
  refine ⟨z, ?_, ?_, hz0⟩
  · exact (hzu.self_of_nhds z₀ rfl h0).symm
  filter_upwards [hz0, hlim.eventually hzu.eventually_nhds] with t ⟨h1, h2⟩ h3 n
  -- the zeros near this one are those of the family
  have hN' : IsSmoothFamilyTerm hT fun s => N (t + s) := fun n hn => by
    obtain ⟨G, hG, h⟩ := hN n hn
    exact ⟨fun p => G (t + p.1, p.2), by fun_prop, fun s w => h _ w⟩
  obtain ⟨y, hy, hy0, -⟩ := hN'.exists_zeros hc (z₀ := z t) (by rwa [add_zero])
    (by simpa only [add_zero] using hD t (z t)) fun v => h2 v _ (hD t (z t) v)
  have h4 : Tendsto (fun s => (t + s, hT.embed 2 (y s))) (𝓝 0) (𝓝 (t, hT.embed 2 (z t))) :=
    (Continuous.tendsto' (by fun_prop) _ _ (add_zero t)).prodMk_nhds (hy 2)
  have h5 : Tendsto (fun s => hT.embed n (z (t + s))) (𝓝 0) (𝓝 (hT.embed n (z t))) := by
    refine (hy n).congr' ?_
    filter_upwards [h4.eventually h3, hy0] with s h5 h6
    rw [h5 (y s) rfl h6.1]
  have h6 := h5.comp (Continuous.tendsto' (f := fun s => s - t) (by fun_prop) t 0 (sub_self t))
  simpa [Function.comp_def, ContinuousAt] using h6

/-- The operators `L t` lower every order by one, smoothly in `t`. -/
def IsSmoothOperatorFamily (hT : SolvableOperator T) (L : P → End ℝ S) : Prop :=
  ∀ n, ∃ Λ : P → Completion S →L[ℝ] Completion S, ContDiff ℝ ∞ Λ ∧
    ∀ t w, Λ t (hT.embed (n + 1) w) = hT.embed n (L t w)

/-- Near the operator `T` itself the shift of the operators stays injective. -/
theorem IsSmoothOperatorFamily.eventually_eq_zero {L : P → End ℝ S}
    (hL : IsSmoothOperatorFamily hT L) (hL0 : L 0 = T) :
    ∀ᶠ t in 𝓝 0, ∀ w, L t w = hT.shiftConst • w → w = 0 := by
  obtain ⟨Λ, hΛ, h⟩ := hL 0
  have h1 := (hΛ.continuous.tendsto 0).sub_const (Λ 0) |>.norm
  rw [sub_self, norm_zero] at h1
  filter_upwards [h1.eventually_lt_const one_half_pos] with t ht w hw
  have h2 : hT.embed 1 w = -(Λ t - Λ 0) (hT.embed 1 w) := by
    rw [sub_apply, h, h, hw, hL0, hT.embed_succ_eq, map_smul, neg_sub]
  have h3 := (congrArg norm h2).trans_le ((norm_neg _).trans_le ((Λ t - Λ 0).le_opNorm _))
  have h4 : ‖hT.embed 1 w‖ = 0 := le_antisymm (by nlinarith [norm_nonneg (hT.embed 1 w)])
    (norm_nonneg _)
  exact (map_eq_zero_iff _ (hT.embed_injective 1)).1 (norm_eq_zero.1 h4)

section Quotient

variable {L : P → End ℝ S} (hL : IsSmoothOperatorFamily hT L)
  (hb : ∀ t, Surjective fun w : S => L t w - hT.shiftConst • w)
  (he : ∀ t n, ∃ C : ℝ, ∀ w, ‖hT.embed (n + 1) w‖ ≤
    C * ‖hT.embed n (L t w - hT.shiftConst • w)‖)

include hL hb he

/-- **The quotients of the shifts** keep every order, and they are smooth. -/
private theorem exists_quotient : ∃ B : P → End ℝ S, (∀ t, Function.Injective (B t)) ∧
    (∀ t w, B t (L t w - hT.shiftConst • w) = hT.shiftEquiv w) ∧
      ∀ n, ∃ Λ : P → Completion S →L[ℝ] Completion S, ContDiff ℝ ∞ Λ ∧
        ∀ t w, Λ t (hT.embed n w) = hT.embed n (B t w) := by
  let A' (t : P) : End ℝ S := L t - hT.shiftConst • LinearMap.id
  have hi (t : P) : Function.Injective (A' t) := (injective_iff_map_eq_zero _).2 fun w hw => by
    obtain ⟨C, hC⟩ := he t 0
    have h1 := hC w
    rw [show L t w - hT.shiftConst • w = 0 from hw, map_zero, norm_zero, mul_zero,
      norm_le_zero_iff] at h1
    exact (map_eq_zero_iff _ (hT.embed_injective 1)).1 h1
  let A (t : P) : S ≃ₗ[ℝ] S := .ofBijective (A' t) ⟨hi t, hb t⟩
  have hA (t : P) (w : S) : A t w = L t w - hT.shiftConst • w := rfl
  refine ⟨fun t => hT.shiftEquiv.toLinearMap ∘ₗ (A t).symm.toLinearMap, fun t =>
    hT.shiftEquiv.injective.comp (A t).symm.injective, fun t w => ?_, fun n => ?_⟩
  · rw [← hA]
    simp
  obtain ⟨Λ, hΛ, h⟩ := hL n
  let C (t : P) : Completion S →L[ℝ] Completion S := Λ t - hT.shiftConst • hT.inclusion
  have hC : ContDiff ℝ ∞ C := hΛ.sub contDiff_const
  have hCe (t : P) (w : S) : C t (hT.embed (n + 1) w) = hT.embed n (A t w) := by
    simp [C, h, hA, hT.inclusion_embed]
  have hB (t : P) : hT.IsScaleBounded n n
      (hT.shiftEquiv.toLinearMap ∘ₗ (A t).symm.toLinearMap) := by
    obtain ⟨K, hK⟩ := he t n
    refine ⟨K, fun u => ?_⟩
    have h1 := hK ((A t).symm u)
    rw [← hA, LinearEquiv.apply_symm_apply, hT.norm_embed, hT.norm_embed, pow_succ] at h1
    exact h1
  have hs (v : S) : hT.embed n (hT.shiftEquiv v) = hT.embed (n + 1) v := by
    rw [hT.embed_apply, hT.embed_apply, pow_succ]
    rfl
  have hCB (t : P) : C t ∘L SolvableOperator.scaleMap (hB t) = .id ℝ _ :=
    SolvableOperator.ext_embed (hT := hT) (m := n) fun u => by
      simp [SolvableOperator.scaleMap_embed, hs, hCe]
  have hBC (t : P) : SolvableOperator.scaleMap (hB t) ∘L C t = .id ℝ _ :=
    SolvableOperator.ext_embed (hT := hT) (m := n + 1) fun u => by
      simp [SolvableOperator.scaleMap_embed, hs, hCe]
  let E (t : P) : Completion S ≃L[ℝ] Completion S := .equivOfInverse (C t)
    (SolvableOperator.scaleMap (hB t)) (DFunLike.congr_fun (hBC t)) (DFunLike.congr_fun (hCB t))
  have hE (t : P) : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (C t) :=
    contDiffAt_map_inverse (E t)
  refine ⟨ContinuousLinearMap.inverse ∘ C, contDiff_iff_contDiffAt.2 fun t =>
    (hE t).comp t hC.contDiffAt, fun t w => ?_⟩
  exact (DFunLike.congr_fun (ContinuousLinearMap.inverse_equiv (E t)) _).trans
    (SolvableOperator.scaleMap_embed (hB t) w)

/-- Regular zeros persist when the operator moves. -/
private theorem exists_zeros_of_forall [CompleteSpace P] (hc : HasSmoothCore hT)
    (hL0 : L 0 = T) {N : P → S → S} (hN : IsSmoothFamilyTerm hT N) (hd : ∀ t w v, ∃ v', HasDerivAt
      (fun s : ℝ => hT.embed 2 (N t (w + s • v))) (hT.embed 2 v') 0) {z₀ : S}
    (h0 : T z₀ + N 0 z₀ = 0) (hi : ∀ v v', HasDerivAt
      (fun s : ℝ => hT.embed 2 (N 0 (z₀ + s • v))) (hT.embed 2 v') 0 → T v + v' = 0 → v = 0) :
    ∃ z : P → S, z 0 = z₀ ∧
      (∀ᶠ t in 𝓝 0, ∀ n, ContinuousAt (fun s => hT.embed n (z s)) t) ∧
      ∀ᶠ t in 𝓝 0, L t (z t) + N t (z t) = 0 ∧ ∀ v v', HasDerivAt
        (fun s : ℝ => hT.embed 2 (N t (z t + s • v))) (hT.embed 2 v') 0 → L t v + v' = 0 →
          v = 0 := by
  obtain ⟨B, hB, hBL, hBs⟩ := exists_quotient hL hb he
  set c := hT.shiftConst
  -- the quotient times the equation
  have hB' (t : P) (w v : S) : T w + (B t (v + c • w) - c • w) = B t (L t w + v) := by
    rw [show L t w + v = (L t w - c • w) + (v + c • w) by abel, (B t).map_add (L t w - c • w), hBL,
      hT.shiftEquiv_apply]
    abel
  have hB0 (w : S) : B 0 w = w := by
    obtain ⟨v, rfl⟩ := hb 0 w
    beta_reduce
    rw [hBL, hL0, hT.shiftEquiv_apply]
  obtain ⟨Λ, hΛ, hΛB⟩ := hBs 2
  have hder {t : P} {w v v' : S} (h : HasDerivAt (fun s : ℝ => hT.embed 2 (N t (w + s • v)))
      (hT.embed 2 v') 0) : HasDerivAt (fun s : ℝ => hT.embed 2
        (B t (N t (w + s • v) + c • (w + s • v)) - c • (w + s • v)))
          (hT.embed 2 (B t (v' + c • v) - c • v)) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => hT.embed 2 (c • (w + s • v))) (hT.embed 2 (c • v)) 0 := by
      have h2 := ((hasDerivAt_id (0 : ℝ)).smul_const (hT.embed 2 (c • v))).const_add
        (hT.embed 2 (c • w))
      rw [one_smul] at h2
      refine h2.congr_of_eventuallyEq (.of_forall fun s => ?_)
      simp only [smul_add, smul_comm c s, map_add, map_smul, id]
    have h2 := ((Λ t).hasFDerivAt.comp_hasDerivAt 0 (h.add h1)).sub h1
    refine (h2.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun s => ?_)
    · rw [← map_add, hΛB, ← map_sub]
    · simp [← hΛB]
  obtain ⟨z, hz0, hz, hzL⟩ := IsSmoothFamilyTerm.exists_continuous_zeros hc (hT := hT)
    (N := fun t w => B t (N t w + c • w) - c • w) (fun n hn => by
      obtain ⟨G, hG, hGN⟩ := hN n hn
      obtain ⟨Λ, hΛ, hΛB⟩ := hBs n
      exact ⟨fun p => Λ p.1 (G p + c • p.2) - c • p.2,
        ((hΛ.comp contDiff_fst).clm_apply (hG.add (contDiff_snd.const_smul c))).sub
          (contDiff_snd.const_smul c), fun t w => by simp [hGN, ← hΛB]⟩)
    (fun t w v => (hd t w v).elim fun v' h => ⟨_, hder h⟩) (z₀ := z₀)
    (by rw [hB', hL0, h0, map_zero]) fun v v' h h1 => by
      obtain ⟨v'', h2⟩ := hd 0 z₀ v
      refine hi v v'' h2 ?_
      rw [hT.embed_injective 2 (h.unique (hder h2)), hB', hL0, hB0] at h1
      exact h1
  refine ⟨z, hz0, hz, hzL.mono fun t ⟨h1, h2⟩ => ⟨?_, fun v v' h h3 => ?_⟩⟩
  · rw [hB'] at h1
    exact (map_eq_zero_iff _ (hB t)).1 h1
  · exact h2 v _ (hder h) (by rw [hB', h3, map_zero])

end Quotient

/-- A smooth function that is the identity near zero and small everywhere. -/
private theorem exists_contDiff_small {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ (∀ᶠ s in 𝓝 0, ρ s = s) ∧ ∀ s, |ρ s| < δ := by
  let b : ContDiffBump (0 : ℝ) := ⟨δ / 4, δ / 2, by positivity, by linarith⟩
  refine ⟨fun s => b s * s, b.contDiff.mul contDiff_id, ?_, fun s => ?_⟩
  · filter_upwards [b.eventuallyEq_one] with s hs
    rw [hs, Pi.one_apply, one_mul]
  · rw [abs_mul, abs_of_nonneg b.nonneg]
    rcases lt_or_ge |s| (δ / 2) with h | h
    · linarith [mul_le_of_le_one_left (abs_nonneg s) (b.le_one (x := s))]
    · rw [b.zero_of_le_dist (by simpa using h), zero_mul]
      exact hδ

/-- **Regular zeros persist** when the operator moves, if the shifts of the operators are invertible
as soon as they are injective. -/
theorem IsSmoothOperatorFamily.exists_zeros (hc : HasSmoothCore hT) {L : ℝ → End ℝ S}
    (hL : IsSmoothOperatorFamily hT L) (hL0 : L 0 = T)
    (hr : ∀ t, (∀ w, L t w = hT.shiftConst • w → w = 0) →
      (Surjective fun w : S => L t w - hT.shiftConst • w) ∧ ∀ n, ∃ C : ℝ, ∀ w,
        ‖hT.embed (n + 1) w‖ ≤ C * ‖hT.embed n (L t w - hT.shiftConst • w)‖)
    {N : ℝ → S → S} (hN : IsSmoothFamilyTerm hT N) (hd : ∀ t w v, ∃ v', HasDerivAt
      (fun s : ℝ => hT.embed 2 (N t (w + s • v))) (hT.embed 2 v') 0) {z₀ : S}
    (h0 : T z₀ + N 0 z₀ = 0) (hi : ∀ v v', HasDerivAt
      (fun s : ℝ => hT.embed 2 (N 0 (z₀ + s • v))) (hT.embed 2 v') 0 → T v + v' = 0 → v = 0) :
    ∃ z : ℝ → S, z 0 = z₀ ∧
      (∀ᶠ t in 𝓝 0, ∀ n, ContinuousAt (fun s => hT.embed n (z s)) t) ∧
      ∀ᶠ t in 𝓝 0, L t (z t) + N t (z t) = 0 ∧ ∀ v v', HasDerivAt
        (fun s : ℝ => hT.embed 2 (N t (z t + s • v))) (hT.embed 2 v') 0 → L t v + v' = 0 →
          v = 0 := by
  obtain ⟨δ, hδ, h1⟩ := Metric.eventually_nhds_iff.1 (hL.eventually_eq_zero hL0)
  obtain ⟨ρ, hρ, hρ0, hρδ⟩ := exists_contDiff_small hδ
  have hr' (t : ℝ) := hr (ρ t) (h1 (by simpa using hρδ t))
  have h2 : ρ 0 = 0 := hρ0.self_of_nhds
  obtain ⟨z, hz0, hz, hzL⟩ := exists_zeros_of_forall (L := fun t => L (ρ t)) (N := fun t => N (ρ t))
    (fun n => by
      obtain ⟨Λ, hΛ, h⟩ := hL n
      exact ⟨fun t => Λ (ρ t), hΛ.comp hρ, fun t w => h _ w⟩) (fun t => (hr' t).1)
    (fun t => (hr' t).2) hc (by simp only [h2, hL0]) (fun n hn => by
      obtain ⟨G, hG, h⟩ := hN n hn
      exact ⟨fun p => G (ρ p.1, p.2), by fun_prop, fun t w => h _ w⟩) (fun t => hd (ρ t))
    (z₀ := z₀) (by simp only [h2, h0]) (by simpa only [h2] using hi)
  refine ⟨z, hz0, hz, ?_⟩
  filter_upwards [hzL, hρ0] with t ht hρt
  simpa only [hρt] using ht

end MonopoleFloer
