/-
Motions of the plane with homotopic tracks have joined ends.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.PlanarMotion
import Mathlib.Geometry.Manifold.SmoothApprox

/-!
# Motions of the plane with homotopic tracks

If the tracks of finitely many points along two motions are homotopic through distinct points
with fixed ends and the two motions turn the upward rays by the same final angles, then the ends
of the motions are joined through maps carrying the points and the rays alike: the homotopy is
smoothed and followed by one framed push, which is compared with either motion.

## Main results

* `FarTopology.ConformalBlocks.PlanarMotion.exists_smooth_homotopy`: smoothing the homotopy.
* `FarTopology.ConformalBlocks.PlanarMotion.exists_joined_of_homotopic`: the ends are joined.
-/

open Set Filter Metric Function
open scoped ContDiff Topology

noncomputable section

namespace FarTopology.ConformalBlocks.PlanarMotion

variable {ι : Type*}

/-- The transition which rests on the outer thirds of the unit interval. -/
private def middleStep (u : ℝ) : ℝ :=
  Real.smoothTransition (3 * u - 1)

private theorem contDiff_middleStep : ContDiff ℝ ∞ middleStep :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

private theorem middleStep_of_le {u : ℝ} (h : u ≤ 1 / 3) : middleStep u = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

private theorem middleStep_of_ge {u : ℝ} (h : 2 / 3 ≤ u) : middleStep u = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

private theorem middleStep_mem (u : ℝ) : middleStep u ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

variable [Fintype ι]

/-- **A homotopy of smooth tracks with fixed ends can be taken smooth.**  The tracks are read at
the time which rests on the outer thirds of the unit interval. -/
theorem exists_smooth_homotopy (H : ι → ℝ × ℝ → ℂ) (hH : ∀ k, Continuous (H k))
    (hinj : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, Injective fun k => H k p)
    {u u' : ι → ℝ → ℂ} {x q : ι → ℂ} (hu : ∀ k, ContDiff ℝ ∞ (u k))
    (hu' : ∀ k, ContDiff ℝ ∞ (u' k))
    (h₀ : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, H k (0, t) = u k t)
    (h₁ : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, H k (1, t) = u' k t)
    (hx : ∀ k, ∀ s ∈ Icc (0 : ℝ) 1, H k (s, 0) = x k)
    (hq : ∀ k, ∀ s ∈ Icc (0 : ℝ) 1, H k (s, 1) = q k) :
    ∃ Φ : ι → ℝ × ℝ → ℂ, (∀ k, ContDiff ℝ ∞ (Φ k)) ∧ (∀ p, Injective fun k => Φ k p) ∧
      (∀ k s t, s ≤ 0 → Φ k (s, t) = u k (Real.smoothTransition (3 * t - 1))) ∧
      (∀ k s t, 1 ≤ s → Φ k (s, t) = u' k (Real.smoothTransition (3 * t - 1))) ∧
      (∀ k s, Φ k (s, 0) = x k) ∧ ∀ k s, Φ k (s, 1) = q k := by
  set sq : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1
  obtain ⟨δ, hδ, hsep⟩ : ∃ δ > 0, ∀ j k, k ≠ j → ∀ p ∈ sq, δ ≤ ‖H k p - H j p‖ := by
    have h : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ j k, k ≠ j → ∀ p ∈ sq, δ ≤ ‖H k p - H j p‖ := by
      refine eventually_all.2 fun j => eventually_all.2 fun k => ?_
      by_cases hjk : k = j
      · exact .of_forall fun _ h => absurd hjk h
      obtain ⟨p₀, hp₀, hmin⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact sq).exists_isMinOn
        ⟨((0 : ℝ), (0 : ℝ)), by simp⟩ (((hH k).sub (hH j)).norm.continuousOn)
      filter_upwards [nhdsWithin_le_nhds (ge_mem_nhds (norm_pos_iff.2
        (sub_ne_zero.2 fun h => hjk (hinj p₀ hp₀ h))))] with δ hδ _ p hp
      exact hδ.trans (hmin hp)
    obtain ⟨δ, h1, h2⟩ := (h.and self_mem_nhdsWithin).exists
    exact ⟨δ, h2, h1⟩
  set S : Set (ℝ × ℝ) := {p | p.1 ≤ 0} ∪ {p | 1 ≤ p.1} ∪ {p | p.2 ≤ 0} ∪ {p | 1 ≤ p.2}
  set U : Set (ℝ × ℝ) := {p | p.1 < 1 / 3} ∪ {p | 2 / 3 < p.1} ∪ {p | p.2 < 1 / 3} ∪
    {p | 2 / 3 < p.2}
  have hU : IsOpen U := (((isOpen_lt continuous_fst continuous_const).union
    (isOpen_lt continuous_const continuous_fst)).union
    (isOpen_lt continuous_snd continuous_const)).union (isOpen_lt continuous_const continuous_snd)
  have hS : IsClosed S := (((isClosed_le continuous_fst continuous_const).union
    (isClosed_le continuous_const continuous_fst)).union
    (isClosed_le continuous_snd continuous_const)).union
    (isClosed_le continuous_const continuous_snd)
  have hSU : S ⊆ U := fun p hp => by
    simp only [S, U, mem_union, mem_ofPred_eq] at hp ⊢
    rcases hp with ((h | h) | h) | h
    · exact .inl (.inl (.inl (by linarith)))
    · exact .inl (.inl (.inr (by linarith)))
    · exact .inl (.inr (by linarith))
    · exact .inr (by linarith)
  set K : ι → ℝ × ℝ → ℂ := fun k p => H k (middleStep p.1, middleStep p.2)
  have hK : ∀ k, Continuous (K k) := fun k =>
    (hH k).comp ((contDiff_middleStep.continuous.comp continuous_fst).prodMk
      (contDiff_middleStep.continuous.comp continuous_snd))
  have hKU : ∀ k, ContDiffOn ℝ ∞ (K k) U := fun k p hp => by
    refine ContDiffAt.contDiffWithinAt ?_
    rcases hp with ((h | h) | h) | h
    · refine ((hu k).comp (contDiff_middleStep.comp contDiff_snd)).contDiffAt.congr_of_eventuallyEq
        ?_
      filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds h] with y hy
      simp only [K, middleStep_of_le (le_of_lt hy), comp_apply]
      exact h₀ k _ (middleStep_mem _)
    · refine ((hu' k).comp (contDiff_middleStep.comp contDiff_snd)).contDiffAt.congr_of_eventuallyEq
        ?_
      filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds h] with y hy
      simp only [K, middleStep_of_ge (le_of_lt hy), comp_apply]
      exact h₁ k _ (middleStep_mem _)
    · refine (contDiff_const (c := x k)).contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds h] with y hy
      simp only [K, middleStep_of_le (le_of_lt hy)]
      exact hx k _ (middleStep_mem _)
    · refine (contDiff_const (c := q k)).contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds h] with y hy
      simp only [K, middleStep_of_ge (le_of_lt hy)]
      exact hq k _ (middleStep_mem _)
  choose Φ hΦ hΦd hΦS _ using fun k =>
    (hK k).exists_contDiff_approx_and_eqOn (⊤ : ℕ∞) (ε := fun _ => δ / 3) continuous_const
      (fun _ => by positivity) hS (hU.mem_nhdsSet.2 hSU) (hKU k)
  refine ⟨Φ, hΦ, fun p k j hkj => ?_, fun k s t hs => ?_, fun k s t hs => ?_, fun k s => ?_,
    fun k s => ?_⟩
  · by_contra h
    have h1 := hsep j k h (middleStep p.1, middleStep p.2) ⟨middleStep_mem _, middleStep_mem _⟩
    have h2 := hΦd k p
    have h3 := hΦd j p
    simp only [K, dist_eq_norm] at h2 h3 hkj
    have h4 := norm_sub_le (Φ j p - H j (middleStep p.1, middleStep p.2))
      (Φ k p - H k (middleStep p.1, middleStep p.2))
    rw [hkj, sub_sub_sub_cancel_left] at h4
    rw [hkj] at h2
    linarith
  · rw [hΦS k (show (s, t) ∈ S from .inl (.inl (.inl hs)))]
    simp only [K, middleStep_of_le (show s ≤ 1 / 3 by linarith)]
    exact h₀ k _ (middleStep_mem _)
  · rw [hΦS k (show (s, t) ∈ S from .inl (.inl (.inr hs)))]
    simp only [K, middleStep_of_ge (show 2 / 3 ≤ s by linarith)]
    exact h₁ k _ (middleStep_mem _)
  · rw [hΦS k (show (s, (0 : ℝ)) ∈ S from .inl (.inr (Set.mem_ofPred.2 le_rfl)))]
    simp only [K, middleStep_of_le (show (0 : ℝ) ≤ 1 / 3 by norm_num)]
    exact hx k _ (middleStep_mem _)
  · rw [hΦS k (show (s, (1 : ℝ)) ∈ S from .inr (Set.mem_ofPred.2 le_rfl))]
    simp only [K, middleStep_of_ge (show (2 / 3 : ℝ) ≤ 1 by norm_num)]
    exact hq k _ (middleStep_mem _)

omit [Fintype ι] in
/-- A push from the points `x`, read along a path of its parameter and compared with a family
which carries alike, joins the ends. -/
theorem joined_push {R : ℝ} {x : ι → ℂ} {q : ℝ → ι → ℂ} {θ : ℝ → ι → ℝ} {G : ℝ → ℂ → ℂ}
    (hG : FramedPush.IsPush R (fun _ => x) q θ G) (τ₁ : ℝ) {τ : ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ)
    {P : ℝ → ℂ → ℂ} (hP : IsPlaneFamily P)
    (hPc : ∀ u, Carries x (q (τ u)) (θ (τ u)) (P u)) (h₀ : τ 0 = τ₁) (h₁ : G (τ 1) = id)
    (hP₁ : P 1 = id) : Joined x (q τ₁) (θ τ₁) (P 0) (G τ₁) := by
  have hGf : IsPlaneFamily G := ⟨hG.contDiff, hG.exists_inverse, R, hG.eq_self⟩
  obtain ⟨H, hH, hl, hr⟩ := hGf.exists_symm
  have hd : ∀ τ k, HasFDerivAt (G τ)
      ((1 : ℝ) • ContinuousLinearMap.mul ℝ ℂ (Complex.exp ((θ τ k : ℂ) * Complex.I))) (x k) :=
    fun τ k => by
      refine ((((hasFDerivAt_id (x k)).sub_const (x k)).mul_const _).const_add
        (q τ k)).congr_fderiv ?_ |>.congr_of_eventuallyEq (hG.germ τ k)
      ext z
      simp [mul_comm]
  have hd' : ∀ τ k, HasFDerivAt (H τ)
      ((1 : ℝ) • ContinuousLinearMap.mul ℝ ℂ (Complex.exp (((-θ τ k : ℝ) : ℂ) * Complex.I)))
      (q τ k) := fun τ k => by
    set e := Complex.exp (((-θ τ k : ℝ) : ℂ) * Complex.I) with he
    refine ((((hasFDerivAt_id (q τ k)).sub_const (q τ k)).mul_const e).const_add
      (x k)).congr_fderiv ?_ |>.congr_of_eventuallyEq ?_
    · ext z
      simp [mul_comm]
    have ht : Tendsto (fun z => x k + (z - q τ k) * e) (𝓝 (q τ k)) (𝓝 (x k)) :=
      (Continuous.tendsto' (by fun_prop) _ _ (by simp))
    filter_upwards [ht.eventually (hG.germ τ k)] with z hz
    rw [add_sub_cancel_left, mul_assoc, he, ← Complex.exp_add] at hz
    simp only [Complex.ofReal_neg, neg_mul, neg_add_cancel, Complex.exp_zero, mul_one,
      add_sub_cancel] at hz
    conv_lhs => rw [← hz]
    rw [hl]
    simp [he]
  refine ⟨fun u z => G τ₁ (H (τ u) (P u z)), (hP.comp (hH.reparam hτ)).comp
    (hGf.reparam (σ := fun _ => τ₁) contDiff_const), fun u => ?_, funext fun z => ?_,
    funext fun z => ?_⟩
  · have hHq : ∀ k, H (τ u) (q (τ u) k) = x k := fun k => by
      rw [← hG.apply_eq (τ u) k]
      exact hl _ _
    have h := ((hPc u).comp (fun k => hP.differentiable u (x k))
      fun k => ⟨hHq k, 1, one_pos, hd' (τ u) k⟩).comp
        (fun k => ((hH.differentiable (τ u)).comp (hP.differentiable u)) (x k))
      fun k => ⟨hG.apply_eq τ₁ k, 1, one_pos, hd τ₁ k⟩
    simpa [Function.comp_def] using h
  · show G τ₁ (H (τ 0) (P 0 z)) = P 0 z
    rw [h₀, hr]
  · show G τ₁ (H (τ 1) (P 1 z)) = G τ₁ z
    have hz := hl (τ 1) z
    rw [h₁] at hz
    rw [hP₁, id_eq]
    exact congrArg (G τ₁) hz

/-- **The ends of motions with homotopic tracks and equal final angles are joined.** -/
theorem exists_joined_of_homotopic {x : ι → ℂ} {F F' : ℝ → ℂ → ℂ} {a a' : ι → ℝ → ℝ}
    (hF : IsMotion x F a) (hF' : IsMotion x F' a') (hend : ∀ k, F' 1 (x k) = F 1 (x k))
    (hangle : ∀ k, a' k 1 = a k 1) (H : ι → ℝ × ℝ → ℂ) (hH : ∀ k, Continuous (H k))
    (hinj : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, Injective fun k => H k p)
    (h₀ : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, H k (0, t) = F t (x k))
    (h₁ : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, H k (1, t) = F' t (x k))
    (hx : ∀ k, ∀ s ∈ Icc (0 : ℝ) 1, H k (s, 0) = x k)
    (hq : ∀ k, ∀ s ∈ Icc (0 : ℝ) 1, H k (s, 1) = F 1 (x k)) :
    ∃ g g', Joined x (fun k => F 1 (x k)) (fun k => a k 1) (F 1) g ∧
      Joined x (fun k => F 1 (x k)) (fun k => a k 1) g g' ∧
      Joined x (fun k => F 1 (x k)) (fun k => a k 1) (F' 1) g' := by
  have hx' : Injective x := fun j k h => hinj (0, 0) (by simp) (show H j (0, 0) = H k (0, 0) by
    rw [hx j 0 (by simp), hx k 0 (by simp), h])
  set σ := Real.smoothTransition with hσdef
  have hσs : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff
  have hσ0 : ∀ t : ℝ, t ≤ 0 → σ t = 0 := fun t ht => Real.smoothTransition.zero_of_nonpos ht
  have hσ1 : ∀ t : ℝ, 1 ≤ t → σ t = 1 := fun t ht => Real.smoothTransition.one_of_one_le ht
  have hFx : ∀ k, ContDiff ℝ ∞ fun t => F t (x k) := fun k =>
    hF.contDiff.comp (contDiff_id.prodMk contDiff_const)
  have hFx' : ∀ k, ContDiff ℝ ∞ fun t => F' t (x k) := fun k =>
    hF'.contDiff.comp (contDiff_id.prodMk contDiff_const)
  obtain ⟨Φ, hΦ, hΦi, hΦ0, hΦ1, hΦx, hΦq⟩ :=
    exists_smooth_homotopy H hH hinj hFx hFx' h₀ h₁ hx hq
  -- the time, which rests on the outer thirds, and the three phases
  set ρ : ℝ × ℝ → ℝ := fun p => σ (3 * p.2 - 1)
  have hρ : ContDiff ℝ ∞ ρ := hσs.comp ((contDiff_const.mul contDiff_snd).sub contDiff_const)
  set b : ℝ × ℝ → ℝ := fun p => σ (3 * p.1)
  have hb : ContDiff ℝ ∞ b := hσs.comp (contDiff_const.mul contDiff_fst)
  set b' : ℝ × ℝ → ℝ := fun p => σ (3 - 3 * p.1)
  have hb' : ContDiff ℝ ∞ b' := hσs.comp (contDiff_const.sub (contDiff_const.mul contDiff_fst))
  set w : ℝ × ℝ → ℝ := fun p => σ (3 * p.1 - 1)
  have hw : ContDiff ℝ ∞ w := hσs.comp ((contDiff_const.mul contDiff_fst).sub contDiff_const)
  set c : ι → ℝ × ℝ → ℂ := fun k p => F (b p * ρ p) (x k) + Φ k (3 * p.1 - 1, p.2) +
    F' (b' p * ρ p) (x k) - F (ρ p) (x k) - F' (ρ p) (x k) with hc_def
  set A : ι → ℝ × ℝ → ℝ := fun k p => a k (b p * ρ p) + a' k (b' p * ρ p) -
    w p * a k (ρ p) - (1 - w p) * a' k (ρ p) with hA_def
  have hc : ∀ k, ContDiff ℝ ∞ (c k) := fun k =>
    (((((hFx k).comp (hb.mul hρ)).add ((hΦ k).comp
      (((contDiff_const.mul contDiff_fst).sub contDiff_const).prodMk contDiff_snd))).add
        ((hFx' k).comp (hb'.mul hρ))).sub ((hFx k).comp hρ)).sub ((hFx' k).comp hρ)
  have hA : ∀ k, ContDiff ℝ ∞ (A k) := fun k =>
    ((((hF.contDiff_angle k).comp (hb.mul hρ)).add
      ((hF'.contDiff_angle k).comp (hb'.mul hρ))).sub
        (hw.mul ((hF.contDiff_angle k).comp hρ))).sub
          ((contDiff_const.sub hw).mul ((hF'.contDiff_angle k).comp hρ))
  have hsq : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have hci : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, Injective fun k => c k p := by
    rintro ⟨s, t⟩ -
    rcases le_total s (1 / 3) with hs | hs
    · have e : ∀ k, c k (s, t) = F (b (s, t) * ρ (s, t)) (x k) := fun k => by
        simp only [hc_def, hΦ0 k (3 * s - 1) t (by linarith)]
        simp [ρ, b', ← hσdef, hσ1 (3 - 3 * s) (by linarith)]
        abel
      simp only [e]
      exact (hF.injective _).comp hx'
    rcases le_total s (2 / 3) with hs' | hs'
    · have e : ∀ k, c k (s, t) = Φ k (3 * s - 1, t) := fun k => by
        simp [hc_def, b, b', hσ1 (3 * s) (by linarith), hσ1 (3 - 3 * s) (by linarith)]
        abel
      simp only [e]
      exact hΦi _
    · have e : ∀ k, c k (s, t) = F' (b' (s, t) * ρ (s, t)) (x k) := fun k => by
        simp only [hc_def, hΦ1 k (3 * s - 1) t (by linarith)]
        simp [ρ, b, ← hσdef, hσ1 (3 * s) (by linarith)]
        abel
      simp only [e]
      exact (hF'.injective _).comp hx'
  obtain ⟨R, hR⟩ : ∃ R, ∀ k, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ‖c k p‖ < R := by
    choose C hC using fun k => hsq.exists_bound_of_continuousOn (hc k).continuous.continuousOn
    exact ⟨1 + ∑ k, |C k|, fun k p hp => lt_of_le_of_lt ((hC k p hp).trans ((le_abs_self _).trans
      (Finset.single_le_sum (fun j _ => abs_nonneg (C j)) (Finset.mem_univ k)))) (by linarith)⟩
  obtain ⟨G, hG, hGrest⟩ := FramedPush.exists_isPush c A hc hA hci hR
  have hσσ : ∀ t, σ t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  have hc0 : ∀ k s, c k (s, 0) = x k := fun k s => by
    simp [hc_def, ρ, hσ0 (-1) (by norm_num), hΦx, hF.apply_zero, hF'.apply_zero]
  have hA0 : ∀ k s, A k (s, 0) = 0 := fun k s => by
    simp [hA_def, ρ, hσ0 (-1) (by norm_num), hF.angle_zero, hF'.angle_zero]
  have hρ1 : ∀ s, ρ (s, 1) = 1 := fun s => hσ1 _ (by norm_num)
  have hc1 : ∀ k s, c k (s, 1) =
      F (σ (3 * s)) (x k) + F' (σ (3 - 3 * s)) (x k) - F 1 (x k) := fun k s => by
    simp only [hc_def, hρ1, hΦq, hend, mul_one, b, b']
    abel
  have hA1 : ∀ k s, A k (s, 1) = a k (σ (3 * s)) + a' k (σ (3 - 3 * s)) - a k 1 := fun k s => by
    simp only [hA_def, hρ1, hangle, mul_one, b, b']
    ring
  simp only [hc0, hA0, hc1, hA1, sub_zero, ← hσdef] at hG
  obtain ⟨τ₁, -, h13⟩ : (1 / 3 : ℝ) ∈ σ '' Icc 0 1 :=
    intermediate_value_Icc zero_le_one hσs.continuous.continuousOn
      (by simp [hσdef]; norm_num)
  obtain ⟨τ₂, -, h23⟩ : (2 / 3 : ℝ) ∈ σ '' Icc 0 1 :=
    intermediate_value_Icc zero_le_one hσs.continuous.continuousOn
      (by simp [hσdef]; norm_num)
  have hτ : τ₁ ≤ τ₂ := by
    by_contra! h
    have := Real.smoothTransition.monotone h.le
    rw [← hσdef] at this
    linarith
  have hrest : ∀ s, s = 0 ∨ s = 1 → G s = id := by
    refine fun s hs => funext fun z => hGrest s (fun k t _ => ?_) z
    have e : σ s = s := by
      rcases hs with rfl | rfl
      · exact hσ0 0 le_rfl
      · exact hσ1 1 le_rfl
    show c k (σ s, t) = c k (σ s, 0) ∧ A k (σ s, t) = A k (σ s, 0)
    rw [hc0, hA0, e]
    simp only [hc_def, hA_def, b, b', w, ρ]
    rcases hs with rfl | rfl
    · simp [← hσdef, hσ0, hσ1, hΦ0, hF.apply_zero, hF.angle_zero]
      abel
    · norm_num [← hσdef, hσ0, hσ1, hΦ1, hF'.apply_zero, hF'.angle_zero]
      abel
  refine ⟨G τ₁, G τ₂, ?_, ?_, ?_⟩
  · have h := joined_push hG τ₁ (τ := fun u => τ₁ * (1 - σ u))
      (contDiff_const.mul (contDiff_const.sub hσs))
      (P := fun u => F (σ (3 * σ (τ₁ * (1 - σ u)))))
      (hF.toIsPlaneFamily.reparam (hσs.comp (contDiff_const.mul
        (hσs.comp (contDiff_const.mul (contDiff_const.sub hσs))))))
      (fun u k => by
        have hle : σ (τ₁ * (1 - σ u)) ≤ 1 / 3 := by
          rw [← h13]
          rcases le_total 0 τ₁ with h | h
          · exact Real.smoothTransition.monotone (by nlinarith [(hσσ u).1])
          · exact (hσ0 _ (by nlinarith [(hσσ u).2])).le.trans (hσσ _).1
        rw [hσ1 (3 - 3 * σ (τ₁ * (1 - σ u))) (by linarith)]
        simp only [hend, hangle, add_sub_cancel_right]
        exact ⟨trivial, (hF.carries _ k).2⟩)
      (by simp [hσ0 0 le_rfl])
      (hrest _ (.inl (by simp [hσ1 1 le_rfl])))
      (funext fun z => by simp [hσ1 1 le_rfl, hσ0 0 le_rfl, hF.apply_zero])
    simpa [hσ0 0 le_rfl, h13, hσ1, hend, hangle, show (3 : ℝ) - 1 = 2 by norm_num] using h
  · refine ⟨fun u => G (τ₁ + σ u * (τ₂ - τ₁)),
      IsPlaneFamily.reparam ⟨hG.contDiff, hG.exists_inverse, R, hG.eq_self⟩
        (contDiff_const.add (hσs.mul contDiff_const)), fun u k => ?_,
      by simp [hσ0 0 le_rfl], by simp [hσ1 1 le_rfl]⟩
    obtain ⟨hu0, hu1⟩ := hσσ u
    have h1 := Real.smoothTransition.monotone
      (show τ₁ ≤ τ₁ + σ u * (τ₂ - τ₁) by nlinarith)
    have h2 := Real.smoothTransition.monotone
      (show τ₁ + σ u * (τ₂ - τ₁) ≤ τ₂ by nlinarith)
    have hg := hG.germ (τ₁ + σ u * (τ₂ - τ₁)) k
    have ha := hG.apply_eq (τ₁ + σ u * (τ₂ - τ₁)) k
    rw [← hσdef, h13] at h1
    rw [← hσdef, h23] at h2
    simp only [hσ1 (3 * σ (τ₁ + σ u * (τ₂ - τ₁))) (by linarith),
      hσ1 (3 - 3 * σ (τ₁ + σ u * (τ₂ - τ₁))) (by linarith), hend, hangle,
      add_sub_cancel_right] at hg ha
    refine ⟨ha, 1, one_pos, ?_⟩
    have hd : HasFDerivAt (fun z => F 1 (x k) + (z - x k) * Complex.exp ((a k 1 : ℂ) * Complex.I))
        (Complex.exp ((a k 1 : ℂ) * Complex.I) • ContinuousLinearMap.id ℝ ℂ) (x k) :=
      (((hasFDerivAt_id (x k)).sub_const (x k)).mul_const _).const_add (F 1 (x k))
    rw [one_smul, Filter.EventuallyEq.fderiv_eq hg, hd.fderiv]
    simp
  · have h := joined_push hG τ₂ (τ := fun u => τ₂ + σ u * (1 - τ₂))
      (contDiff_const.add (hσs.mul contDiff_const))
      (P := fun u => F' (σ (3 - 3 * σ (τ₂ + σ u * (1 - τ₂)))))
      (hF'.toIsPlaneFamily.reparam (hσs.comp (contDiff_const.sub (contDiff_const.mul
        (hσs.comp (contDiff_const.add (hσs.mul contDiff_const)))))))
      (fun u k => by
        have hge : 2 / 3 ≤ σ (τ₂ + σ u * (1 - τ₂)) := by
          rw [← h23]
          rcases le_total τ₂ 1 with h | h
          · exact Real.smoothTransition.monotone (by nlinarith [(hσσ u).1])
          · exact (hσσ _).2.trans (hσ1 _ (by nlinarith [(hσσ u).2])).ge
        rw [hσ1 (3 * σ (τ₂ + σ u * (1 - τ₂))) (by linarith)]
        simp only [add_sub_cancel_left]
        exact ⟨trivial, (hF'.carries _ k).2⟩)
      (by simp [hσ0 0 le_rfl])
      (hrest _ (.inr (by simp [hσ1 1 le_rfl])))
      (funext fun z => by simp [hσ1 1 le_rfl, hσ0 0 le_rfl, hF'.apply_zero])
    simpa [hσ0 0 le_rfl, h23, hσ1, hend, hangle, show (3 : ℝ) - 3 * (2 / 3) = 1 by norm_num,
      show (3 : ℝ) * (2 / 3) = 2 by norm_num, show (3 : ℝ) - 2 = 1 by norm_num] using h

end FarTopology.ConformalBlocks.PlanarMotion
