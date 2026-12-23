/-
Uniquely solvable bordered equations stay so, with one bound, under small corrections of their
pairs.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.MovingStability
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.GluedModel

/-!
# Stability of bordered equations

Let the pairs of right hand sides and solutions of two moving equations be identified up to a
small correction.  Then a bordered equation over one is uniquely solvable as soon as that over the
other is, with one bound, and also after small changes of the term and of the vectors.

## Main results

* `FarTopology.InstantonClosed.IsSolutionOperator.exists_of_correction`: one small correction.
* `FarTopology.InstantonClosed.IsSolutionOperator.eventually_of_correction`: along a filter.
-/

open Set Filter Topology
open scoped RealInnerProductSpace BoundedContinuousFunction
open FarTopology.InstantonClosed.Cylinder

noncomputable section

namespace FarTopology.InstantonClosed

variable {ι S H P Y : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {i : S →ₗ[ℝ] H} {l : Filter ι}
  {A₀ A : ℝ → S →ₗ[ℝ] H} {B₀ B : ℝ →ᵇ (H →L[ℝ] H)} {Ψ₀ Ψ : P →L[ℝ] (ℝ →ᵇ H)}
  {Q : (ℝ →ᵇ H) →L[ℝ] Y} {M : P →L[ℝ] Y} {R₀ : (ℝ →ᵇ H) × Y →L[ℝ] (ℝ →ᵇ H) × P}
  {N : ((ℝ →ᵇ H) × (ℝ →ᵇ H)) →L[ℝ] ((ℝ →ᵇ H) × (ℝ →ᵇ H))} {δ : ℝ}

/-- The homogeneous corrected equation has only the trivial solution. -/
theorem IsSolutionOperator.eq_zero_of_correction (h : IsSolutionOperator i A₀ B₀ Ψ₀ Q M R₀)
    (hN : ‖N‖ ≤ δ) (hfrom : ∀ p ∈ weakGraph i A B₀, p - N p ∈ weakGraph i A₀ B₀)
    (hB : ‖B - B₀‖ ≤ δ) (hΨ : ‖Ψ - Ψ₀‖ ≤ δ) (hδ1 : δ ≤ 1)
    (hδ : δ * (‖R₀‖ * (2 + (1 + ‖Q‖) * (‖Ψ₀‖ + 3)) + (‖Ψ₀‖ + 3)) ≤ 1 / 2)
    {v : ℝ →ᵇ H} {p : P} (hv : IsWeakPath i A B ⇑(-Ψ p) v) (hy : Q v + M p = 0) :
    v = 0 ∧ p = 0 := by
  have hδ0 : 0 ≤ δ := (norm_nonneg N).trans hN
  set m := ‖Ψ₀‖ + 3
  have hm : 0 ≤ m := by positivity
  set z : (ℝ →ᵇ H) × (ℝ →ᵇ H) := (-Ψ p + mulOp (B₀ - B) v, v) with hz
  have hmem : z ∈ weakGraph i A B₀ := mem_weakGraph.2 (by
    convert hv.change ⇑B₀ using 1
    funext t
    simp)
  have h0 : IsWeakPath i A₀ B₀ ⇑((z - N z).1 + Ψ₀ p - Ψ₀ p) (z - N z).2 := by
    rw [add_sub_cancel_right]
    exact mem_weakGraph.1 (hfrom z hmem)
  have heq : ((z - N z).2, p) = R₀ ((z - N z).1 + Ψ₀ p, -Q (N z).2) := (h _ _).1 ⟨h0, by
    simp [z, map_sub]
    rw [sub_add_eq_add_sub, hy, zero_sub]⟩
  set s := max ‖v‖ ‖p‖
  have hs : 0 ≤ s := (norm_nonneg v).trans (le_max_left _ _)
  have hvs : ‖v‖ ≤ s := le_max_left _ _
  have hps : ‖p‖ ≤ s := le_max_right _ _
  have hBv : ‖mulOp (B₀ - B) v‖ ≤ δ * s :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul ((norm_mulOp_le _).trans ((norm_sub_rev (E := ℝ →ᵇ (H →L[ℝ] H)) _ _).le.trans hB))
        hvs (norm_nonneg _) hδ0)
  have hΨp : ‖(Ψ₀ - Ψ) p‖ ≤ δ * s :=
    ((Ψ₀ - Ψ).le_opNorm _).trans
      (mul_le_mul ((norm_sub_rev (E := P →L[ℝ] ℝ →ᵇ H) _ _).le.trans hΨ) hps (norm_nonneg _) hδ0)
  have hzn : ‖z‖ ≤ m * s := by
    refine max_le ?_ (hvs.trans (le_mul_of_one_le_left hs
      (by simp only [m]; linarith [norm_nonneg Ψ₀])))
    have e1 : -Ψ p = (Ψ₀ - Ψ) p - Ψ₀ p := by simp
    show ‖-Ψ p + _‖ ≤ _
    rw [e1]
    refine (norm_add_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add hΨp
      ((Ψ₀.le_opNorm p).trans (mul_le_mul_of_nonneg_left hps (norm_nonneg Ψ₀))))) hBv).trans ?_)
    simp only [m]
    linarith [mul_le_mul_of_nonneg_right hδ1 hs]
  have hNz : ‖N z‖ ≤ δ * (m * s) := (N.le_opNorm z).trans (mul_le_mul hN hzn (norm_nonneg z) hδ0)
  have hrhs : ‖((z - N z).1 + Ψ₀ p, -Q (N z).2)‖ ≤ δ * ((2 + (1 + ‖Q‖) * m) * s) := by
    refine max_le ?_ ?_
    · have e2 : (z - N z).1 + Ψ₀ p = (Ψ₀ - Ψ) p + mulOp (B₀ - B) v - (N z).1 := by
        simp [z]
        abel
      show ‖(z - N z).1 + Ψ₀ p‖ ≤ _
      rw [e2]
      refine (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add hΨp hBv))
        ((norm_fst_le _).trans hNz)).trans ?_)
      linarith [mul_nonneg (norm_nonneg Q) (mul_nonneg hδ0 (mul_nonneg hm hs))]
    · show ‖-Q (N z).2‖ ≤ _
      rw [norm_neg]
      refine (Q.le_opNorm _).trans
        ((mul_le_mul_of_nonneg_left ((norm_snd_le _).trans hNz) (norm_nonneg Q)).trans ?_)
      linarith [mul_nonneg hδ0 (mul_nonneg hm hs), mul_nonneg hδ0 hs]
  have hR : ‖((z - N z).2, p)‖ ≤ ‖R₀‖ * (δ * ((2 + (1 + ‖Q‖) * m) * s)) := by
    rw [heq]
    exact (R₀.le_opNorm _).trans (mul_le_mul_of_nonneg_left hrhs (norm_nonneg R₀))
  have hs2 : s ≤ δ * (‖R₀‖ * (2 + (1 + ‖Q‖) * m) + m) * s := by
    refine max_le ?_ ((le_max_right _ _).trans (hR.trans ?_))
    · have e3 : v = (z - N z).2 + (N z).2 := by simp [z]
      conv_lhs => rw [e3]
      refine (norm_add_le _ _).trans ((add_le_add ((le_max_left _ _).trans hR)
        ((norm_snd_le _).trans hNz)).trans_eq ?_)
      ring
    · linarith [mul_nonneg hδ0 (mul_nonneg hm hs)]
  have hs3 : s ≤ 1 / 2 * s := hs2.trans (mul_le_mul_of_nonneg_right hδ hs)
  exact ⟨norm_le_zero_iff.1 (by linarith), norm_le_zero_iff.1 (by linarith)⟩

/-- **One small correction.**  The bordered equation of the corrected pairs is uniquely solvable,
with a bound from that of the first. -/
theorem IsSolutionOperator.exists_of_correction [CompleteSpace H] [CompleteSpace Y]
    (h : IsSolutionOperator i A₀ B₀ Ψ₀ Q M R₀) (hN : ‖N‖ ≤ δ)
    (hto : ∀ p ∈ weakGraph i A₀ B₀, p + N p ∈ weakGraph i A B₀)
    (hfrom : ∀ p ∈ weakGraph i A B₀, p - N p ∈ weakGraph i A₀ B₀)
    (hB : ‖B - B₀‖ ≤ δ) (hΨ : ‖Ψ - Ψ₀‖ ≤ δ) (hδ1 : δ ≤ 1)
    (hδ : δ * (‖R₀‖ * (2 + (1 + ‖Q‖) * (‖Ψ₀‖ + 3)) + (‖Ψ₀‖ + 3)) ≤ 1 / 2)
    (hδ' : δ * ((3 + ‖Q‖) * (1 + ‖Ψ₀‖) + 1) * (‖R₀‖ + 1) ≤ 1 / 2) :
    ∃ R, ‖R‖ ≤ 6 * (1 + ‖Ψ₀‖) * (‖R₀‖ + 1) ∧ IsSolutionOperator i A B Ψ Q M R := by
  have hδ0 : 0 ≤ δ := (norm_nonneg N).trans hN
  set b := (1 + ‖Ψ₀‖) * (‖R₀‖ + 1) with hbdef
  have hb : 0 ≤ b := by positivity
  set P₀ : (ℝ →ᵇ H) × Y →L[ℝ] (ℝ →ᵇ H) × (ℝ →ᵇ H) :=
    (ContinuousLinearMap.fst ℝ _ _ - Ψ₀ ∘L ContinuousLinearMap.snd ℝ _ _ ∘L R₀).prod
      (ContinuousLinearMap.fst ℝ _ _ ∘L R₀)
  have hP : ∀ w, ‖P₀ w‖ ≤ b * ‖w‖ := fun w => by
    have h1 := R₀.le_opNorm w
    refine max_le ((norm_sub_le _ _).trans ((add_le_add (norm_fst_le w)
      ((Ψ₀.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((norm_snd_le _).trans h1)
        (norm_nonneg Ψ₀)))).trans ?_)) ((norm_fst_le _).trans (h1.trans ?_)) <;>
    · simp only [b]
      linarith [mul_nonneg (norm_nonneg R₀) (norm_nonneg w), norm_nonneg w,
        mul_nonneg (norm_nonneg Ψ₀) (mul_nonneg (norm_nonneg R₀) (norm_nonneg w)),
        mul_nonneg (norm_nonneg Ψ₀) (norm_nonneg w)]
  set C := P₀ + N ∘L P₀
  have hNw : ∀ w, ‖N (P₀ w)‖ ≤ δ * (b * ‖w‖) := fun w =>
    (N.le_opNorm _).trans (mul_le_mul hN (hP w) (norm_nonneg _) hδ0)
  have hC : ∀ w, ‖C w‖ ≤ 2 * (b * ‖w‖) := fun w =>
    (norm_add_le _ _).trans ((add_le_add (hP w) (hNw w)).trans
      (by linarith [mul_le_mul_of_nonneg_right hδ1 (mul_nonneg hb (norm_nonneg w))]))
  set X : (ℝ →ᵇ H) × Y →L[ℝ] (ℝ →ᵇ H) × P :=
    (ContinuousLinearMap.snd ℝ _ _ ∘L C).prod (ContinuousLinearMap.snd ℝ _ _ ∘L R₀)
  set D : (ℝ →ᵇ H) × Y →L[ℝ] (ℝ →ᵇ H) × Y :=
    (ContinuousLinearMap.fst ℝ _ _ ∘L C + mulOp (B - B₀) ∘L ContinuousLinearMap.snd ℝ _ _ ∘L C +
        Ψ ∘L ContinuousLinearMap.snd ℝ _ _ ∘L R₀).prod
      (Q ∘L ContinuousLinearMap.snd ℝ _ _ ∘L C + M ∘L ContinuousLinearMap.snd ℝ _ _ ∘L R₀)
  have hE : ∀ w, ‖D w - w‖ ≤ 1 / 2 * ‖w‖ := fun w => by
    obtain ⟨-, hy⟩ := h.apply w
    have h1 : (D w - w).1 = (N (P₀ w)).1 + mulOp (B - B₀) (C w).2 + (Ψ - Ψ₀) (R₀ w).2 := by
      simp [D, C, P₀]
      abel
    have h2 : (D w - w).2 = Q (N (P₀ w)).2 := by
      simp [D, C, P₀]
      rw [← hy]
      abel
    have hb' : ‖mulOp (B - B₀) (C w).2‖ ≤ δ * (2 * (b * ‖w‖)) :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul ((norm_mulOp_le _).trans hB) ((norm_snd_le _).trans (hC w))
          (norm_nonneg _) hδ0)
    have hp : ‖(Ψ - Ψ₀) (R₀ w).2‖ ≤ δ * (‖R₀‖ * ‖w‖) :=
      ((Ψ - Ψ₀).le_opNorm _).trans (mul_le_mul hΨ ((norm_snd_le _).trans (R₀.le_opNorm w))
        (norm_nonneg _) hδ0)
    have hq : ‖Q (N (P₀ w)).2‖ ≤ ‖Q‖ * (δ * (b * ‖w‖)) :=
      (Q.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left ((norm_snd_le _).trans (hNw w)) (norm_nonneg Q))
    have hsmall := mul_le_mul_of_nonneg_right hδ' (norm_nonneg w)
    rw [Prod.norm_def, h1, h2]
    refine max_le (norm_add₃_le.trans
      ((add_le_add_three ((norm_fst_le _).trans (hNw w)) hb' hp).trans ?_)) (hq.trans ?_) <;>
    · simp only [b] at hb ⊢
      linarith [mul_nonneg (mul_nonneg hδ0 hb) (norm_nonneg w),
        mul_nonneg (norm_nonneg Q) (mul_nonneg (mul_nonneg hδ0 hb) (norm_nonneg w)),
        mul_nonneg hδ0 (norm_nonneg w),
        mul_nonneg (mul_nonneg hδ0 (norm_nonneg R₀)) (norm_nonneg w)]
  have hE1 : ‖1 - D‖ < 1 := by
    refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun w => ?_)
      (by norm_num : (1 : ℝ) / 2 < 1)
    rw [sub_apply, one_apply_eq_self, norm_sub_rev]
    exact hE w
  set U := Units.oneSub (1 - D) hE1
  have hU : (U : (ℝ →ᵇ H) × Y →L[ℝ] (ℝ →ᵇ H) × Y) = D := by simp [U]
  have hsol : ∀ g, IsWeakPath i A B ⇑((D g).1 - Ψ (X g).2) (X g).1 ∧
      Q (X g).1 + M (X g).2 = (D g).2 := fun g => by
    refine ⟨?_, by simp [D, X]⟩
    have hweak := mem_weakGraph.1 (hto (P₀ g) (mem_weakGraph.2 (h.apply g).1))
    convert hweak.change ⇑B using 1
    funext t
    simp [D, X, C, map_add]
    abel
  refine ⟨X ∘L (↑U⁻¹ : (ℝ →ᵇ H) × Y →L[ℝ] (ℝ →ᵇ H) × Y),
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_, fun w y => ?_⟩
  all_goals
    obtain ⟨g, hg⟩ : ∃ g, g = (↑U⁻¹ : (ℝ →ᵇ H) × Y →L[ℝ] (ℝ →ᵇ H) × Y) w := ⟨_, rfl⟩
    have hDg : D g = w := by rw [hg, ← hU, ← mul_apply_eq_comp, U.mul_inv, one_apply_eq_self]
    rw [ContinuousLinearMap.comp_apply, ← hg]
  · have hgw : ‖g‖ ≤ 2 * ‖w‖ := by
      have := hE g
      rw [hDg] at this
      linarith [norm_le_norm_add_norm_sub' g w, norm_sub_rev g w]
    refine max_le (((norm_snd_le _).trans (hC g)).trans ?_)
      (((norm_snd_le _).trans (R₀.le_opNorm g)).trans ?_)
    · rw [show 6 * (1 + ‖Ψ₀‖) * (‖R₀‖ + 1) = 6 * b by simp only [b]; ring]
      linarith [mul_le_mul_of_nonneg_left hgw hb, mul_nonneg hb (norm_nonneg w)]
    · have hR0 : ‖R₀‖ ≤ b := by
        simp only [b]
        linarith [norm_nonneg Ψ₀, mul_nonneg (norm_nonneg Ψ₀) (norm_nonneg R₀)]
      rw [show 6 * (1 + ‖Ψ₀‖) * (‖R₀‖ + 1) = 6 * b by simp only [b]; ring]
      linarith [mul_le_mul hR0 hgw (norm_nonneg g) hb, mul_nonneg hb (norm_nonneg w)]
  · have hXg := hsol g
    rw [hDg] at hXg
    refine ⟨fun hy => sub_eq_zero.1 (Prod.mk_eq_zero.2
      (h.eq_zero_of_correction (v := (y - X g).1) (p := (y - X g).2) hN hfrom hB hΨ hδ1 hδ
        ?_ ?_)), fun hy => hy ▸ hXg⟩
    · convert hy.1.sub hXg.1 using 1 <;> funext t <;> simp
    · simp only [Prod.fst_sub, Prod.snd_sub, map_sub]
      rw [sub_add_sub_comm, hy.2, hXg.2, sub_self]

/-- **Bordered equations stay uniquely solvable, with one bound**, where the pairs of the moving
equation are identified by small corrections and the term and the vectors move little. -/
theorem IsSolutionOperator.eventually_of_correction [CompleteSpace H] [CompleteSpace Y]
    {A : ι → ℝ → S →ₗ[ℝ] H} {B : ι → ℝ →ᵇ (H →L[ℝ] H)} {Ψ : ι → P →L[ℝ] (ℝ →ᵇ H)}
    (h : IsSolutionOperator i A₀ B₀ Ψ₀ Q M R₀) (hB : Tendsto B l (𝓝 B₀))
    (hΨ : Tendsto Ψ l (𝓝 Ψ₀))
    (hcorr : ∀ δ > 0, ∀ᶠ x in l, ∃ N : ((ℝ →ᵇ H) × (ℝ →ᵇ H)) →L[ℝ] ((ℝ →ᵇ H) × (ℝ →ᵇ H)),
      ‖N‖ < δ ∧ (∀ p ∈ weakGraph i A₀ B₀, p + N p ∈ weakGraph i (A x) B₀) ∧
        ∀ p ∈ weakGraph i (A x) B₀, p - N p ∈ weakGraph i A₀ B₀) :
    ∃ c, 0 ≤ c ∧ ∀ᶠ x in l, ∃ R, ‖R‖ ≤ c ∧
      IsSolutionOperator i (A x) (B x) (Ψ x) Q M R := by
  obtain ⟨K, hK⟩ : ∃ K, K = ((3 + ‖Q‖) * (1 + ‖Ψ₀‖) + 1) * (‖R₀‖ + 1) +
      (‖R₀‖ * (2 + (1 + ‖Q‖) * (‖Ψ₀‖ + 3)) + (‖Ψ₀‖ + 3)) + 1 := ⟨_, rfl⟩
  obtain ⟨δ, hδdef⟩ : ∃ δ, δ = 1 / (2 * K) := ⟨_, rfl⟩
  have hK1 : 1 ≤ K := by
    rw [hK]
    exact le_add_of_nonneg_left (by positivity)
  have hδ : 0 < δ := by rw [hδdef]; positivity
  have hle : ∀ a, a ≤ K → δ * a ≤ 1 / 2 := fun a ha =>
    (mul_le_mul_of_nonneg_left ha hδ.le).trans_eq (by rw [hδdef]; field_simp)
  refine ⟨6 * (1 + ‖Ψ₀‖) * (‖R₀‖ + 1), by positivity, ?_⟩
  filter_upwards [hcorr δ hδ,
    ((tendsto_iff_norm_sub_tendsto_zero (E := ℝ →ᵇ (H →L[ℝ] H))).1 hB).eventually
      (eventually_le_nhds hδ),
    ((tendsto_iff_norm_sub_tendsto_zero (E := P →L[ℝ] ℝ →ᵇ H)).1 hΨ).eventually
      (eventually_le_nhds hδ)]
    with x ⟨N, hN, hto, hfrom⟩ hBx hΨx
  refine h.exists_of_correction hN.le hto hfrom hBx hΨx ?_ (hle _ ?_) ?_
  · linarith [hle 1 hK1]
  · rw [hK]
    linarith [show 0 ≤ ((3 + ‖Q‖) * (1 + ‖Ψ₀‖) + 1) * (‖R₀‖ + 1) by positivity]
  · rw [mul_assoc]
    refine hle _ ?_
    rw [hK]
    linarith [show 0 ≤ ‖R₀‖ * (2 + (1 + ‖Q‖) * (‖Ψ₀‖ + 3)) + (‖Ψ₀‖ + 3) by positivity]

end FarTopology.InstantonClosed

end
