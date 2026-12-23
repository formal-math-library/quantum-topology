/-
Tame families of perturbations at late times.
-/
import Canon.Lemmas.MonopoleFloer.Lines.MovedLabels
import Canon.Lemmas.SeibergWitten.VortexSurface.SmallChange

/-!
# Tame families at late times

Let perturbations of monopole Floer theory be tame all at once. Seen from later and later times they
are so, too, if they look like such perturbations there. Moving one-forms which rest before and after
some time are an example. Two such paths of perturbations may be joined at later and later times.

## Main results

* `FurtherProofs.MonopoleKnot.IsTameFamily.shift_of_eventually_eq`: late times.
* `FurtherProofs.MonopoleKnot.isTameFamily_form_of_eq`: moving one-forms.
* `FurtherProofs.MonopoleKnot.IsTameFamily.join`: joined paths.
-/

open Filter Manifold MonopoleFloer Set
open Real (smoothTransition)
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {m : ℕ∞}

/-- **Tame families at late times** `c n` are tame, if they look like a tame family there. -/
theorem IsTameFamily.shift_of_eventually_eq
    {p q : ℕ → ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y} (hp : IsTameFamily he u m p)
    (hq : IsTameFamily he u m q) {c : ℕ → ℝ}
    (h : ∀ a b, ∀ᶠ n in atTop, ∀ t ∈ Icc a b, p n (t + c n) = q n t) :
    IsTameFamily he u m fun n t => p n (t + c n) where
  smooth n z hz := hp.isSmoothFamily_shift n (c n) hz
  apply_gaugeField n t := hp.apply_gaugeField n (t + c n)
  linear_bound := hp.linear_bound.imp fun _ hB n t => hB n (t + c n)
  covariant_bound R := (hp.covariant_bound R).imp fun C hC n s c' z hc hz hR => by
    simpa only [add_assoc] using hC n (s + c n) c' z hc hz hR
  cauchy j s l z hj hjm hl hz h0 := by
    have h1 := hl.eventually (h (s - 1) (s + 2))
    refine (hq.cauchy j s l z hj hjm hl hz h0).congr' ?_
    rw [← prod_atTop_atTop_eq]
    filter_upwards [h1.prod_mk h1] with i hi
    refine pathNormNat_congr j fun t ht => ?_
    filter_upwards [Ioo_mem_nhds (show -1 < t by linarith [ht.1]) (show t < 2 by linarith [ht.2])]
      with r hr
    have hr' : r + s ∈ Icc (s - 1) (s + 2) := ⟨by linarith [hr.1], by linarith [hr.2]⟩
    simp only [Pi.sub_apply, hi.1 _ hr', hi.2 _ hr']

variable [CompactSpace Y] [T2Space Y]
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)

section Forms

variable {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {l : ℕ → Λ} {l₀ : Λ}
  (hl : Tendsto l atTop (𝓝 l₀))
include hl

omit [T2Space Y] in
/-- Moving one-forms with compact support in the time, which have a factor. -/
private theorem isTameFamily_smul_form {b : Λ → ℝ → Y → Fin 3 → ℝ}
    (hb : IsSmoothFunctionFamily fun p : Λ × ℝ => b p.1 p.2) {β : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β)
    {a c : ℝ} (h : ∀ t ∉ Icc a c, β t = 0) :
    IsTameFamily he u m fun n t _ => (β t • b (l n) t, 0) :=
  isTameFamily_form (J := Icc a c) isCompact_Icc hl (b := fun l t => β t • b l t)
    ((hβ.contMDiff.comp (contDiff_snd.contMDiff.comp contMDiff_fst)).smul hb)
    fun l t ht => by rw [h t ht, zero_smul]

omit [T2Space Y] in
/-- One-forms that do not move are tame all at once. -/
private theorem isTameFamily_form_const {b : Λ → Y → Fin 3 → ℝ} (hb : IsSmoothFunctionFamily b) :
    IsTameFamily he u m fun n _ _ => (b (l n), 0) := by
  have h1 := isTameFamily_smul_form (he := he) (u := u) (m := m) hl (b := fun l _ => b l)
    (hb.comp ((contDiff_fst.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd))
    (β := fun t => smoothTransition (t + 2) * smoothTransition (3 - t)) (a := -2) (c := 3)
    ((smoothTransition.contDiff.comp (by fun_prop)).mul (smoothTransition.contDiff.comp
      (by fun_prop))) fun t ht => by
        rw [mem_Icc, not_and_or, not_le, not_le] at ht
        rcases ht with ht | ht
        · rw [smoothTransition.zero_of_nonpos (x := t + 2) (by linarith), zero_mul]
        · rw [smoothTransition.zero_of_nonpos (x := 3 - t) (by linarith), mul_zero]
  refine h1.of_forall_eq (r := 0) fun n t ht => ?_
  rw [smoothTransition.one_of_one_le (by linarith [ht.1]),
    smoothTransition.one_of_one_le (by linarith [ht.2])]
  simp

include hu hu0

/-- **Moving one-forms** which rest before and after some time are tame all at once. -/
theorem isTameFamily_form_of_eq {b : Λ → ℝ → Y → Fin 3 → ℝ}
    (hb : IsSmoothFunctionFamily fun p : Λ × ℝ => b p.1 p.2) {S : ℝ} (hS : 0 ≤ S)
    (h : ∀ n, ∀ t ≤ -S, b (l n) t = b (l n) (-S)) (h' : ∀ n, ∀ t ≥ S, b (l n) t = b (l n) S) :
    IsTameFamily he u m fun n t _ => (b (l n) t, 0) := by
  have h0 {t : ℝ} (ht : t ≤ 0) := smoothTransition.zero_of_nonpos ht
  have h1 {t : ℝ} (ht : 1 ≤ t) := smoothTransition.one_of_one_le ht
  have hc (t : ℝ) : IsTameFamily he u m fun n _ _ => (b (l n) t, 0) :=
    isTameFamily_form_const hl (b := fun l => b l t)
      (hb.comp (((contDiff_id.prodMk contDiff_const).contMDiff.comp contMDiff_fst).prodMk
        contMDiff_snd))
  have hl' : ContDiff ℝ ∞ fun t => smoothTransition (-t - S) :=
    smoothTransition.contDiff.comp (by fun_prop)
  have hr' : ContDiff ℝ ∞ fun t => smoothTransition (t - S) :=
    smoothTransition.contDiff.comp (by fun_prop)
  have h2 := isTameFamily_smul_form (he := he) (u := u) (m := m) hl hb
    (β := fun t => 1 - smoothTransition (-t - S) - smoothTransition (t - S)) (a := -(S + 1))
    (c := S + 1) ((contDiff_const.sub hl').sub hr') fun t ht => by
      rw [mem_Icc, not_and_or, not_le, not_le] at ht
      rcases ht with ht | ht
      · rw [h1 (t := -t - S) (by linarith), h0 (t := t - S) (by linarith)]
        norm_num
      · rw [h0 (t := -t - S) (by linarith), h1 (t := t - S) (by linarith)]
        norm_num
  convert (h2.add hu hu0 ((hc (-S)).smul_of_eq hu hu0 hl' (R := S + 1) (a := 1) (b := 0)
    (fun t ht => h1 (by linarith)) fun t ht => h0 (by linarith))).add hu hu0
      ((hc S).smul_of_eq hu hu0 hr' (R := S + 1) (a := 0) (b := 1)
        (fun t ht => h0 (by linarith)) fun t ht => h1 (by linarith)) using 1
  funext n t x
  refine Prod.ext (funext fun y => ?_) (by simp)
  rcases le_total t (-S) with ht | ht
  · have h3 := h0 (t := t - S) (by linarith)
    simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, h n t ht, h3]
    module
  rcases le_total S t with ht' | ht'
  · have h3 := h0 (t := -t - S) (by linarith)
    simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, h' n t ht', h3]
    module
  · have h3 := h0 (t := -t - S) (by linarith)
    have h4 := h0 (t := t - S) (by linarith)
    simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, h3, h4]
    module

end Forms

section Join

variable {p q : ℕ → ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y} (hp : IsTameFamily he u m p)
  (hq : IsTameFamily he u m q) {R T : ℝ} {c : ℕ → ℝ} (hT : R < T) (hcT : ∀ n, T + R < c n)
  (hc : Tendsto c atTop atTop) (h : ∀ n, ∀ t > R, ∀ t' < -R, p n t = q n t')
include hu hu0 hp hq hT hcT hc h

/-- **Joined paths**: the perturbations `p n` up to the time `T`, and then `q n`, later by times
`c n` which tend to infinity. -/
theorem IsTameFamily.join :
    IsTameFamily he u m fun n t => if t ≤ T then p n t else q n (t - c n) := by
  let ψ (t : ℝ) : ℝ := smoothTransition ((t - R) / (T - R))
  have hψ : ContDiff ℝ ∞ ψ := smoothTransition.contDiff.comp (by fun_prop)
  have h1 : 0 < T - R := by linarith
  have hψ0 {t : ℝ} (ht : t ≤ R) : ψ t = 0 :=
    smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) h1.le)
  have hψ1 {t : ℝ} (ht : T ≤ t) : ψ t = 1 :=
    smoothTransition.one_of_one_le ((one_le_div h1).2 (by linarith))
  have hrest : IsTameFamily he u m fun n _ => p n (R + 1) :=
    hp.of_forall_eq (r := R + 2) fun n t ht =>
      (h n t (by linarith [ht.1]) (-R - 1) (by linarith)).trans
        (h n (R + 1) (by linarith) (-R - 1) (by linarith)).symm
  have hq' : IsTameFamily he u m fun n t => q n (t + -c n) :=
    hq.shift_of_eventually_eq hrest fun a b => by
      filter_upwards [hc.eventually_gt_atTop (b + R)] with n hn t ht
      exact (h n (R + 1) (by linarith) _ (by linarith [ht.2])).symm
  have h2 {t : ℝ} (ht : t ≤ -max |R| |T|) : ψ t = 0 :=
    hψ0 (by linarith [neg_abs_le R, le_max_left |R| |T|])
  have h3 {t : ℝ} (ht : t ≥ max |R| |T|) : ψ t = 1 :=
    hψ1 (by linarith [le_abs_self T, le_max_right |R| |T|])
  have h4 : (fun n t => if t ≤ T then p n t else q n (t - c n)) = fun n t x =>
      (1 - ψ t) • p n t x + ψ t • q n (t + -c n) x := by
    funext n t x
    rw [← sub_eq_add_neg]
    rcases le_or_gt t R with ht | ht
    · rw [if_pos (ht.trans hT.le), hψ0 ht, sub_zero, one_smul, zero_smul, add_zero]
    rcases le_or_gt t T with ht' | ht'
    · rw [if_pos ht', ← h n t ht (t - c n) (by linarith [hcT n]), ← add_smul, sub_add_cancel,
        one_smul]
    · rw [if_neg ht'.not_ge, hψ1 ht'.le, sub_self, one_smul, zero_smul, zero_add]
  rw [h4]
  exact (hp.smul_of_eq hu hu0 (contDiff_const.sub hψ) (a := 1) (b := 0)
      (fun t ht => by rw [h2 ht, sub_zero]) fun t ht => by rw [h3 ht, sub_self]).add hu hu0
        (hq'.smul_of_eq hu hu0 hψ (fun _ => h2) fun _ => h3)

/-- **Joined paths, seen from the later one.** -/
theorem IsTameFamily.join_shift :
    IsTameFamily he u m fun n t => if t + c n ≤ T then p n (t + c n) else q n (t + c n - c n) :=
  (hp.join hu hu0 hq hT hcT hc h).shift_of_eventually_eq hq fun a b => by
    filter_upwards [hc.eventually_gt_atTop (T - a)] with n hn t ht
    rw [if_neg (by linarith [ht.1]), add_sub_cancel_right]

omit hq hT hcT hc h in
/-- Products of tame families with numbers which converge. -/
theorem IsTameFamily.smul_of_tendsto {a : ℕ → ℝ} {a₀ : ℝ} (ha : Tendsto a atTop (𝓝 a₀)) :
    IsTameFamily he u m fun n t x => a n • p n t x := by
  obtain ⟨B, hB⟩ := (Metric.isBounded_range_of_tendsto a ha).exists_norm_le
  refine hp.smul hu hu0 (β := fun n _ => a n) (β₀ := fun _ => a₀) (fun _ => contDiff_const)
    (fun k => ⟨B, fun n t => ?_⟩) fun k => ?_
  · have hB0 := (norm_nonneg _).trans (hB (a n) (mem_range_self n))
    rw [iteratedDeriv_const]
    split_ifs
    exacts [hB _ (mem_range_self n), abs_zero.trans_le hB0]
  · have h1 (b : ℝ) : (iteratedDeriv k fun _ : ℝ => b) = fun _ => if k = 0 then b else 0 :=
      funext fun t => iteratedDeriv_const
    simp only [h1]
    refine (tendstoUniformlyOn_univ.1
      (Tendsto.tendstoUniformlyOn_const ?_ univ)).tendstoLocallyUniformly
    split_ifs
    exacts [ha, tendsto_const_nhds]

end Join

end FurtherProofs.MonopoleKnot
