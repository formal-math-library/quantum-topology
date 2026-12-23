/-
Short steps along smooth families of one-forms.
-/
import Canon.Lemmas.MonopoleFloer.Lines.MovedLabels
import Canon.Lemmas.MonopoleFloer.Lines.ShortSteps
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Limits.NeckFamily
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NeckJets

/-!
# Labels along short steps

Let the labels of pairs not rise along the trajectories for one member of a smooth family of
one-forms.  Then they do not rise along the trajectories for short steps near this member either,
also if the family is curved: such a step is a blend of the one-forms at its ends, up to a small
one-form.

## Main results

* `FurtherProofs.MonopoleKnot.eventually_isSmallForm`: one-forms which tend to zero are small.
* `FurtherProofs.MonopoleKnot.KeepsLabels.exists_forall_step`: **short steps keep the labels.**
-/

open Filter MonopoleFloer Set
open Real (smoothTransition)
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- A smooth transition from one weight to the other one. -/
private theorem exists_isWeightFamily : ∃ B, IsWeightFamily B (fun _ : Fin 1 => 0)
    ![fun r => 1 - smoothTransition r, smoothTransition] := by
  have hs : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  choose B hB using SeibergWitten.HeegaardPlug.exists_abs_iteratedDeriv_smoothTransition_le
  refine ⟨fun k => 1 + B k, ?_, ?_, fun r => ?_, ?_, ?_⟩
  · exact Fin.forall_fin_two.2 ⟨contDiff_const.sub hs, hs⟩
  · exact Fin.forall_fin_two.2 ⟨fun r => sub_nonneg.2 (smoothTransition.le_one r),
      smoothTransition.nonneg⟩
  · simp
  · refine Fin.forall_fin_two.2 ⟨fun k r => ?_, fun k r => (hB k r).trans (by simp)⟩
    obtain _ | k := k
    · have h1 := smoothTransition.nonneg r
      have h2 := smoothTransition.le_one r
      have h3 := (abs_nonneg _).trans (hB 0 0)
      simp only [iteratedDeriv_zero, Matrix.cons_val_zero]
      rw [abs_of_nonneg (by linarith)]
      linarith
    · have h1 : iteratedDeriv (k + 1) (fun r => 1 - smoothTransition r) r =
          -iteratedDeriv (k + 1) smoothTransition r := by
        rw [iteratedDeriv_const_sub k.succ_pos, iteratedDeriv_neg]
      exact (congrArg _ h1).trans_le ((abs_neg _).trans_le ((hB _ r).trans (by simp)))
  · have h1 {r : ℝ} (hr : r ∉ Icc (0 : ℝ) (0 + 1)) : deriv smoothTransition r = 0 := by
      rcases not_and_or.1 hr with h | h
      · have h1 : smoothTransition =ᶠ[𝓝 r] fun _ => 0 := (gt_mem_nhds (not_le.1 h)).mono fun r hr =>
          smoothTransition.zero_of_nonpos hr.le
        rw [h1.deriv_eq, deriv_const]
      · have h1 : smoothTransition =ᶠ[𝓝 r] fun _ => 1 := (lt_mem_nhds (not_le.1 h)).mono fun r hr =>
          smoothTransition.one_of_one_le (by linarith)
        rw [h1.deriv_eq, deriv_const]
    exact Fin.forall_fin_two.2 ⟨fun {r} hr => (deriv_const_sub 1).trans
      (neg_eq_zero.2 (h1 (hr 0))), fun {r} hr => h1 (hr 0)⟩

section

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x} [CompactSpace Y] [T2Space Y]
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}

include he in
/-- **One-forms which tend to zero** are small. -/
theorem eventually_isSmallForm {b : ℕ → ℝ → Y → Fin 3 → ℝ}
    (hb : ∀ n, ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => b n p.1 p.2)
    (h : TendsToPath e univ (fun n t => (b n t, 0)) 0) {N : ℕ} {c : Fin N → ℝ}
    (hc : ∀ n t, (∀ j, t ∉ Icc (c j) (c j + 1)) → b n t = 0) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ n in atTop, IsSmallForm e ρ c (b n) := by
  have hs (n : ℕ) : IsSmoothFamily fun t => ((b n t, 0) : MonopoleFloer.Field Y) :=
    ⟨hb n, contMDiff_const⟩
  have h0 : IsSmoothFamily (0 : ℝ → MonopoleFloer.Field Y) := ⟨contMDiff_const, contMDiff_const⟩
  have hsj (j n : ℕ) := MonopoleFloer.isSmoothFamily_timeDeriv (hs n) j
  have hd (j : ℕ) : timeDeriv j (0 : ℝ → MonopoleFloer.Field Y) = 0 := funext fun t =>
    Prod.ext (funext fun y => by simp [timeDeriv]) (funext fun y => by simp [timeDeriv])
  have hj (j : ℕ) : TendsToPath e univ (fun n => timeDeriv j fun t => (b n t, 0)) 0 := by
    induction j with
    | zero =>
      have h1 (z : ℝ → MonopoleFloer.Field Y) : timeDeriv 0 z = z := funext fun t => by
        simp only [timeDeriv, iteratedDeriv_zero]
      simpa only [h1] using h
    | succ j ih =>
      have h1 := ih.timeDeriv (he := he) (hsj j) h0
      simpa only [← timeDeriv_succ, hd] using h1
  obtain ⟨S, hS⟩ := (Set.finite_range fun j => |c j|).bddAbove
  have key (j k : ℕ) : ∀ᶠ n in atTop, ∀ t,
      fieldNorm e k (timeDeriv j (fun s => (b n s, 0)) t) ≤ ρ := by
    filter_upwards [(hj j).eventually_fieldNorm_le he (hsj j) h0 (mem_univ (-|S| - 2))
      (mem_univ (|S| + 2)) (by linarith [abs_nonneg S]) k hρ] with n hn t
    by_cases ht : t ∈ Icc (-|S| - 2) (|S| + 2)
    · simpa using hn t ht
    · have h1 : (fun s => ((b n s, 0) : MonopoleFloer.Field Y)) =ᶠ[𝓝 t] 0 := by
        filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds ht] with s hs
        refine Prod.ext (hc n s fun j hj => hs ?_) rfl
        have h1 := abs_le.1 ((hS ⟨j, rfl⟩).trans (le_abs_self S))
        exact ⟨by linarith [h1.1, hj.1], by linarith [h1.2, hj.2]⟩
      have h2 : timeDeriv j (fun s => ((b n s, 0) : MonopoleFloer.Field Y)) t =
          timeDeriv j (0 : ℝ → MonopoleFloer.Field Y) t :=
        Prod.ext (funext fun y => (h1.fun_comp fun x => x.1 y).iteratedDeriv_eq j)
          (funext fun y => (h1.fun_comp fun x => x.2 y).iteratedDeriv_eq j)
      rw [h2, hd, Pi.zero_apply, fieldNorm_zero_right]
      exact hρ.le
  have h1 := (eventually_all_finset (Finset.range (⌊ρ⁻¹⌋₊ + 1))).2 fun j _ =>
    (eventually_all_finset (Finset.range (⌊ρ⁻¹⌋₊ + 1))).2 fun k _ => key j k
  filter_upwards [h1] with n hn
  refine ⟨hb n, fun j k t hjk => hn j ?_ k ?_ t, fun {t} ht => hc n t ht⟩
  all_goals
    refine Finset.mem_range_succ_iff.2 (Nat.le_floor (le_trans ?_ hjk))
    simp

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

include he in
/-- One-forms that depend smoothly on a parameter. -/
theorem tendsToPath_form {F : V → ℝ → Y → Fin 3 → ℝ} (hF : ContMDiff (𝓘(ℝ, V).prod
      (𝓘(ℝ).prod (𝓡 3))) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : V × ℝ × Y => F p.1 p.2.1 p.2.2)
    {s : ℕ → V} {t : V} (hs : Tendsto s atTop (𝓝 t)) :
    TendsToPath e univ (fun n r => (F (s n) r, 0)) fun r => (F t r, 0) := by
  have h1 (v : V) : IsSmoothFamily fun r => ((F v r, 0) : MonopoleFloer.Field Y) :=
    ⟨hF.comp (contMDiff_const.prodMk contMDiff_id), contMDiff_const⟩
  refine tendsToPath_of_isSupClose he (fun n => h1 _) (h1 t) fun a _ b _ k => ?_
  exact isSupClose_of_contMDiff (InstantonFloer.isLocalFrameOn_cylinderFrame he)
    (f := fun p : V × ℝ × Y => (F p.1 p.2.1 p.2.2, 0)) (hF.prodMk_space contMDiff_const) hs
      (isCompact_Icc.prod isCompact_univ) k

variable {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {f : V → Y → Fin 3 → ℝ}
  (hf : ContMDiff (𝓘(ℝ, V).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : V × Y => f p.1 p.2) {t : V}
  (hft : IsTame he u fun _ => (f t, 0))
include hu hu0 hf hft

/-- **One-forms which converge** and do not move are a tame family. -/
theorem isTameFamily_form_const {s : ℕ → V} (hs : Tendsto s atTop (𝓝 t)) :
    IsTameFamily he u ⊤ fun n _ _ => (f (s n), 0) := by
  let β (r : ℝ) : ℝ := smoothTransition (r + 3) * smoothTransition (4 - r)
  have hβ : ContDiff ℝ ∞ β := by
    unfold β
    fun_prop
  have h1 : ContMDiff (𝓘(ℝ, V × ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞
      fun p : (V × ℝ) × Y => β p.1.2 • (f p.1.1 p.2 - f t p.2) :=
    ((hβ.comp contDiff_snd).contMDiff.comp contMDiff_fst).smul
      ((hf.comp ((contDiff_fst.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)).sub
        (hf.comp (contMDiff_const.prodMk contMDiff_snd)))
  have h2 : IsTameFamily he u ⊤ fun n r _ => (β r • (f (s n) - f t), 0) :=
    isTameFamily_form (isCompact_Icc (a := -3) (b := 4)) hs (b := fun v r => β r • (f v - f t)) h1
      fun v r hr => by
        have h3 : β r = 0 := by
          rcases not_and_or.1 hr with h | h
          · exact mul_eq_zero_of_left (smoothTransition.zero_of_nonpos (by linarith)) _
          · exact mul_eq_zero_of_right _ (smoothTransition.zero_of_nonpos (by linarith))
        rw [h3, zero_smul]
  have h3 : IsTameFamily he u ⊤ fun n _ _ => (f (s n) - f t, 0) :=
    h2.of_forall_eq (r := 0) fun n r hr => by
      have h3 : β r = 1 := by
        show smoothTransition (r + 3) * smoothTransition (4 - r) = 1
        rw [smoothTransition.one_of_one_le (by linarith [hr.1]),
          smoothTransition.one_of_one_le (by linarith [hr.2]), one_mul]
      simp only [h3, one_smul]
  simpa using (isTameFamily_const he hu hu0 hft).add hu hu0 h3

end

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x} [CompactSpace Y] [T2Space Y]
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x}

omit [CompactSpace Y] [T2Space Y] in
/-- One perturbation, written several times. -/
private theorem keepsLabels_const {κ Λ : Type*} [Fintype κ] [Preorder Λ]
    {lab : Λ → Set (MonopoleFloer.Field Y)} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
    {E ρ : ℝ} {N : ℕ} (h : KeepsLabels he u lab (fun _ : Unit => q) (fun _ => 1) N ρ E)
    (B : ℕ → ℝ) : KeepsLabels he u lab (fun _ : κ => q) B N ρ E where
  exists_mem {w x} _ hw hx h1 := h.exists_mem (w := fun _ => 1) (fun _ => zero_le_one) (by simp)
    (by simpa [← Finset.sum_smul, hw] using hx) h1
  exists_le := by
    rintro p z l ⟨c, w, b, hw, hb, hp⟩ hz hE hl
    refine h.exists_le ⟨c, fun _ _ => 1, b, ⟨fun _ => contDiff_const, fun _ _ => zero_le_one,
      fun _ => by simp, fun _ k t => ?_, fun _ _ _ => deriv_const _ _⟩, hb, fun t x => ?_⟩ hz hE hl
    · rw [iteratedDeriv_const]
      split_ifs <;> simp
    · rw [hp, ← Finset.sum_smul, hw.sum_eq_one]
      simp

variable (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : V → Y → Fin 3 → ℝ}
  (hf : ContMDiff (𝓘(ℝ, V).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : V × Y => f p.1 p.2) {t : V}
  (hft : IsTame he u fun _ => (f t, 0))
include hu hu0 hf hft

/-- **Short steps keep labels.** -/
theorem KeepsLabels.exists_forall_step {Λ : Type*} [Preorder Λ]
    {lab : Λ → Set (MonopoleFloer.Field Y)} (hlab : IsLabelling he u lab) {E : ℝ}
    (h : KeepsLabels he u lab (fun (_ : Unit) _ => (f t, 0)) (fun _ => 1) 1 0 E) :
    ∃ δ > 0, ∀ s s', ‖s - t‖ ≤ δ → ‖s' - t‖ ≤ δ → ∀ {z : ℝ → MonopoleFloer.Field Y} {l : Λ},
      IsFlowOn he u (fun r _ => (f ((TimeLine.step s s').toFun r), 0)) univ z →
      (∀ a b, a ≤ b → ∫ r in a..b, fieldNorm e 0 (timeDeriv 1 z r) ^ 2 ≤ E) →
      (∀ᶠ r in atBot, z r ∈ lab l) → ∃ m ≤ l, ∀ᶠ r in atTop, z r ∈ lab m := by
  by_contra! h0
  choose s s' hs hs' z l hz hE hl hn using fun n : ℕ => h0 (1 / (n + 1)) Nat.one_div_pos_of_nat
  have hlim {s : ℕ → V} (hs : ∀ n : ℕ, ‖s n - t‖ ≤ 1 / (n + 1)) : Tendsto s atTop (𝓝 t) :=
    tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) hs
      tendsto_one_div_add_atTop_nhds_zero_nat)
  have hnorm {s : ℕ → V} (hs : Tendsto s atTop (𝓝 t)) : Tendsto (fun n => fieldNorm e 0
      (((f (s n), 0) : MonopoleFloer.Field Y) - (f t, 0))) atTop (𝓝 0) := by
    have h1 (v : V) : IsSmoothFamily fun _ : ℝ => ((f v, 0) : MonopoleFloer.Field Y) :=
      ⟨hf.comp (contMDiff_const.prodMk contMDiff_snd), contMDiff_const⟩
    have h2 := tendsToPath_form (he := he) (F := fun v _ => f v)
      (hf.comp (contMDiff_fst.prodMk (contMDiff_snd.comp contMDiff_snd))) hs
    refine tendsto_order.2 ⟨fun r hr => .of_forall fun n => hr.trans_le (Real.sqrt_nonneg _),
      fun ε hε => ?_⟩
    filter_upwards [h2.eventually_fieldNorm_le he (fun n => h1 _) (h1 t) (mem_univ 0) (mem_univ 1)
      (by norm_num) 0 (half_pos hε)] with n hn
    exact (hn 0 ⟨le_rfl, zero_le_one⟩).trans_lt (half_lt_self hε)
  let χ := smoothTransition
  have hχ : ContDiff ℝ ∞ χ := smoothTransition.contDiff
  obtain ⟨C, hw⟩ := exists_isWeightFamily
  let b (p : V × V) (r : ℝ) : Y → Fin 3 → ℝ :=
    f (p.1 + χ r • (p.2 - p.1)) - ((1 - χ r) • f p.1 + χ r • f p.2)
  have hb : ContMDiff (𝓘(ℝ, V × V).prod (𝓘(ℝ).prod (𝓡 3))) 𝓘(ℝ, Fin 3 → ℝ) ∞
      fun p : (V × V) × ℝ × Y => b p.1 p.2.1 p.2.2 := by
    have h0 : ContMDiff (𝓘(ℝ, V × V).prod (𝓘(ℝ).prod (𝓡 3))) 𝓘(ℝ, ℝ) ∞
        fun p : (V × V) × ℝ × Y => χ p.2.1 := hχ.contMDiff.comp (contMDiff_fst.comp contMDiff_snd)
    have h1 {g : (V × V) × ℝ → V} (hg : ContDiff ℝ ∞ g) :
        ContMDiff (𝓘(ℝ, V × V).prod (𝓘(ℝ).prod (𝓡 3))) 𝓘(ℝ, Fin 3 → ℝ) ∞
          fun p : (V × V) × ℝ × Y => f (g (p.1, p.2.1)) p.2.2 :=
      hf.comp ((hg.contMDiff.comp (contMDiff_fst.prodMk_space (contMDiff_fst.comp
        contMDiff_snd))).prodMk (contMDiff_snd.comp contMDiff_snd))
    exact (h1 (g := fun p => p.1.1 + χ p.2 • (p.1.2 - p.1.1)) (by fun_prop)).sub
      (((contMDiff_const.sub h0).smul (h1 (g := fun p => p.1.1) (by fun_prop))).add
        (h0.smul (h1 (g := fun p => p.1.2) (by fun_prop))))
  have hb0 (p : V × V) (r : ℝ) (hr : r ∉ Icc (0 : ℝ) (0 + 1)) : b p r = 0 := by
    rcases not_and_or.1 hr with h | h
    · have h1 : χ r = 0 := smoothTransition.zero_of_nonpos (by linarith)
      simp [b, h1]
    · have h1 : χ r = 1 := smoothTransition.one_of_one_le (by linarith)
      simp [b, h1]
  have hbt : TendsToPath e univ (fun n r => (b (s n, s' n) r, 0)) 0 := by
    have h1 := tendsToPath_form (he := he) (F := b) hb ((hlim hs).prodMk_nhds (hlim hs'))
    have h2 (r : ℝ) : b (t, t) r = 0 := by
      simp only [b, sub_self, smul_zero, add_zero, ← add_smul, sub_add_cancel, one_smul]
    simp only [h2] at h1
    exact h1
  obtain ⟨ρ, hρ, h1⟩ := (keepsLabels_const (κ := Fin 2) h C).exists_eventually hu hu0
    (q := fun n => ![fun _ => (f (s n), 0), fun _ => (f (s' n), 0)])
    (Fin.forall_fin_two.2 ⟨isTameFamily_form_const hu hu0 hf hft (hlim hs),
      isTameFamily_form_const hu hu0 hf hft (hlim hs')⟩) (fun _ => hft)
    (Fin.forall_fin_two.2 ⟨fun _ _ => hnorm (hlim hs), fun _ _ => hnorm (hlim hs')⟩) hlab
  obtain ⟨n, h1, h2⟩ := (h1.and (eventually_isSmallForm (he := he) (c := fun _ : Fin 1 => 0)
    (fun n => hb.comp (contMDiff_const.prodMk contMDiff_id)) hbt (fun n r hr => hb0 _ r (hr 0))
      hρ)).exists
  have h3 : IsBlend e ![fun _ => (f (s n), 0), fun _ => (f (s' n), 0)] C 1 ρ
      fun r _ => (f ((TimeLine.step (s n) (s' n)).toFun r), 0) :=
    ⟨_, _, _, hw, h2, fun r x => Prod.ext (by simp [b, TimeLine.step, χ]) (by simp)⟩
  obtain ⟨m, hm, h4⟩ := h1.exists_le h3 (hz n) (hE n) (hl n)
  exact hn n m hm (h4.mono fun _ => not_not.2)

end FurtherProofs.MonopoleKnot
