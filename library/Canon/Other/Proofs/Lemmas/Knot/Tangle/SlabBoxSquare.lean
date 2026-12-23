import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabBox
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabSmoothedGeneric

/-!
# The projection near a straight box

Over a square a little larger than that of a straight box a band with the crossing in the box, and
with no other point seen over the smaller square, has at most the double point of the crossing,
when its points seen over the larger square and outside the box are in the plane of the box.

## Main results

* `Canon.IsSlabModel.isGenericOff_square`, `Canon.IsStraightBand.exists_lines`
-/

noncomputable section

open scoped ContDiff
open Set Filter Topology Function

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {n m a l : ℕ} {e : Fin a × Fin 2 ≃ Fin n ⊕ Fin m} {γ W : Fin a ⊕ Fin l → ℝ → E}
  {p : E} {ε r : ℝ} {K : Set (E × E)} {S : Set E}

/-- A function pinched by one with derivative zero has derivative zero. -/
private lemma hasDerivAt_zero_of_abs_sub_le {f g : ℝ → ℝ} {t₀ : ℝ} (hg : HasDerivAt g 0 t₀)
    (h : ∀ᶠ t in 𝓝 t₀, |f t - f t₀| ≤ |g t - g t₀|) : HasDerivAt f 0 t₀ := by
  rw [hasDerivAt_iff_isLittleO] at hg ⊢
  simp only [smul_zero, sub_zero] at hg ⊢
  exact (Asymptotics.IsBigO.of_bound 1 (h.mono fun t ht => by simpa using ht)).trans_isLittleO hg

/-- The height over the plane of the box of the upper branch of the crossing, as a function of the
first coordinate. -/
private def upperHeight (p : E) (ε x : ℝ) : ℝ := p 1 - ε * Skein.bend (((x - p 0) / ε) ^ 2)

private lemma eventually_seen {f : ℝ → E} {t₀ : ℝ} (hf : ContinuousAt f t₀)
    (h0 : |f t₀ 0 - p 0| < r) (h2 : |f t₀ 2 - p 2| < r) :
    ∀ᶠ t in 𝓝 t₀, |f t 0 - p 0| < r ∧ |f t 2 - p 2| < r :=
  hf.eventually (((isOpen_lt (f := fun x : E => |x 0 - p 0|) (by fun_prop) continuous_const).inter
    (isOpen_lt (f := fun x : E => |x 2 - p 2|) (by fun_prop) continuous_const)).mem_nhds ⟨h0, h2⟩)

/-- A curve of the band seen over the larger square is on one of the two branches or is level. -/
private lemma cases_of_seen (hε : 0 < ε) (hm : IsSlabModel (slabBoxPoint p ε) S K γ W)
    (hS : S ⊆ Skein.crossingModel) (hK : IsClearBox p ε K)
    (hflat : ∀ x ∈ K, |x.1 0 - p 0| < r → |x.1 2 - p 2| < r → x.1 1 = p 1)
    {c : Fin a ⊕ Fin l} {t : ℝ} (ht : t ∈ slabTimes c) (h0 : |γ c t 0 - p 0| < r)
    (h2 : |γ c t 2 - p 2| < r) :
    (γ c t 2 = p 2 ∧ γ c t 1 = upperHeight p ε (γ c t 0)) ∨
      (γ c t 1 = p 1 ∧ (γ c t 0 = p 0 ∨ ε ≤ |γ c t 0 - p 0| ∨ ε ≤ |γ c t 2 - p 2|)) := by
  rcases hm.framedPoints_eq.subset (mem_iUnion.2 ⟨c, t, ht, rfl⟩) with hk | ⟨q, hq, he⟩
  · exact .inr ⟨hflat _ hk h0 h2, .inr (hK _ hk)⟩
  · replace he : slabBoxPoint p ε q = γ c t := congrArg Prod.fst he
    rw [← he]
    rcases hS hq.1 with ⟨h1, hq2⟩ | ⟨h0', hq2⟩
    · exact .inl ⟨by simp [h1], by simp [upperHeight, hq2, hε.ne']⟩
    · exact .inr ⟨by simp [hq2], .inl (by simp [h0'])⟩

/-- **The projection near the box.** With no point seen over the square but those of a model in
the crossing, and the other points seen over the square of size `r` level with the centre, the
band is generic off the parameters seen outside a smaller square. -/
theorem IsSlabModel.isGenericOff_square (hm : IsSlabModel (slabBoxPoint p ε) S K γ W)
    (h : IsStraightBand e γ W) (hε : 0 < ε) (hlo : r ≤ p 2) (hhi : p 2 + r ≤ 1)
    (hS : S ⊆ Skein.crossingModel) (hK : IsClearBox p ε K)
    (hflat : ∀ x ∈ K, |x.1 0 - p 0| < r → |x.1 2 - p 2| < r → x.1 1 = p 1) {r' : ℝ}
    (hr' : r' < r) :
    h.tangle.IsGenericOff γ fun c => {t | r' < |γ c t 0 - p 0| ∨ r' < |γ c t 2 - p 2|} := by
  have hseen : ∀ {c : Fin a ⊕ Fin l} {t : ℝ},
      t ∉ {t | r' < |γ c t 0 - p 0| ∨ r' < |γ c t 2 - p 2|} →
      |γ c t 0 - p 0| < r ∧ |γ c t 2 - p 2| < r := fun hn => by
    simp only [mem_ofPred_eq, not_or, not_lt] at hn
    exact ⟨hn.1.trans_lt hr', hn.2.trans_lt hr'⟩
  -- parameters seen over the square are inner
  have hev : ∀ {c : Fin a ⊕ Fin l} {t₀ : ℝ}, t₀ ∈ Icc (0 : ℝ) 1 → |γ c t₀ 0 - p 0| < r →
      |γ c t₀ 2 - p 2| < r → ∀ᶠ t in 𝓝 t₀, t ∈ slabTimes c ∧ |γ c t 0 - p 0| < r ∧
        |γ c t 2 - p 2| < r := by
    intro c t₀ ht₀ h0 h2
    refine Eventually.and ?_ (eventually_seen (h.contDiff c).continuous.continuousAt h0 h2)
    rcases c with i | i
    · obtain ⟨hl, hu⟩ := abs_lt.1 h2
      refine Icc_mem_nhds (ht₀.1.lt_of_ne fun h' => ?_) (ht₀.2.lt_of_ne fun h' => ?_)
      · have := h.end_height i 0
        simp only [Fin.val_zero, Nat.cast_zero] at this
        rw [h', tangleBoundaryPoint_two] at this
        subst h'
        split_ifs at this <;> linarith
      · have := h.end_height i 1
        simp only [Fin.val_one, Nat.cast_one] at this
        rw [← h', tangleBoundaryPoint_two] at this
        split_ifs at this <;> linarith
    · exact univ_mem
  have hd : ∀ (c : Fin a ⊕ Fin l) (i : Fin 3) (t : ℝ),
      HasDerivAt (fun t => γ c t i) (deriv (γ c) t i) t := fun c i t =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t
      ((h.contDiff c).differentiable (by simp) t).hasDerivAt
  have hb : ContDiff ℝ ∞ (upperHeight p ε) :=
    contDiff_const.sub (contDiff_const.mul (Skein.contDiff_bend.comp
      (((contDiff_id.sub contDiff_const).div_const ε).pow 2)))
  have hG : ∀ (c : Fin a ⊕ Fin l) (t : ℝ), deriv (γ c) t 0 = 0 →
      HasDerivAt (fun t => upperHeight p ε (γ c t 0)) 0 t := fun c t h0 => by
    have := ((hb.differentiable (by simp)) (γ c t 0)).hasDerivAt.comp t (hd c 0 t)
    simpa [h0, Function.comp_def] using this
  have himm : ∀ c, ∀ t₀ ∈ Icc (0 : ℝ) 1, |γ c t₀ 0 - p 0| < r → |γ c t₀ 2 - p 2| < r →
      frontProjection (deriv (γ c) t₀) ≠ 0 := by
    intro c t₀ ht₀ h0 h2 hzero
    obtain ⟨d0, d2⟩ := Prod.ext_iff.1 hzero
    simp only [frontProjection_apply, Prod.fst_zero, Prod.snd_zero] at d0 d2
    refine h.deriv_ne_zero c (Icc_subset_slabTimes c ht₀) ?_
    rw [h.derivWithin_eq c (Icc_subset_slabTimes c ht₀)]
    ext i
    fin_cases i
    · exact d0
    · refine (hd c 1 t₀).unique (hasDerivAt_zero_of_abs_sub_le (hG c t₀ d0) ?_)
      have hev' := hev ht₀ h0 h2
      have hor : ∀ᶠ t in 𝓝 t₀, γ c t 1 = p 1 ∨ γ c t 1 = upperHeight p ε (γ c t 0) :=
        hev'.mono fun t ht => by
          rcases cases_of_seen hε hm hS hK hflat ht.1 ht.2.1 ht.2.2 with h | h
          exacts [.inr h.2, .inl h.1]
      by_cases hg0 : upperHeight p ε (γ c t₀ 0) = p 1
      · filter_upwards [hor] with t ht
        rw [show γ c t₀ 1 = p 1 from hor.self_of_nhds.elim id fun h => h.trans hg0]
        rcases ht with ht | ht <;> simp [ht, hg0]
      · have hc1 : ContinuousAt (fun t => γ c t 1) t₀ := (hd c 1 t₀).continuousAt
        have hcg := (hG c t₀ d0).continuousAt
        rcases hor.self_of_nhds with h1 | h1
        · filter_upwards [hor, (hc1.sub hcg).eventually_ne
            (show γ c t₀ 1 - upperHeight p ε (γ c t₀ 0) ≠ 0 by
              rw [h1]; exact sub_ne_zero.2 (Ne.symm hg0))] with t ht hne
          rw [ht.resolve_right fun e => hne (sub_eq_zero.2 e), h1]
          simp
        · filter_upwards [hor, hc1.eventually_ne (h1.symm ▸ hg0 : γ c t₀ 1 ≠ p 1)] with t ht hne
          rw [ht.resolve_left hne, h1]
    · exact d2
  -- two branches meet over the centre only, along the two axes
  have hmeet : ∀ {c d : Fin a ⊕ Fin l} {s t : ℝ}, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 →
      |γ c s 0 - p 0| < r → |γ c s 2 - p 2| < r →
      frontProjection (γ c s) = frontProjection (γ d t) → γ c s ≠ γ d t →
      (γ c s 1 = p 1 ∨ γ d t 1 = p 1) ∧ (γ c s 1 = p 1 →
        γ d t 1 = upperHeight p ε (p 0) ∧ deriv (γ c) s 0 = 0 ∧ deriv (γ d) t 2 = 0) := by
    intro c d s t hs ht h0 h2 he hne
    obtain ⟨e0, e2⟩ := Prod.ext_iff.1 he
    simp only [frontProjection_apply] at e0 e2
    have e1 : γ c s 1 ≠ γ d t 1 := fun e1 => hne (by ext i; fin_cases i; exacts [e0, e1, e2])
    have f0 : |γ d t 0 - p 0| < r := by rwa [← e0]
    have f2 : |γ d t 2 - p 2| < r := by rwa [← e2]
    have hc := cases_of_seen hε hm hS hK hflat (Icc_subset_slabTimes c hs) h0 h2
    have hd' := cases_of_seen hε hm hS hK hflat (Icc_subset_slabTimes d ht) f0 f2
    refine ⟨?_, fun hlow => ?_⟩
    · rcases hc with hc | hc <;> rcases hd' with hd' | hd'
      · exact absurd (hc.2.trans ((congrArg _ e0).trans hd'.2.symm)) e1
      · exact .inr hd'.1
      · exact .inl hc.1
      · exact .inl hc.1
    rcases hd' with ⟨hd2, hd1⟩ | ⟨hd1, -⟩
    swap
    · exact absurd (hlow.trans hd1.symm) e1
    have hne0 : Skein.bend (((γ d t 0 - p 0) / ε) ^ 2) ≠ 0 := fun hb => e1 (by
      rw [hlow, hd1, upperHeight, hb, mul_zero, sub_zero])
    have hin : |γ c s 0 - p 0| < ε := by
      by_contra hge
      refine hne0 (Skein.bend_eq_zero ?_)
      rw [← e0, div_pow, le_div_iff₀ (by positivity)]
      nlinarith [not_lt.1 hge, sq_abs (γ c s 0 - p 0)]
    have hin2 : |γ c s 2 - p 2| < ε := by rw [e2, hd2]; simpa using hε
    obtain hc0 : γ c s 0 = p 0 := by
      rcases hc with hc | ⟨-, hc | hc | hc⟩
      · exact absurd (hc.2.trans (by rw [e0, hd1])) e1
      · exact hc
      exacts [absurd hin hc.not_gt, absurd hin2 hc.not_gt]
    refine ⟨by rw [hd1, ← e0, hc0], ?_, ?_⟩
    · refine (hd c 0 s).unique ((hasDerivAt_const s (p 0)).congr_of_eventuallyEq ?_)
      have hlt : upperHeight p ε (γ c s 0) < p 1 := by
        rw [upperHeight, ← e0] at *
        nlinarith [(Skein.bend_nonneg (((γ c s 0 - p 0) / ε) ^ 2)).lt_of_ne (Ne.symm hne0)]
      filter_upwards [hev hs h0 h2,
        eventually_seen (h.contDiff c).continuous.continuousAt hin hin2,
        ((hd c 1 s).continuousAt.sub (ContinuousAt.comp (g := upperHeight p ε)
          (f := fun u => γ c u 0) hb.continuous.continuousAt
          (hd c 0 s).continuousAt)).eventually_ne
          (show γ c s 1 - upperHeight p ε (γ c s 0) ≠ 0 by rw [hlow]; linarith)]
        with u hu hu' hne'
      rcases cases_of_seen hε hm hS hK hflat hu.1 hu.2.1 hu.2.2 with hu'' | ⟨-, hu'' | hu'' | hu''⟩
      · exact absurd (sub_eq_zero.2 hu''.2) hne'
      · exact hu''
      exacts [absurd hu'.1 hu''.not_gt, absurd hu'.2 hu''.not_gt]
    · refine (hd d 2 t).unique ((hasDerivAt_const t (p 2)).congr_of_eventuallyEq ?_)
      filter_upwards [hev ht f0 f2,
        (hd d 1 t).continuousAt.eventually_ne (fun h' => e1 (hlow.trans h'.symm))] with u hu hne'
      exact ((cases_of_seen hε hm hS hK hflat hu.1 hu.2.1 hu.2.2).resolve_right
        fun hc => hne' hc.1).1
  have hboth : ∀ {c d : Fin a ⊕ Fin l} {s t : ℝ},
      frontProjection (γ c s) = frontProjection (γ d t) →
      ¬ (s ∈ {t | r' < |γ c t 0 - p 0| ∨ r' < |γ c t 2 - p 2|} ∧
        t ∈ {t | r' < |γ d t 0 - p 0| ∨ r' < |γ d t 2 - p 2|}) →
      |γ c s 0 - p 0| < r ∧ |γ c s 2 - p 2| < r := fun he hn => by
    obtain ⟨e0, e2⟩ := Prod.ext_iff.1 he
    simp only [frontProjection_apply] at e0 e2
    rcases not_and_or.1 hn with h' | h'
    · exact hseen h'
    · obtain ⟨u0, u2⟩ := hseen h'
      exact ⟨by rwa [e0], by rwa [e2]⟩
  refine ⟨fun c t ht hn => himm c t ht (hseen hn).1 (hseen hn).2,
    fun P Q hP hQ hn hM hne hcr => ?_, fun P Q R hP hQ hR hn h₁ h₂ => ?_⟩
  · obtain ⟨u0, u2⟩ := hboth hM hn
    obtain ⟨e0, e2⟩ : γ P.1 P.2 0 = γ Q.1 Q.2 0 ∧ γ P.1 P.2 2 = γ Q.1 Q.2 2 := Prod.ext_iff.1 hM
    have v0 : |γ Q.1 Q.2 0 - p 0| < r := by rwa [← e0]
    have v2 : |γ Q.1 Q.2 2 - p 2| < r := by rwa [← e2]
    obtain ⟨hor, hP1⟩ := hmeet hP hQ u0 u2 hM hne
    simp only [Link.planeCross, frontProjection_apply] at hcr
    rcases hor with hl | hl
    · obtain ⟨-, a0, b2⟩ := hP1 hl
      rw [a0, b2, zero_mul, zero_sub, neg_eq_zero] at hcr
      rcases mul_eq_zero.1 hcr with h' | h'
      exacts [himm _ _ hP u0 u2 (Prod.ext a0 h'), himm _ _ hQ v0 v2 (Prod.ext h' b2)]
    · obtain ⟨-, b0, a2⟩ := (hmeet hQ hP v0 v2 hM.symm (Ne.symm hne)).2 hl
      rw [a2, b0, zero_mul, sub_zero] at hcr
      rcases mul_eq_zero.1 hcr with h' | h'
      exacts [himm _ _ hP u0 u2 (Prod.ext h' a2), himm _ _ hQ v0 v2 (Prod.ext b0 h')]
  · by_contra! hall
    obtain ⟨n₁, n₂, n₃⟩ := hall
    obtain ⟨u0, u2⟩ : |γ P.1 P.2 0 - p 0| < r ∧ |γ P.1 P.2 2 - p 2| < r := by
      rcases not_and_or.1 hn with h' | h'
      · exact hseen h'
      rcases not_and_or.1 h' with h' | h'
      · exact hboth h₁ fun hh => h' hh.2
      · exact hboth h₂ fun hh => h' hh.2
    obtain ⟨e0, e2⟩ : γ P.1 P.2 0 = γ Q.1 Q.2 0 ∧ γ P.1 P.2 2 = γ Q.1 Q.2 2 := Prod.ext_iff.1 h₁
    have v0 : |γ Q.1 Q.2 0 - p 0| < r := by rwa [← e0]
    have v2 : |γ Q.1 Q.2 2 - p 2| < r := by rwa [← e2]
    have differ : ∀ {x y : E}, frontProjection x = frontProjection y → x 1 = y 1 → x = y :=
      fun he e1 => by
      ext i
      fin_cases i
      exacts [congrArg Prod.fst he, e1, congrArg Prod.snd he]
    obtain ⟨a₁, b₁⟩ := hmeet hP hQ u0 u2 h₁ n₁
    obtain ⟨a₂, b₂⟩ := hmeet hP hR u0 u2 h₂ n₂
    obtain ⟨a₃, b₃⟩ := hmeet hQ hR v0 v2 (h₁.symm.trans h₂) n₃
    by_cases hl : γ P.1 P.2 1 = p 1
    · exact n₃ (differ (h₁.symm.trans h₂) ((b₁ hl).1.trans (b₂ hl).1.symm))
    · exact n₃ (differ (h₁.symm.trans h₂) ((a₁.resolve_left hl).trans (a₂.resolve_left hl).symm))

namespace IsStraightBand

/-- Near the faces a straight band is on the standard lines, framed by the line of sight. -/
lemma exists_lines (h : IsStraightBand e γ W) :
    ∃ η > (0 : ℝ), ∀ d, ∀ t ∈ slabTimes d,
      (γ d t 2 ≤ η → W d t = sightVector ∧
        ∃ j : Fin n, γ d t 0 = ((j : ℕ) : ℝ) + 1 ∧ γ d t 1 = 0) ∧
      (1 - η ≤ γ d t 2 → W d t = sightVector ∧
        ∃ j : Fin m, γ d t 0 = ((j : ℕ) : ℝ) + 1 ∧ γ d t 1 = 0) := by
  obtain ⟨η₀, hη₀, hs⟩ := h.straight
  have hw : (0 : ℝ) < min η₀ (1 / 2) := lt_min hη₀ (by norm_num)
  obtain ⟨c₀, hc₀, hfar⟩ := (IsSlabFamily.exists_faceDistance (F := fun c p => γ c p.2)
    (G := fun c p => W c p.2) ⟨fun c => ((h.contDiff c).comp contDiff_snd).contDiffOn,
      fun c => ((h.contDiff_field c).comp contDiff_snd).contDiffOn, fun _ => h.toIsSlabBand⟩) hw
  obtain ⟨harc, hcirc⟩ := hfar 0 ⟨le_rfl, zero_le_one⟩
  obtain ⟨η, hη, hη'⟩ := exists_between (lt_min hc₀ (show (0 : ℝ) < 1 / 2 by norm_num))
  obtain ⟨hηc, hη2⟩ := lt_min_iff.1 hη'
  refine ⟨η, hη, fun d t ht => ?_⟩
  rcases d with i | i
  swap
  · have := hcirc i t
    exact ⟨fun hz => by linarith [this.1], fun hz => by linarith [this.2]⟩
  by_cases hb : ∀ b, min η₀ (1 / 2) ≤ slabEndParam b t
  · have := harc i t ht hb
    exact ⟨fun hz => by linarith [this.1], fun hz => by linarith [this.2]⟩
  push Not at hb
  obtain ⟨b, hb⟩ := hb
  obtain ⟨hs0, -⟩ := slabEndParam_mem_Icc (b := b) ht
  obtain ⟨hb₁, hb₂⟩ := lt_min_iff.1 hb
  obtain ⟨e1, e2⟩ := hs i b t (lt_of_le_of_lt (le_of_eq (by
    rw [← abs_of_nonneg hs0, slabEndParam, abs_mul,
      show |endDir b| = 1 by fin_cases b <;> norm_num [endDir], one_mul])) hb₁)
  have e1' : γ (.inl i) t = endLine (e (i, b)) (slabEndParam b t) := e1
  simp only [e1', e2, true_and]
  rcases e (i, b) with j | j <;> simp [endLine, tangleBoundaryPoint, faceSign]
  all_goals exact fun _ => by linarith

end IsStraightBand

end Canon
