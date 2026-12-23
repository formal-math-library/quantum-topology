/-
The passes of a knot about a low and a high segment.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.TurnedStretch

/-!
# Windows about two turns of a knot

A knot without critical heights in a slab has a segment below and one above, whose neighbouring
ends have one foot. Along the knot they bound a fall, the low segment, a rise, the high segment and
a fall. The last fall is the first one of the next period exactly when the outer ends have one
foot, and else it ends before that.

## Main results

* `Manifold3.SeifertIsotopy.exists_fall_before`
* `Manifold3.SeifertIsotopy.exists_fall_after`
* `Manifold3.SeifertIsotopy.exists_rise_after`
* `Manifold3.SeifertIsotopy.Thin.IsKnotFlow.exists_turn_windows`
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy

open Thin

/-- **The fall into a level.** Where the derivative does not vanish between two heights, a fall to
the lower one comes down from the upper one, if this is reached before it at all. -/
theorem exists_fall_before {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {t₀ t₁ A : ℝ} (ht : t₀ < t₁)
    (hslab : ∀ u, f u ∈ Icc t₀ t₁ → deriv f u ≠ 0) (hA : f A = t₀) (hdA : deriv f A < 0)
    (hup : ∃ u ≤ A, t₁ ≤ f u) :
    ∃ A₀ < A, f A₀ = t₁ ∧ ∀ u ∈ Icc A₀ A, f u ∈ Icc t₀ t₁ ∧ deriv f u < 0 := by
  have hc : Continuous f := hf.continuous
  set S := {u | u ≤ A ∧ t₁ ≤ f u}
  have hbdd : BddAbove S := ⟨A, fun u hu => hu.1⟩
  obtain ⟨hle, hge⟩ : sSup S ∈ S :=
    ((isClosed_le continuous_id continuous_const).inter (isClosed_le continuous_const hc)).csSup_mem
      hup hbdd
  set A₀ := sSup S
  have hlt : A₀ < A := hle.lt_of_ne fun he => by rw [he, hA] at hge; linarith
  have hbelow : ∀ u ∈ Ioc A₀ A, f u < t₁ := fun u hu => not_le.1 fun h' =>
    hu.1.not_ge (le_csSup hbdd ⟨hu.2, h'⟩)
  have hval : f A₀ = t₁ := by
    refine le_antisymm (not_lt.1 fun h' => ?_) hge
    obtain ⟨u, hu, hut⟩ := intermediate_value_Ioo' hlt.le hc.continuousOn
      (show t₁ ∈ Ioo (f A) (f A₀) from ⟨by rw [hA]; exact ht, h'⟩)
    exact (hbelow u (Ioo_subset_Ioc_self hu)).ne hut
  have habove : ∀ u ∈ Icc A₀ A, t₀ ≤ f u := fun u hu => by
    by_contra hlow
    rw [not_le] at hlow
    have huA : u < A := hu.2.lt_of_ne fun he => by rw [he, hA] at hlow; linarith
    obtain ⟨r, hr, hruA⟩ := ((((hf.differentiable (by simp)) A).hasDerivAt.tendsto_slope.mono_left
      (nhdsWithin_mono A fun x (hx : x ∈ Iio A) => ne_of_lt hx)).eventually (gt_mem_nhds hdA)
        |>.and (Ioo_mem_nhdsLT huA)).exists
    rw [slope_def_field, hA, div_lt_iff_of_neg (sub_neg.2 hruA.2), zero_mul] at hr
    obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 huA.le) hc.continuousOn
    have hmr : t₀ < f m := lt_of_lt_of_le (by linarith) (hmax (Ioo_subset_Icc_self hruA))
    have hm' : m ∈ Ioo u A := ⟨hm.1.lt_of_ne fun he => by rw [← he] at hmr; linarith,
      hm.2.lt_of_ne fun he => by rw [he, hA] at hmr; linarith⟩
    exact hslab m ⟨hmr.le, (hbelow m ⟨hu.1.trans_lt hm'.1, hm.2⟩).le⟩
      (hmax.isLocalMax (Icc_mem_nhds hm'.1 hm'.2)).deriv_eq_zero
  have hband : ∀ u ∈ Icc A₀ A, f u ∈ Icc t₀ t₁ := fun u hu => ⟨habove u hu,
    hu.1.eq_or_lt.elim (fun he => he ▸ hval.le) fun h' => (hbelow u ⟨h', hu.2⟩).le⟩
  refine ⟨A₀, hlt, hval, fun u hu => ⟨hband u hu, ?_⟩⟩
  by_contra hpos
  obtain ⟨r, hr, hr0⟩ := intermediate_value_uIcc (a := u) (b := A)
    (hf.continuous_deriv (by simp)).continuousOn
    (mem_uIcc.2 (Or.inr ⟨hdA.le, not_lt.1 hpos⟩) : (0 : ℝ) ∈ uIcc _ _)
  rw [uIcc_of_le hu.2] at hr
  exact hslab r (hband r ⟨hu.1.trans hr.1, hr.2⟩) hr0

/-- The fall out of a level. -/
theorem exists_fall_after {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {t₀ t₁ B : ℝ} (ht : t₀ < t₁)
    (hslab : ∀ u, f u ∈ Icc t₀ t₁ → deriv f u ≠ 0) (hB : f B = t₁) (hdB : deriv f B < 0)
    (hdown : ∃ u ≥ B, f u ≤ t₀) :
    ∃ B₃, B < B₃ ∧ f B₃ = t₀ ∧ ∀ u ∈ Icc B B₃, f u ∈ Icc t₀ t₁ ∧ deriv f u < 0 := by
  have hd : ∀ u, deriv (fun r => -f (-r)) u = deriv f (-u) := fun u => by
    rw [deriv.fun_neg, deriv_comp_neg, neg_neg]
  obtain ⟨u₀, hu₀, hfu₀⟩ := hdown
  obtain ⟨A₀, hA₀, hval, hband⟩ := exists_fall_before (f := fun r => -f (-r)) (A := -B)
    (t₀ := -t₁) (t₁ := -t₀) (hf.comp contDiff_neg).neg (neg_lt_neg ht)
    (fun u hu => by rw [hd]; exact hslab _ ⟨neg_le_neg_iff.1 hu.2, neg_le_neg_iff.1 hu.1⟩)
    (by simp [hB]) (by rw [hd, neg_neg]; exact hdB)
    ⟨-u₀, neg_le_neg hu₀, by simpa using hfu₀⟩
  refine ⟨-A₀, lt_neg.1 hA₀, neg_inj.1 hval, fun u hu => ?_⟩
  obtain ⟨h1, h2⟩ := hband (-u) ⟨le_neg.1 hu.2, neg_le_neg hu.1⟩
  rw [hd, neg_neg] at h2
  simp only [neg_neg] at h1
  exact ⟨⟨neg_le_neg_iff.1 h1.2, neg_le_neg_iff.1 h1.1⟩, h2⟩

/-- The rise out of a level. -/
theorem exists_rise_after {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {t₀ t₁ B : ℝ} (ht : t₀ < t₁)
    (hslab : ∀ u, f u ∈ Icc t₀ t₁ → deriv f u ≠ 0) (hB : f B = t₀) (hdB : 0 < deriv f B)
    (hup : ∃ u ≥ B, t₁ ≤ f u) :
    ∃ C, B < C ∧ f C = t₁ ∧ ∀ u ∈ Icc B C, f u ∈ Icc t₀ t₁ ∧ 0 < deriv f u := by
  have hd : ∀ u, deriv (fun r => f (-r)) u = -deriv f (-u) := fun u => deriv_comp_neg f u
  obtain ⟨u₀, hu₀, hfu₀⟩ := hup
  obtain ⟨A₀, hA₀, hval, hband⟩ := exists_fall_before (f := fun r => f (-r)) (A := -B)
    (hf.comp contDiff_neg) ht (fun u hu => by rw [hd]; exact neg_ne_zero.2 (hslab _ hu))
    (by simp [hB]) (by rw [hd, neg_neg]; exact neg_lt_zero.2 hdB)
    ⟨-u₀, neg_le_neg hu₀, by simpa using hfu₀⟩
  refine ⟨-A₀, lt_neg.1 hA₀, hval, fun u hu => ?_⟩
  obtain ⟨h1, h2⟩ := hband (-u) ⟨le_neg.1 hu.2, neg_le_neg hu.1⟩
  rw [hd, neg_neg] at h2
  simp only [neg_neg] at h1
  exact ⟨h1, neg_lt_zero.1 h2⟩

/-- A segment below the value at its ends falls at the first and rises at the second. -/
theorem deriv_ends_of_lt {f : ℝ → ℝ} {A B : ℝ} (hf : Differentiable ℝ f) (hAB : A < B)
    (hA : deriv f A ≠ 0) (hB : deriv f B ≠ 0) (heq : f A = f B)
    (hlt : ∀ u ∈ Ioo A B, f u < f A) : deriv f A < 0 ∧ 0 < deriv f B := by
  refine ⟨hA.lt_or_gt.resolve_right fun h => ?_, hB.lt_or_gt.resolve_left fun h => ?_⟩
  · obtain ⟨r, hr, hrI⟩ := (((hf A).hasDerivAt.tendsto_slope.mono_left
      (nhdsWithin_mono A fun x (hx : x ∈ Ioi A) => ne_of_gt hx)).eventually (lt_mem_nhds h)
        |>.and (Ioo_mem_nhdsGT hAB)).exists
    rw [slope_def_field, lt_div_iff₀ (sub_pos.2 hrI.1), zero_mul] at hr
    linarith [hlt r hrI]
  · obtain ⟨r, hr, hrI⟩ := (((hf B).hasDerivAt.tendsto_slope.mono_left
      (nhdsWithin_mono B fun x (hx : x ∈ Iio B) => ne_of_lt hx)).eventually (gt_mem_nhds h)
        |>.and (Ioo_mem_nhdsLT hAB)).exists
    rw [slope_def_field, div_lt_iff_of_neg (sub_neg.2 hrI.2), zero_mul] at hr
    linarith [hlt r hrI]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [T2Space M]
  {h : M → ℝ} {γ : ℝ → M} {Θ : ℝ → M → M} {c d T : ℝ}

/-- **The passes at a low and a high segment with neighbouring ends of one foot.** After a shift of
the high segment by a number of periods the knot falls on `[A₀, A₁]`, rises between the segments
and falls on `[B₂, B₃]`, all within one period unless the outer ends have one foot; then the last
fall is the first of the next period. -/
theorem Thin.IsKnotFlow.exists_turn_windows (hΘ : IsKnotFlow h γ Θ c d)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ) (hper : Periodic γ 1)
    (hγi : ∀ s r, γ s = γ r → ∃ k : ℤ, r = s + k) (hTI : T ∈ Icc c d)
    (hfin : (range γ ∩ h ⁻¹' {T}).Finite) {t₀ t₁ : ℝ} (ht : t₀ < t₁) (hc : c ≤ t₀) (hd : t₁ ≤ d)
    (hknot : ∀ s, h (γ s) ∈ Icc t₀ t₁ → deriv (h ∘ γ) s ≠ 0) {A₁ B₁ A B : ℝ}
    (hA₁B₁ : A₁ < B₁) (hfA₁ : h (γ A₁) = t₀) (hfB₁ : h (γ B₁) = t₀)
    (hbelow : ∀ u ∈ Ioo A₁ B₁, h (γ u) < t₀) (hAB : A < B) (hfA : h (γ A) = t₁)
    (hfB : h (γ B) = t₁) (habove : ∀ u ∈ Ioo A B, t₁ < h (γ u))
    (hmid : levelProj h Θ T (γ B₁) = levelProj h Θ T (γ A)) :
    ∃ (k : ℤ) (A₀ B₃ : ℝ), A₀ < A₁ ∧ B₁ < A + k ∧ B + k < B₃ ∧
      (∀ u ∈ Icc A₀ A₁, deriv (h ∘ γ) u < 0) ∧ h (γ A₀) = t₁ ∧
      (∀ u ∈ Icc B₁ (A + k), 0 < deriv (h ∘ γ) u) ∧
      (∀ u ∈ Icc (B + k) B₃, deriv (h ∘ γ) u < 0) ∧ h (γ B₃) = t₀ ∧
      (levelProj h Θ T (γ A₁) ≠ levelProj h Θ T (γ B) → B₃ ≤ A₀ + 1) ∧
      (levelProj h Θ T (γ A₁) = levelProj h Θ T (γ B) → B + k = A₀ + 1 ∧ B₃ = A₁ + 1) := by
  set f := h ∘ γ
  have hf : ContDiff ℝ ∞ f := (hh.comp hγ).contDiff
  have hfd : Differentiable ℝ f := hf.differentiable (by simp)
  have hperf : Periodic f 1 := hper.comp h
  have hIb : ∀ {v}, h (γ v) = t₀ ∨ h (γ v) = t₁ → deriv f v ≠ 0 := fun hv => by
    refine hknot _ ?_
    rcases hv with hv | hv <;> rw [hv]
    exacts [left_mem_Icc.2 ht.le, right_mem_Icc.2 ht.le]
  obtain ⟨hdA₁, hdB₁⟩ := deriv_ends_of_lt hfd hA₁B₁ (hIb (Or.inl hfA₁)) (hIb (Or.inl hfB₁))
    (hfA₁.trans hfB₁.symm) fun u hu => (hbelow u hu).trans_eq hfA₁.symm
  obtain ⟨-, hdB⟩ := deriv_ends_of_lt (f := fun u => -f u) hfd.neg hAB
    (by rw [deriv.fun_neg]; exact neg_ne_zero.2 (hIb (Or.inr hfA)))
    (by rw [deriv.fun_neg]; exact neg_ne_zero.2 (hIb (Or.inr hfB)))
    (neg_inj.2 (hfA.trans hfB.symm)) fun u hu => neg_lt_neg (hfA.trans_lt (habove u hu))
  rw [deriv.fun_neg, neg_pos] at hdB
  have hreach : ∀ v, ∀ x, f v = t₁ → (∃ u ≤ x, t₁ ≤ f u) ∧ ∃ u ≥ x, t₁ ≤ f u := fun v x hv =>
    ⟨⟨v + (⌊x - v⌋ : ℤ), by linarith [Int.floor_le (x - v)], by
        rw [show f (v + (⌊x - v⌋ : ℤ)) = f v by simpa using hperf.int_mul ⌊x - v⌋ v, hv]⟩,
      ⟨v + (⌈x - v⌉ : ℤ), by linarith [Int.le_ceil (x - v)], by
        rw [show f (v + (⌈x - v⌉ : ℤ)) = f v by simpa using hperf.int_mul ⌈x - v⌉ v, hv]⟩⟩
  obtain ⟨A₀, hA₀, hfA₀, hfall⟩ :=
    exists_fall_before hf ht hknot hfA₁ hdA₁ (hreach A A₁ hfA).1
  obtain ⟨A₂, hB₁A₂, hfA₂, hrise⟩ :=
    exists_rise_after hf ht hknot hfB₁ hdB₁ (hreach A B₁ hfA).2
  have hcd : Icc t₀ t₁ ⊆ Icc c d := Icc_subset_Icc hc hd
  have hpass : ∀ {x y : ℝ}, x ≤ y → (∀ u ∈ Icc x y, f u ∈ Icc t₀ t₁) →
      levelProj h Θ T (γ x) = levelProj h Θ T (γ y) := fun hxy hI =>
    hΘ.levelProj_eq_of_mem hh.continuous hγ.continuous hfin hTI (fun u hu => hcd (hI u hu))
      (left_mem_Icc.2 hxy) (right_mem_Icc.2 hxy)
  obtain ⟨k, rfl⟩ : ∃ k : ℤ, A₂ = A + k := by
    refine hγi A A₂ (hΘ.eq_of_levelProj_eq (T := T) (hfA.trans hfA₂.symm) ?_)
    rw [← hmid, hpass hB₁A₂.le fun u hu => (hrise u hu).1]
  have hshift : ∀ v : ℝ, γ (v + k) = γ v := fun v => by simpa using hper.int_mul k v
  set B₂ := B + (k : ℝ)
  have hA₂B₂ : A + k < B₂ := by simp only [B₂]; linarith
  have hfB₂ : f B₂ = t₁ := by simp only [B₂, f, comp_apply, hshift, hfB]
  have habove₂ : ∀ u ∈ Ioo (A + k) B₂, t₁ < f u := fun u hu => by
    have h1 := habove (u - k) ⟨by linarith [hu.1], by simp only [B₂] at hu; linarith [hu.2]⟩
    rwa [← hshift (u - k), sub_add_cancel] at h1
  have hdB₂ : deriv f B₂ < 0 := by
    have h1 : deriv (fun u => f (u + k)) B = deriv f B :=
      congrArg (deriv · B) (funext fun u => congrArg h (hshift u))
    rw [deriv_comp_add_const] at h1
    exact h1 ▸ hdB
  obtain ⟨B₃, hB₃, hfB₃, hfall'⟩ := exists_fall_after hf ht hknot hfB₂ hdB₂
    ⟨A₁ + (⌈B₂ - A₁⌉ : ℤ), by linarith [Int.le_ceil (B₂ - A₁)], by
      rw [show f (A₁ + (⌈B₂ - A₁⌉ : ℤ)) = f A₁ by simpa using hperf.int_mul ⌈B₂ - A₁⌉ A₁]
      exact hfA₁.le⟩
  refine ⟨k, A₀, B₃, hA₀, hB₁A₂, hB₃, fun u hu => (hfall u hu).2, hfA₀,
    fun u hu => (hrise u hu).2, fun u hu => (hfall' u hu).2, hfB₃, ?_⟩
  have hanti : ∀ {x y : ℝ}, (∀ u ∈ Icc x y, f u ∈ Icc t₀ t₁ ∧ deriv f u < 0) →
      StrictAntiOn f (Icc x y) := fun hI =>
    strictAntiOn_of_deriv_neg (convex_Icc _ _) hf.continuous.continuousOn fun u hu =>
      (hI u (interior_subset hu)).2
  have hmono : StrictMonoOn f (Icc B₁ (A + k)) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) hf.continuous.continuousOn fun u hu =>
      (hrise u (interior_subset hu)).2
  -- the first fall does not recur before the high segment ends
  have hnext : f (A₀ + 1) = t₁ := (hperf A₀).trans hfA₀
  have hd₀ : deriv f (A₀ + 1) < 0 := by
    have h1 : deriv (fun u => f (u + 1)) A₀ = deriv f A₀ := congrArg (deriv · A₀) (funext hperf)
    rw [deriv_comp_add_const] at h1
    rw [h1]
    exact (hfall A₀ (left_mem_Icc.2 hA₀.le)).2
  have hwin : B₂ ≤ A₀ + 1 := by
    by_contra hlt
    rw [not_le] at hlt
    rcases le_or_gt (A₀ + 1) A₁ with h1 | h1
    · exact (hanti hfall (left_mem_Icc.2 hA₀.le) ⟨by linarith, h1⟩ (by linarith)).ne
        (hnext.trans hfA₀.symm)
    rcases lt_or_ge (A₀ + 1) B₁ with h2 | h2
    · have h3 : f (A₀ + 1) < t₀ := hbelow _ ⟨h1, h2⟩
      linarith
    rcases le_or_gt (A₀ + 1) (A + k) with h3 | h3
    · rw [hmono.injOn ⟨h2, h3⟩ (right_mem_Icc.2 hB₁A₂.le) (hnext.trans hfA₂.symm)] at hd₀
      exact lt_asymm hd₀ (hrise _ (right_mem_Icc.2 hB₁A₂.le)).2
    · exact (habove₂ _ ⟨h3, hlt⟩).ne' hnext
  have hfeet : B₂ = A₀ + 1 ↔ levelProj h Θ T (γ A₁) = levelProj h Θ T (γ B) := by
    rw [← hshift B, ← hpass hA₀.le fun u hu => (hfall u hu).1]
    refine ⟨fun he => by rw [show B + k = A₀ + 1 from he, hper A₀], fun he => ?_⟩
    obtain ⟨j, hj⟩ := hγi A₀ B₂ (hΘ.eq_of_levelProj_eq (T := T) (hfA₀.trans hfB₂.symm) he)
    have h0 : (0 : ℝ) < j := by linarith
    have h1 : (j : ℝ) ≤ 1 := by linarith
    norm_cast at h0 h1
    rw [hj, show j = 1 by omega, Int.cast_one]
  refine ⟨fun hne => ?_, fun he => ⟨hfeet.2 he, ?_⟩⟩
  · have hlt : B₂ < A₀ + 1 := hwin.lt_of_ne (mt hfeet.1 hne)
    by_contra hgt
    exact (hanti hfall' (left_mem_Icc.2 hB₃.le) ⟨hlt.le, (not_le.1 hgt).le⟩ hlt).ne
      (hnext.trans hfB₂.symm)
  · have h0 := hfeet.2 he
    have hnext' : f (A₁ + 1) = t₀ := (hperf A₁).trans hfA₁
    rcases lt_trichotomy B₃ (A₁ + 1) with h1 | h1 | h1
    · have h2 := hanti hfall ⟨by linarith, by linarith⟩ (right_mem_Icc.2 hA₀.le)
        (show B₃ - 1 < A₁ by linarith)
      rw [hperf.sub_eq, hfB₃, show f A₁ = t₀ from hfA₁] at h2
      exact absurd h2 (lt_irrefl _)
    · exact h1
    · exact absurd (hnext'.trans hfB₃.symm) (hanti hfall' ⟨by linarith, h1.le⟩
        (right_mem_Icc.2 hB₃.le) h1).ne'

end Manifold3.SeifertIsotopy

end
