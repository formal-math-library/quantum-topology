import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.InsertionFamily

/-!
# Existence of insertions in monotone windows

In a monotone window of Morse curves there is a place, at a regular level, for the data of a
squeezed zigzag. The new height is allowed in the window and has exactly two critical points
there, both non-degenerate.
-/

noncomputable section

open Set Filter Function Topology
open scoped ContDiff ComplexConjugate

namespace Canon.Kontsevich

variable {n : ℕ} {γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)} {i : Fin n}

/-- Every monotone window of Morse curves has room for an insertion, at a translate of it in the
first period. -/
theorem exists_insertionData {a b : ℝ} {J : Set ℝ} (hγ : IsMorseCurves γ)
    (hW : IsWindow γ i a b J) (hslope : ∀ s ∈ Icc a b, deriv (height ∘ γ i) s ≠ 0) :
    ∃ (D : InsertionData γ i) (k : ℤ), a + k < D.s₀ - D.ρ ∧ D.s₀ + D.ρ < b + k := by
  classical
  have hh : ∀ c, ContDiff ℝ ∞ (height ∘ γ c) := fun c => contDiff_euclidean.1 (hγ.smooth c) 2
  have hd : ∀ c, Continuous (deriv (height ∘ γ c)) := fun c =>
    (contDiff_infty_iff_deriv.1 (hh c)).2.continuous
  have hz : ContDiff ℝ ∞ (horizontal ∘ γ i) := by
    have := horizontalCLM.contDiff.comp (hγ.smooth i)
    rwa [show horizontalCLM ∘ γ i = horizontal ∘ γ i from
      funext fun s => horizontalCLM_apply _] at this
  have hper : ∀ c (k : ℤ) s, γ c (s + k) = γ c s := fun c k s => by
    simpa using (hγ.periodic c).int_mul k s
  have hper' : ∀ c (k : ℤ) s, deriv (height ∘ γ c) (s + k) = deriv (height ∘ γ c) s :=
    fun c k s => by
      rw [← deriv_comp_add_const]
      exact congrArg (deriv · s) (funext fun x => congrArg height (hper c k x))
  have hperz : ∀ (k : ℤ) s, deriv (horizontal ∘ γ i) (s + k) = deriv (horizontal ∘ γ i) s :=
    fun k s => by
      rw [← deriv_comp_add_const]
      exact congrArg (deriv · s) (funext fun x => congrArg horizontal (hper i k x))
  -- the critical values
  set C : Set ℝ := ⋃ c, (height ∘ γ c) '' {s ∈ Ico (0 : ℝ) 1 | deriv (height ∘ γ c) s = 0}
  have hC : C.Finite := finite_iUnion fun c =>
    ((hγ.isMorse_toLink).finite_criticalPoints c).image _
  -- translate the window so that it starts in the first period
  set k := -⌊a⌋
  have ha0 : 0 ≤ a + k := by simp only [k, Int.cast_neg]; linarith [Int.floor_le a]
  have ha1 : a + k < 1 := by simp only [k, Int.cast_neg]; linarith [Int.lt_floor_add_one a]
  set M := min (b + k) 1
  have hM : a + k < M := lt_min (by linarith [hW.lt]) ha1
  set I := Ioo (a + (k : ℝ)) M
  have hI : ∀ s ∈ I, s - (k : ℝ) ∈ Ioo a b := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2, min_le_left (b + (k : ℝ)) 1]⟩
  have hne : ∀ s ∈ I, deriv (height ∘ γ i) s ≠ 0 := fun s hs => by
    have := hslope _ (Ioo_subset_Icc_self (hI s hs))
    rwa [← hper' i k, sub_add_cancel] at this
  have hinj : InjOn (height ∘ γ i) I := by
    intro x hx y hy hxy
    by_contra hne'
    wlog hlt : x < y generalizing x y
    · exact this hy hx hxy.symm (Ne.symm hne') (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne'))
    obtain ⟨z, hz', hz0⟩ := exists_deriv_eq_zero hlt (hh i).continuous.continuousOn hxy
    exact hne z ⟨hx.1.trans hz'.1, hz'.2.trans hy.2⟩ hz0
  have hfin : (I ∩ (height ∘ γ i) ⁻¹' C).Finite :=
    Finite.of_finite_image (hC.subset (image_subset_iff.2 fun s hs => hs.2))
      (hinj.mono inter_subset_left)
  obtain ⟨s₀, hs₀, hs₀'⟩ := (Ioo_infinite hM).exists_notMem_finite hfin
  replace hs₀' : height (γ i s₀) ∉ C := fun h => hs₀' ⟨hs₀, h⟩
  have hreg : ∀ c s, height (γ c s) = height (γ i s₀) → deriv (height ∘ γ c) s ≠ 0 := by
    intro c s hs h0
    refine hs₀' (mem_iUnion.2 ⟨c, s + ((-⌊s⌋ : ℤ) : ℝ), ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩)
    · push_cast; linarith [Int.floor_le s]
    · push_cast; linarith [Int.lt_floor_add_one s]
    · rw [hper']; exact h0
    · simp only [comp_apply, hper]; exact hs
  have hd0 := hne s₀ hs₀
  have hz0 : deriv (horizontal ∘ γ i) s₀ ≠ 0 := by
    have := hW.horizontal_deriv _ (Ioo_subset_Icc_self (hI s₀ hs₀))
    rwa [← hperz k, sub_add_cancel] at this
  set σ : ℝ := if 0 < deriv (height ∘ γ i) s₀ then 1 else -1
  have hσ : σ = 1 ∨ σ = -1 := by simp only [σ]; split_ifs <;> simp
  have hσd : 0 < σ * deriv (height ∘ γ i) s₀ := by
    simp only [σ]; split_ifs with h
    · simpa using h
    · have := lt_of_le_of_ne (not_lt.1 h) hd0
      linarith
  set v : ℂ := deriv (horizontal ∘ γ i) s₀ / ((deriv (height ∘ γ i) s₀ : ℝ) : ℂ)
  have hv : v ≠ 0 := div_ne_zero hz0 (Complex.ofReal_ne_zero.2 hd0)
  have hturn : 0 < σ * (conj v * deriv (horizontal ∘ γ i) s₀).re := by
    have : deriv (horizontal ∘ γ i) s₀ = ((deriv (height ∘ γ i) s₀ : ℝ) : ℂ) * v := by
      simp only [v]; field_simp [Complex.ofReal_ne_zero.2 hd0]
    rw [this, mul_left_comm, ← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_mul,
      Complex.ofReal_re, ← mul_assoc]
    exact mul_pos hσd (Complex.normSq_pos.2 hv)
  obtain ⟨e, he, hgood⟩ : ∃ e > 0, ∀ s, |s - s₀| ≤ e → s ∈ I ∧
      0 < σ * deriv (height ∘ γ i) s ∧ 0 < σ * (conj v * deriv (horizontal ∘ γ i) s).re := by
    have h1 : ∀ᶠ s in 𝓝 s₀, 0 < σ * deriv (height ∘ γ i) s :=
      (continuous_const.mul (hd i)).continuousAt.eventually (lt_mem_nhds hσd)
    have h2 : ∀ᶠ s in 𝓝 s₀, 0 < σ * (conj v * deriv (horizontal ∘ γ i) s).re :=
      (continuous_const.mul (Complex.continuous_re.comp
        (continuous_const.mul (contDiff_infty_iff_deriv.1
            hz).2.continuous))).continuousAt.eventually
        (lt_mem_nhds hturn)
    obtain ⟨e, he, hb⟩ := Metric.eventually_nhds_iff.1
      ((show ∀ᶠ s in 𝓝 s₀, s ∈ I from isOpen_Ioo.mem_nhds hs₀).and (h1.and h2))
    exact ⟨e / 2, by linarith, fun s hs => hb (by rw [Real.dist_eq]; linarith)⟩
  obtain ⟨ρ, η, sep, T, P, hρe, hS⟩ := exists_isStraightening hγ.toIsLinkCurves i
    (s₀ := s₀) ⟨by linarith [hs₀.1], by linarith [hs₀.2, min_le_right (b + (k : ℝ)) 1]⟩ he hreg
  have hρ := hS.pos.1
  have hin : ∀ s, |s - s₀| ≤ ρ → s ∈ I := fun s hs => (hgood s (hs.trans hρe)).1
  have hL : s₀ - ρ ∈ I := hin _ (by rw [abs_le]; constructor <;> linarith)
  have hR : s₀ + ρ ∈ I := hin _ (by rw [abs_le]; constructor <;> linarith)
  have hL' : 0 < |height (γ i (s₀ - ρ)) - height (γ i s₀)| :=
    abs_pos.2 (sub_ne_zero.2 fun h => by have := hinj hL hs₀ h; linarith)
  have hR' : 0 < |height (γ i (s₀ + ρ)) - height (γ i s₀)| :=
    abs_pos.2 (sub_ne_zero.2 fun h => by have := hinj hR hs₀ h; linarith)
  set δ := min (min (η / 10) (sep / (8 * (‖v‖ + 1))))
    (min |height (γ i (s₀ - ρ)) - height (γ i s₀)| |height (γ i (s₀ + ρ)) - height (γ i s₀)| / 5)
  have hη := hS.pos.2.1
  have hsep := hS.pos.2.2
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ η / 10 := (min_le_left _ _).trans (min_le_left _ _)
  have hδ2 : δ * (8 * (‖v‖ + 1)) ≤ sep :=
    (le_div_iff₀ (by positivity)).1 ((min_le_left _ _).trans (min_le_right _ _))
  have hδ3 : δ * 5 ≤ min |height (γ i (s₀ - ρ)) - height (γ i s₀)|
      |height (γ i (s₀ + ρ)) - height (γ i s₀)| :=
    (le_div_iff₀ (by norm_num)).1 (min_le_right _ _)
  refine ⟨⟨s₀, ρ, η, sep, T, P, σ, δ, v, hS, hγ, hσ, fun s hs => (hgood s (hs.trans hρe)).2.1,
    fun s hs => (hgood s (hs.trans hρe)).2.2, hv, ⟨hδ, by linarith, ?_⟩, ⟨?_, ?_⟩,
    by linarith [hL.1], by linarith [hR.2, min_le_right (b + (k : ℝ)) 1]⟩, k, hL.1,
    hR.2.trans_le (min_le_left _ _)⟩
  · nlinarith [norm_nonneg v]
  · linarith [(min_le_left _ _).trans' hδ3]
  · linarith [(min_le_right _ _).trans' hδ3]

namespace InsertionData

variable (D : InsertionData γ i)

/-- In the interval of its level the new height has exactly two critical points, both
non-degenerate. -/
theorem critical_newHeight {a b : ℝ} (ha : D.s₀ - D.ρ < a) (hb : b < D.s₀ + D.ρ)
    (hchar : ∀ s, |s - D.s₀| ≤ D.ρ → (|D.offset i s| ≤ D.δ ↔ s ∈ Icc a b)) :
    {s ∈ Icc a b | deriv D.newHeight s = 0}.ncard = 2 ∧
      ∀ s ∈ Icc a b, deriv D.newHeight s = 0 → deriv (deriv D.newHeight) s ≠ 0 := by
  have hσ2 : D.σ * D.σ = 1 := by rcases D.sign with e | e <;> simp [e]
  have hδ := D.delta_pos
  have hnear : ∀ s ∈ Icc a b, |s - D.s₀| < D.ρ ∧ |D.offset i s| < D.η := fun s hs => by
    have h : |s - D.s₀| < D.ρ := abs_lt.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
    refine ⟨h, ((hchar s h.le).2 hs).trans_lt ?_⟩
    linarith [D.small.2.1]
  set F := fun y => D.σ * D.offset i y / D.δ
  have hF : ∀ y, HasDerivAt F (D.σ * deriv (height ∘ γ i) y / D.δ) y := fun y =>
    ((((D.contDiff_height_comp i).differentiable (by simp) y).hasDerivAt.sub_const _).const_mul
      _).div_const _
  have hdif : Differentiable ℝ zigzag := contDiff_zigzag.differentiable (by simp)
  have hG1 : ∀ s ∈ Icc a b, deriv D.newHeight =ᶠ[𝓝 s]
      fun y => deriv zigzag (F y) * deriv (height ∘ γ i) y := by
    intro s hs
    filter_upwards [(D.newHeight_eq_strand (hnear s hs).1 (hnear s hs).2).eventuallyEq_nhds]
      with y hy
    rw [hy.deriv_eq]
    refine ((((hdif (F y)).hasDerivAt.comp y (hF y)).const_mul (D.σ * D.δ)).const_add _).deriv.trans
        ?_
    field_simp [hδ.ne']
    linear_combination (deriv zigzag (F y) * deriv (height ∘ γ i) y) * hσ2
  have hh' : ∀ s ∈ Icc a b, deriv (height ∘ γ i) s ≠ 0 := fun s hs h0 => by
    have := D.slope s (hnear s hs).1.le
    simp [h0] at this
  have hzero : ∀ s ∈ Icc a b,
      (deriv D.newHeight s = 0 ↔ deriv zigzag (F s) = 0) := fun s hs => by
    rw [(hG1 s hs).eq_of_nhds]; simp [hh' s hs]
  refine ⟨?_, fun s hs h0 => ?_⟩
  · obtain ⟨a', b', ha', ha'', hb'', hb', hch, hFa, hFb⟩ :=
      D.exists_interval (k := 1 / 4) ⟨by norm_num, by norm_num⟩
    have hcard : {s ∈ Icc a b | deriv D.newHeight s = 0} = {a', b'} := by
      have hmem : ∀ x, |x - D.s₀| ≤ D.ρ → |D.offset i x| = 1 / 4 * D.δ → x ∈ Icc a b :=
        fun x hx hx' => (hchar x hx).1 (by rw [hx']; linarith)
      have habs : ∀ x, |D.σ * D.offset i x| = |D.offset i x| := fun x => by
        rcases D.sign with e | e <;> simp [e]
      have hna : |a' - D.s₀| ≤ D.ρ := abs_le.2 ⟨by linarith, by linarith⟩
      have hnb : |b' - D.s₀| ≤ D.ρ := abs_le.2 ⟨by linarith, by linarith⟩
      have hxa : |D.offset i a'| = 1 / 4 * D.δ := by
        rw [← habs, hFa, abs_neg, abs_of_pos (by positivity)]
      have hxb : |D.offset i b'| = 1 / 4 * D.δ := by
        rw [← habs, hFb, abs_of_pos (by positivity)]
      ext s
      constructor
      · rintro ⟨hs, h0⟩
        have hmono : StrictMonoOn F (Icc (D.s₀ - D.ρ) (D.s₀ + D.ρ)) :=
          strictMonoOn_of_deriv_pos (convex_Icc _ _)
            (fun y _ => (hF y).continuousAt.continuousWithinAt) fun y hy => by
              rw [interior_Icc] at hy
              rw [(hF y).deriv]
              exact div_pos (D.slope y (abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩)) hδ
        have ms : s ∈ Icc (D.s₀ - D.ρ) (D.s₀ + D.ρ) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
        rcases deriv_zigzag_eq_zero.1 ((hzero s hs).1 h0) with e | e
        · refine .inr (hmono.injOn ms ⟨by linarith, hb'.le⟩ (e.trans ?_))
          simp only [F, hFb]; field_simp
        · refine .inl (hmono.injOn ms ⟨ha'.le, by linarith⟩ (e.trans ?_))
          simp only [F, hFa]; field_simp
      · rintro (rfl | rfl)
        · refine ⟨hmem _ hna hxa, (hzero _ (hmem _ hna hxa)).2 (deriv_zigzag_eq_zero.2 (.inr ?_))⟩
          simp only [F, hFa]; field_simp
        · refine ⟨hmem _ hnb hxb, (hzero _ (hmem _ hnb hxb)).2 (deriv_zigzag_eq_zero.2 (.inl ?_))⟩
          simp only [F, hFb]; field_simp
    rw [hcard]
    exact ncard_pair (by linarith : a' < b').ne
  · have z := (hzero s hs).1 h0
    have hz2 : Differentiable ℝ (deriv zigzag) :=
      (contDiff_infty_iff_deriv.1 contDiff_zigzag).2.differentiable (by simp)
    have hh2 : Differentiable ℝ (deriv (height ∘ γ i)) :=
      (contDiff_infty_iff_deriv.1 (D.contDiff_height_comp i)).2.differentiable (by simp)
    have h2 := (((hz2 (F s)).hasDerivAt.comp s (hF s)).fun_mul (hh2 s).hasDerivAt).deriv
    simp only [comp_apply] at h2
    rw [(hG1 s hs).deriv_eq, h2, z, zero_mul, add_zero]
    exact mul_ne_zero (mul_ne_zero (deriv_deriv_zigzag_ne_zero z)
      (div_ne_zero (mul_ne_zero (by rcases D.sign with e | e <;> simp [e]) (hh' s hs)) hδ.ne'))
      (hh' s hs)

/-- The new height is allowed in any window around the strand whose column holds the zigzag, for
any curves with the height of the given ones on the component. -/
theorem isWindowHeight_newHeight {γ' : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hh : height ∘ γ' i = height ∘ γ i) {a b A B : ℝ} {J : Set ℝ}
    (hchar : ∀ s, |s - D.s₀| ≤ D.ρ → (|D.offset i s| ≤ D.δ ↔ s ∈ Icc a b)) {k : ℤ}
    (hA : A + k ≤ a) (hB : b ≤ B + k)
    (hJ : Icc (height (γ i D.s₀) - D.δ) (height (γ i D.s₀) + D.δ) ⊆ J)
    (hmem : ∀ s ∈ Icc A B, height (γ i s) ∈ J) :
    IsWindowHeight γ' i A B J D.newHeight where
  smooth := D.contDiff_newHeight.1
  periodic := D.contDiff_newHeight.2
  eqOn s hs := by
    rw [hh]
    by_cases hx : D.δ ≤ |D.offset i s|
    · exact D.newHeight_eq_self (.inl hx)
    refine D.newHeight_eq_self (.inr ?_)
    rcases D.straight.ind i s (by
      have := not_le.1 hx
      show |D.offset i s| ≤ D.η
      linarith [D.small.2.1, D.delta_pos]) with ⟨-, -, -, l, hl⟩ | ⟨h, -⟩
    swap
    · exact h
    exfalso
    have hper : D.offset i (s + l) = D.offset i s := by
      simpa using (D.periodic_offset i).int_mul l s
    have hm : |D.offset i (s + l)| < D.δ := by rw [hper]; exact not_le.1 hx
    obtain ⟨h1, h2⟩ := (hchar _ hl.le).1 hm.le
    obtain ⟨a₁, b₁, ha₁, -, -, hb₁, hch, -, -⟩ := D.exists_interval (k := 1) ⟨one_pos, by norm_num⟩
    obtain ⟨h3, h4⟩ := ((hch _ hl.le).2.1 (by simpa using hm))
    -- the point cannot be an end of the interval
    have hEq : ∀ x, |x - D.s₀| ≤ D.ρ → (x ∈ Icc a b ↔ x ∈ Icc a₁ b₁) := fun x hx => by
      rw [← hchar x hx, ← (hch x hx).1, one_mul]
    have haa : a < s + l := by
      refine h1.lt_of_ne fun e => ?_
      have hw : |(a₁ + (s + l)) / 2 - D.s₀| ≤ D.ρ := by
        have := abs_lt.1 hl
        rw [abs_le]; constructor <;> linarith
      have := ((hEq _ hw).2 ⟨by linarith, by linarith⟩).1
      linarith
    have hbb : s + l < b := by
      refine h2.lt_of_ne fun e => ?_
      have hw : |((s + l) + b₁) / 2 - D.s₀| ≤ D.ρ := by
        have := abs_lt.1 hl
        rw [abs_le]; constructor <;> linarith
      have := ((hEq _ hw).2 ⟨by linarith, by linarith⟩).2
      linarith
    have e1 : ((l - k : ℤ) : ℝ) < 0 := by push_cast; linarith [hs.1]
    have e2 : ((-1 : ℤ) : ℝ) < ((l - k : ℤ) : ℝ) := by push_cast; linarith [hs.2]
    rw [Int.cast_lt] at e2
    have e1' : l - k < 0 := by exact_mod_cast e1
    omega
  mapsTo s hs := by
    by_cases h : D.δ ≤ |D.offset i s| ∨ D.P i s = 0
    · rw [D.newHeight_eq_self h]; exact hmem s hs
    push Not at h
    have hP : D.P i s = 1 := by
      rcases D.straight.ind i s (by
        show |D.offset i s| ≤ D.η
        linarith [h.1, D.small.2.1, D.delta_pos]) with ⟨e, -⟩ | ⟨e, -⟩
      · exact e
      · exact absurd e h.2
    refine hJ ?_
    have hz := zigzag_mapsTo (show D.σ * D.offset i s / D.δ ∈ Icc (-1 : ℝ) 1 from by
      rw [mem_Icc, ← abs_le, abs_div, abs_of_pos D.delta_pos, div_le_one D.delta_pos]
      rcases D.sign with e | e <;> simpa [e] using h.1.le)
    have heq : D.newHeight s = height (γ i D.s₀) +
        D.σ * D.δ * zigzag (D.σ * D.offset i s / D.δ) := by
      simp only [newHeight, hP, offset]; ring
    rw [heq]
    rcases D.sign with e | e <;> rw [e] at hz ⊢ <;> constructor <;>
      nlinarith [hz.1, hz.2, D.delta_pos]

end InsertionData

end Canon.Kontsevich
