/-
Innermost returning arcs of a regular level on a periodic strip.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.ReturnDisc
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.SideArc
import Mathlib.Data.Set.Card

/-!
# Innermost returning arcs

Two arcs of a regular level on a strip are equal or disjoint. An arc of the level which starts
inside the segment cut off by a returning arc returns inside it, so every returning arc has one
inside it with a segment free of the level: a low or high arc. When the height has period `p` on
the edges, that segment is shorter than `p`.

## Main results

* `Manifold3.SeifertIsotopy.Thin.IsBandArc.image_subset_of_meet`
* `Manifold3.SeifertIsotopy.Thin.IsBandArc.exists_isSideArc`
-/

open Set Function Filter Topology
open scoped ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy.Thin

variable {g : ℝ × ℝ → ℝ} {t : ℝ} {w w' : ℝ → ℝ × ℝ}

/-- The points of a regular level on a bounded piece of an edge are finite. -/
theorem IsRegularLevel.finite_edge (hg : IsRegularLevel g t) {e : ℝ} (he : |e| = 1) (a b : ℝ) :
    {θ ∈ Icc a b | g (e, θ) = t}.Finite := by
  have hc : Continuous fun θ => g (e, θ) :=
    hg.smooth.continuous.comp (continuous_const.prodMk continuous_id)
  refine (isCompact_Icc.inter_right (isClosed_eq hc continuous_const)).finite
    (isDiscrete_iff_nhdsNE.2 fun θ hθ => ?_)
  have hd : HasDerivAt (fun r => g (e, r)) (fderiv ℝ g (e, θ) (0, 1)) θ :=
    (hg.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt θ
      ((hasDerivAt_const θ e).prodMk (hasDerivAt_id θ))
  rw [inf_principal_eq_bot]
  filter_upwards [hd.eventually_ne (hg.edge (e, θ) he hθ.2) (c := t)] with r hr hr'
  exact hr hr'.2

namespace IsBandArc

/-- An arc run backwards is an arc. -/
theorem reverse (h : IsBandArc g t w) : IsBandArc g t fun y => w (-y) where
  smooth := h.smooth.comp contDiff_neg
  level y hy := h.level (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
  velocity y hy := by
    rw [deriv_comp_neg]
    simpa using h.velocity (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
  start := by simpa using h.finish
  finish := by simpa using h.start
  inside y hy := h.inside (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
  injOn y hy r hr k he := by
    obtain ⟨e₁, e₂⟩ := h.injOn (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩ (-r)
      ⟨by linarith [hr.2], by linarith [hr.1]⟩ k he
    exact ⟨neg_injective e₁, e₂⟩

/-- The parameters at which an arc is on the edges are the ends. -/
theorem eq_end (h : IsBandArc g t w) {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) (he : |(w y).1| = 1) :
    y = -1 ∨ y = 1 := by
  by_contra hcon
  rw [not_or] at hcon
  exact (h.inside y ⟨hy.1.lt_of_ne' hcon.1, hy.2.lt_of_ne hcon.2⟩).ne he

/-- The arc is injective. -/
theorem injOn_self (h : IsBandArc g t w) : InjOn w (Icc (-1) 1) := fun y hy r hr he =>
  (h.injOn y hy r hr 0 (by rw [Int.cast_zero, Prod.mk_zero_zero, add_zero, he])).1

/-- At a common inner point, each of two arcs covers the other nearby. -/
theorem eventually_mem_image (hg : IsRegularLevel g t) (hw : IsBandArc g t w)
    (hw' : IsBandArc g t w') {y r : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1)
    (he : w y = w' r) : ∀ᶠ x in 𝓝[Icc (-1) 1] y, w x ∈ w' '' Ioo (-1) 1 := by
  have hrI := Ioo_subset_Icc_self hr
  set v := deriv w' r
  set L := fderiv ℝ g (w' r)
  have hL : L ≠ 0 := hg.regular _ (hw'.inside r hr).le (hw'.level r hrI)
  have hd' : HasDerivAt w' v r := (hw'.smooth.differentiable (by simp) r).hasDerivAt
  have hLv : L v = 0 := by
    have h1 : HasDerivAt (fun x => g (w' x)) (L v) r :=
      (hg.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r hd'
    refine h1.unique ((hasDerivAt_const r t).congr_of_eventuallyEq ?_)
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with x hx
    exact hw'.level x (Ioo_subset_Icc_self hx)
  set ℓ : ℝ × ℝ →L[ℝ] ℝ :=
    v.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + v.2 • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hℓ : ∀ u : ℝ × ℝ, ℓ u = v.1 * u.1 + v.2 * u.2 := fun u => rfl
  have hv : 0 < ℓ v := by
    rw [hℓ]
    rcases lt_or_eq_of_le (add_nonneg (mul_self_nonneg v.1) (mul_self_nonneg v.2)) with h | h
    · exact h
    · obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (mul_self_nonneg v.1)
        (mul_self_nonneg v.2)).1 h.symm
      exact absurd (Prod.ext (mul_self_eq_zero.1 h1) (mul_self_eq_zero.1 h2)) (hw'.velocity r hrI)
  have hker : Injective (ℓ.prod L) := by
    refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
    simp only [ContinuousLinearMap.prod_apply, Prod.mk_eq_zero] at hu
    obtain ⟨h1, h2⟩ := hu
    rw [hℓ] at h1
    have hLa := fderiv_apply_prod g (w' r) u
    have hLb := fderiv_apply_prod g (w' r) v
    rw [show fderiv ℝ g (w' r) = L from rfl, h2] at hLa
    rw [show fderiv ℝ g (w' r) = L from rfl, hLv] at hLb
    have hdet : v.2 * u.1 - v.1 * u.2 = 0 := by
      by_contra hne
      refine hL (ContinuousLinearMap.ext fun x => ?_)
      have e1 : L (1, 0) * (v.2 * u.1 - v.1 * u.2) = 0 := by
        linear_combination -v.2 * hLa + u.2 * hLb
      have e2 : L (0, 1) * (v.2 * u.1 - v.1 * u.2) = 0 := by
        linear_combination v.1 * hLa - u.1 * hLb
      have hx := fderiv_apply_prod g (w' r) x
      rw [show fderiv ℝ g (w' r) = L from rfl] at hx
      rw [hx, (mul_eq_zero.1 e1).resolve_right hne, (mul_eq_zero.1 e2).resolve_right hne]
      simp
    have hv' : 0 < v.1 * v.1 + v.2 * v.2 := hv
    have e1 : (v.1 * v.1 + v.2 * v.2) * u.1 = 0 := by linear_combination v.1 * h1 + v.2 * hdet
    have e2 : (v.1 * v.1 + v.2 * v.2) * u.2 = 0 := by linear_combination v.2 * h1 - v.1 * hdet
    exact Prod.ext ((mul_eq_zero.1 e1).resolve_left hv'.ne')
      ((mul_eq_zero.1 e2).resolve_left hv'.ne')
  set E : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ :=
    (LinearEquiv.ofBijective (ℓ.prod L).toLinearMap ⟨hker,
      LinearMap.surjective_of_injective hker⟩).toContinuousLinearEquiv
  set Γ : ℝ × ℝ → ℝ × ℝ := fun z => (ℓ z, g z)
  have hΓ : HasStrictFDerivAt Γ (E : ℝ × ℝ →L[ℝ] ℝ × ℝ) (w' r) := by
    rw [show (E : ℝ × ℝ →L[ℝ] ℝ × ℝ) = ℓ.prod L from ContinuousLinearMap.ext fun _ => rfl]
    exact ℓ.hasStrictFDerivAt.prodMk (hg.smooth.contDiffAt.hasStrictFDerivAt (by simp))
  set P := hΓ.toOpenPartialHomeomorph Γ
  have hN : P.source ∈ 𝓝 (w' r) :=
    P.open_source.mem_nhds hΓ.mem_toOpenPartialHomeomorph_source
  set f : ℝ → ℝ := fun x => ℓ (w' x)
  have hfd : HasStrictDerivAt f (ℓ v) r :=
    ℓ.hasStrictFDerivAt.comp_hasStrictDerivAt r
      (hw'.smooth.contDiffAt.hasStrictDerivAt (by simp))
  have hnhds : f '' {x | w' x ∈ P.source ∧ x ∈ Ioo (-1 : ℝ) 1} ∈ 𝓝 (f r) := by
    rw [← hfd.map_nhds_eq hv.ne']
    exact image_mem_map (inter_mem (hd'.continuousAt.preimage_mem_nhds hN) (Ioo_mem_nhds hr.1 hr.2))
  replace hN : P.source ∈ 𝓝 (w y) := by rwa [he]
  replace hnhds : f '' {x | w' x ∈ P.source ∧ x ∈ Ioo (-1 : ℝ) 1} ∈ 𝓝 (ℓ (w y)) := by rwa [he]
  filter_upwards [(hw.smooth.continuous.continuousWithinAt (s := Icc (-1) 1) (x := y)).eventually hN,
    ((ℓ.continuous.comp hw.smooth.continuous).continuousWithinAt
      (s := Icc (-1) 1) (x := y)).eventually hnhds, self_mem_nhdsWithin] with x hxN hxf hxI
  obtain ⟨r', ⟨hr'N, hr'I⟩, hr'⟩ := hxf
  refine ⟨r', hr'I, P.injOn hr'N hxN (Prod.ext hr' ?_)⟩
  show g (w' r') = g (w x)
  rw [hw'.level r' (Ioo_subset_Icc_self hr'I), hw.level x hxI]

/-- Two arcs with a common inner point have common ends. -/
theorem image_subset_of_meet (hg : IsRegularLevel g t) (hw : IsBandArc g t w)
    (hw' : IsBandArc g t w') {y r : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) (hr : r ∈ Ioo (-1 : ℝ) 1)
    (he : w y = w' r) : w '' Icc (-1) 1 ⊆ w' '' Icc (-1) 1 := by
  set S := {x | w x ∈ w' '' Ioo (-1) 1}
  set T := {x | w x ∈ w' '' Icc (-1) 1}
  have hcl : IsClosed T :=
    ((isCompact_Icc.image hw'.smooth.continuous).isClosed).preimage hw.smooth.continuous
  have hST : Ioo (-1 : ℝ) 1 ∩ T ⊆ S := by
    rintro x ⟨hx, r', hr', he'⟩
    refine ⟨r', ⟨hr'.1.lt_of_ne ?_, hr'.2.lt_of_ne ?_⟩, he'⟩
    · rintro rfl
      exact (hw.inside x hx).ne (he' ▸ hw'.start)
    · rintro rfl
      exact (hw.inside x hx).ne (he' ▸ hw'.finish)
  have hI : Ioo (-1 : ℝ) 1 ⊆ interior T := by
    refine isPreconnected_Ioo.subset_left_of_subset_union isOpen_interior hcl.isOpen_compl
      (disjoint_compl_right.mono_left interior_subset) (fun x hx => ?_) ⟨y, hy, ?_⟩
    · by_cases hxT : x ∈ T
      · obtain ⟨r', hr', he'⟩ := hST ⟨hx, hxT⟩
        have := eventually_mem_image hg hw hw' hr' he'.symm
        rw [nhdsWithin_eq_nhds.2 (Icc_mem_nhds hx.1 hx.2)] at this
        exact Or.inl (mem_interior_iff_mem_nhds.2
          (this.mono fun u hu => image_mono Ioo_subset_Icc_self hu))
      · exact Or.inr hxT
    · have := eventually_mem_image hg hw hw' hr he
      rw [nhdsWithin_eq_nhds.2 (Icc_mem_nhds hy.1 hy.2)] at this
      exact mem_interior_iff_mem_nhds.2 (this.mono fun u hu => image_mono Ioo_subset_Icc_self hu)
  rintro _ ⟨x, hx, rfl⟩
  rw [← closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)] at hx
  exact closure_minimal (hI.trans interior_subset) hcl hx

/-- An arc which starts off the ends of another has no inner point on it. -/
theorem ne_of_start_ne (hg : IsRegularLevel g t) (hw : IsBandArc g t w) (hw' : IsBandArc g t w')
    (h₁ : w' (-1) ≠ w (-1)) (h₂ : w' (-1) ≠ w 1) {x y : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1)
    (hy : y ∈ Icc (-1 : ℝ) 1) : w' x ≠ w y := by
  intro he
  rcases eq_or_lt_of_le hy.1 with rfl | hy1
  · exact (hw'.inside x hx).ne (he ▸ hw.start)
  rcases eq_or_lt_of_le hy.2 with rfl | hy2
  · exact (hw'.inside x hx).ne (he ▸ hw.finish)
  obtain ⟨s, hs, hse⟩ := image_subset_of_meet hg hw' hw hx ⟨hy1, hy2⟩ he ⟨-1, by simp, rfl⟩
  rcases hw.eq_end hs (hse ▸ hw'.start) with rfl | rfl
  exacts [h₁ hse.symm, h₂ hse.symm]

/-- **Inside a returning arc lies a low or high arc with a segment shorter than the period.** -/
theorem exists_isSideArc (hg : IsRegularLevel g t) {p : ℝ} (hp : 0 < p)
    (hper : ∀ e θ : ℝ, |e| = 1 → g (e, θ + p) = g (e, θ)) (hw : IsBandArc g t w)
    (hret : (w (-1)).1 = (w 1).1) :
    ∃ (e a b : ℝ) (v : ℝ → ℝ × ℝ), b - a < p ∧
      (IsSideArc g t e a b v ∨ IsSideArc (fun z => -g z) (-t) e a b v) := by
  set e := (w (-1)).1
  have he : |e| = 1 := hw.start
  suffices key : ∀ (n : ℕ) (a b : ℝ) (w : ℝ → ℝ × ℝ), IsBandArc g t w → w (-1) = (e, a) →
      w 1 = (e, b) → a < b → {θ ∈ Icc a b | g (e, θ) = t}.ncard ≤ n →
      ∃ (a b : ℝ) (v : ℝ → ℝ × ℝ), b - a < p ∧
        (IsSideArc g t e a b v ∨ IsSideArc (fun z => -g z) (-t) e a b v) by
    obtain ⟨a, b, v, h⟩ : ∃ (a b : ℝ) (v : ℝ → ℝ × ℝ), b - a < p ∧
        (IsSideArc g t e a b v ∨ IsSideArc (fun z => -g z) (-t) e a b v) := by
      rcases lt_trichotomy (w (-1)).2 (w 1).2 with hlt | heq | hlt
      · exact key _ _ (w 1).2 w hw rfl (Prod.ext hret.symm rfl) hlt le_rfl
      · exact absurd (hw.injOn_self (by simp) (by simp) (Prod.ext hret heq)) (by norm_num)
      · exact key _ _ _ _ hw.reverse (by simp [e, hret]) (by simp [e]) hlt le_rfl
    exact ⟨e, a, b, v, h⟩
  intro n
  induction n with
  | zero =>
    intro a b w hw ha _ hab hn
    have := (Set.ncard_eq_zero (hg.finite_edge he a b)).1 (Nat.le_zero.1 hn)
    exact absurd (show a ∈ {θ ∈ Icc a b | g (e, θ) = t} from
      ⟨left_mem_Icc.2 hab.le, ha ▸ hw.level (-1) (by simp)⟩) (this ▸ notMem_empty a)
  | succ n ih =>
    intro a b w hw ha hb hab hn
    have hta : g (e, a) = t := ha ▸ hw.level (-1) (by simp)
    have htb : g (e, b) = t := hb ▸ hw.level 1 (by simp)
    by_cases hfree : ∀ θ ∈ Ioo a b, g (e, θ) ≠ t
    · have hc : Continuous fun θ => g (e, θ) :=
        hg.smooth.continuous.comp (continuous_const.prodMk continuous_id)
      have hside : (∀ θ ∈ Ioo a b, g (e, θ) < t) ∨ ∀ θ ∈ Ioo a b, t < g (e, θ) := by
        by_contra hcon
        simp only [not_or, not_forall, not_lt] at hcon
        obtain ⟨⟨θ, hθ, h1⟩, θ', hθ', h2⟩ := hcon
        obtain ⟨r, hr, hrt⟩ := isPreconnected_Ioo.intermediate_value hθ' hθ hc.continuousOn
          (show t ∈ Icc (g (e, θ')) (g (e, θ)) from ⟨h2, h1⟩)
        exact hfree r hr hrt
      refine ⟨a, b, w, ?_, ?_⟩
      · by_contra hcon
        rw [not_lt] at hcon
        rcases hcon.eq_or_lt with heq | hlt
        · -- the level is an extreme value at the end
          obtain rfl : b = a + p := by linarith
          have hd : HasDerivAt (fun r => g (e, r)) (fderiv ℝ g (e, a) (0, 1)) a :=
            (hg.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt a
              ((hasDerivAt_const a e).prodMk (hasDerivAt_id a))
          refine hg.edge (e, a) he hta (hd.deriv ▸ IsLocalExtr.deriv_eq_zero ?_)
          rcases hside with hs | hs
          · refine Or.inr ?_
            filter_upwards [Ioo_mem_nhds (show a - p < a by linarith) (show a < a + p by linarith)]
              with θ hθ
            rcases lt_trichotomy θ a with h | rfl | h
            · have := hs (θ + p) ⟨by linarith [hθ.1], by linarith⟩
              rw [hper e θ he] at this
              exact hta.symm ▸ this.le
            · exact le_rfl
            · exact hta.symm ▸ (hs θ ⟨h, hθ.2⟩).le
          · refine Or.inl ?_
            filter_upwards [Ioo_mem_nhds (show a - p < a by linarith) (show a < a + p by linarith)]
              with θ hθ
            rcases lt_trichotomy θ a with h | rfl | h
            · have := hs (θ + p) ⟨by linarith [hθ.1], by linarith⟩
              rw [hper e θ he] at this
              exact hta.symm ▸ this.le
            · exact le_rfl
            · exact hta.symm ▸ (hs θ ⟨h, hθ.2⟩).le
        · exact hfree (a + p) ⟨by linarith, by linarith⟩ ((hper e a he).trans hta)
      · exact hside.imp (fun hs => ⟨hw, ha, hb, hab, hs⟩)
          fun hs => ⟨hw.neg, ha, hb, hab, fun θ hθ => neg_lt_neg (hs θ hθ)⟩
    · simp only [not_forall, not_not] at hfree
      obtain ⟨c, hc, hct⟩ := hfree
      obtain ⟨w', hw', hw'0⟩ := exists_isBandArc hg (p := (e, c)) he hct
      have hne : ∀ x ∈ Ioo (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1, w' x ≠ w y := fun x hx y hy =>
        ne_of_start_ne hg hw hw' (by rw [hw'0, ha]; simp [hc.1.ne'])
          (by rw [hw'0, hb]; simp [hc.2.ne]) hx hy
      set β : (ℝ → ℝ × ℝ) → ℝ → ℂ := fun u y => Complex.equivRealProdCLM.symm (u y)
      have hβre : ∀ u y, (β u y).re = (u y).1 := fun u y => by simp [β]
      have hβim : ∀ u y, (β u y).im = (u y).2 := fun u y => by simp [β]
      have hR : IsReturnArc e a b (β w) := by
        refine ⟨(abs_eq zero_le_one).1 he, hab, ?_, fun x hx y hy hxy => ?_, ?_, ?_, fun y hy => ?_⟩
        · exact (Complex.equivRealProdCLM.symm.continuous.comp hw.smooth.continuous).continuousOn
        · exact hw.injOn_self hx hy (Complex.equivRealProdCLM.symm.injective hxy)
        · apply Complex.ext <;> simp [hβre, hβim, ha]
        · apply Complex.ext <;> simp [hβre, hβim, hb]
        · rw [hβre]
          exact abs_lt.1 (hw.inside y hy)
      obtain ⟨hd1, hd2⟩ := hR.right_mem_of_left_mem (β' := β w')
        (Complex.equivRealProdCLM.symm.continuous.comp hw'.smooth.continuous).continuousOn
        (fun y hy => by rw [hβre]; exact abs_lt.1 (hw'.inside y hy))
        (fun y hy x hx h => hne y hy x hx (Complex.equivRealProdCLM.symm.injective h))
        (by rw [hβre, hw'0]) (by rw [hβim, hw'0]; exact hc)
        (by rw [hβre]; exact (abs_eq zero_le_one).1 hw'.finish)
      rw [hβre] at hd1
      rw [hβim] at hd2
      set d := (w' 1).2
      have hw'1 : w' 1 = (e, d) := Prod.ext hd1 rfl
      have hcd : c ≠ d := fun h => by
        have := hw'.injOn_self (x₁ := -1) (x₂ := 1) (by simp) (by simp) (by rw [hw'0, hw'1, h])
        norm_num at this
      obtain ⟨u, lo, hi, hu, hlo, hhi, hlt, hsub⟩ : ∃ (u : ℝ → ℝ × ℝ) (lo hi : ℝ),
          IsBandArc g t u ∧ u (-1) = (e, lo) ∧ u 1 = (e, hi) ∧ lo < hi ∧
          Icc lo hi ⊂ Icc a b := by
        rcases hcd.lt_or_gt with h | h
        · refine ⟨w', c, d, hw', hw'0, hw'1, h, (Icc_subset_Icc hc.1.le hd2.2).ssubset_of_ne ?_⟩
          exact fun heq => hc.1.not_ge (heq.symm ▸ left_mem_Icc.2 hab.le : a ∈ Icc c d).1
        · refine ⟨_, d, c, hw'.reverse, by simp [hw'1], by simp [hw'0], h,
            (Icc_subset_Icc hd2.1 hc.2.le).ssubset_of_ne ?_⟩
          exact fun heq => hc.2.not_ge (heq.symm ▸ right_mem_Icc.2 hab.le : b ∈ Icc d c).2
      refine ih lo hi u hu hlo hhi hlt (Nat.lt_succ_iff.1 (lt_of_lt_of_le
        (Set.ncard_lt_ncard ?_ (hg.finite_edge he a b)) hn))
      refine ssubset_iff_subset_not_subset.2 ⟨fun θ hθ => ⟨hsub.1 hθ.1, hθ.2⟩, fun hcon => ?_⟩
      refine hsub.2 (Icc_subset_Icc ?_ ?_)
      · exact (hcon ⟨left_mem_Icc.2 hab.le, hta⟩).1.1
      · exact (hcon ⟨right_mem_Icc.2 hab.le, htb⟩).1.2

end IsBandArc

end Manifold3.SeifertIsotopy.Thin
