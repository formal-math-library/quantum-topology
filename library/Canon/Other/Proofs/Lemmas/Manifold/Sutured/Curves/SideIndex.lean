import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.UrysohnsLemma

/-!
# Side indices of the zeros of a function

In a simply connected space a closed part of the zeros of a function, closed in them with closed
complement, carries an integer index: it is constant near each point off the part and drops by one
to the negative side of it. It is unique up to a constant, and along a path it changes by at most
the number of times at which the path is on the part.

## Main definitions

* `Canon.IsSideIndex`

## Main results

* `Canon.exists_isSideIndex`
* `Canon.IsSideIndex.sub_eq_sub`: uniqueness.
* `Canon.IsSideIndex.abs_sub_le_ncard`, `Canon.IsSideIndex.abs_sub_eq_one`
-/

noncomputable section

open Set Filter Topology Function
open scoped Real

namespace Canon

variable {X : Type*} [TopologicalSpace X]

/-- An index of the sides of a part `ℓ` of the zeros of `q`. -/
structure IsSideIndex (q : X → ℝ) (ℓ : Set X) (n : X → ℤ) : Prop where
  eventually_eq : ∀ x ∉ ℓ, ∀ᶠ y in 𝓝 x, n y = n x
  eventually_jump : ∀ x ∈ ℓ, ∀ᶠ y in 𝓝 x, n y = if q y < 0 then n x - 1 else n x

/-- A part of the zeros that is closed with closed complement in them has a side index in a simply
connected space. -/
theorem exists_isSideIndex [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] [NormalSpace X]
    {q : X → ℝ} (hq : Continuous q) {ℓ : Set X} (hℓ : ℓ ⊆ q ⁻¹' {0}) (hc : IsClosed ℓ)
    (hc' : IsClosed (q ⁻¹' {0} \ ℓ)) : ∃ n, IsSideIndex q ℓ n := by
  classical
  obtain ⟨O, V, hO, hV, hℓO, hZV, hOV⟩ := normal_separation hc hc' disjoint_sdiff_right
  obtain ⟨d, hd0, hd1, hdI⟩ := exists_continuous_zero_one_of_isClosed hO.isClosed_compl hc
    (disjoint_compl_left_iff_subset.2 hℓO)
  have hdV : ∀ x ∈ V, d x = 0 := fun x hx => hd0 fun h => disjoint_left.1 hOV h hx
  set a : X → ℝ := fun x => q x / (|q x| + d x)
  have hpos : ∀ x ∉ q ⁻¹' {0} \ ℓ, 0 < |q x| + d x := fun x hx => by
    rcases eq_or_ne (q x) 0 with h | h
    · rw [h, abs_zero, zero_add, hd1 (by_contra fun hxℓ => hx ⟨h, hxℓ⟩)]
      exact one_pos
    · exact add_pos_of_pos_of_nonneg (abs_pos.2 h) (hdI x).1
  have ha1 : ∀ x, |a x| ≤ 1 := fun x => by
    rw [abs_div, abs_of_nonneg (add_nonneg (abs_nonneg _) (hdI x).1)]
    exact div_le_one_of_le₀ (le_add_of_nonneg_right (hdI x).1)
      (add_nonneg (abs_nonneg _) (hdI x).1)
  have haV : ∀ x ∈ V, q x ≠ 0 → |a x| = 1 := fun x hx h => by
    simp [a, hdV x hx, abs_div, h]
  have hac : ∀ x ∉ q ⁻¹' {0} \ ℓ, ContinuousAt a x := fun x hx =>
    hq.continuousAt.div (hq.abs.add d.continuous).continuousAt (hpos x hx).ne'
  have hsign : ∀ x ∉ q ⁻¹' {0} \ ℓ, (a x < 0 ↔ q x < 0) ∧ (a x = 0 ↔ q x = 0) := fun x hx =>
    ⟨by rw [div_lt_iff₀ (hpos x hx), zero_mul],
      by rw [div_eq_zero_iff, or_iff_left (hpos x hx).ne']⟩
  -- the map to the circle
  set Φ : X → Circle := fun x => if x ∈ V then Circle.exp π else Circle.exp (π * a x)
  have hexp : ∀ x, |a x| = 1 → Circle.exp (π * a x) = Circle.exp π := fun x h => by
    rcases abs_eq zero_le_one |>.1 h with h | h
    · rw [h, mul_one]
    · rw [h, mul_neg, mul_one, Circle.exp_eq_exp]
      exact ⟨-1, by push_cast; ring⟩
  have hΦ : ∀ x ∉ q ⁻¹' {0} \ ℓ, Φ x = Circle.exp (π * a x) := fun x hx => by
    by_cases hV' : x ∈ V
    · simp only [Φ, if_pos hV']
      refine (hexp x (haV x hV' fun h => hx ⟨h, fun hxℓ => ?_⟩)).symm
      exact disjoint_left.1 hOV (hℓO hxℓ) hV'
    · simp [Φ, if_neg hV']
  have hΦc : Continuous Φ := continuous_iff_continuousAt.2 fun x => by
    by_cases hx : x ∈ q ⁻¹' {0} \ ℓ
    · exact (continuousAt_const (y := Circle.exp π)).congr (eventually_of_mem (hV.mem_nhds (hZV hx))
        fun y hy => by simp [Φ, if_pos hy])
    · exact ((Circle.exp.continuous.continuousAt.comp
        (continuousAt_const.mul (hac x hx)))).congr
        (eventually_of_mem (hc'.isOpen_compl.mem_nhds hx) fun y hy => (hΦ y hy).symm)
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  obtain ⟨r, hr⟩ := Circle.exp_surjective (Φ x₀)
  obtain ⟨F, ⟨-, hF⟩, -⟩ :=
    Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts ⟨Φ, hΦc⟩ x₀ r hr
  have hFΦ : ∀ x, Circle.exp (F x) = Φ x := congrFun hF
  set n : X → ℤ := fun x => ⌊F x / (2 * π)⌋
  refine ⟨n, fun x hx => ?_, fun x hx => ?_⟩
  · -- off the part the lift is no multiple of a turn
    have hne : ∀ k : ℤ, F x / (2 * π) ≠ k := fun k hk => by
      have h1 : Φ x = 1 := by
        rw [← hFΦ, Circle.exp_eq_one]
        exact ⟨k, by rw [← hk]; field_simp⟩
      by_cases hx' : x ∈ q ⁻¹' {0} \ ℓ
      · simp only [Φ, if_pos (hZV hx')] at h1
        obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 h1
        have h2 : (1 : ℝ) = m * 2 := by
          have := Real.pi_pos
          nlinarith
        have h3 : (1 : ℤ) = m * 2 := by exact_mod_cast h2
        omega
      · rw [hΦ x hx', Circle.exp_eq_one] at h1
        obtain ⟨m, hm⟩ := h1
        have h2 : a x = m * 2 := by
          have := Real.pi_pos
          nlinarith
        have hm0 : m = 0 := by
          have := ha1 x
          rw [h2, abs_le] at this
          have h3 : -1 ≤ m * 2 ∧ m * 2 ≤ 1 := by exact_mod_cast this
          omega
        rw [hm0, Int.cast_zero, zero_mul] at h2
        exact hx' ⟨(hsign x hx').2.1 h2, hx⟩
    have hfl : (n x : ℝ) < F x / (2 * π) :=
      lt_of_le_of_ne (Int.floor_le _) (hne _).symm
    filter_upwards [(F.continuous.div_const (2 * π)).continuousAt.eventually
      (Ioo_mem_nhds hfl (Int.lt_floor_add_one (F x / (2 * π))))] with y hy
    exact Int.floor_eq_iff.2 ⟨hy.1.le, hy.2⟩
  · -- on it the lift is a multiple, and moves with the sign of the function
    have hxZ : x ∉ q ⁻¹' {0} \ ℓ := fun h => h.2 hx
    have hax : a x = 0 := (hsign x hxZ).2.2 (hℓ hx)
    obtain ⟨k, hk⟩ : ∃ k : ℤ, F x = k * (2 * π) := Circle.exp_eq_one.1 (by
      rw [hFΦ, hΦ x hxZ, hax, mul_zero, Circle.exp_zero])
    set w : X → ℝ := fun y => F y / (2 * π) - a y / 2
    have hw : ContinuousAt w x :=
      (F.continuous.div_const _).continuousAt.sub ((hac x hxZ).div_const _)
    have hwx : w x = k := by simp [w, hax, hk]
    have hnx : n x = k := by
      show ⌊F x / (2 * π)⌋ = k
      rw [hk, mul_div_cancel_right₀ _ (by positivity), Int.floor_intCast]
    filter_upwards [hc'.isOpen_compl.mem_nhds hxZ,
      hw.eventually (Ioo_mem_nhds (show (k : ℝ) - 1 / 2 < w x by linarith)
        (show w x < k + 1 / 2 by linarith)),
      (hac x hxZ).eventually (Ioo_mem_nhds (show -(1 : ℝ) < a x by linarith)
        (show a x < 1 by linarith))] with y hyZ hwy hay
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 ((hFΦ y).trans (hΦ y hyZ))
    have hwm : w y = m := by simp only [w, hm]; field_simp; ring
    obtain rfl : m = k := by
      have h1 : (k : ℝ) - 1 < m ∧ (m : ℝ) < k + 1 := by
        rw [hwm] at hwy
        constructor <;> linarith [hwy.1, hwy.2]
      have h2 : k - 1 < m ∧ m < k + 1 := by exact_mod_cast h1
      omega
    have hy :
      F y / (2 * π) = m + a y / 2 := by linarith [show w y = F y / (2 * π) - a y / 2 from rfl]
    by_cases hneg : q y < 0
    · rw [if_pos hneg, hnx]
      have := (hsign y hyZ).1.2 hneg
      exact Int.floor_eq_iff.2 ⟨by push_cast; linarith [hay.1], by push_cast; linarith⟩
    · rw [if_neg hneg, hnx]
      have := not_lt.1 fun h => hneg ((hsign y hyZ).1.1 h)
      exact Int.floor_eq_iff.2 ⟨by linarith, by linarith [hay.2]⟩

namespace IsSideIndex

variable {q : X → ℝ} {ℓ : Set X} {n n' : X → ℤ}

/-- Two side indices of one part differ by a constant. -/
theorem sub_eq_sub [PreconnectedSpace X] (h : IsSideIndex q ℓ n) (h' : IsSideIndex q ℓ n')
    (x y : X) : n x - n y = n' x - n' y := by
  have hloc : IsLocallyConstant fun z => n z - n' z := (IsLocallyConstant.iff_eventually_eq _).2
    fun z => by
      by_cases hz : z ∈ ℓ
      · filter_upwards [h.eventually_jump z hz, h'.eventually_jump z hz] with w hw hw'
        rw [hw, hw']
        split_ifs <;> ring
      · filter_upwards [h.eventually_eq z hz, h'.eventually_eq z hz] with w hw hw'
        rw [hw, hw']
  linarith [hloc.apply_eq_of_preconnectedSpace x y]

/-- A side index pulled back along a homeomorphism that keeps the function. -/
theorem comp_homeomorph (h : IsSideIndex q ℓ n) (g : X ≃ₜ X) (hg : ∀ x, q (g x) = q x) :
    IsSideIndex q (g ⁻¹' ℓ) (n ∘ g) :=
  ⟨fun x hx => g.continuous.continuousAt.eventually (h.eventually_eq (g x) hx), fun x hx =>
    (g.continuous.continuousAt.eventually (h.eventually_jump (g x) hx)).mono fun y hy => by
      rw [comp_apply, hy, hg]
      rfl⟩

/-- A side index is constant on connected sets off its part. -/
theorem eq_of_isPreconnected (h : IsSideIndex q ℓ n) {S : Set X} (hS : IsPreconnected S)
    (hSℓ : Disjoint S ℓ) {x y : X} (hx : x ∈ S) (hy : y ∈ S) : n x = n y :=
  hS.constant (fun z hz => continuousWithinAt_const.congr_of_eventuallyEq
    (eventually_nhdsWithin_of_eventually_nhds (h.eventually_eq z (disjoint_left.1 hSℓ hz))) rfl)
    hx hy

variable {c : ℝ → X} {a b τ : ℝ}

/-- Along a path the index changes by at most the number of times on the part. -/
theorem abs_sub_le_ncard (h : IsSideIndex q ℓ n) (hc : Continuous c) (hab : a ≤ b)
    (ha : c a ∉ ℓ) (hb : c b ∉ ℓ) (hfin : {t ∈ Icc a b | c t ∈ ℓ}.Finite) :
    |n (c b) - n (c a)| ≤ {t ∈ Icc a b | c t ∈ ℓ}.ncard := by
  induction hk : {t ∈ Icc a b | c t ∈ ℓ}.ncard using Nat.strong_induction_on generalizing b with
  | _ k ih =>
    rcases {t ∈ Icc a b | c t ∈ ℓ}.eq_empty_or_nonempty with he | hne
    · have hd : Disjoint (c '' Icc a b) ℓ := disjoint_left.2 fun y ⟨t, ht, hty⟩ hy =>
        (eq_empty_iff_forall_notMem.1 he t) ⟨ht, hty ▸ hy⟩
      rw [h.eq_of_isPreconnected (isPreconnected_Icc.image c hc.continuousOn) hd
        (mem_image_of_mem c (right_mem_Icc.2 hab)) (mem_image_of_mem c (left_mem_Icc.2 hab))]
      simp
    obtain ⟨τ, hτ, hmax⟩ := Set.exists_max_image _ id hfin hne
    have hτa : a < τ := lt_of_le_of_ne hτ.1.1 fun e => ha (e ▸ hτ.2)
    have hτb : τ < b := lt_of_le_of_ne hτ.1.2 fun e => hb (e ▸ hτ.2)
    -- a time just before the last one
    have hev : ∀ᶠ t in 𝓝[<] τ, a ≤ t ∧ c t ∉ ℓ ∧
        n (c t) = if q (c t) < 0 then n (c τ) - 1 else n (c τ) := by
      filter_upwards [Ioo_mem_nhdsLT hτa,
        nhdsWithin_le_nhds ((hfin.sdiff (t := {τ})).isClosed.isOpen_compl.mem_nhds
          (by simp : τ ∈ _)),
        nhdsWithin_le_nhds (hc.continuousAt.eventually (h.eventually_jump _ hτ.2))] with t ht ht' hj
      exact ⟨ht.1.le, fun hmem => ht' ⟨⟨⟨ht.1.le, (ht.2.trans hτb).le⟩, hmem⟩,
        fun e => ht.2.ne e⟩, hj⟩
    obtain ⟨s, ⟨has, hs, hjs⟩, hsτ⟩ := (hev.and self_mem_nhdsWithin).exists
    obtain ⟨u, hju, hτu, hub⟩ : ∃ u, (n (c u) = if q (c u) < 0 then n (c τ) - 1 else n (c τ)) ∧
        τ < u ∧ u ≤ b := by
      obtain ⟨u, hu, hu'⟩ := ((eventually_nhdsWithin_of_eventually_nhds (s := Ioi τ)
        (hc.continuousAt.eventually (h.eventually_jump _ hτ.2))).and (Ioc_mem_nhdsGT hτb)).exists
      exact ⟨u, hu, hu'.1, hu'.2⟩
    have hnb : n (c b) = n (c u) := by
      refine h.eq_of_isPreconnected (isPreconnected_Icc.image c hc.continuousOn) ?_
        (mem_image_of_mem c (right_mem_Icc.2 hub)) (mem_image_of_mem c (left_mem_Icc.2 hub))
      exact disjoint_left.2 fun y ⟨t, ht, hty⟩ hy => (hτu.trans_le ht.1).not_ge
        (hmax t ⟨⟨hτa.le.trans (hτu.le.trans ht.1), ht.2⟩, hty ▸ hy⟩)
    have hlast : |n (c b) - n (c s)| ≤ 1 := by
      rw [hnb, hju, hjs, abs_le]
      split_ifs <;> constructor <;> linarith
    have hsub : {t ∈ Icc a s | c t ∈ ℓ} ⊆ {t ∈ Icc a b | c t ∈ ℓ} \ {τ} := fun t ht =>
      ⟨⟨⟨ht.1.1, ht.1.2.trans ((mem_Iio.1 hsτ).le.trans hτb.le)⟩, ht.2⟩,
        fun e => (mem_Iio.1 hsτ).not_ge ((show t = τ from e) ▸ ht.1.2)⟩
    have hlt : {t ∈ Icc a s | c t ∈ ℓ}.ncard < k :=
      (ncard_le_ncard hsub hfin.sdiff).trans_lt (hk ▸ ncard_sdiff_singleton_lt_of_mem hτ hfin)
    have := ih _ hlt has hs (hfin.subset (hsub.trans sdiff_subset)) rfl
    calc |n (c b) - n (c a)| ≤ |n (c b) - n (c s)| + |n (c s) - n (c a)| := abs_sub_le _ _ _
      _ ≤ k := by omega

/-- Past a single time at which the function changes sign the index moves by one. -/
theorem abs_sub_eq_one (h : IsSideIndex q ℓ n) (hc : Continuous c) (haτ : a < τ) (hτb : τ < b)
    (hτ : c τ ∈ ℓ) (honly : ∀ t ∈ Icc a b, t ≠ τ → c t ∉ ℓ)
    (hsign : (∀ᶠ t in 𝓝[≠] τ, (q (c t) < 0 ↔ t < τ)) ∨ ∀ᶠ t in 𝓝[≠] τ, (q (c t) < 0 ↔ τ < t)) :
    |n (c b) - n (c a)| = 1 := by
  have hj := hc.continuousAt.eventually (h.eventually_jump _ hτ)
  have hside : ∀ {u v : ℝ}, u ≤ v → a ≤ u → v ≤ b → (∀ t ∈ Icc u v, t ≠ τ) →
      n (c v) = n (c u) := fun {u v} huv hu hv hne =>
    h.eq_of_isPreconnected (isPreconnected_Icc.image c hc.continuousOn)
      (disjoint_left.2 fun y ⟨t, ht, hty⟩ hy =>
        honly t ⟨hu.trans ht.1, ht.2.trans hv⟩ (hne t ht) (hty ▸ hy))
      (mem_image_of_mem c (right_mem_Icc.2 huv)) (mem_image_of_mem c (left_mem_Icc.2 huv))
  rcases hsign with hs | hs
  all_goals
    obtain ⟨s, ⟨hs1, hs2⟩, hs3⟩ := (((hs.filter_mono (nhdsLT_le_nhdsNE τ)).and
      (hj.filter_mono nhdsWithin_le_nhds)).and (Ioo_mem_nhdsLT haτ)).exists
    obtain ⟨u, ⟨hu1, hu2⟩, hu3⟩ := (((hs.filter_mono (nhdsGT_le_nhdsNE τ)).and
      (hj.filter_mono nhdsWithin_le_nhds)).and (Ioo_mem_nhdsGT hτb)).exists
    have e1 : n (c s) = n (c a) := hside hs3.1.le le_rfl (hs3.2.le.trans hτb.le)
      fun t ht => (ht.2.trans_lt hs3.2).ne
    have e2 : n (c b) = n (c u) := hside hu3.2.le (haτ.le.trans hu3.1.le) le_rfl
      fun t ht => (hu3.1.trans_le ht.1).ne'
    simp only [hs3.2, not_lt.2 hs3.2.le, hu3.1, not_lt.2 hu3.1.le, iff_true, iff_false] at hs1 hu1
    simp only [hs1, hu1, if_true, if_false] at hs2 hu2
    rw [e2, ← e1, hs2, hu2]
    norm_num

end IsSideIndex

end Canon
