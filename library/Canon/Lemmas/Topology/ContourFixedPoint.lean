/-
Fixed points of shrinking maps of trees given by contours.
-/
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.IntermediateValue

/-!
# Shrinking maps of contour trees

A height function on an interval folds it into a tree: the distance of two points is the sum of
their heights less twice the lowest height between them.  A map which preserves the points at
distance zero and shrinks by a factor every short step shrinks the distance, so it has a point at
distance zero from its image.

* `Surface.treeDist`: the distance.
* `Surface.treeDist_le_div`: the distance shrinks.
* `Surface.exists_treeDist_eq_zero`: the fixed point.
-/

noncomputable section

open Set

namespace Surface

/-- The distance in the tree of a height function. -/
def treeDist (h : ℝ → ℝ) (s u : ℝ) : ℝ :=
  h s + h u - 2 * sInf (h '' uIcc s u)

variable {h : ℝ → ℝ} {a b s u w : ℝ}

/-- The lowest height between two points is attained. -/
theorem exists_isLeast_uIcc (hh : LipschitzWith 1 h) (s u : ℝ) :
    ∃ w ∈ uIcc s u, h w = sInf (h '' uIcc s u) ∧ ∀ x ∈ uIcc s u, h w ≤ h x := by
  obtain ⟨w, hw, hmin⟩ := isCompact_uIcc.exists_isMinOn nonempty_uIcc hh.continuous.continuousOn
  have hmin : ∀ x ∈ uIcc s u, h w ≤ h x := isMinOn_iff.1 hmin
  exact ⟨w, hw, (IsLeast.csInf_eq ⟨mem_image_of_mem _ hw, forall_mem_image.2 hmin⟩).symm, hmin⟩

theorem treeDist_comm (h : ℝ → ℝ) (s u : ℝ) : treeDist h s u = treeDist h u s := by
  rw [treeDist, treeDist, uIcc_comm, add_comm (h s)]

theorem treeDist_nonneg (hh : LipschitzWith 1 h) (s u : ℝ) : 0 ≤ treeDist h s u := by
  obtain ⟨w, -, hw, hmin⟩ := exists_isLeast_uIcc hh s u
  have := hmin s left_mem_uIcc
  have := hmin u right_mem_uIcc
  rw [treeDist, ← hw]
  linarith

theorem treeDist_le_abs (hh : LipschitzWith 1 h) (s u : ℝ) : treeDist h s u ≤ |s - u| := by
  obtain ⟨w, hw, he, -⟩ := exists_isLeast_uIcc hh s u
  have h₁ : h s - h w ≤ |s - w| := le_trans (le_abs_self _) (by
    simpa [Real.dist_eq] using hh.dist_le_mul s w)
  have h₂ : h u - h w ≤ |u - w| := le_trans (le_abs_self _) (by
    simpa [Real.dist_eq] using hh.dist_le_mul u w)
  have h₃ : |s - w| + |u - w| = |s - u| := by
    rcases mem_uIcc.1 hw with hw | hw
    · rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
      ring
    · rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
      ring
  rw [treeDist, ← he]
  linarith

theorem treeDist_triangle (hh : LipschitzWith 1 h) (s w u : ℝ) :
    treeDist h s u ≤ treeDist h s w + treeDist h w u := by
  obtain ⟨p, hp, hpe, hpm⟩ := exists_isLeast_uIcc hh s w
  obtain ⟨q, hq, hqe, hqm⟩ := exists_isLeast_uIcc hh w u
  obtain ⟨r, hr, hre, -⟩ := exists_isLeast_uIcc hh s u
  have h₁ := hpm w right_mem_uIcc
  have h₂ := hqm w left_mem_uIcc
  have h₃ : min (h p) (h q) ≤ h r := by
    rcases uIcc_subset_uIcc_union_uIcc hr with hr' | hr'
    exacts [(min_le_left _ _).trans (hpm r hr'), (min_le_right _ _).trans (hqm r hr')]
  simp only [treeDist, ← hpe, ← hqe, ← hre]
  rcases min_le_iff.1 h₃ with h₃ | h₃ <;> linarith

/-- At distance zero no point between is lower and the two heights agree. -/
theorem treeDist_eq_zero_iff (hh : LipschitzWith 1 h) :
    treeDist h s u = 0 ↔ h s = h u ∧ ∀ x ∈ uIcc s u, h s ≤ h x := by
  obtain ⟨w, hw, he, hmin⟩ := exists_isLeast_uIcc hh s u
  have h₁ := hmin s left_mem_uIcc
  have h₂ := hmin u right_mem_uIcc
  rw [treeDist, ← he]
  refine ⟨fun h0 => ⟨by linarith, fun x hx => by linarith [hmin x hx]⟩, fun ⟨h0, h3⟩ => ?_⟩
  linarith [h3 w hw]

/-- A point is joined to a lower one, below which nothing lies between, by the drop of height. -/
theorem dist_le_of_descent (hh : LipschitzWith 1 h) (B : Finset ℝ) {δ : ℝ → ℝ → ℝ}
    (tri : ∀ x y z, δ x z ≤ δ x y + δ y z) {K : ℝ}
    (hpiece : ∀ x y, a ≤ x → x ≤ y → y ≤ b → (∀ c ∈ B, c ≤ x ∨ y ≤ c) →
      δ x y ≤ K * (y - x) ∧ (h y - h x = y - x ∨ h y - h x = x - y))
    (hzero : ∀ x y, a ≤ x → x ≤ y → y ≤ b → h x = h y → (∀ z ∈ Icc x y, h x ≤ h z) → δ x y ≤ 0)
    (hs : a ≤ s) (hw : w ≤ b) (hsw : s ≤ w) (hmin : ∀ x ∈ Icc s w, h w ≤ h x) :
    δ s w ≤ K * (h s - h w) := by
  induction n : (B.filter fun c => s < c ∧ c < w).card using Nat.strong_induction_on generalizing s
  next n ih =>
  subst n
  -- the furthest point of the same height with nothing lower before it
  let S := {x | x ∈ Icc s w ∧ h x = h s ∧ ∀ z ∈ Icc s w, z < x → h s ≤ h z}
  have hS : IsCompact S := by
    refine isCompact_Icc.inter_right ((isClosed_eq hh.continuous continuous_const).inter ?_)
    change IsClosed {x | ∀ z ∈ Icc s w, z < x → h s ≤ h z}
    simp only [ofPred_forall]
    refine isClosed_biInter fun z _ => ?_
    by_cases hz : h s ≤ h z
    · simp [hz]
    · simp only [hz, imp_false, not_lt]
      exact isClosed_Iic
  obtain ⟨t, ⟨ht, hte, hbefore⟩, htmax⟩ := hS.exists_isGreatest
    ⟨s, left_mem_Icc.2 hsw, rfl, fun z hz hzs => absurd hz.1 (not_le.2 hzs)⟩
  have hst : δ s t ≤ 0 := hzero s t hs ht.1 (ht.2.trans hw) hte.symm fun z hz => by
    rcases hz.2.eq_or_lt with rfl | hzt
    exacts [hte.ge, hbefore z ⟨hz.1, hz.2.trans ht.2⟩ hzt]
  rcases ht.2.eq_or_lt with rfl | htw
  · rw [hte, sub_self, mul_zero]
    exact hst
  let T := insert w (B.filter fun c => t < c ∧ c < w)
  set q := T.min' (Finset.insert_nonempty _ _) with hq
  have hqT : q ∈ T := T.min'_mem _
  have hq' : t < q ∧ q ≤ w := by
    rcases Finset.mem_insert.1 hqT with e | e
    · rw [e]; exact ⟨htw, le_rfl⟩
    · exact ⟨(Finset.mem_filter.1 e).2.1, (Finset.mem_filter.1 e).2.2.le⟩
  obtain ⟨h₁, h₂⟩ := hpiece t q (hs.trans ht.1) hq'.1.le (hq'.2.trans hw) fun c hc => by
    by_contra! hcon
    have hcT : c ∈ T := Finset.mem_insert_of_mem
      (Finset.mem_filter.2 ⟨hc, hcon.1, hcon.2.trans_le hq'.2⟩)
    exact absurd (T.min'_le c hcT) (not_le.2 hcon.2)
  have hdrop : h q - h t = t - q := h₂.resolve_left fun e => by
    -- rising after `t`, the height would return later
    obtain ⟨y, ⟨hy, hye : h y = h s⟩, hymin⟩ :=
      (isCompact_Icc.inter_right (isClosed_singleton.preimage hh.continuous)).exists_isLeast
        (s := Icc q w ∩ h ⁻¹' {h s}) <| by
          obtain ⟨y, hy⟩ := intermediate_value_Icc' hq'.2 hh.continuous.continuousOn
            ⟨hmin s (left_mem_Icc.2 hsw), by linarith [hq'.1]⟩
          exact ⟨y, hy⟩
    refine absurd (htmax ⟨⟨by linarith [ht.1, hq'.1, hy.1], hy.2⟩, hye, fun z hz hzy => ?_⟩)
      (not_le.2 (hq'.1.trans_le hy.1))
    rcases lt_or_ge z t with hzt | hzt
    · exact hbefore z hz hzt
    rcases le_or_gt z q with hzq | hzq
    · have htri : |h q - h z| ≤ |q - z| := by simpa [Real.dist_eq] using hh.dist_le_mul q z
      rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ q - z)] at htri
      linarith [le_abs_self (h q - h z)]
    · by_contra! hlt
      obtain ⟨x, hx, hxe⟩ := intermediate_value_Icc' hzq.le hh.continuous.continuousOn
        ⟨hlt.le, by linarith [hq'.1]⟩
      have := hymin ⟨⟨hx.1, hx.2.trans (hzy.le.trans hy.2)⟩, hxe⟩
      linarith [hx.2]
  have hrest : δ q w ≤ K * (h q - h w) := by
    rcases hq'.2.eq_or_lt with e | e
    · have := hzero w w (hs.trans hsw) le_rfl hw rfl fun z hz => by
        rw [le_antisymm hz.2 hz.1]
      rw [e, sub_self, mul_zero]
      exact this
    · refine ih _ (Finset.card_lt_card ?_) (by linarith [ht.1]) hq'.2
        (fun x hx => hmin x ⟨by linarith [ht.1, hx.1], hx.2⟩) rfl
      refine Finset.ssubset_iff_subset_ne.2 ⟨fun c hc => ?_, fun he => ?_⟩
      · simp only [Finset.mem_filter] at hc ⊢
        exact ⟨hc.1, by linarith [ht.1], hc.2.2⟩
      · have hqB : q ∈ B.filter fun c => t < c ∧ c < w :=
          (Finset.mem_insert.1 hqT).resolve_left e.ne
        simp only [Finset.mem_filter] at hqB
        have : q ∈ B.filter fun c => q < c ∧ c < w := he ▸ Finset.mem_filter.2
          ⟨hqB.1, by linarith [ht.1], e⟩
        exact lt_irrefl q (Finset.mem_filter.1 this).2.1
  calc δ s w ≤ δ s t + (δ t q + δ q w) := (tri s t w).trans (by linarith [tri t q w])
    _ ≤ 0 + (K * (q - t) + K * (h q - h w)) := by linarith
    _ = _ := by rw [← hte, show q - t = h t - h q by linarith]; ring

/-- A map which shrinks short steps and preserves distance zero shrinks the distance. -/
theorem treeDist_le_div (hh : LipschitzWith 1 h) (B : Finset ℝ)
    (hslope : ∀ x y, a ≤ x → x ≤ y → y ≤ b → (∀ c ∈ B, c ≤ x ∨ y ≤ c) →
      h y - h x = y - x ∨ h y - h x = x - y)
    {f : ℝ → ℝ} {R : ℝ}
    (hpiece : ∀ x y, a ≤ x → x ≤ y → y ≤ b → (∀ c ∈ B, c ≤ x ∨ y ≤ c) →
      treeDist h (f x) (f y) ≤ (y - x) / R)
    (hzero : ∀ x y, a ≤ x → x ≤ y → y ≤ b → h x = h y → (∀ z ∈ Icc x y, h x ≤ h z) →
      treeDist h (f x) (f y) = 0)
    (hs : s ∈ Icc a b) (hu : u ∈ Icc a b) :
    treeDist h (f s) (f u) ≤ treeDist h s u / R := by
  let δ : ℝ → ℝ → ℝ := fun x y => treeDist h (f x) (f y)
  have tri : ∀ x y z, δ x z ≤ δ x y + δ y z := fun x y z => treeDist_triangle hh _ _ _
  have hshrink : ∀ s u, a ≤ s → s ≤ u → u ≤ b → δ s u ≤ treeDist h s u / R := by
    intro s u hs hsu hu
    obtain ⟨w, hw, he, hmin⟩ := exists_isLeast_uIcc hh s u
    rw [uIcc_of_le hsu] at hw hmin
    have h₁ := dist_le_of_descent hh B tri (K := R⁻¹)
      (fun x y hx hxy hy hc => ⟨(hpiece x y hx hxy hy hc).trans_eq (by ring),
        hslope x y hx hxy hy hc⟩)
      (fun x y hx hxy hy e hz => (hzero x y hx hxy hy e hz).le) hs (hw.2.trans hu) hw.1
      (fun x hx => hmin x ⟨hx.1, hx.2.trans hw.2⟩)
    -- the other side, reflected
    have h₂ := dist_le_of_descent (h := fun x => h (-x)) (a := -b) (b := -a)
      (LipschitzWith.mk_one fun x y => by
        simpa [Real.dist_eq, abs_sub_comm, neg_add_eq_sub] using hh.dist_le_mul (-x) (-y))
      (B.image Neg.neg) (δ := fun x y => δ (-x) (-y)) (fun x y z => tri _ _ _) (K := R⁻¹)
      (fun x y hx hxy hy hc => by
        have hc' : ∀ c ∈ B, c ≤ -y ∨ -x ≤ c := fun c hcB =>
          (hc (-c) (Finset.mem_image_of_mem _ hcB)).elim (fun hle => .inr (by linarith))
            fun hle => .inl (by linarith)
        refine ⟨?_, ?_⟩
        · simp only [δ, treeDist_comm h (f (-x))]
          exact (hpiece _ _ (by linarith) (by linarith) (by linarith) hc').trans_eq (by ring)
        · rcases hslope (-y) (-x) (by linarith) (by linarith) (by linarith) hc' with e | e
          exacts [.inr (by linarith), .inl (by linarith)])
      (fun x y hx hxy hy e hz => by
        simp only [δ, treeDist_comm h (f (-x))]
        refine (hzero _ _ (by linarith) (by linarith) (by linarith) e.symm fun z hz' => ?_).le
        have := hz (-z) ⟨by linarith [hz'.2], by linarith [hz'.1]⟩
        simp only [neg_neg] at this
        linarith)
      (s := -u) (w := -w) (by linarith) (by linarith [hs, hw.1]) (by linarith [hw.2])
      (fun x hx => by
        rw [neg_neg]
        exact hmin _ ⟨by linarith [hw.1, hx.2], by linarith [hx.1]⟩)
    simp only [neg_neg] at h₂
    have h₃ := tri s w u
    have h₄ : δ w u = δ u w := treeDist_comm h _ _
    rw [treeDist, ← he, div_eq_mul_inv]
    linarith
  rcases le_total s u with hsu | hsu
  · exact hshrink s u hs.1 hsu hu.2
  · rw [treeDist_comm h s, treeDist_comm h (f s)]
    exact hshrink u s hu.1 hsu hs.2

/-- **Fixed points of shrinking maps of contour trees.** -/
theorem exists_treeDist_eq_zero (hh : LipschitzWith 1 h) (hab : a ≤ b) (B : Finset ℝ)
    (hslope : ∀ x y, a ≤ x → x ≤ y → y ≤ b → (∀ c ∈ B, c ≤ x ∨ y ≤ c) →
      h y - h x = y - x ∨ h y - h x = x - y)
    {f : ℝ → ℝ} (hmaps : MapsTo f (Icc a b) (Icc a b)) {R : ℝ} (hR : 1 < R)
    (hpiece : ∀ x y, a ≤ x → x ≤ y → y ≤ b → (∀ c ∈ B, c ≤ x ∨ y ≤ c) →
      treeDist h (f x) (f y) ≤ (y - x) / R)
    (hzero : ∀ x y, a ≤ x → x ≤ y → y ≤ b → h x = h y → (∀ z ∈ Icc x y, h x ≤ h z) →
      treeDist h (f x) (f y) = 0) :
    ∃ p ∈ Icc a b, treeDist h p (f p) = 0 := by
  have hshrink : ∀ {s u}, s ∈ Icc a b → u ∈ Icc a b →
      treeDist h (f s) (f u) ≤ treeDist h s u / R := fun hs hu =>
    treeDist_le_div hh B hslope hpiece hzero hs hu
  let F : ℝ → ℝ := fun x => treeDist h x (f x)
  have hF : ContinuousOn F (Icc a b) := by
    refine (LipschitzOnWith.of_dist_le_mul (K := 2) fun x hx y hy => ?_).continuousOn
    have key : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → |F x - F y| ≤ 2 * |x - y| := by
      intro x hx y hy hxy
      have h₀ := treeDist_le_abs hh x y
      have h₁ := (hshrink hx hy).trans
        (div_le_self (treeDist_nonneg hh x y) hR.le)
      have h₂ := treeDist_triangle hh x y (f x)
      have h₃ := treeDist_triangle hh y (f y) (f x)
      have h₄ := treeDist_triangle hh y x (f y)
      have h₅ := treeDist_triangle hh x (f x) (f y)
      have h₆ := treeDist_comm h x y
      have h₇ := treeDist_comm h (f y) (f x)
      simp only [F]
      exact abs_le.2 ⟨by linarith, by linarith⟩
    simp only [Real.dist_eq, NNReal.coe_ofNat]
    rcases le_total x y with hle | hle
    · exact key x hx y hy hle
    · rw [abs_sub_comm, abs_sub_comm x]
      exact key y hy x hx hle
  obtain ⟨p, hp, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hab) hF
  refine ⟨p, hp, le_antisymm ?_ (treeDist_nonneg hh _ _)⟩
  have hfp := hmaps hp
  have h₁ : F (f p) ≤ F p / R := hshrink hp hfp
  have h₂ : F p ≤ F (f p) := hmin hfp
  have h₃ : F p ≤ F p / R := h₂.trans h₁
  rw [le_div_iff₀ (by linarith)] at h₃
  change F p ≤ 0
  nlinarith [treeDist_nonneg hh p (f p)]

end Surface

end
