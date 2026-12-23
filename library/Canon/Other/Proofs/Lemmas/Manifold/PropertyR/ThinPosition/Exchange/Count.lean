import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.LevelCount

/-!
# An exchange lowers the width

An arc of a knot above a level and an arc below it are replaced by at most two extrema near the
level. Each critical level passed by an arc loses at least two points, the level of its top loses
all, and there are not many more points on the level than on that of the top and the critical
levels between. So the width drops.

## Main results

* `Canon.ThinPosition.width_lt_of_exchange`: the width drops.
-/

noncomputable section

open Set Filter Topology Function
open scoped ContDiff

namespace Canon.ThinPosition

variable {f : ℝ → ℝ} {a b r : ℝ}

/-- An arc over a level passes twice through the heights between the level and its top. -/
theorem exists_top (hf : ContDiff ℝ ∞ f) (hab : a < b) (ha : f a = r) (hb : f b = r)
    (hhigh : ∀ t ∈ Ioo a b, r < f t) :
    ∃ T ∈ Ioo a b, deriv f T = 0 ∧ r < f T ∧
      ∀ c ∈ Ioo r (f T), ∃ t₁ ∈ Ioo a b, ∃ t₂ ∈ Ioo a b, t₁ ≠ t₂ ∧ f t₁ = c ∧ f t₂ = c := by
  obtain ⟨T, hT, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hab.le)
    hf.continuous.continuousOn
  obtain ⟨m, hm⟩ := nonempty_Ioo.2 hab
  have hTm : r < f T := (hhigh m hm).trans_le (hmax (Ioo_subset_Icc_self hm))
  have hT' : T ∈ Ioo a b := ⟨hT.1.lt_of_ne fun h => hTm.ne' (h ▸ ha),
    hT.2.lt_of_ne fun h => hTm.ne' (h ▸ hb)⟩
  refine ⟨T, hT', (hmax.isLocalMax (Icc_mem_nhds hT'.1 hT'.2)).deriv_eq_zero, hTm, fun c hc => ?_⟩
  obtain ⟨t₁, ht₁, he₁⟩ :=
    intermediate_value_Ioo hT'.1.le hf.continuous.continuousOn (ha.symm ▸ hc : c ∈ Ioo (f a) (f T))
  obtain ⟨t₂, ht₂, he₂⟩ :=
    intermediate_value_Ioo' hT'.2.le hf.continuous.continuousOn (hb.symm ▸ hc : c ∈ Ioo (f b) (f T))
  exact ⟨t₁, ⟨ht₁.1, ht₁.2.trans hT'.2⟩, t₂, ⟨hT'.1.trans ht₂.1, ht₂.2⟩,
    (ht₁.2.trans ht₂.1).ne, he₁, he₂⟩

/-- The parameters inside an arc of at most one turn are different points. -/
theorem injOn_fract_Ioo (hb1 : b ≤ a + 1) : InjOn Int.fract (Ioo a b) := fun x hx y hy e => by
  obtain ⟨m, hm⟩ := Int.fract_eq_fract.1 e
  have h1 : (m : ℝ) < 1 := by linarith [hx.2, hy.1]
  have h2 : -1 < (m : ℝ) := by linarith [hx.1, hy.2]
  norm_cast at h1 h2
  rw [show m = 0 by omega, Int.cast_zero, sub_eq_zero] at hm
  exact hm

variable {L L' : Knot}

/-- The width as a sum over the critical levels. -/
theorem HasGenericHeight.width_eq (hL : HasGenericHeight L) :
    width L = ∑ c ∈ hL.finite_critical.toFinset.image (height L), levelCount L c := by
  rw [Finset.sum_image (by rw [Set.Finite.coe_toFinset]; exact hL.injOn), width,
    finsum_mem_eq_finite_toFinset_sum _ hL.finite_critical]

/-- The derivative of the height is periodic. -/
theorem periodic_deriv_height (L : Knot) : Periodic (deriv (height L)) 1 := fun y => by
  rw [← deriv_comp_add_const (height L) 1 y]
  exact congrArg (deriv · y) (funext (periodic_height L))

/-- The height and its derivative at the parameter in the first turn. -/
theorem height_fract (L : Knot) (x : ℝ) :
    height L (Int.fract x) = height L x ∧ deriv (height L) (Int.fract x) = deriv (height L) x := by
  rw [Int.fract, show x - (⌊x⌋ : ℝ) = x - (⌊x⌋ : ℤ) * 1 by ring]
  exact ⟨(periodic_height L).sub_int_mul_eq _, (periodic_deriv_height L).sub_int_mul_eq _⟩

/-- An arc of at most one turn has no more points at a height than the knot, and two parameters
of it at one height are two points. -/
theorem HasGenericHeight.two_le_levelCount (hL : HasGenericHeight L) (hb1 : b ≤ a + 1)
    {c t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Ioo a b) (ht₂ : t₂ ∈ Ioo a b) (hne : t₁ ≠ t₂) (he₁ : height L t₁ = c)
    (he₂ : height L t₂ = c) :
    2 ≤ {t ∈ Ioo a b | height L t = c}.ncard ∧ 2 ≤ levelCount L c := by
  have hinj : InjOn Int.fract {t ∈ Ioo a b | height L t = c} :=
    (injOn_fract_Ioo hb1).mono fun _ hx => hx.1
  have hsub : MapsTo Int.fract {t ∈ Ioo a b | height L t = c}
      {t ∈ Ico (0 : ℝ) 1 | height L t = c} := fun x hx =>
    ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, (height_fract L x).1.trans hx.2⟩
  have hfl := finite_level hL.simple c
  have htwo : 2 ≤ {t ∈ Ioo a b | height L t = c}.ncard := by
    rw [← ncard_pair hne]
    exact ncard_le_ncard (insert_subset ⟨ht₁, he₁⟩ (singleton_subset_iff.2 ⟨ht₂, he₂⟩))
      (Finite.of_finite_image (hfl.subset (mapsTo_iff_image_subset.1 hsub)) hinj)
  exact ⟨htwo, htwo.trans (ncard_le_ncard_of_injOn _ hsub hinj hfl)⟩

open scoped Classical in
/-- An exchange lowers the width: an arc above a regular level and one below it are replaced by at
most two extrema, each on a height with at least two points fewer than the level; no other critical
height gains a point, and those on the two arcs lose them. -/
theorem width_lt_of_exchange (hL : HasGenericHeight L) (hL' : HasGenericHeight L')
    (hr : r ∉ height L '' critical L) {a' b' : ℝ} (hab : a < b) (hb1 : b ≤ a + 1)
    (ha : height L a = r) (hb : height L b = r) (hhigh : ∀ t ∈ Ioo a b, r < height L t)
    (hab' : a' < b') (hb1' : b' ≤ a' + 1) (ha' : height L a' = r) (hb' : height L b' = r)
    (hlow : ∀ t ∈ Ioo a' b', height L t < r) {E : Finset ℝ} (hE : E.card ≤ 2)
    (hnew : ∀ c ∈ height L' '' critical L',
      ((∃ s ∈ critical L, height L s = c ∧ ∀ k : ℤ, s + k ∉ Ioo a b ∧ s + k ∉ Ioo a' b') ∧
        levelCount L' c + {t ∈ Ioo a b | height L t = c}.ncard +
          {t ∈ Ioo a' b' | height L t = c}.ncard ≤ levelCount L c) ∨
      (c ∈ E ∧ levelCount L' c + 2 ≤ levelCount L r)) :
    width L' < width L := by
  have hper := periodic_height L
  have hfr := fun x => (height_fract L x).1
  have hreg : ∀ s ∈ critical L, height L s ≠ r := fun s hs h => hr ⟨s, hs, h⟩
  -- the top of the arc above and the bottom of the one below
  obtain ⟨T, hT, hT0, hrT, htwo⟩ := exists_top (contDiff_height L) hab ha hb hhigh
  obtain ⟨T', hT', hT0', hTr', htwo'⟩ := exists_top (f := fun t => -height L t) (r := -r)
    (contDiff_height L).neg hab' (by simp [ha']) (by simp [hb'])
    (fun t ht => neg_lt_neg (hlow t ht))
  rw [deriv.fun_neg, neg_eq_zero] at hT0'
  obtain ⟨S, hS, hrS, ⟨k, hk⟩, hbtw⟩ : ∃ s ∈ critical L, r < height L s ∧
      (∃ k : ℤ, s + k ∈ Ioo a b) ∧ ∀ c ∈ Ioo r (height L s),
        2 ≤ {t ∈ Ioo a b | height L t = c}.ncard ∧ 2 ≤ levelCount L c := by
    refine ⟨Int.fract T, ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩,
      (height_fract L T).2.trans hT0⟩, hrT.trans_eq (hfr T).symm,
      ⟨⌊T⌋, by rwa [Int.fract_add_floor]⟩, fun c hc => ?_⟩
    rw [(height_fract L T).1] at hc
    obtain ⟨t₁, ht₁, t₂, ht₂, hne, he₁, he₂⟩ := htwo c hc
    exact hL.two_le_levelCount hb1 ht₁ ht₂ hne he₁ he₂
  obtain ⟨S', hS', hrS', ⟨k', hk'⟩, hbtw'⟩ : ∃ s ∈ critical L, height L s < r ∧
      (∃ k : ℤ, s + k ∈ Ioo a' b') ∧ ∀ c ∈ Ioo (height L s) r,
        2 ≤ {t ∈ Ioo a' b' | height L t = c}.ncard ∧ 2 ≤ levelCount L c := by
    refine ⟨Int.fract T', ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩,
      (height_fract L T').2.trans hT0'⟩, (hfr T').trans_lt (neg_lt_neg_iff.1 hTr'),
      ⟨⌊T'⌋, by rwa [Int.fract_add_floor]⟩, fun c hc => ?_⟩
    rw [(height_fract L T').1] at hc
    obtain ⟨t₁, ht₁, t₂, ht₂, hne, he₁, he₂⟩ := htwo' (-c) ⟨neg_lt_neg hc.2, neg_lt_neg hc.1⟩
    exact hL.two_le_levelCount hb1' ht₁ ht₂ hne (neg_injective he₁) (neg_injective he₂)
  set v := height L S
  set v' := height L S'
  set V := hL.finite_critical.toFinset.image (height L)
  set V' := hL'.finite_critical.toFinset.image (height L')
  set A := V'.filter fun c => c ∉ E ∨ ¬ levelCount L' c + 2 ≤ levelCount L r
  set Hi := V.filter fun c => c ∈ Ioo r v
  set Lo := V.filter fun c => c ∈ Ioo v' r
  have hcount : ∀ (I : Set ℝ) [DecidablePred fun c => c ∈ I],
      {s ∈ Ico (0 : ℝ) 1 | deriv (height L) s = 0 ∧ height L s ∈ I}.ncard =
      (V.filter fun c => c ∈ I).card := fun I _ => by
    have himg : height L '' {s ∈ Ico (0 : ℝ) 1 | deriv (height L) s = 0 ∧ height L s ∈ I} =
        ↑(V.filter fun c => c ∈ I) := by
      ext c
      simp only [V, Finset.coe_filter, Finset.mem_image, Set.Finite.mem_toFinset, mem_image,
        mem_ofPred_eq]
      constructor
      · rintro ⟨s, ⟨hs, h0, hI⟩, rfl⟩
        exact ⟨⟨s, ⟨hs, h0⟩, rfl⟩, hI⟩
      · rintro ⟨⟨s, ⟨hs, h0⟩, rfl⟩, hI⟩
        exact ⟨s, ⟨hs, h0, hI⟩, rfl⟩
    rw [← ncard_coe_finset, ← himg]
    exact (InjOn.ncard_image (hL.injOn.mono
      (show _ ⊆ critical L from fun s hs => ⟨hs.1, hs.2.1⟩))).symm
  have hset : ∀ I : Set ℝ, {s ∈ critical L | height L s ∈ I} =
      {s ∈ Ico (0 : ℝ) 1 | deriv (height L) s = 0 ∧ height L s ∈ I} := fun I => by
    ext s
    simp [critical, and_assoc]
  have hup := hL.levelCount_le hreg v
  have hdown := hL.levelCount_le hreg v'
  rw [uIoo_of_lt hrS, hset, hcount (Ioo r v)] at hup
  rw [uIoo_comm, uIoo_of_lt hrS', hset, hcount (Ioo v' r)] at hdown
  -- what each critical height loses
  have hterm : ∀ c ∈ V, (if c ∈ A then levelCount L' c else 0) + (if c ∈ Hi then 2 else 0) +
      (if c ∈ Lo then 2 else 0) + (if c = v then levelCount L c else 0) +
      (if c = v' then levelCount L c else 0) ≤ levelCount L c := by
    intro c hc
    by_cases hA : c ∈ A
    · obtain ⟨hcV', hcE⟩ := Finset.mem_filter.1 hA
      have hc' : c ∈ height L' '' critical L' := by simpa [V'] using hcV'
      obtain ⟨⟨s, hs, hsc, hoff⟩, hle⟩ :=
        (hnew c hc').resolve_right fun h => hcE.elim (· h.1) (· h.2)
      have hne : c ≠ v := fun h => (hoff k).1 (by rwa [hL.injOn hs hS (hsc.trans h)])
      have hne' : c ≠ v' := fun h => (hoff k').2 (by rwa [hL.injOn hs hS' (hsc.trans h)])
      rw [if_pos hA, if_neg hne, if_neg hne']
      by_cases h1 : c ∈ Hi
      · have hI := (Finset.mem_filter.1 h1).2
        rw [if_pos h1, if_neg fun h2 => hI.1.not_gt (Finset.mem_filter.1 h2).2.2]
        have := (hbtw c hI).1
        omega
      · rw [if_neg h1]
        by_cases h2 : c ∈ Lo
        · have := (hbtw' c (Finset.mem_filter.1 h2).2).1
          rw [if_pos h2]
          omega
        · rw [if_neg h2]
          omega
    · rw [if_neg hA]
      by_cases h1 : c ∈ Hi
      · have hI := (Finset.mem_filter.1 h1).2
        rw [if_pos h1, if_neg fun h2 => hI.1.not_gt (Finset.mem_filter.1 h2).2.2,
          if_neg hI.2.ne, if_neg (hrS'.trans hI.1).ne']
        have := (hbtw c hI).2
        omega
      · rw [if_neg h1]
        by_cases h2 : c ∈ Lo
        · have hI := (Finset.mem_filter.1 h2).2
          rw [if_pos h2, if_neg (hI.2.trans hrS).ne, if_neg hI.1.ne']
          have := (hbtw' c hI).2
          omega
        · rw [if_neg h2]
          by_cases h3 : c = v
          · rw [if_pos h3, if_neg fun h4 => (hrS'.trans hrS).ne (h4.symm.trans h3)]
            omega
          · rw [if_neg h3]
            split <;> omega
  have hAV : A ⊆ V := fun c hc => by
    obtain ⟨hcV', hcE⟩ := Finset.mem_filter.1 hc
    have hc' : c ∈ height L' '' critical L' := by simpa [V'] using hcV'
    obtain ⟨⟨s, hs, hsc, -⟩, -⟩ :=
      (hnew c hc').resolve_right fun h => hcE.elim (· h.1) (· h.2)
    exact Finset.mem_image.2 ⟨s, hL.finite_critical.mem_toFinset.2 hs, hsc⟩
  have hvV : v ∈ V ∧ v' ∈ V :=
    ⟨Finset.mem_image_of_mem _ (hL.finite_critical.mem_toFinset.2 hS),
      Finset.mem_image_of_mem _ (hL.finite_critical.mem_toFinset.2 hS')⟩
  have hsum := Finset.sum_le_sum hterm
  simp only [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.sum_ite_eq', hvV, if_true,
    Finset.inter_eq_right.2 hAV, Finset.sum_const, smul_eq_mul] at hsum
  rw [show V ∩ Hi = Hi by ext c; simp [Hi], show V ∩ Lo = Lo by ext c; simp [Lo]] at hsum
  -- the new extrema carry little
  have hrest : ∀ c ∈ V' \ A, c ∈ E ∧ levelCount L' c + 2 ≤ levelCount L r := fun c hc => by
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hc
    by_contra hn
    exact h2 (Finset.mem_filter.2 ⟨h1, not_and_or.1 hn⟩)
  have htwo : 2 ≤ levelCount L r := by
    have hb1'' : b < a + 1 := hb1.lt_of_ne fun e => by
      obtain ⟨m, hm⟩ := nonempty_Ioo.2 hab'
      have h1 : a + Int.fract (m - a) ∈ Ico a b :=
        ⟨by linarith [Int.fract_nonneg (m - a)], by linarith [Int.fract_lt_one (m - a)]⟩
      have h2 : height L (a + Int.fract (m - a)) = height L m := by
        rw [Int.fract, show a + (m - a - (⌊m - a⌋ : ℝ)) = m - (⌊m - a⌋ : ℤ) * 1 by ring,
          hper.sub_int_mul_eq]
      rcases h1.1.eq_or_lt with h | h
      · exact (hlow m hm).ne (h2.symm.trans (h ▸ ha))
      · exact ((hlow m hm).trans (hhigh _ ⟨h, h1.2⟩)).ne h2.symm
    rw [levelCount, ← ncard_pair (fun h : Int.fract a = Int.fract b => by
      obtain ⟨m, hm⟩ := Int.fract_eq_fract.1 h
      have h1 : (m : ℝ) < 0 := by linarith
      have h2 : -1 < (m : ℝ) := by linarith
      norm_cast at h1 h2
      omega)]
    exact ncard_le_ncard (insert_subset ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, (hfr a).trans ha⟩
      (singleton_subset_iff.2 ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, (hfr b).trans hb⟩))
      (finite_level hL.simple r)
  have hcaps : ∑ c ∈ V' \ A, levelCount L' c + 4 ≤ 2 * levelCount L r := by
    have hle : (V' \ A).card ≤ 2 :=
      (Finset.card_le_card fun c hc => (hrest c hc).1).trans hE
    calc ∑ c ∈ V' \ A, levelCount L' c + 4
        ≤ (V' \ A).card • (levelCount L r - 2) + 4 := Nat.add_le_add_right
          (Finset.sum_le_card_nsmul _ _ _ fun c hc => by have := (hrest c hc).2; omega) 4
      _ ≤ 2 * (levelCount L r - 2) + 4 :=
          Nat.add_le_add_right (Nat.mul_le_mul_right _ hle) 4
      _ = 2 * levelCount L r := by omega
  have hW : width L = ∑ c ∈ V, levelCount L c := by
    rw [hL.width_eq]
  have hW' : width L' = ∑ c ∈ V', levelCount L' c := by
    rw [hL'.width_eq]
  rw [hW, hW', ← Finset.sum_sdiff (show A ⊆ V' from Finset.filter_subset _ _)]
  have hup' : levelCount L r ≤ 2 * Hi.card + levelCount L v + 1 := hup
  have hdown' : levelCount L r ≤ 2 * Lo.card + levelCount L v' + 1 := hdown
  omega

end Canon.ThinPosition

end
