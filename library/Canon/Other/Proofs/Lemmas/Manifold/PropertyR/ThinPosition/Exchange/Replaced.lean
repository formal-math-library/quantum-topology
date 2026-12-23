import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Exchange.Count

/-!
# The width of a knot with two arcs replaced near their level

In a slab without critical values a knot is changed in windows about an arc above a level and an
arc below it, and its new pieces stay in the slab. When they have one maximum below the level and
one minimum above it, or no critical point at all, the new knot has generic height and less width.

## Main results

* `Canon.ThinPosition.width_lt_of_replaced`
* `Canon.ThinPosition.width_lt_of_replaced_pair`
* `Canon.ThinPosition.width_lt_of_replaced_monotone`
-/

noncomputable section

open Set Filter Topology Function
open scoped ContDiff

namespace Canon.ThinPosition

variable {L L' : Knot} {r r₁ r₂ a b a' b' : ℝ}

/-- A parameter whose translate is `x` has the height and the derivative of the height at `x`. -/
theorem height_eq_of_translate (L : Knot) {t x : ℝ} {k : ℤ} (h : t + k = x) :
    height L t = height L x ∧ deriv (height L) t = deriv (height L) x := by
  subst h
  exact ⟨by simpa using ((periodic_height L).int_mul k t).symm,
    by simpa using ((periodic_deriv_height L).int_mul k t).symm⟩

/-- The second derivative of the height at a translate. -/
theorem deriv_deriv_height_translate (L : Knot) (t : ℝ) (k : ℤ) :
    deriv (deriv (height L)) (t + k) = deriv (deriv (height L)) t := by
  rw [← deriv_comp_add_const (deriv (height L))]
  exact congrArg (deriv · t) (funext fun x => (height_eq_of_translate L (t := x) rfl).2.symm)

/-- A set of points on a level outside two arcs on the two sides of another level, and the points
of the arcs on it, are no more than all its points. -/
theorem HasGenericHeight.ncard_add_arcs_le (hL : HasGenericHeight L) (hb1 : b ≤ a + 1)
    (hb1' : b' ≤ a' + 1) (hhigh : ∀ t ∈ Ioo a b, r < height L t)
    (hlow : ∀ t ∈ Ioo a' b', height L t < r) {c : ℝ} {P : Set ℝ}
    (hP : ∀ t ∈ P, t ∈ Ico (0 : ℝ) 1 ∧ height L t = c ∧
      ∀ k : ℤ, t + k ∉ Ioo a b ∧ t + k ∉ Ioo a' b') :
    P.ncard + {t ∈ Ioo a b | height L t = c}.ncard + {t ∈ Ioo a' b' | height L t = c}.ncard ≤
      levelCount L c := by
  set A := {t ∈ Ioo a b | height L t = c}
  set A' := {t ∈ Ioo a' b' | height L t = c}
  have hfin := finite_level hL.simple c
  have hmem : ∀ x, height L x = c → Int.fract x ∈ {t ∈ Ico (0 : ℝ) 1 | height L t = c} :=
    fun x hx => ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, (height_fract L x).1.trans hx⟩
  have hPsub : P ⊆ {t ∈ Ico (0 : ℝ) 1 | height L t = c} := fun t ht =>
    ⟨(hP t ht).1, (hP t ht).2.1⟩
  have hAsub : Int.fract '' A ⊆ {t ∈ Ico (0 : ℝ) 1 | height L t = c} := by
    rintro _ ⟨x, hx, rfl⟩
    exact hmem x hx.2
  have hAsub' : Int.fract '' A' ⊆ {t ∈ Ico (0 : ℝ) 1 | height L t = c} := by
    rintro _ ⟨x, hx, rfl⟩
    exact hmem x hx.2
  have hd₁ : Disjoint P (Int.fract '' A) := disjoint_left.2 fun _ ht ⟨x, hx, he⟩ => by
    subst he
    exact ((hP _ ht).2.2 ⌊x⌋).1 (by rw [Int.fract_add_floor]; exact hx.1)
  have hd₂ : Disjoint P (Int.fract '' A') := disjoint_left.2 fun _ ht ⟨x, hx, he⟩ => by
    subst he
    exact ((hP _ ht).2.2 ⌊x⌋).2 (by rw [Int.fract_add_floor]; exact hx.1)
  have hd₃ : Disjoint (Int.fract '' A) (Int.fract '' A') :=
    disjoint_left.2 fun _ ⟨x, hx, hxe⟩ ⟨y, hy, hye⟩ => by
      have := hhigh x hx.1
      have := hlow y hy.1
      linarith [hx.2, hy.2]
  calc P.ncard + A.ncard + A'.ncard
      = (P ∪ Int.fract '' A ∪ Int.fract '' A').ncard := by
        rw [ncard_union_eq (disjoint_union_left.2 ⟨hd₂, hd₃⟩)
            ((hfin.subset hPsub).union (hfin.subset hAsub)) (hfin.subset hAsub'),
          ncard_union_eq hd₁ (hfin.subset hPsub) (hfin.subset hAsub),
          ((injOn_fract_Ioo hb1).mono fun _ h => h.1).ncard_image,
          ((injOn_fract_Ioo hb1').mono fun _ h => h.1).ncard_image]
    _ ≤ levelCount L c := ncard_le_ncard (union_subset (union_subset hPsub hAsub) hAsub') hfin

/-- A knot changed on a set over the arcs above and below a regular level, staying in a slab
without critical values there, has less width when it has at most two new critical values, each
with at least two points fewer than the level. -/
theorem width_lt_of_replaced (hL : HasGenericHeight L) (h0 : ∀ t, L'.curve t ≠ 0)
    (hband : ∀ s, height L s ∈ Icc r₁ r₂ → deriv (height L) s ≠ 0) (hr : r ∈ Icc r₁ r₂)
    (hab : a < b) (hb1 : b ≤ a + 1) (ha : height L a = r) (hb : height L b = r)
    (hhigh : ∀ t ∈ Ioo a b, r < height L t) (hab' : a' < b') (hb1' : b' ≤ a' + 1)
    (ha' : height L a' = r) (hb' : height L b' = r) (hlow : ∀ t ∈ Ioo a' b', height L t < r)
    {S : Set ℝ} (hcov : ∀ (t : ℝ) (k : ℤ), t + k ∈ Ioo a b ∪ Ioo a' b' → t ∈ S)
    (hout : ∀ t ∉ S, height L' =ᶠ[𝓝 t] height L) (hin : ∀ t ∈ S, height L' t ∈ Ioo r₁ r₂)
    (hnd : ∀ t ∈ S, deriv (height L') t = 0 → deriv (deriv (height L')) t ≠ 0)
    (hinj : InjOn (height L') (critical L' ∩ S)) {E : Finset ℝ} (hE : E.card ≤ 2)
    (hnew : ∀ s ∈ critical L' ∩ S,
      height L' s ∈ E ∧ levelCount L' (height L' s) + 2 ≤ levelCount L r) :
    HasGenericHeight L' ∧ width L' < width L := by
  have hold : ∀ s ∉ S, deriv (height L') s = 0 → deriv (height L) s = 0 ∧
      height L' s = height L s ∧ height L s ∉ Icc r₁ r₂ := fun s hs h =>
    have e : deriv (height L) s = 0 := (hout s hs).deriv_eq.symm.trans h
    ⟨e, (hout s hs).eq_of_nhds, fun hI => hband s hI e⟩
  have hgen : HasGenericHeight L' := by
    refine ⟨h0, fun s h => ?_, fun s hs t ht he => ?_⟩
    · by_cases hS : s ∈ S
      · exact hnd s hS h
      · rw [(hout s hS).deriv.deriv_eq]
        exact hL.simple s (hold s hS h).1
    · by_cases hS : s ∈ S <;> by_cases hT : t ∈ S
      · exact hinj ⟨hs, hS⟩ ⟨ht, hT⟩ he
      · obtain ⟨-, e, hn⟩ := hold t hT ht.2
        exact absurd (Ioo_subset_Icc_self (hin s hS)) (he ▸ e ▸ hn)
      · obtain ⟨-, e, hn⟩ := hold s hS hs.2
        exact absurd (Ioo_subset_Icc_self (hin t hT)) (he ▸ e ▸ hn)
      · obtain ⟨hs0, hse, -⟩ := hold s hS hs.2
        obtain ⟨ht0, hte, -⟩ := hold t hT ht.2
        exact hL.injOn ⟨hs.1, hs0⟩ ⟨ht.1, ht0⟩ (hse.symm.trans (he.trans hte))
  refine ⟨hgen, width_lt_of_exchange hL hgen
    (fun ⟨s, hs, he⟩ => hband s (he.symm ▸ hr) hs.2) hab hb1 ha hb hhigh hab' hb1' ha' hb' hlow
    hE ?_⟩
  rintro c ⟨s, hs, rfl⟩
  by_cases hS : s ∈ S
  · exact Or.inr (hnew s ⟨hs, hS⟩)
  obtain ⟨hs0, hse, hn⟩ := hold s hS hs.2
  refine Or.inl ⟨⟨s, ⟨hs.1, hs0⟩, hse.symm, fun k => ⟨fun h => hS (hcov s k (Or.inl h)),
    fun h => hS (hcov s k (Or.inr h))⟩⟩, ?_⟩
  rw [hse, levelCount]
  refine hL.ncard_add_arcs_le hb1 hb1' hhigh hlow fun t ht => ?_
  have hT : t ∉ S := fun hT => hn (Ioo_subset_Icc_self (ht.2 ▸ hin t hT))
  exact ⟨ht.1, (hout t hT).eq_of_nhds.symm.trans ht.2,
    fun k => ⟨fun h => hT (hcov t k (Or.inl h)), fun h => hT (hcov t k (Or.inr h))⟩⟩

variable {lo hi lo' hi' : ℝ}

/-- A new critical value in a changed set, taken once there, has at least two points fewer than
the old level, when the old knot has a point on it in the set off the arcs and two in the arcs. -/
private theorem cap_count (hL : HasGenericHeight L) (hb1 : b ≤ a + 1) (hb1' : b' ≤ a' + 1)
    (hhigh : ∀ t ∈ Ioo a b, r < height L t) (hlow : ∀ t ∈ Ioo a' b', height L t < r) {S : Set ℝ}
    (hcov : ∀ (t : ℝ) (k : ℤ), t + k ∈ Ioo a b ∪ Ioo a' b' → t ∈ S)
    (hout : ∀ t ∉ S, height L' =ᶠ[𝓝 t] height L) {c m t₁ : ℝ}
    (hone : ∀ t ∈ S, height L' t = c → ∃ k : ℤ, t + k = m) (ht₁ : height L t₁ = c)
    (hS₁ : ∀ k : ℤ, t₁ + k ∈ S ∧ t₁ + k ∉ Ioo a b ∧ t₁ + k ∉ Ioo a' b')
    (h2 : 2 ≤ {t ∈ Ioo a b | height L t = c}.ncard + {t ∈ Ioo a' b' | height L t = c}.ncard) :
    levelCount L' c + 2 ≤ levelCount L c := by
  set Out := {t ∈ Ico (0 : ℝ) 1 | height L t = c ∧ t ∉ S}
  have hfin : Out.Finite := (finite_level hL.simple c).subset fun _ h => ⟨h.1, h.2.1⟩
  have hL' : levelCount L' c ≤ Out.ncard + 1 := by
    refine (ncard_le_ncard (fun t ht => ?_) (hfin.insert (Int.fract m))).trans
      (ncard_insert_le _ _)
    by_cases hT : t ∈ S
    · obtain ⟨k, hk⟩ := hone t hT ht.2
      exact Or.inl (by rw [← hk, Int.fract_add_intCast, Int.fract_eq_self.2 ht.1])
    · exact Or.inr ⟨ht.1, (hout t hT).eq_of_nhds.symm.trans ht.2, hT⟩
  have hf : ∀ k : ℤ, Int.fract t₁ + k = t₁ + (k - ⌊t₁⌋ : ℤ) := fun k => by
    rw [Int.fract, Int.cast_sub]
    ring
  have hnot : Int.fract t₁ ∉ Out := fun h => h.2.2 <| by
    rw [← add_zero (Int.fract t₁), ← Int.cast_zero, hf]
    exact (hS₁ _).1
  have hP := hL.ncard_add_arcs_le hb1 hb1' hhigh hlow (c := c)
    (P := insert (Int.fract t₁) Out) fun t ht => by
      rcases ht with rfl | ht
      · exact ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, (height_fract L t₁).1.trans ht₁,
          fun k => by rw [hf]; exact (hS₁ _).2⟩
      · exact ⟨ht.1, ht.2.1, fun k => ⟨fun h => ht.2.2 (hcov t k (Or.inl h)),
          fun h => ht.2.2 (hcov t k (Or.inr h))⟩⟩
  rw [ncard_insert_of_notMem hnot hfin] at hP
  omega

/-- A value at the only critical point of an interval is taken there once. -/
private theorem eq_of_height_eq {x m : ℝ} (hx : x ∈ Ioo lo hi) (hm : m ∈ Ioo lo hi)
    (hone : ∀ t ∈ Ioo lo hi, deriv (height L) t = 0 → t = m) (he : height L x = height L m) :
    x = m := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨z, hz, hz0⟩ := exists_deriv_eq_zero h (contDiff_height L).continuous.continuousOn he
    exact hz.2.ne (hone z ⟨hx.1.trans hz.1, hz.2.trans hm.2⟩ hz0)
  · obtain ⟨z, hz, hz0⟩ :=
      exists_deriv_eq_zero h (contDiff_height L).continuous.continuousOn he.symm
    exact hz.1.ne' (hone z ⟨hm.1.trans hz.1, hz.2.trans hx.2⟩ hz0)

/-- An arc above a level in a slab without critical values passes twice through each height
between the level and the top of the slab. -/
private theorem two_le_ncard_arc (hL : HasGenericHeight L)
    (hband : ∀ s, height L s ∈ Icc r₁ r₂ → deriv (height L) s ≠ 0) (hr : r₁ ≤ r) (hab : a < b)
    (hb1 : b ≤ a + 1) (ha : height L a = r) (hb : height L b = r)
    (hhigh : ∀ t ∈ Ioo a b, r < height L t) {c : ℝ} (hc : c ∈ Ioo r r₂) :
    2 ≤ {t ∈ Ioo a b | height L t = c}.ncard := by
  obtain ⟨T, -, hT0, hrT, htwo⟩ := exists_top (contDiff_height L) hab ha hb hhigh
  have hT : c < height L T :=
    hc.2.trans_le (not_lt.1 fun h => hband T ⟨hr.trans hrT.le, h.le⟩ hT0)
  obtain ⟨t₁, ht₁, t₂, ht₂, hne, he₁, he₂⟩ := htwo c ⟨hc.1, hT⟩
  exact (hL.two_le_levelCount hb1 ht₁ ht₂ hne he₁ he₂).1

/-- An arc below a level in a slab without critical values passes twice through each height
between the level and the bottom of the slab. -/
private theorem two_le_ncard_arc' (hL : HasGenericHeight L)
    (hband : ∀ s, height L s ∈ Icc r₁ r₂ → deriv (height L) s ≠ 0) (hr : r ≤ r₂) (hab : a' < b')
    (hb1 : b' ≤ a' + 1) (ha : height L a' = r) (hb : height L b' = r)
    (hlow : ∀ t ∈ Ioo a' b', height L t < r) {c : ℝ} (hc : c ∈ Ioo r₁ r) :
    2 ≤ {t ∈ Ioo a' b' | height L t = c}.ncard := by
  obtain ⟨T, -, hT0, hrT, htwo⟩ := exists_top (f := fun t => -height L t) (r := -r)
    (contDiff_height L).neg hab (by simp [ha]) (by simp [hb])
    (fun t ht => neg_lt_neg (hlow t ht))
  rw [deriv.fun_neg, neg_eq_zero] at hT0
  have hT : height L T < c := (not_le.1 fun h => hband T
    ⟨h, by linarith [neg_lt_neg_iff.1 hrT]⟩ hT0).trans hc.1
  obtain ⟨t₁, ht₁, t₂, ht₂, hne, he₁, he₂⟩ := htwo (-c) ⟨neg_lt_neg hc.2, neg_lt_neg hT⟩
  exact (hL.two_le_levelCount hb1 ht₁ ht₂ hne (neg_injective he₁) (neg_injective he₂)).1

/-- The exchange in two windows: one about the arc above, in which the new height has one critical
point and is below the level, one about the arc below, in which it has one and is above it. -/
theorem width_lt_of_replaced_pair (hL : HasGenericHeight L) (h0 : ∀ t, L'.curve t ≠ 0)
    (hband : ∀ s, height L s ∈ Icc r₁ r₂ → deriv (height L) s ≠ 0) (hr : r ∈ Ioo r₁ r₂)
    (hab : a < b) (hb1 : b ≤ a + 1) (ha : height L a = r) (hb : height L b = r)
    (hhigh : ∀ t ∈ Ioo a b, r < height L t) (hab' : a' < b') (hb1' : b' ≤ a' + 1)
    (ha' : height L a' = r) (hb' : height L b' = r) (hlow : ∀ t ∈ Ioo a' b', height L t < r)
    (hlo : lo < a) (hhi : b ≤ hi) (hlor : height L lo ≤ r₁) (hlo' : lo' < a') (hhi' : b' ≤ hi')
    (hlor' : r₂ ≤ height L lo') (hdisj : ∀ t ∈ Ioo lo hi, ∀ k : ℤ, t + k ∉ Ioo lo' hi')
    (hout : ∀ t : ℝ, (∀ k : ℤ, t + k ∉ Ioo lo hi ∧ t + k ∉ Ioo lo' hi') →
      height L' =ᶠ[𝓝 t] height L)
    (hpeak : ∀ t ∈ Ioo lo hi, height L' t ∈ Ioo r₁ r)
    (hvalley : ∀ t ∈ Ioo lo' hi', height L' t ∈ Ioo r r₂)
    (hm : ∃ m ∈ Ioo lo hi, deriv (deriv (height L')) m ≠ 0 ∧
      ∀ t ∈ Ioo lo hi, deriv (height L') t = 0 → t = m)
    (hm' : ∃ m ∈ Ioo lo' hi', deriv (deriv (height L')) m ≠ 0 ∧
      ∀ t ∈ Ioo lo' hi', deriv (height L') t = 0 → t = m) :
    HasGenericHeight L' ∧ width L' < width L := by
  classical
  obtain ⟨m, hm, hm2, hone⟩ := hm
  obtain ⟨m', hm', hm2', hone'⟩ := hm'
  set S := {t : ℝ | ∃ k : ℤ, t + k ∈ Ioo lo hi ∪ Ioo lo' hi'}
  have hcov : ∀ (t : ℝ) (k : ℤ), t + k ∈ Ioo a b ∪ Ioo a' b' → t ∈ S := fun t k h =>
    ⟨k, h.imp (fun h => ⟨hlo.trans h.1, h.2.trans_le hhi⟩)
      fun h => ⟨hlo'.trans h.1, h.2.trans_le hhi'⟩⟩
  have hout' : ∀ t ∉ S, height L' =ᶠ[𝓝 t] height L := fun t ht =>
    hout t fun k => ⟨fun h => ht ⟨k, Or.inl h⟩, fun h => ht ⟨k, Or.inr h⟩⟩
  have hin : ∀ t ∈ S, height L' t ∈ Ioo r₁ r₂ := by
    rintro t ⟨k, hk | hk⟩ <;> rw [(height_eq_of_translate L' rfl).1]
    · exact ⟨(hpeak _ hk).1, (hpeak _ hk).2.trans hr.2⟩
    · exact ⟨hr.1.trans (hvalley _ hk).1, (hvalley _ hk).2⟩
  -- the critical parameters in the windows
  have hcrit : ∀ t ∈ S, deriv (height L') t = 0 →
      (∃ k : ℤ, t + k = m) ∨ ∃ k : ℤ, t + k = m' := by
    rintro t ⟨k, hk | hk⟩ h <;> rw [(height_eq_of_translate L' rfl).2] at h
    · exact Or.inl ⟨k, hone _ hk h⟩
    · exact Or.inr ⟨k, hone' _ hk h⟩
  have htwin : ∀ {x s t : ℝ}, s ∈ Ico (0 : ℝ) 1 → t ∈ Ico (0 : ℝ) 1 → (∃ k : ℤ, s + k = x) →
      (∃ k : ℤ, t + k = x) → s = t := by
    rintro x s t hs ht ⟨k, hk⟩ ⟨l, hl⟩
    rw [← Int.fract_eq_self.2 hs, ← Int.fract_eq_self.2 ht, ← Int.fract_add_intCast s k, hk, ← hl,
      Int.fract_add_intCast]
  have hval : ∀ {x t : ℝ}, (∃ k : ℤ, t + k = x) → height L' t = height L' x :=
    fun ⟨_, hk⟩ => (height_eq_of_translate L' hk).1
  refine width_lt_of_replaced hL h0 hband (Ioo_subset_Icc_self hr) hab hb1 ha hb hhigh hab' hb1'
    ha' hb' hlow hcov hout' hin (fun t ht h => ?_) (fun s hs t ht he => ?_)
    (E := {height L' m, height L' m'}) Finset.card_le_two fun s hs => ?_
  · rcases hcrit t ht h with ⟨k, hk⟩ | ⟨k, hk⟩ <;>
      rw [← deriv_deriv_height_translate L' t k, hk] <;> assumption
  · rcases hcrit s hs.2 hs.1.2 with h₁ | h₁ <;> rcases hcrit t ht.2 ht.1.2 with h₂ | h₂
    · exact htwin hs.1.1 ht.1.1 h₁ h₂
    · linarith [hval h₁, hval h₂, (hpeak m hm).2, (hvalley m' hm').1]
    · linarith [hval h₁, hval h₂, (hpeak m hm).2, (hvalley m' hm').1]
    · exact htwin hs.1.1 ht.1.1 h₁ h₂
  have hlevel : ∀ {c}, c ∈ Ioo r₁ r₂ → levelCount L c = levelCount L r := fun {c} hc => by
    have hno : ∀ {u v}, r₁ ≤ u → v ≤ r₂ → ∀ s ∈ critical L, height L s ∉ Icc u v :=
      fun hu hv s hs h => hband s ⟨hu.trans h.1, h.2.trans hv⟩ hs.2
    rcases le_total c r with h | h
    · exact levelCount_eq_of_forall hL.simple h (hno hc.1.le hr.2.le)
    · exact (levelCount_eq_of_forall hL.simple h (hno hr.1.le hc.2.le)).symm
  rcases hcrit s hs.2 hs.1.2 with h | h <;>
    refine ⟨by simp [hval h], (le_of_le_of_eq ?_ (hlevel (hin s hs.2)))⟩ <;> rw [hval h]
  · obtain ⟨t₁, ht₁, he₁⟩ := intermediate_value_Ioo hlo.le
      (contDiff_height L).continuous.continuousOn
      (show height L' m ∈ Ioo (height L lo) (height L a) from
        ⟨hlor.trans_lt (hpeak m hm).1, ha.symm ▸ (hpeak m hm).2⟩)
    have ht₁' : t₁ ∈ Ioo lo hi := ⟨ht₁.1, ht₁.2.trans (hab.trans_le hhi)⟩
    refine cap_count hL hb1 hb1' hhigh hlow hcov hout' (m := m) (fun t ht he => ?_) he₁
      (fun k => ⟨⟨-k, Or.inl ?_⟩, fun h => ?_, fun h => hdisj t₁ ht₁' k
        ⟨hlo'.trans h.1, h.2.trans_le hhi'⟩⟩) ?_
    · obtain ⟨k, hk | hk⟩ := ht <;> rw [(height_eq_of_translate L' rfl).1] at he
      · exact ⟨k, eq_of_height_eq hk hm hone he⟩
      · linarith [(hvalley _ hk).1, (hpeak m hm).2]
    · simpa using ht₁'
    · linarith [hhigh _ h, (height_eq_of_translate L (t := t₁) (k := k) rfl).1, (hpeak m hm).2]
    · exact le_add_left (two_le_ncard_arc' hL hband hr.2.le hab' hb1' ha' hb' hlow (hpeak m hm))
  · obtain ⟨t₁, ht₁, he₁⟩ := intermediate_value_Ioo' hlo'.le
      (contDiff_height L).continuous.continuousOn
      (show height L' m' ∈ Ioo (height L a') (height L lo') from
        ⟨ha'.symm ▸ (hvalley m' hm').1, (hvalley m' hm').2.trans_le hlor'⟩)
    have ht₁' : t₁ ∈ Ioo lo' hi' := ⟨ht₁.1, ht₁.2.trans (hab'.trans_le hhi')⟩
    refine cap_count hL hb1 hb1' hhigh hlow hcov hout' (m := m') (fun t ht he => ?_) he₁
      (fun k => ⟨⟨-k, Or.inr ?_⟩, fun h => hdisj (t₁ + k) ⟨hlo.trans h.1, h.2.trans_le hhi⟩ (-k)
        (by simpa using ht₁'), fun h => ?_⟩) ?_
    · obtain ⟨k, hk | hk⟩ := ht <;> rw [(height_eq_of_translate L' rfl).1] at he
      · linarith [(hvalley m' hm').1, (hpeak _ hk).2]
      · exact ⟨k, eq_of_height_eq hk hm' hone' he⟩
    · simpa using ht₁'
    · linarith [hlow _ h, (height_eq_of_translate L (t := t₁) (k := k) rfl).1,
        (hvalley m' hm').1]
    · exact le_add_right (two_le_ncard_arc hL hband hr.1.le hab hb1 ha hb hhigh (hvalley m' hm'))

/-- The exchange in one window about both arcs, without critical point of the new height. -/
theorem width_lt_of_replaced_monotone (hL : HasGenericHeight L) (h0 : ∀ t, L'.curve t ≠ 0)
    (hband : ∀ s, height L s ∈ Icc r₁ r₂ → deriv (height L) s ≠ 0) (hr : r ∈ Icc r₁ r₂)
    (hab : a < b) (hb1 : b ≤ a + 1) (ha : height L a = r) (hb : height L b = r)
    (hhigh : ∀ t ∈ Ioo a b, r < height L t) (hab' : a' < b') (hb1' : b' ≤ a' + 1)
    (ha' : height L a' = r) (hb' : height L b' = r) (hlow : ∀ t ∈ Ioo a' b', height L t < r)
    (hcov : ∀ t ∈ Ioo a b ∪ Ioo a' b', ∃ k : ℤ, t + k ∈ Ioo lo hi)
    (hout : ∀ t : ℝ, (∀ k : ℤ, t + k ∉ Ioo lo hi) → height L' =ᶠ[𝓝 t] height L)
    (hin : ∀ t ∈ Ioo lo hi, height L' t ∈ Ioo r₁ r₂)
    (hreg : ∀ t ∈ Ioo lo hi, deriv (height L') t ≠ 0) :
    HasGenericHeight L' ∧ width L' < width L := by
  have hreg' : ∀ t ∈ {t : ℝ | ∃ k : ℤ, t + k ∈ Ioo lo hi}, deriv (height L') t ≠ 0 :=
    fun t ⟨k, hk⟩ h => hreg _ hk ((height_eq_of_translate L' rfl).2.symm.trans h)
  refine width_lt_of_replaced hL h0 hband hr hab hb1 ha hb hhigh hab' hb1' ha' hb' hlow
    (S := {t : ℝ | ∃ k : ℤ, t + k ∈ Ioo lo hi}) (fun t k h => ?_)
    (fun t ht => hout t fun k hk => ht ⟨k, hk⟩)
    (fun t ⟨k, hk⟩ => by rw [(height_eq_of_translate L' rfl).1]; exact hin _ hk)
    (fun t ht h => absurd h (hreg' t ht)) (fun s hs => absurd hs.1.2 (hreg' s hs.2))
    (E := ∅) (by simp) fun s hs => absurd hs.1.2 (hreg' s hs.2)
  obtain ⟨l, hl⟩ := hcov _ h
  exact ⟨k + l, by rwa [Int.cast_add, ← add_assoc]⟩

end Canon.ThinPosition

end
