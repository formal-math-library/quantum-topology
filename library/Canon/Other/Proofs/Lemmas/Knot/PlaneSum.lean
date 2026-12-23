import Canon.Other.Proofs.Knot.ConnectedSum
import Canon.Other.Proofs.Lemmas.Knot.KnotCurve
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Plane sums of knots in terms of their curves
-/

noncomputable section

open Set
open scoped ContDiff Topology

namespace Canon.Knot

/-- The closure condition of a plane sum, for knots. -/
lemma isPlanarClosure_iff {σ : ℝ} {K₁ K : Knot} :
    Link.IsPlanarClosure σ K₁.1 K.1 ↔
      range K₁.curve ∩ {p | 0 < σ * p 0} = range K.curve ∩ {p | 0 < σ * p 0} ∧
      (∀ s t, K₁.curve s = K.curve t → 0 < σ * K.curve t 0 →
        ∃ c : ℝ, 0 < c ∧ deriv K.curve t = c • deriv K₁.curve s) ∧
      (∀ s, σ * K₁.curve s 0 ≤ 0 → K₁.curve s 2 = 0) ∧
      ∃ s, 0 < σ * K₁.curve s 0 := by
  have hi : ∀ J : Knot, ∃ i : Fin J.1.numComponents, True := fun J =>
    ⟨⟨0, by rw [show J.1.numComponents = 1 from J.2]; exact one_pos⟩, trivial⟩
  obtain ⟨i, -⟩ := hi K₁
  obtain ⟨j, -⟩ := hi K
  simp only [Link.IsPlanarClosure, image_eq_range, curve_apply]
  exact ⟨fun ⟨a, b, c, d⟩ => ⟨a, b i j, c i, d i⟩,
    fun ⟨a, b, c, d⟩ => ⟨a, fun _ _ => b, fun _ => c, fun _ => d⟩⟩

/-- A plane sum of knots, in terms of the three curves. -/
lemma isPlaneSum_iff {K₁ K₂ K : Knot} :
    Link.IsPlaneSum K₁.1 K₂.1 K.1 ↔
      {s ∈ Ico (0 : ℝ) 1 | K.curve s 0 = 0}.ncard = 2 ∧
      (∀ s, K.curve s 0 = 0 → deriv (fun u => K.curve u 0) s ≠ 0) ∧
      Link.IsPlanarClosure (-1) K₁.1 K.1 ∧ Link.IsPlanarClosure 1 K₂.1 K.1 := by
  rw [Link.IsPlaneSum, ncard_crossings]
  simp only [curve_apply]
  refine and_congr_right fun _ => and_congr_left fun _ => ?_
  exact ⟨fun h => h ⟨0, by rw [show K.1.numComponents = 1 from K.2]; exact one_pos⟩,
    fun h _ => h⟩

/-- A closed curve that crosses a plane transversally at two points meets each open side in a
preconnected set. -/
lemma isPreconnected_side {σ : ℝ} (hσ : σ ≠ 0) (K : Knot)
    (hn : {s ∈ Ico (0 : ℝ) 1 | K.curve s 0 = 0}.ncard = 2)
    (ht : ∀ s, K.curve s 0 = 0 → deriv (fun u => K.curve u 0) s ≠ 0) :
    IsPreconnected (range K.curve ∩ {p | 0 < σ * p 0}) := by
  set f : ℝ → ℝ := fun t => σ * K.curve t 0 with hf
  have hc : ContDiff ℝ ∞ fun t => K.curve t 0 := contDiff_euclidean.1 K.contDiff_curve 0
  have hfc : Continuous f := continuous_const.mul hc.continuous
  obtain ⟨a, b, hab, hset⟩ : ∃ a b, a < b ∧ {s ∈ Ico (0 : ℝ) 1 | K.curve s 0 = 0} = {a, b} := by
    obtain ⟨a, b, hne, h⟩ := ncard_eq_two.1 hn
    rcases lt_or_gt_of_ne hne with h' | h'
    · exact ⟨a, b, h', h⟩
    · exact ⟨b, a, h', h.trans (pair_comm a b)⟩
  have ha : a ∈ {s ∈ Ico (0 : ℝ) 1 | K.curve s 0 = 0} := hset ▸ by simp
  have hb : b ∈ {s ∈ Ico (0 : ℝ) 1 | K.curve s 0 = 0} := hset ▸ by simp
  have hzero : ∀ t, f t = 0 → t ∈ Icc a (a + 1) → t = a ∨ t = b ∨ t = a + 1 := by
    intro t h0 hI
    have h0' : K.curve t 0 = 0 := by simpa [hf, hσ] using h0
    rcases lt_or_ge t 1 with h1 | h1
    · have : t ∈ ({a, b} : Set ℝ) := hset ▸ ⟨⟨ha.1.1.trans hI.1, h1⟩, h0'⟩
      simp only [mem_insert_iff, mem_singleton_iff] at this
      tauto
    · have : t - 1 ∈ ({a, b} : Set ℝ) := hset ▸
        ⟨⟨by linarith, by linarith [hI.2, ha.1.2]⟩, by rw [K.periodic_curve.sub_eq]; exact h0'⟩
      simp only [mem_insert_iff, mem_singleton_iff] at this
      rcases this with h | h
      · exact Or.inr (Or.inr (by linarith))
      · linarith [hI.2]
  -- near `b` the function takes both signs
  obtain ⟨u, hu, v, hv, huv⟩ : ∃ u ∈ Ioo a b, ∃ v ∈ Ioo b (a + 1), f u * f v < 0 := by
    have hd : HasDerivAt f (σ * deriv (fun t => K.curve t 0) b) b :=
      (hc.differentiable (by simp) b).hasDerivAt.const_mul σ
    set d := σ * deriv (fun t => K.curve t 0) b
    have hd0 : d ≠ 0 := mul_ne_zero hσ (ht b hb.2)
    have hev : ∀ᶠ x in 𝓝[≠] b, 0 < slope f b x * d :=
      ((hasDerivAt_iff_tendsto_slope.1 hd).mul_const d).eventually
        (lt_mem_nhds (mul_self_pos.2 hd0))
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hev)
    set δ := min (ε / 2) (min ((b - a) / 2) ((a + 1 - b) / 2)) with hδdef
    have hb1 : b < a + 1 := by linarith [hb.1.2, ha.1.1]
    have hδ : 0 < δ := lt_min (by linarith) (lt_min (by linarith) (by linarith))
    have h1 : δ ≤ ε / 2 := min_le_left _ _
    have h2 : δ ≤ (b - a) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have h3 : δ ≤ (a + 1 - b) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have hb0 : f b = 0 := by simp [hf, hb.2]
    have e1 := hball (show dist (b - δ) b < ε by simp [abs_of_pos hδ]; linarith)
      (show b - δ ≠ b by linarith)
    have e2 := hball (show dist (b + δ) b < ε by simp [abs_of_pos hδ]; linarith)
      (show b + δ ≠ b by linarith)
    refine ⟨b - δ, ⟨by linarith, by linarith⟩, b + δ, ⟨by linarith, by linarith⟩, ?_⟩
    rw [slope_def_field, hb0] at e1 e2
    rw [show b - δ - b = -δ by ring, sub_zero, div_neg, neg_mul, neg_pos, div_mul_eq_mul_div,
      div_neg_iff] at e1
    rw [show b + δ - b = δ by ring, sub_zero, div_mul_eq_mul_div, div_pos_iff] at e2
    have n1 : f (b - δ) * d < 0 := by rcases e1 with h | h <;> [linarith [h.2]; exact h.1]
    have n2 : 0 < f (b + δ) * d := by rcases e2 with h | h <;> [exact h.1; linarith [h.2]]
    nlinarith [mul_neg_of_neg_of_pos n1 n2, sq_nonneg d]
  have hsign : ∀ p q x y : ℝ, Icc p q ⊆ Icc a (a + 1) → (∀ w ∈ Ioo p q, w ≠ b) →
      x ∈ Ioo p q → y ∈ Ioo p q → a ≤ p → q ≤ a + 1 → 0 < f x → 0 < f y := by
    intro p q x y hsub hne hx hy hp hq hfx
    by_contra hfy
    push Not at hfy
    obtain ⟨w, hw, hw0⟩ := intermediate_value_uIcc (a := x) (b := y) hfc.continuousOn
      (mem_uIcc_of_ge hfy hfx.le)
    have hwI : w ∈ Ioo p q :=
      ⟨lt_of_lt_of_le (lt_min hx.1 hy.1) hw.1, lt_of_le_of_lt hw.2 (max_lt hx.2 hy.2)⟩
    rcases hzero w hw0 (hsub (Ioo_subset_Icc_self hwI)) with h | h | h
    · linarith [hwI.1]
    · exact hne w hwI h
    · linarith [hwI.2]
  have hleft : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, 0 < f x → 0 < f y := fun x hx y hy =>
    hsign a b x y (Icc_subset_Icc_right (by linarith [hb.1.2, ha.1.1]))
      (fun w hw => hw.2.ne) hx hy le_rfl (by linarith [hb.1.2, ha.1.1])
  have hright : ∀ x ∈ Ioo b (a + 1), ∀ y ∈ Ioo b (a + 1), 0 < f x → 0 < f y := fun x hx y hy =>
    hsign b (a + 1) x y (Icc_subset_Icc_left hab.le) (fun w hw => hw.1.ne') hx hy hab.le le_rfl
  have hside : ∀ q ∈ range K.curve ∩ {p | 0 < σ * p 0}, ∃ t, t ∈ Ioo a b ∪ Ioo b (a + 1) ∧
      0 < f t ∧ K.curve t = q := by
    rintro q ⟨⟨t₀, rfl⟩, hq⟩
    obtain ⟨t, ht', hte⟩ := K.periodic_curve.exists_mem_Ico one_pos t₀ a
    have hq' : 0 < f t := by simpa [hf, ← hte] using hq
    refine ⟨t, ?_, hq', hte.symm⟩
    rcases lt_trichotomy t b with h | h | h
    · refine Or.inl ⟨lt_of_le_of_ne ht'.1 fun e => ?_, h⟩
      subst e; simp [hf, ha.2] at hq'
    · subst h; simp [hf, hb.2] at hq'
    · exact Or.inr ⟨h, ht'.2⟩
  have himg : ∀ p q : ℝ, (∀ x ∈ Ioo p q, 0 < f x) →
      (∀ x, x ∈ Ioo a b ∪ Ioo b (a + 1) → 0 < f x → x ∈ Ioo p q) →
      range K.curve ∩ {z | 0 < σ * z 0} = K.curve '' Ioo p q := by
    intro p q hpos hall
    ext z
    constructor
    · intro hz
      obtain ⟨t, h1, h2, rfl⟩ := hside z hz
      exact mem_image_of_mem _ (hall t h1 h2)
    · rintro ⟨t, htI, rfl⟩
      exact ⟨mem_range_self t, hpos t htI⟩
  rcases lt_or_gt_of_ne (show f u ≠ 0 from fun h => by simp [h] at huv) with hfu | hfu
  · have hfv : 0 < f v := by nlinarith
    rw [himg b (a + 1) (fun x hx => hright v hv x hx hfv) fun x hx hfx => hx.resolve_left
      fun h => absurd (hleft x h u hu hfx) hfu.le.not_gt]
    exact isPreconnected_Ioo.image _ K.contDiff_curve.continuous.continuousOn
  · have hfv : f v < 0 := by nlinarith
    rw [himg a b (fun x hx => hleft u hu x hx hfu) fun x hx hfx => hx.resolve_right
      fun h => absurd (hright x h v hv hfx) hfv.le.not_gt]
    exact isPreconnected_Ioo.image _ K.contDiff_curve.continuous.continuousOn

/-- The summands of a knot cut along a plane are knots. -/
lemma isKnot_of_isPlanarClosure {σ : ℝ} (hσ : σ ≠ 0) {L₁ : Link} {K : Knot}
    (hn : {s ∈ Ico (0 : ℝ) 1 | K.curve s 0 = 0}.ncard = 2)
    (ht : ∀ s, K.curve s 0 = 0 → deriv (fun u => K.curve u 0) s ≠ 0)
    (h : Link.IsPlanarClosure σ L₁ K.1) : L₁.IsKnot := by
  obtain ⟨hr, -, -, hm⟩ := h
  rw [image_eq_range] at hr
  have hpre := isPreconnected_side hσ K hn ht
  rw [← hr] at hpre
  have hclosed : ∀ i, IsClosed (range (L₁.curve i)) := fun i =>
    (Function.Periodic.compact_of_continuous (L₁.periodic i) one_ne_zero (L₁.smooth i).continuous).isClosed
  have hsub : ∀ i j : Fin L₁.numComponents, i = j := by
    intro i j
    by_contra hne
    set A := range (L₁.curve i)
    set B := ⋃ k ∈ {k : Fin L₁.numComponents | k ≠ i}, range (L₁.curve k)
    have hB : IsClosed B := ({k : Fin L₁.numComponents | k ≠ i}.toFinite).isClosed_biUnion
      fun k _ => hclosed k
    obtain ⟨s, hs⟩ := hm i
    obtain ⟨t, ht'⟩ := hm j
    have hcov : L₁.image ∩ {p | 0 < σ * p 0} ⊆ A ∪ B := by
      rintro q ⟨hq, -⟩
      obtain ⟨k, hk⟩ := mem_iUnion.1 hq
      rcases eq_or_ne k i with rfl | hki
      · exact Or.inl hk
      · exact Or.inr (mem_biUnion (s := {k | k ≠ i}) hki hk)
    obtain ⟨q, -, ⟨u, hu⟩, hqB⟩ := isPreconnected_closed_iff.1 hpre A B (hclosed i) hB hcov
      ⟨_, ⟨mem_iUnion.2 ⟨i, s, rfl⟩, hs⟩, s, rfl⟩
      ⟨_, ⟨mem_iUnion.2 ⟨j, t, rfl⟩, ht'⟩,
        mem_biUnion (s := {k | k ≠ i}) (Ne.symm hne) ⟨t, rfl⟩⟩
    obtain ⟨k, hk, w, hw⟩ := mem_iUnion₂.1 hqB
    exact hk (L₁.eq_imp k i w u (hw.trans hu.symm)).1
  have hne : (range K.curve ∩ {p | 0 < σ * p 0}).Nonempty := by
    obtain ⟨a, b, hab, hset⟩ := ncard_eq_two.1 hn
    have ha : a ∈ {s ∈ Ico (0 : ℝ) 1 | K.curve s 0 = 0} := hset ▸ by simp
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have hle : ∀ u, σ * K.curve u 0 ≤ σ * K.curve a 0 := fun u => by
      rw [ha.2, mul_zero]
      exact le_of_not_gt fun h => (eq_empty_iff_forall_notMem.1 hemp _) ⟨mem_range_self u, h⟩
    have h0 := (IsLocalMax.deriv_eq_zero (f := fun u => σ * K.curve u 0)
      (Filter.Eventually.of_forall hle))
    rw [deriv_const_mul_field] at h0
    exact ht a ha.2 ((mul_eq_zero.1 h0).resolve_left hσ)
  obtain ⟨q, hq⟩ := hne
  rw [← hr] at hq
  obtain ⟨i, -⟩ := mem_iUnion.1 hq.1
  show L₁.numComponents = 1
  have : Nonempty (Fin L₁.numComponents) := ⟨i⟩
  have h1 : Subsingleton (Fin L₁.numComponents) := ⟨hsub⟩
  exact le_antisymm (Fin.subsingleton_iff_le_one.1 h1) (Fin.pos_iff_nonempty.2 this)

end Canon.Knot

end
