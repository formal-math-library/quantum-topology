import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Regions

/-!
# Cutting a point at one of its largest coordinates

A point of the realisation is the sum of the parts of its coordinates above and below the `k`-th
largest of them. The weight above the third coordinate is the height of the regions of the chain
mail. Scaling the two parts separately moves the point inside its simplex.

## Main definitions

* `Canon.ChainMail.kth`: the `k`-th largest value;
* `Canon.ChainMail.cutHeight`: the weight above it;
* `Canon.ChainMail.rescale`: the two parts scaled separately.
-/

open Set

noncomputable section

namespace Canon.ChainMail

variable {V : Type} [Fintype V] {k j : ℕ} {f : V → ℝ} {a : ℝ}

/-- The `k`-th largest value, zero if there are fewer positive ones. -/
def kth (k : ℕ) (f : V → ℝ) : ℝ :=
  (Finset.univ.powersetCard k).fold max 0 fun S =>
    if h : S.Nonempty then S.inf' h f else 0

/-- The `k`-th value is nonnegative. -/
theorem kth_nonneg (k : ℕ) (f : V → ℝ) : 0 ≤ kth k f := (Finset.le_fold_max _).2 (Or.inl le_rfl)

/-- Above zero, the `k`-th value exceeds `a` when `k` values do. -/
theorem lt_kth_iff [NeZero k] (ha : 0 ≤ a) :
    a < kth k f ↔ ∃ S : Finset V, S.card = k ∧ ∀ v ∈ S, a < f v := by
  rw [kth, Finset.lt_fold_max]
  constructor
  · rintro (h | ⟨S, hS, h⟩)
    · exact absurd h ha.not_gt
    · rw [Finset.mem_powersetCard] at hS
      have hne : S.Nonempty := Finset.card_pos.1 (hS.2 ▸ NeZero.pos k)
      rw [dif_pos hne, Finset.lt_inf'_iff] at h
      exact ⟨S, hS.2, h⟩
  · rintro ⟨S, hS, h⟩
    have hne : S.Nonempty := Finset.card_pos.1 (hS ▸ NeZero.pos k)
    exact Or.inr ⟨S, Finset.mem_powersetCard.2 ⟨S.subset_univ, hS⟩, by
      rwa [dif_pos hne, Finset.lt_inf'_iff]⟩

/-- Above zero, the `k`-th value is at least `a` when `k` values are. -/
theorem le_kth_iff [NeZero k] (ha : 0 < a) :
    a ≤ kth k f ↔ ∃ S : Finset V, S.card = k ∧ ∀ v ∈ S, a ≤ f v := by
  rw [kth, Finset.le_fold_max]
  constructor
  · rintro (h | ⟨S, hS, h⟩)
    · exact absurd h ha.not_ge
    · rw [Finset.mem_powersetCard] at hS
      have hne : S.Nonempty := Finset.card_pos.1 (hS.2 ▸ NeZero.pos k)
      rw [dif_pos hne, Finset.le_inf'_iff] at h
      exact ⟨S, hS.2, h⟩
  · rintro ⟨S, hS, h⟩
    have hne : S.Nonempty := Finset.card_pos.1 (hS ▸ NeZero.pos k)
    exact Or.inr ⟨S, Finset.mem_powersetCard.2 ⟨S.subset_univ, hS⟩, by
      rwa [dif_pos hne, Finset.le_inf'_iff]⟩

/-- The `k`-th value is at most `a` when every `k` values contain one at most `a`. -/
theorem kth_le_iff [NeZero k] (ha : 0 ≤ a) :
    kth k f ≤ a ↔ ∀ S : Finset V, S.card = k → ∃ v ∈ S, f v ≤ a := by
  rw [← not_lt, lt_kth_iff ha]
  push Not
  rfl

/-- The `k`-th value is below `a` when every `k` values contain one below `a`. -/
theorem kth_lt_iff [NeZero k] (ha : 0 < a) :
    kth k f < a ↔ ∀ S : Finset V, S.card = k → ∃ v ∈ S, f v < a := by
  rw [← not_le, le_kth_iff ha]
  push Not
  rfl

/-- A positive `k`-th value is reached by `k` values. -/
theorem exists_card_eq_of_kth_pos [NeZero k] (h : 0 < kth k f) :
    ∃ S : Finset V, S.card = k ∧ ∀ v ∈ S, kth k f ≤ f v :=
  (le_kth_iff h).1 le_rfl

/-- Fewer than `k` values exceed the `k`-th. -/
theorem card_filter_kth_lt [NeZero k] : (Finset.univ.filter fun v => kth k f < f v).card < k := by
  by_contra h
  obtain ⟨S, hS, hcard⟩ := Finset.exists_subset_card_eq (not_lt.1 h)
  exact lt_irrefl _ ((lt_kth_iff (kth_nonneg k f)).2
    ⟨S, hcard, fun v hv => (Finset.mem_filter.1 (hS hv)).2⟩)

/-- The `k`-th value is antitone in `k`. -/
theorem kth_anti [NeZero k] [NeZero j] (h : k ≤ j) : kth j f ≤ kth k f := by
  refine (kth_le_iff (kth_nonneg k f)).2 fun S hS => ?_
  obtain ⟨S', hS', hcard⟩ := Finset.exists_subset_card_eq (hS.symm ▸ h)
  obtain ⟨v, hv, hle⟩ := (kth_le_iff (kth_nonneg k f)).1 le_rfl S' hcard
  exact ⟨v, hS' hv, hle⟩

/-- A monotone map fixing zero commutes with taking the `k`-th value. -/
theorem kth_comp [NeZero k] {F : ℝ → ℝ} (hF : Monotone F) (h0 : F 0 = 0) :
    kth k (fun v => F (f v)) = F (kth k f) := by
  have hk : 0 ≤ F (kth k f) := h0 ▸ hF (kth_nonneg k f)
  refine le_antisymm ((kth_le_iff hk).2 fun S hS => ?_) ?_
  · obtain ⟨v, hv, hle⟩ := (kth_le_iff (kth_nonneg k f)).1 le_rfl S hS
    exact ⟨v, hv, hF hle⟩
  · rcases hk.lt_or_eq with h | h
    · have hpos : 0 < kth k f := lt_of_not_ge fun hle => h.ne' (by
        rw [le_antisymm hle (kth_nonneg k f), h0])
      obtain ⟨S, hS, hle⟩ := exists_card_eq_of_kth_pos hpos
      exact (le_kth_iff h).2 ⟨S, hS, fun v hv => hF (hle v hv)⟩
    · exact h ▸ kth_nonneg k _

/-- The `k`-th value depends continuously on the values. -/
theorem continuous_kth [NeZero k] : Continuous fun f : V → ℝ => kth k f := by
  refine continuous_iff_continuousAt.2 fun f => tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩
  · rcases lt_or_ge b 0 with hb0 | hb0
    · exact Filter.Eventually.of_forall fun g => hb0.trans_le (kth_nonneg k g)
    · obtain ⟨S, hS, h⟩ := (lt_kth_iff hb0).1 hb
      filter_upwards [(Finset.eventually_all S).2 fun v hv =>
        (continuous_apply v).continuousAt.eventually (lt_mem_nhds (h v hv))] with g hg
      exact (lt_kth_iff hb0).2 ⟨S, hS, hg⟩
  · have hb0 : 0 < b := (kth_nonneg k f).trans_lt hb
    have key : ∀ S : Finset V, ∀ᶠ g : V → ℝ in nhds f, S.card = k → ∃ v ∈ S, g v < b := fun S => by
      by_cases hS : S.card = k
      · obtain ⟨v, hv, h⟩ := (kth_lt_iff hb0).1 hb S hS
        filter_upwards [(continuous_apply v).continuousAt.eventually (gt_mem_nhds h)] with g hg _
        exact ⟨v, hv, hg⟩
      · exact Filter.Eventually.of_forall fun g h => absurd h hS
    filter_upwards [Filter.eventually_all.2 key] with g hg
    exact (kth_lt_iff hb0).2 hg

/-- The part of the values above the `k`-th. -/
def upper (k : ℕ) (f : V → ℝ) (v : V) : ℝ := max (f v - kth k f) 0

/-- The part of the values below the `k`-th. -/
def lower (k : ℕ) (f : V → ℝ) (v : V) : ℝ := min (f v) (kth k f)

/-- The two parts make up each value. -/
theorem upper_add_lower (k : ℕ) (f : V → ℝ) (v : V) : upper k f v + lower k f v = f v := by
  rw [upper, lower]
  rcases le_total (f v) (kth k f) with h | h
  · rw [max_eq_right (by linarith), min_eq_left h]; ring
  · rw [max_eq_left (by linarith), min_eq_right h]; ring

/-- The weight above the `k`-th value. -/
def cutHeight (k : ℕ) (f : V → ℝ) : ℝ := ∑ v, upper k f v

/-- The weight above the `k`-th value is continuous. -/
theorem continuous_cutHeight [NeZero k] : Continuous fun f : V → ℝ => cutHeight k f :=
  continuous_finsetSum _ fun v _ => ((continuous_apply v).sub continuous_kth).max continuous_const

/-- The value scaled by `p` above the `k`-th value and by `m` below it. -/
def scaleParts (k : ℕ) (p m : ℝ) (f : V → ℝ) (v : V) : ℝ := p * upper k f v + m * lower k f v

section Scale

variable {p m : ℝ}

/-- Scaling the parts is a monotone map of the values. -/
theorem monotone_scale (hp : 0 ≤ p) (hm : 0 ≤ m) (c : ℝ) :
    Monotone fun y : ℝ => p * max (y - c) 0 + m * min y c := fun y z h =>
  add_le_add (mul_le_mul_of_nonneg_left (max_le_max (by linarith) le_rfl) hp)
    (mul_le_mul_of_nonneg_left (min_le_min h le_rfl) hm)

/-- The values after scaling in terms of those before. -/
theorem kth_scaleParts [NeZero j] (hp : 0 ≤ p) (hm : 0 ≤ m) :
    kth j (scaleParts k p m f) =
      p * max (kth j f - kth k f) 0 + m * min (kth j f) (kth k f) :=
  kth_comp (f := f) (monotone_scale hp hm (kth k f))
    (by simp [kth_nonneg])

/-- The cutting value is scaled by the lower factor. -/
theorem kth_scaleParts_self [NeZero k] (hp : 0 ≤ p) (hm : 0 ≤ m) :
    kth k (scaleParts k p m f) = m * kth k f := by
  simp [kth_scaleParts hp hm]

/-- Scaling twice multiplies the factors. -/
theorem scaleParts_scaleParts [NeZero k] (hp : 0 ≤ p) (hm : 0 ≤ m) (p' m' : ℝ) :
    scaleParts k p' m' (scaleParts k p m f) = scaleParts k (p' * p) (m' * m) f := by
  funext v
  rw [scaleParts, upper, lower, kth_scaleParts_self hp hm, scaleParts, scaleParts, upper, lower]
  rcases le_total (f v) (kth k f) with h | h
  · rw [max_eq_right (sub_nonpos.2 h), min_eq_left h]
    rw [mul_zero, zero_add, mul_zero, zero_add,
      max_eq_right (sub_nonpos.2 (mul_le_mul_of_nonneg_left h hm)),
      min_eq_left (mul_le_mul_of_nonneg_left h hm)]
    ring
  · rw [max_eq_left (sub_nonneg.2 h), min_eq_right h]
    have : 0 ≤ p * (f v - kth k f) := mul_nonneg hp (sub_nonneg.2 h)
    rw [add_sub_cancel_right, max_eq_left this,
      min_eq_right (le_add_of_nonneg_left this)]
    ring

/-- Scaling both parts by one changes nothing. -/
theorem scaleParts_one (k : ℕ) (f : V → ℝ) : scaleParts k 1 1 f = f :=
  funext fun v => by rw [scaleParts, one_mul, one_mul, upper_add_lower]

/-- The weights above the earlier values scale by the upper factor. -/
theorem cutHeight_scaleParts_of_ge [NeZero k] [NeZero j] (hp : 0 ≤ p) (hm : 0 ≤ m) (h : j ≤ k) :
    cutHeight j (scaleParts k p m f) = p * cutHeight j f := by
  have hkj := kth_anti (f := f) h
  rw [cutHeight, cutHeight, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [upper, kth_scaleParts hp hm, max_eq_left (sub_nonneg.2 hkj), min_eq_right hkj, scaleParts,
    upper, upper, lower]
  rcases le_total (f v) (kth j f) with h2 | h2
  · rw [max_eq_right (sub_nonpos.2 h2), mul_zero]
    refine max_eq_right (sub_nonpos.2 (add_le_add (mul_le_mul_of_nonneg_left ?_ hp) ?_))
    · exact max_le (by linarith) (by linarith)
    · exact mul_le_mul_of_nonneg_left (min_le_right _ _) hm
  · rw [max_eq_left (sub_nonneg.2 h2), max_eq_left (by linarith : 0 ≤ f v - kth k f),
      min_eq_right (hkj.trans h2)]
    have := mul_nonneg hp (sub_nonneg.2 h2)
    rw [max_eq_left (by linarith)]
    ring

end Scale

section Space

variable [DecidableEq V] {T : OrientedSingularManifold V}

/-- The parts of the coordinates of a point have total weight one. -/
theorem sum_lower (k : ℕ) (x : Space T) : ∑ v, lower k x.1 v = 1 - cutHeight k x.1 := by
  rw [eq_sub_iff_add_eq', cutHeight, ← Finset.sum_add_distrib, ← sum_coord x]
  exact Finset.sum_congr rfl fun v _ => upper_add_lower k x.1 v

/-- The weight above the `k`-th coordinate is one exactly when that coordinate vanishes. -/
theorem cutHeight_lt_one_iff [NeZero k] (x : Space T) :
    cutHeight k x.1 < 1 ↔ 0 < kth k x.1 := by
  have hiff : cutHeight k x.1 < 1 ↔ 0 < ∑ v, lower k x.1 v := by rw [sum_lower, sub_pos]
  rw [hiff]
  constructor
  · intro h
    refine lt_of_not_ge fun hle => h.ne' (Finset.sum_eq_zero fun v _ => ?_)
    rw [lower, le_antisymm hle (kth_nonneg k _), min_eq_right (coord_nonneg x v)]
  · intro h
    obtain ⟨S, hS, hle⟩ := exists_card_eq_of_kth_pos h
    obtain ⟨v, hv⟩ := Finset.card_pos.1 (hS ▸ NeZero.pos k)
    exact Finset.sum_pos' (fun u _ => le_min (coord_nonneg x u) h.le)
      ⟨v, Finset.mem_univ v, lt_min (h.trans_le (hle v hv)) h⟩

/-- Scaled parts of total weight one form a point of the same simplices. -/
theorem scaleParts_mem (k : ℕ) (x : Space T) {p m : ℝ} (hp : 0 ≤ p) (hm : 0 ≤ m)
    (h : p * cutHeight k x.1 + m * (1 - cutHeight k x.1) = 1) :
    scaleParts k p m x.1 ∈ geometricRealization T.toAbstractSimplicialComplex := by
  obtain ⟨s, hs, hx⟩ := mem_iUnion₂.1 x.2
  refine mem_iUnion₂.2 ⟨s, hs, ⟨fun v => add_nonneg (mul_nonneg hp (le_max_right _ _))
    (mul_nonneg hm (le_min (coord_nonneg x v) (kth_nonneg k _))), ?_⟩, fun v hv => ?_⟩
  · simp only [scaleParts, Finset.sum_add_distrib, ← Finset.mul_sum, sum_lower]
    exact h
  · simp [scaleParts, upper, lower, hx.2 v hv, kth_nonneg]

/-- A point with its two parts scaled, when the weights allow it. -/
def rescale (k : ℕ) (p m : ℝ) (x : Space T) : Space T :=
  if h : 0 ≤ p ∧ 0 ≤ m ∧ p * cutHeight k x.1 + m * (1 - cutHeight k x.1) = 1 then
    ⟨scaleParts k p m x.1, scaleParts_mem k x h.1 h.2.1 h.2.2⟩
  else x

/-- The coordinates of a rescaled point. -/
theorem rescale_val {k : ℕ} {p m : ℝ} {x : Space T} (hp : 0 ≤ p) (hm : 0 ≤ m)
    (h : p * cutHeight k x.1 + m * (1 - cutHeight k x.1) = 1) :
    (rescale k p m x).1 = scaleParts k p m x.1 := by
  rw [rescale, dif_pos ⟨hp, hm, h⟩]

/-- Rescaling with continuous admissible factors is continuous. -/
theorem continuousOn_rescale [NeZero k] {s : Set (Space T)} {p m : Space T → ℝ}
    (hp : ContinuousOn p s) (hm : ContinuousOn m s)
    (h : ∀ x ∈ s, 0 ≤ p x ∧ 0 ≤ m x ∧
      p x * cutHeight k x.1 + m x * (1 - cutHeight k x.1) = 1) :
    ContinuousOn (fun x => rescale k (p x) (m x) x) s := by
  refine Topology.IsInducing.subtypeVal.continuousOn_iff.2 ?_
  refine ContinuousOn.congr (f := fun x => scaleParts k (p x) (m x) x.1) ?_ fun x hx => by
    simp only [Function.comp_apply]
    exact rescale_val (h x hx).1 (h x hx).2.1 (h x hx).2.2
  have hk : Continuous fun x : Space T => kth k x.1 := continuous_kth.comp continuous_subtype_val
  exact continuousOn_pi.2 fun v =>
    (hp.mul (((continuous_coord v).sub hk).max continuous_const).continuousOn).add
      (hm.mul ((continuous_coord v).min hk).continuousOn)

/-- Two coordinates lead all others and carry the weight above the third. -/
theorem exists_top_pair [Nontrivial V] (x : Space T) :
    ∃ v w, v ≠ w ∧ kth 3 x.1 ≤ x.1 v ∧ kth 3 x.1 ≤ x.1 w ∧
      (∀ u, u ≠ v → u ≠ w → x.1 u ≤ kth 3 x.1) ∧
      cutHeight 3 x.1 = x.1 v + x.1 w - 2 * kth 3 x.1 := by
  have hcard := card_filter_kth_lt (k := 3) (f := x.1)
  obtain ⟨P, hP, hsub, hge⟩ : ∃ P : Finset V, P.card = 2 ∧
      (Finset.univ.filter fun v => kth 3 x.1 < x.1 v) ⊆ P ∧ ∀ v ∈ P, kth 3 x.1 ≤ x.1 v := by
    rcases (kth_nonneg 3 x.1).lt_or_eq with h | h
    · obtain ⟨S, hS, hle⟩ := exists_card_eq_of_kth_pos h
      obtain ⟨P, h1, h2, h3⟩ := Finset.exists_subsuperset_card_eq
        (n := 2) (s := Finset.univ.filter fun v => kth 3 x.1 < x.1 v)
        (t := S ∪ Finset.univ.filter fun v => kth 3 x.1 < x.1 v) Finset.subset_union_right
        (by omega) (le_trans (by omega) (Finset.card_le_card Finset.subset_union_left))
      refine ⟨P, h3, h1, fun v hv => ?_⟩
      rcases Finset.mem_union.1 (h2 hv) with hv | hv
      · exact hle v hv
      · exact (Finset.mem_filter.1 hv).2.le
    · obtain ⟨P, h1, -, h3⟩ := Finset.exists_subsuperset_card_eq
        (n := 2) (s := Finset.univ.filter fun v => kth 3 x.1 < x.1 v) (t := Finset.univ)
        (Finset.subset_univ _) (by omega) Fintype.one_lt_card
      exact ⟨P, h3, h1, fun v _ => h ▸ coord_nonneg x v⟩
  obtain ⟨v, w, hvw, rfl⟩ := Finset.card_eq_two.1 hP
  have hle : ∀ u, u ≠ v → u ≠ w → x.1 u ≤ kth 3 x.1 := fun u hu hu' => by
    by_contra h
    have := hsub (Finset.mem_filter.2 ⟨Finset.mem_univ u, not_le.1 h⟩)
    simp [hu, hu'] at this
  refine ⟨v, w, hvw, hge v (by simp), hge w (by simp), hle, ?_⟩
  rw [cutHeight, ← Finset.sum_subset (Finset.subset_univ {v, w}) fun u _ hu => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
    exact max_eq_right (sub_nonpos.2 (hle u hu.1 hu.2)), Finset.sum_pair hvw,
    upper, upper, max_eq_left (sub_nonneg.2 (hge v (by simp))),
    max_eq_left (sub_nonneg.2 (hge w (by simp)))]
  ring

/-- Below one, the sublevel sets are those of the height. -/
theorem mem_lowSet_iff_cutHeight [Nontrivial V] {c : ℝ} (hc : c < 1) (x : Space T) :
    x ∈ lowSet T c ↔ cutHeight 3 x.1 ≤ c := by
  obtain ⟨v, w, hvw, hv, hw, hle, heq⟩ := exists_top_pair x
  constructor
  · intro h
    obtain ⟨u, hu, hu', hs⟩ := h v w hvw
    linarith [hle u hu hu']
  · intro h a b hab
    have hpos := (cutHeight_lt_one_iff x).1 (h.trans_lt hc)
    obtain ⟨S, hS, hSle⟩ := exists_card_eq_of_kth_pos hpos
    obtain ⟨u, huS, hu⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := {a, b}) (t := S) (hS ▸ Finset.card_le_two.trans_lt (by norm_num))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
    refine ⟨u, hu.1, hu.2, ?_⟩
    have h2 : upper 3 x.1 a + upper 3 x.1 b ≤ cutHeight 3 x.1 := by
      rw [← Finset.sum_pair (f := upper 3 x.1) hab]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun _ _ _ => le_max_right _ _
    have ha : x.1 a - kth 3 x.1 ≤ upper 3 x.1 a := le_max_left _ _
    have hb : x.1 b - kth 3 x.1 ≤ upper 3 x.1 b := le_max_left _ _
    linarith [hSle u huS]

/-- Up to one, the superlevel sets are those of the height. -/
theorem mem_highSet_iff_cutHeight [Nontrivial V] {c : ℝ} (hc : c ≤ 1) (x : Space T) :
    x ∈ highSet T c ↔ c ≤ cutHeight 3 x.1 := by
  obtain ⟨v, w, hvw, hv, hw, hle, heq⟩ := exists_top_pair x
  constructor
  · rintro ⟨a, b, hab, h⟩
    rcases (kth_nonneg 3 x.1).lt_or_eq with hpos | h0
    · obtain ⟨S, hS, hSle⟩ := exists_card_eq_of_kth_pos hpos
      obtain ⟨u, huS, hu⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (s := {a, b}) (t := S) (hS ▸ Finset.card_le_two.trans_lt (by norm_num))
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
      have h2 : upper 3 x.1 a + upper 3 x.1 b ≤ cutHeight 3 x.1 := by
        rw [← Finset.sum_pair (f := upper 3 x.1) hab]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun _ _ _ => le_max_right _ _
      have ha : x.1 a - kth 3 x.1 ≤ upper 3 x.1 a := le_max_left _ _
      have hb : x.1 b - kth 3 x.1 ≤ upper 3 x.1 b := le_max_left _ _
      linarith [h u hu.1 hu.2, hSle u huS]
    · refine hc.trans (le_of_not_gt fun h1 => ?_)
      exact ((cutHeight_lt_one_iff x).1 h1).ne h0
  · intro h
    exact ⟨v, w, hvw, fun u hu hu' => by linarith [hle u hu hu']⟩

/-- Four positive coordinates are those of a tetrahedron. -/
theorem exists_simplex_three_of_pos (x : Space T) {S : Finset V} (hS : S.card = 4)
    (h : ∀ v ∈ S, 0 < x.1 v) :
    ∃ t : T.Simplex 3, t.vertices = S ∧ ∀ u ∉ S, x.1 u = 0 := by
  obtain ⟨s, hs, hx⟩ := mem_iUnion₂.1 x.2
  have hsub : S ⊆ s := fun v hv => by
    by_contra hvs
    exact (h v hv).ne' (hx.2 v hvs)
  obtain rfl : S = s := Finset.eq_of_subset_of_card_le hsub
    (hS.symm ▸ T.isSingularManifold.card_le s hs)
  obtain ⟨t, ht⟩ := T.exists_simplex (n := 3) hs hS
  exact ⟨t, ht, hx.2⟩

/-- The fourth coordinate is at least a positive level exactly in the cells of that level. -/
theorem le_kth_four_iff {c : ℝ} (hc : 0 < c) (x : Space T) :
    c ≤ kth 4 x.1 ↔ ∃ t : T.Simplex 3, ∀ i, c ≤ x.1 (t i) := by
  constructor
  · intro h
    obtain ⟨S, hS, hle⟩ := (le_kth_iff hc).1 h
    obtain ⟨t, rfl, -⟩ := exists_simplex_three_of_pos x hS fun v hv => hc.trans_le (hle v hv)
    exact ⟨t, fun i => hle _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩
  · rintro ⟨t, ht⟩
    refine (le_kth_iff hc).2 ⟨t.vertices, t.card_vertices, fun v hv => ?_⟩
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
    exact ht i

end Space

end Canon.ChainMail

end
