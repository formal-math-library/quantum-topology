/-
The signs of the end points of a tangle, read off its image, and the words of products.

Whether an arc starts or ends at a point of the top or the bottom face is decided by the image of
the tangle near that point together with the direction there: from an initial point the tangle
continues on the side to which the velocity points, and near a final point it lies on the
opposite side. Hence the words of signs of a product of tangles are those of its factors, the
factors of a product have matching words, and the words of a tensor product are the
concatenations of the words of its factors.
-/
import Canon.Lemmas.Tangle.EndWord
import Canon.Lemmas.Tangle.Product
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Instances.Real.Lemmas

open Set Filter Topology

namespace TangleB

variable {a c a' c' : ℕ}

/-! ### Limits of points ahead -/

/-- Near a point where a real function has a non-zero derivative `f'`, the increment
`f t - f t₀` has the sign of `f' * (t - t₀)`. -/
theorem eventually_mul_pos_of_hasDerivAt {f : ℝ → ℝ} {f' t₀ : ℝ} (h : HasDerivAt f f' t₀)
    (hf' : f' ≠ 0) : ∀ᶠ t in 𝓝[≠] t₀, 0 < (f t - f t₀) * (f' * (t - t₀)) := by
  have h1 : Tendsto (fun t => slope f t₀ t * f') (𝓝[≠] t₀) (𝓝 (f' * f')) :=
    (hasDerivAt_iff_tendsto_slope.1 h).mul_const f'
  have h2 : ∀ᶠ t in 𝓝[≠] t₀, 0 < slope f t₀ t * f' :=
    h1.eventually (lt_mem_nhds (mul_self_pos.2 hf'))
  filter_upwards [h2, self_mem_nhdsWithin] with t ht hne
  have hne' : t - t₀ ≠ 0 := sub_ne_zero.2 hne
  rw [slope_def_field] at ht
  have e : (f t - f t₀) * (f' * (t - t₀)) =
      (f t - f t₀) / (t - t₀) * f' * ((t - t₀) * (t - t₀)) := by
    field_simp
  rw [e]
  exact mul_pos ht (mul_self_pos.2 hne')

/-- Points on the side of `t₀` on which `s * (t - t₀)` is positive occur arbitrarily close to
`t₀` in any set that is a neighbourhood of `t₀` on that side. -/
theorem frequently_mem_and_mul_pos {s t₀ : ℝ} (hs : s ≠ 0) {A : Set ℝ}
    (hA : if 0 < s then A ∈ 𝓝[>] t₀ else A ∈ 𝓝[<] t₀) :
    ∃ᶠ t in 𝓝[≠] t₀, t ∈ A ∧ 0 < s * (t - t₀) := by
  by_cases h : 0 < s
  · rw [if_pos h] at hA
    have hev : ∀ᶠ t in 𝓝[>] t₀, t ∈ A ∧ 0 < s * (t - t₀) := by
      filter_upwards [hA, self_mem_nhdsWithin] with t ht ht'
      exact ⟨ht, mul_pos h (sub_pos.2 ht')⟩
    exact hev.frequently.filter_mono (nhdsWithin_mono _ fun t ht => ne_of_gt ht)
  · rw [if_neg h] at hA
    have h' : s < 0 := lt_of_le_of_ne (not_lt.1 h) hs
    have hev : ∀ᶠ t in 𝓝[<] t₀, t ∈ A ∧ 0 < s * (t - t₀) := by
      filter_upwards [hA, self_mem_nhdsWithin] with t ht ht'
      exact ⟨ht, mul_pos_of_neg_of_neg h' (sub_neg.2 ht')⟩
    exact hev.frequently.filter_mono (nhdsWithin_mono _ fun t ht => ne_of_lt ht)

/-- `IsLimitAhead S ℓ p`: the point `p` is a limit of points of `S` at which the linear
functional `ℓ` is larger than at `p`. -/
def IsLimitAhead (S : Set (ℝ × ℝ × ℝ)) (ℓ : (ℝ × ℝ × ℝ) →L[ℝ] ℝ) (p : ℝ × ℝ × ℝ) : Prop :=
  p ∈ closure (S ∩ {q | ℓ p < ℓ q})

/-- A limit of points ahead in a union is one in either part. -/
theorem isLimitAhead_union {S S' : Set (ℝ × ℝ × ℝ)} {ℓ : (ℝ × ℝ × ℝ) →L[ℝ] ℝ}
    {p : ℝ × ℝ × ℝ} :
    IsLimitAhead (S ∪ S') ℓ p ↔ IsLimitAhead S ℓ p ∨ IsLimitAhead S' ℓ p := by
  unfold IsLimitAhead
  rw [union_inter_distrib_right, closure_union, mem_union]

/-- A point outside the closure of a set is not a limit of its points ahead. -/
theorem not_isLimitAhead_of_notMem_closure {S : Set (ℝ × ℝ × ℝ)} {ℓ : (ℝ × ℝ × ℝ) →L[ℝ] ℝ}
    {p : ℝ × ℝ × ℝ} (h : p ∉ closure S) : ¬ IsLimitAhead S ℓ p :=
  fun h' => h (closure_mono inter_subset_left h')

/-- A point at which `ℓ` is largest on a set is not a limit of points of the set ahead. -/
theorem not_isLimitAhead_of_forall_le {S : Set (ℝ × ℝ × ℝ)} {ℓ : (ℝ × ℝ × ℝ) →L[ℝ] ℝ}
    {p : ℝ × ℝ × ℝ} (h : ∀ q ∈ S, ℓ q ≤ ℓ p) : ¬ IsLimitAhead S ℓ p := by
  have hempty : S ∩ {q | ℓ p < ℓ q} = ∅ :=
    eq_empty_of_forall_notMem fun q hq => not_lt.2 (h q hq.1) hq.2
  unfold IsLimitAhead
  rw [hempty, closure_empty]
  exact notMem_empty p

/-- Limits of points ahead in a translated set. -/
theorem isLimitAhead_image_add {S : Set (ℝ × ℝ × ℝ)} {ℓ : (ℝ × ℝ × ℝ) →L[ℝ] ℝ}
    {p u : ℝ × ℝ × ℝ} :
    IsLimitAhead ((fun q => q + u) '' S) ℓ p ↔ IsLimitAhead S ℓ (p - u) := by
  unfold IsLimitAhead
  have e : (fun q : ℝ × ℝ × ℝ => q + u) '' S ∩ {q | ℓ p < ℓ q} =
      (Homeomorph.addRight u) '' (S ∩ {q | ℓ (p - u) < ℓ q}) := by
    ext q
    simp only [mem_inter_iff, mem_image, mem_ofPred_eq, Homeomorph.coe_addRight, map_sub]
    constructor
    · rintro ⟨⟨r, hr, rfl⟩, hq⟩
      refine ⟨r, ⟨hr, ?_⟩, rfl⟩
      rw [map_add] at hq
      linarith
    · rintro ⟨r, ⟨hr, hq⟩, rfl⟩
      refine ⟨⟨r, hr, rfl⟩, ?_⟩
      rw [map_add]
      linarith
  rw [e, ← Homeomorph.image_closure]
  constructor
  · rintro ⟨r, hr, e'⟩
    have hr' : r = p - u := by
      rw [← e']
      simp
    subst hr'
    exact hr
  · intro h
    exact ⟨p - u, h, by simp⟩

/-- A curve with velocity `w` at `t₀`, where `ℓ w ≠ 0`, that meets `S` arbitrarily soon after
`t₀` when `0 < ℓ w`, or before `t₀` when `ℓ w < 0`, has `γ t₀` as a limit of points of `S`
ahead. -/
theorem isLimitAhead_of_hasDerivAt {S : Set (ℝ × ℝ × ℝ)} {ℓ : (ℝ × ℝ × ℝ) →L[ℝ] ℝ}
    {γ : ℝ → ℝ × ℝ × ℝ} {w : ℝ × ℝ × ℝ} {t₀ : ℝ} (hγ : HasDerivAt γ w t₀) (hw : ℓ w ≠ 0)
    (hS : ∃ᶠ t in 𝓝[≠] t₀, γ t ∈ S ∧ 0 < ℓ w * (t - t₀)) :
    IsLimitAhead S ℓ (γ t₀) := by
  have hf : HasDerivAt (fun t => ℓ (γ t)) (ℓ w) t₀ := ℓ.hasFDerivAt.comp_hasDerivAt t₀ hγ
  have hev := eventually_mul_pos_of_hasDerivAt hf hw
  have hfreq : ∃ᶠ t in 𝓝[≠] t₀, γ t ∈ S ∩ {q | ℓ (γ t₀) < ℓ q} := by
    refine (hS.and_eventually hev).mono ?_
    rintro t ⟨⟨htS, hpos⟩, ht⟩
    exact ⟨htS, by simpa using (pos_iff_pos_of_mul_pos ht).2 hpos⟩
  have hcont : Tendsto γ (𝓝[≠] t₀) (𝓝 (γ t₀)) :=
    hγ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact mem_closure_iff_frequently.2 (hcont.frequently hfreq)

/-! ### The image of a tangle near a point of an arc -/

/-- The image of a tangle is compact. -/
theorem isCompact_carrier (T : TangleB a c) : IsCompact T.carrier := by
  refine IsCompact.union (isCompact_iUnion fun i => ?_) (isCompact_iUnion fun j => ?_)
  · exact isCompact_Icc.image (T.arc_contDiff i).continuous
  · exact (T.circle_periodic j).compact_of_continuous one_ne_zero
      (T.circle_contDiff j).continuous

/-- The points of the image of a tangle are the points of its oriented image. -/
theorem mem_carrier_iff_exists (T : TangleB a c) {p : ℝ × ℝ × ℝ} :
    p ∈ T.carrier ↔ ∃ v, (p, v) ∈ T.orientedCarrier := by
  rw [← image_fst_orientedCarrier]
  constructor
  · rintro ⟨⟨q, v⟩, hq, rfl⟩
    exact ⟨v, hq⟩
  · rintro ⟨v, hv⟩
    exact ⟨(p, v), hv, rfl⟩

/-- The heights of the points of a tangle lie between `0` and the height of its box. -/
theorem snd_snd_mem_Icc_of_mem_carrier (T : TangleB a c) {p : ℝ × ℝ × ℝ} (hp : p ∈ T.carrier) :
    p.2.2 ∈ Icc (0 : ℝ) T.height := by
  obtain ⟨v, hv⟩ := T.mem_carrier_iff_exists.1 hp
  exact T.snd_snd_mem_Icc_of_mem_orientedCarrier hv

/-- An arc cannot start where an arc ends. -/
theorem not_exists_arc_zero_and_arc_one (T : TangleB a c) {p : ℝ × ℝ × ℝ}
    (h0 : ∃ i, T.arc i 0 = p) (h1 : ∃ i, T.arc i 1 = p) : False := by
  obtain ⟨i, rfl⟩ := h0
  obtain ⟨i', e⟩ := h1
  exact one_ne_zero (T.arc_injective i' i 1 (by simp) 0 (by simp) e).2

/-- The points of a tangle close to a point of an arc are points of that arc at nearby
parameters. -/
theorem eventually_mem_carrier_imp_arc (T : TangleB a c) (i : Fin a) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) {U : Set ℝ} (hU : U ∈ 𝓝 t₀) :
    ∀ᶠ q in 𝓝 (T.arc i t₀), q ∈ T.carrier → ∃ t ∈ U ∩ Icc (0 : ℝ) 1, T.arc i t = q := by
  obtain ⟨K, hK⟩ : ∃ K : Set (ℝ × ℝ × ℝ), K =
      (⋃ i', T.arc i' '' (Icc (0 : ℝ) 1 \ (if i' = i then interior U else ∅))) ∪
        ⋃ j, range (T.circle j) := ⟨_, rfl⟩
  have hcomp : IsCompact K := by
    rw [hK]
    refine IsCompact.union (isCompact_iUnion fun i' => ?_) (isCompact_iUnion fun j => ?_)
    · refine (isCompact_Icc.diff ?_).image (T.arc_contDiff i').continuous
      split_ifs
      · exact isOpen_interior
      · exact isOpen_empty
    · exact (T.circle_periodic j).compact_of_continuous one_ne_zero
        (T.circle_contDiff j).continuous
  have hp : T.arc i t₀ ∉ K := by
    rw [hK]
    rintro (h | h)
    · obtain ⟨i', t, ⟨ht, hnot⟩, e⟩ := mem_iUnion.1 h
      obtain ⟨rfl, rfl⟩ := T.arc_injective i' i t ht t₀ ht₀ e
      rw [if_pos rfl] at hnot
      exact hnot (mem_interior_iff_mem_nhds.2 hU)
    · obtain ⟨j, t, e⟩ := mem_iUnion.1 h
      exact T.arc_ne_circle i j t₀ ht₀ t e.symm
  filter_upwards [hcomp.isClosed.isOpen_compl.mem_nhds hp] with q hq hqc
  rcases hqc with h | h
  · obtain ⟨i', t, ht, e⟩ := mem_iUnion.1 h
    by_cases hi : i' = i
    · subst hi
      by_cases htU : t ∈ interior U
      · exact ⟨t, ⟨interior_subset htU, ht⟩, e⟩
      · refine absurd ?_ hq
        rw [hK]
        exact Or.inl (mem_iUnion.2 ⟨i', t, ⟨ht, by rwa [if_pos rfl]⟩, e⟩)
    · refine absurd ?_ hq
      rw [hK]
      exact Or.inl (mem_iUnion.2 ⟨i', t, ⟨ht, by rw [if_neg hi]; exact notMem_empty t⟩, e⟩)
  · refine absurd ?_ hq
    rw [hK]
    exact Or.inr h

/-- A point of an arc from which the arc continues, inside `[0, 1]`, in the direction in which
`ℓ` increases, is a limit of points of the tangle ahead. -/
theorem isLimitAhead_arc (T : TangleB a c) (i : Fin a) {t₀ : ℝ} (ℓ : (ℝ × ℝ × ℝ) →L[ℝ] ℝ)
    (hw : ℓ (deriv (T.arc i) t₀) ≠ 0)
    (hS : ∃ᶠ t in 𝓝[≠] t₀, t ∈ Icc (0 : ℝ) 1 ∧ 0 < ℓ (deriv (T.arc i) t₀) * (t - t₀)) :
    IsLimitAhead T.carrier ℓ (T.arc i t₀) := by
  have hd : HasDerivAt (T.arc i) (deriv (T.arc i) t₀) t₀ :=
    ((T.arc_contDiff i).differentiable (by simp)).differentiableAt.hasDerivAt
  refine isLimitAhead_of_hasDerivAt hd hw (hS.mono ?_)
  rintro t ⟨ht, hpos⟩
  exact ⟨Or.inl (mem_iUnion.2 ⟨i, t, ht, rfl⟩), hpos⟩

/-- A point of an arc from which the arc does not continue, inside `[0, 1]`, in the direction
in which `ℓ` increases, is not a limit of points of the tangle ahead. -/
theorem not_isLimitAhead_arc (T : TangleB a c) (i : Fin a) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1)
    (ℓ : (ℝ × ℝ × ℝ) →L[ℝ] ℝ) (hw : ℓ (deriv (T.arc i) t₀) ≠ 0)
    (hS : ∀ t ∈ Icc (0 : ℝ) 1, ℓ (deriv (T.arc i) t₀) * (t - t₀) ≤ 0) :
    ¬ IsLimitAhead T.carrier ℓ (T.arc i t₀) := by
  have hd : HasDerivAt (T.arc i) (deriv (T.arc i) t₀) t₀ :=
    ((T.arc_contDiff i).differentiable (by simp)).differentiableAt.hasDerivAt
  have hf : HasDerivAt (fun t => ℓ (T.arc i t)) (ℓ (deriv (T.arc i) t₀)) t₀ :=
    ℓ.hasFDerivAt.comp_hasDerivAt t₀ hd
  have hev : ∀ᶠ t in 𝓝 t₀, t ∈ Icc (0 : ℝ) 1 → ℓ (T.arc i t) ≤ ℓ (T.arc i t₀) := by
    filter_upwards [eventually_nhdsWithin_iff.1 (eventually_mul_pos_of_hasDerivAt hf hw)]
      with t ht htI
    by_cases htt : t = t₀
    · rw [htt]
    · have h1 := ht htt
      have h3 : ℓ (deriv (T.arc i) t₀) * (t - t₀) < 0 := by
        refine lt_of_le_of_ne (hS t htI) fun h0 => ?_
        rw [h0, mul_zero] at h1
        exact lt_irrefl _ h1
      have h4 := (neg_iff_neg_of_mul_pos h1).2 h3
      linarith
  intro hlim
  obtain ⟨q, ⟨hqc, hq⟩, hq'⟩ := ((mem_closure_iff_frequently.1 hlim).and_eventually
    (T.eventually_mem_carrier_imp_arc i ht₀ hev)).exists
  obtain ⟨t, ⟨ht, htI⟩, rfl⟩ := hq' hqc
  exact absurd (ht htI) (not_le.2 hq)

/-- At a point `p` of a tangle on the top or the bottom face, with direction `v`, and for a
linear functional `ℓ` that does not vanish on `v`: the point `p` is a limit of points of the
tangle ahead exactly when an arc starts at `p`, if `0 < ℓ v`, and exactly when an arc ends at
`p`, if `ℓ v < 0`. -/
theorem isLimitAhead_iff_of_face (T : TangleB a c) {p v : ℝ × ℝ × ℝ}
    (h : (p, v) ∈ T.orientedCarrier) (hz : p.2.2 = 0 ∨ p.2.2 = T.height)
    (ℓ : (ℝ × ℝ × ℝ) →L[ℝ] ℝ) (hℓ : ℓ v ≠ 0) :
    IsLimitAhead T.carrier ℓ p ↔ ∃ i, T.arc i (if 0 < ℓ v then 0 else 1) = p := by
  obtain ⟨i, t, ht, rfl, k, hk, rfl⟩ := (T.mem_orientedCarrier_face_iff hz).1 h
  rw [map_smul, smul_eq_mul] at hℓ ⊢
  have hw : ℓ (deriv (T.arc i) t) ≠ 0 := right_ne_zero_of_mul hℓ
  have hpos : 0 < k * ℓ (deriv (T.arc i) t) ↔ 0 < ℓ (deriv (T.arc i) t) :=
    mul_pos_iff_of_pos_left hk
  simp only [hpos]
  have hfreq : ∀ t₀ : ℝ, (if 0 < ℓ (deriv (T.arc i) t₀) then Ioo (0 : ℝ) 1 ∈ 𝓝[>] t₀
      else Ioo (0 : ℝ) 1 ∈ 𝓝[<] t₀) → ℓ (deriv (T.arc i) t₀) ≠ 0 →
      ∃ᶠ t in 𝓝[≠] t₀, t ∈ Icc (0 : ℝ) 1 ∧ 0 < ℓ (deriv (T.arc i) t₀) * (t - t₀) :=
    fun t₀ hA hw => (frequently_mem_and_mul_pos hw hA).mono fun t ht =>
      ⟨Ioo_subset_Icc_self ht.1, ht.2⟩
  rcases ht with rfl | rfl
  · by_cases hs : 0 < ℓ (deriv (T.arc i) 0)
    · rw [if_pos hs]
      refine iff_of_true (T.isLimitAhead_arc i ℓ hw (hfreq 0 ?_ hw)) ⟨i, rfl⟩
      rw [if_pos hs]
      exact Ioo_mem_nhdsGT one_pos
    · rw [if_neg hs]
      refine iff_of_false (T.not_isLimitAhead_arc i (by simp) ℓ hw fun t ht => ?_) ?_
      · rw [sub_zero]
        exact mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hs) ht.1
      · rintro ⟨i', e⟩
        exact T.not_exists_arc_zero_and_arc_one ⟨i, rfl⟩ ⟨i', e⟩
  · by_cases hs : 0 < ℓ (deriv (T.arc i) 1)
    · rw [if_pos hs]
      refine iff_of_false (T.not_isLimitAhead_arc i (by simp) ℓ hw fun t ht => ?_) ?_
      · exact mul_nonpos_of_nonneg_of_nonpos hs.le (sub_nonpos.2 ht.2)
      · rintro ⟨i', e⟩
        exact T.not_exists_arc_zero_and_arc_one ⟨i', e⟩ ⟨i, rfl⟩
    · rw [if_neg hs]
      refine iff_of_true (T.isLimitAhead_arc i ℓ hw (hfreq 1 ?_ hw)) ⟨i, rfl⟩
      rw [if_neg hs]
      exact Ioo_mem_nhdsLT one_pos

/-- A point `p` of a tangle that is neither on the bottom nor on the top face, with direction
`v`, is a limit of points of the tangle ahead for every linear functional `ℓ` that does not
vanish on `v`: the tangle passes through `p`. -/
theorem isLimitAhead_of_interior (T : TangleB a c) {p v : ℝ × ℝ × ℝ}
    (h : (p, v) ∈ T.orientedCarrier) (hz0 : p.2.2 ≠ 0) (hz1 : p.2.2 ≠ T.height)
    (ℓ : (ℝ × ℝ × ℝ) →L[ℝ] ℝ) (hℓ : ℓ v ≠ 0) : IsLimitAhead T.carrier ℓ p := by
  rcases h with ⟨i, t, ht, k, hk, e⟩ | ⟨j, t, k, hk, e⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    rw [map_smul, smul_eq_mul] at hℓ
    have hw : ℓ (deriv (T.arc i) t) ≠ 0 := right_ne_zero_of_mul hℓ
    have ht' : t ∈ Ioo (0 : ℝ) 1 := by
      rcases eq_zero_or_eq_one_or_mem_Ioo ht with rfl | rfl | h
      · rcases (T.arc_zero_mem i).2.2.2 with h | h
        · exact absurd h hz0
        · exact absurd h hz1
      · rcases (T.arc_one_mem i).2.2.2 with h | h
        · exact absurd h hz0
        · exact absurd h hz1
      · exact h
    refine T.isLimitAhead_arc i ℓ hw ((frequently_mem_and_mul_pos hw (A := Ioo 0 1) ?_).mono
      fun t ht => ⟨Ioo_subset_Icc_self ht.1, ht.2⟩)
    split_ifs
    · exact mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds ht'.1 ht'.2)
    · exact mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds ht'.1 ht'.2)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    rw [map_smul, smul_eq_mul] at hℓ
    have hw : ℓ (deriv (T.circle j) t) ≠ 0 := right_ne_zero_of_mul hℓ
    have hd : HasDerivAt (T.circle j) (deriv (T.circle j) t) t :=
      ((T.circle_contDiff j).differentiable (by simp)).differentiableAt.hasDerivAt
    refine isLimitAhead_of_hasDerivAt hd hw ((frequently_mem_and_mul_pos hw (A := univ) ?_).mono
      fun t ht => ⟨Or.inr (mem_iUnion.2 ⟨j, t, rfl⟩), ht.2⟩)
    split_ifs
    · exact univ_mem
    · exact univ_mem

/-- A point outside the image of a tangle is not a limit of points of the tangle ahead. -/
theorem not_isLimitAhead_carrier (T : TangleB a c) {ℓ : (ℝ × ℝ × ℝ) →L[ℝ] ℝ} {p : ℝ × ℝ × ℝ}
    (hp : p ∉ T.carrier) : ¬ IsLimitAhead T.carrier ℓ p :=
  not_isLimitAhead_of_notMem_closure (by rwa [T.isCompact_carrier.isClosed.closure_eq])

/-- A point outside a translate of the image of a tangle is not a limit of points of the
translate ahead. -/
theorem not_isLimitAhead_image_add_carrier (T : TangleB a c) {ℓ : (ℝ × ℝ × ℝ) →L[ℝ] ℝ}
    {p u : ℝ × ℝ × ℝ} (hp : p - u ∉ T.carrier) :
    ¬ IsLimitAhead ((fun q => q + u) '' T.carrier) ℓ p := by
  rw [isLimitAhead_image_add]
  exact T.not_isLimitAhead_carrier hp

/-! ### The velocity at the end points -/

/-- A non-zero vector is detected by a continuous linear functional. -/
theorem exists_functional_pos {v : ℝ × ℝ × ℝ} (hv : v ≠ 0) :
    ∃ ℓ : (ℝ × ℝ × ℝ) →L[ℝ] ℝ, 0 < ℓ v := by
  refine ⟨v.1 • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
    v.2.1 • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) +
    v.2.2 • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)), ?_⟩
  obtain ⟨x, y, z⟩ := v
  have h : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 := by
    by_contra h
    rw [not_or, not_or, not_not, not_not, not_not] at h
    exact hv (by simp [h.1, h.2.1, h.2.2])
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', smul_eq_mul]
  rcases h with h | h | h <;>
    nlinarith [mul_self_pos.2 h, mul_self_nonneg x, mul_self_nonneg y, mul_self_nonneg z]

/-- If a linear functional `ℓ` is largest, on a tangle, at an end point of an arc, then `ℓ`
does not increase along the velocity at an initial point and does not decrease along it at a
final point. -/
theorem deriv_arc_of_forall_le (T : TangleB a c) (i : Fin a) (ℓ : (ℝ × ℝ × ℝ) →L[ℝ] ℝ) :
    ((∀ q ∈ T.carrier, ℓ q ≤ ℓ (T.arc i 0)) → ℓ (deriv (T.arc i) 0) ≤ 0) ∧
      ((∀ q ∈ T.carrier, ℓ q ≤ ℓ (T.arc i 1)) → 0 ≤ ℓ (deriv (T.arc i) 1)) := by
  have hv : ∀ t ∈ Icc (0 : ℝ) 1, (T.arc i t, deriv (T.arc i) t) ∈ T.orientedCarrier :=
    fun t ht => by simpa using T.mem_orientedCarrier_arc i ht one_pos
  constructor
  · intro hmax
    by_contra hpos
    rw [not_le] at hpos
    refine not_isLimitAhead_of_forall_le hmax ((T.isLimitAhead_iff_of_face (hv 0 (by simp))
      (T.arc_zero_mem i).2.2.2 ℓ hpos.ne').2 ⟨i, ?_⟩)
    rw [if_pos hpos]
  · intro hmax
    by_contra hneg
    rw [not_le] at hneg
    refine not_isLimitAhead_of_forall_le hmax ((T.isLimitAhead_iff_of_face (hv 1 (by simp))
      (T.arc_one_mem i).2.2.2 ℓ hneg.ne).2 ⟨i, ?_⟩)
    rw [if_neg (not_lt.2 hneg.le)]

/-- At an end point on the top face the velocity of an arc does not point upwards if the arc
starts there, and does not point downwards if the arc ends there. -/
theorem deriv_arc_snd_snd_of_top (T : TangleB a c) (i : Fin a) :
    ((T.arc i 0).2.2 = T.height → (deriv (T.arc i) 0).2.2 ≤ 0) ∧
      ((T.arc i 1).2.2 = T.height → 0 ≤ (deriv (T.arc i) 1).2.2) := by
  have h := T.deriv_arc_of_forall_le i
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd'] at h
  exact ⟨fun e => h.1 fun q hq => by rw [e]; exact (T.snd_snd_mem_Icc_of_mem_carrier hq).2,
    fun e => h.2 fun q hq => by rw [e]; exact (T.snd_snd_mem_Icc_of_mem_carrier hq).2⟩

/-- At an end point on the bottom face the velocity of an arc does not point downwards if the
arc starts there, and does not point upwards if the arc ends there. -/
theorem deriv_arc_snd_snd_of_bot (T : TangleB a c) (i : Fin a) :
    ((T.arc i 0).2.2 = 0 → 0 ≤ (deriv (T.arc i) 0).2.2) ∧
      ((T.arc i 1).2.2 = 0 → (deriv (T.arc i) 1).2.2 ≤ 0) := by
  have h := T.deriv_arc_of_forall_le i
    (-(ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
  simp only [neg_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
    neg_le_neg_iff, neg_nonpos, neg_nonneg] at h
  exact ⟨fun e => h.1 fun q hq => by rw [e]; exact (T.snd_snd_mem_Icc_of_mem_carrier hq).1,
    fun e => h.2 fun q hq => by rw [e]; exact (T.snd_snd_mem_Icc_of_mem_carrier hq).1⟩

/-! ### Transfer of the ends between tangles with the same image near a point -/

/-- If, at a point `p` of a face of `T` and a point `p'` of a face of `T'`, the directions of
`T` are directions of `T'` and limits ahead in `T` are limits ahead in `T'`, then `T'` has an
arc starting (ending) at `p'` whenever `T` has an arc starting (ending) at `p`. -/
theorem exists_arc_eq_of_isLimitAhead {T : TangleB a c} {T' : TangleB a' c'} {p p' : ℝ × ℝ × ℝ}
    (hz : p.2.2 = 0 ∨ p.2.2 = T.height) (hz' : p'.2.2 = 0 ∨ p'.2.2 = T'.height)
    (hO : ∀ v, (p, v) ∈ T.orientedCarrier → (p', v) ∈ T'.orientedCarrier)
    (hL : ∀ ℓ, IsLimitAhead T.carrier ℓ p → IsLimitAhead T'.carrier ℓ p') {t₀ : ℝ}
    (ht₀ : t₀ = 0 ∨ t₀ = 1) (h : ∃ i, T.arc i t₀ = p) : ∃ i, T'.arc i t₀ = p' := by
  obtain ⟨i, rfl⟩ := h
  have hmem : t₀ ∈ Icc (0 : ℝ) 1 := by rcases ht₀ with rfl | rfl <;> simp
  have hv : (T.arc i t₀, deriv (T.arc i) t₀) ∈ T.orientedCarrier := by
    simpa using T.mem_orientedCarrier_arc i hmem one_pos
  obtain ⟨ℓ, hℓ⟩ := exists_functional_pos (T.arc_deriv_ne_zero i t₀ hmem)
  rcases ht₀ with rfl | rfl
  · have h1 := (T.isLimitAhead_iff_of_face hv hz ℓ hℓ.ne').2 ⟨i, by rw [if_pos hℓ]⟩
    have h2 := (T'.isLimitAhead_iff_of_face (hO _ hv) hz' ℓ hℓ.ne').1 (hL ℓ h1)
    rwa [if_pos hℓ] at h2
  · have hneg : (-ℓ) (deriv (T.arc i) 1) < 0 := by simpa using hℓ
    have h1 := (T.isLimitAhead_iff_of_face hv hz (-ℓ) hneg.ne).2
      ⟨i, by rw [if_neg (not_lt.2 hneg.le)]⟩
    have h2 := (T'.isLimitAhead_iff_of_face (hO _ hv) hz' (-ℓ) hneg.ne).1 (hL _ h1)
    rwa [if_neg (not_lt.2 hneg.le)] at h2

section Product

variable {a₁ c₁ a₂ c₂ : ℕ} {T₁ : TangleB a₁ c₁} {T₂ : TangleB a₂ c₂} {T : TangleB a c}

/-- The arcs of a product that start (end) on its top face are those of its upper factor. -/
theorem IsProduct.exists_arc_top_iff (h : IsProduct T₁ T₂ T) (x : ℝ) {t₀ : ℝ}
    (ht₀ : t₀ = 0 ∨ t₀ = 1) :
    (∃ i, T.arc i t₀ = (x, 0, T.height)) ↔ ∃ i, T₁.arc i t₀ = (x, 0, T₁.height) := by
  have hsub : ((x, 0, T.height) : ℝ × ℝ × ℝ) - (0, 0, T₂.height) = (x, 0, T₁.height) := by
    simp [h.height_eq]
  have hL : ∀ ℓ, IsLimitAhead T.carrier ℓ (x, 0, T.height) ↔
      IsLimitAhead T₁.carrier ℓ (x, 0, T₁.height) := by
    intro ℓ
    rw [h.carrier_eq, isLimitAhead_union, isLimitAhead_image_add, hsub]
    refine or_iff_right (T₂.not_isLimitAhead_carrier fun hmem => ?_)
    have h1 := (T₂.snd_snd_mem_Icc_of_mem_carrier hmem).2
    have h2 := T₁.height_pos
    simp only [h.height_eq] at h1
    linarith
  exact ⟨exists_arc_eq_of_isLimitAhead (Or.inr rfl) (Or.inr rfl) (fun v => (h.top_iff x v).1)
      (fun ℓ => (hL ℓ).1) ht₀,
    exists_arc_eq_of_isLimitAhead (Or.inr rfl) (Or.inr rfl) (fun v => (h.top_iff x v).2)
      (fun ℓ => (hL ℓ).2) ht₀⟩

/-- The arcs of a product that start (end) on its bottom face are those of its lower
factor. -/
theorem IsProduct.exists_arc_bot_iff (h : IsProduct T₁ T₂ T) (x : ℝ) {t₀ : ℝ}
    (ht₀ : t₀ = 0 ∨ t₀ = 1) :
    (∃ i, T.arc i t₀ = (x, 0, 0)) ↔ ∃ i, T₂.arc i t₀ = (x, 0, 0) := by
  have hL : ∀ ℓ, IsLimitAhead T.carrier ℓ (x, 0, 0) ↔ IsLimitAhead T₂.carrier ℓ (x, 0, 0) := by
    intro ℓ
    rw [h.carrier_eq, isLimitAhead_union]
    refine or_iff_left (T₁.not_isLimitAhead_image_add_carrier fun hmem => ?_)
    have h1 := (T₁.snd_snd_mem_Icc_of_mem_carrier hmem).1
    have h2 := T₂.height_pos
    simp only [Prod.mk_sub_mk, sub_zero, zero_sub] at h1
    linarith
  exact ⟨exists_arc_eq_of_isLimitAhead (Or.inl rfl) (Or.inl rfl) (fun v => (h.bottom_iff x v).1)
      (fun ℓ => (hL ℓ).1) ht₀,
    exists_arc_eq_of_isLimitAhead (Or.inl rfl) (Or.inl rfl) (fun v => (h.bottom_iff x v).2)
      (fun ℓ => (hL ℓ).2) ht₀⟩

/-- At a common end point of the two factors of a product, one of the factors has an arc that
starts there, and one has an arc that ends there: the product passes through the point. -/
theorem IsProduct.exists_arc_mid (h : IsProduct T₁ T₂ T) {x : ℝ} {v : ℝ × ℝ × ℝ}
    (hv : ((x, 0, 0), v) ∈ T₁.orientedCarrier) {t₀ : ℝ} (ht₀ : t₀ = 0 ∨ t₀ = 1) :
    (∃ i, T₂.arc i t₀ = (x, 0, T₂.height)) ∨ ∃ i, T₁.arc i t₀ = (x, 0, 0) := by
  have hv₂ : ((x, 0, T₂.height), v) ∈ T₂.orientedCarrier := (h.ends_iff x v).1 hv
  have hvT : ((x, 0, T₂.height), v) ∈ T.orientedCarrier :=
    h.mem_orientedCarrier_iff.2 (Or.inl hv₂)
  have hsub : ((x, 0, T₂.height) : ℝ × ℝ × ℝ) - (0, 0, T₂.height) = (x, 0, 0) := by
    ext <;> simp
  have hz0 : ((x, 0, T₂.height) : ℝ × ℝ × ℝ).2.2 ≠ 0 := T₂.height_pos.ne'
  have hz1 : ((x, 0, T₂.height) : ℝ × ℝ × ℝ).2.2 ≠ T.height := by
    have := T₁.height_pos
    simp only [h.height_eq]
    linarith
  have key : ∀ ℓ : (ℝ × ℝ × ℝ) →L[ℝ] ℝ, ℓ v ≠ 0 →
      (∃ i, T₂.arc i (if 0 < ℓ v then 0 else 1) = (x, 0, T₂.height)) ∨
        ∃ i, T₁.arc i (if 0 < ℓ v then 0 else 1) = (x, 0, 0) := by
    intro ℓ hℓ
    have hlim := T.isLimitAhead_of_interior hvT hz0 hz1 ℓ hℓ
    rw [h.carrier_eq, isLimitAhead_union, isLimitAhead_image_add, hsub] at hlim
    exact hlim.imp (T₂.isLimitAhead_iff_of_face hv₂ (Or.inr rfl) ℓ hℓ).1
      (T₁.isLimitAhead_iff_of_face hv (Or.inl rfl) ℓ hℓ).1
  obtain ⟨ℓ, hℓ⟩ := exists_functional_pos (T₁.snd_ne_zero_of_mem_orientedCarrier hv)
  rcases ht₀ with rfl | rfl
  · have := key ℓ hℓ.ne'
    rwa [if_pos hℓ] at this
  · have hneg : (-ℓ) v < 0 := by simpa using hℓ
    have := key (-ℓ) hneg.ne
    rwa [if_neg (not_lt.2 hneg.le)] at this

/-- In a product, the lower factor has an arc starting at a point of its top line exactly when
the upper factor has an arc ending at the corresponding point of its bottom line. -/
theorem IsProduct.exists_arc_zero_iff (h : IsProduct T₁ T₂ T) (x : ℝ) :
    (∃ i, T₂.arc i 0 = (x, 0, T₂.height)) ↔ ∃ i, T₁.arc i 1 = (x, 0, 0) := by
  constructor
  · rintro ⟨i, e⟩
    have hv : ((x, 0, T₂.height), deriv (T₂.arc i) 0) ∈ T₂.orientedCarrier := by
      simpa [e] using T₂.mem_orientedCarrier_arc i (t := 0) (by simp) one_pos
    refine (h.exists_arc_mid ((h.ends_iff x _).2 hv) (Or.inr rfl)).resolve_left fun h1 => ?_
    exact T₂.not_exists_arc_zero_and_arc_one ⟨i, e⟩ h1
  · rintro ⟨i, e⟩
    have hv : ((x, 0, 0), deriv (T₁.arc i) 1) ∈ T₁.orientedCarrier := by
      simpa [e] using T₁.mem_orientedCarrier_arc i (t := 1) (by simp) one_pos
    refine (h.exists_arc_mid hv (Or.inl rfl)).resolve_right fun h0 => ?_
    exact T₁.not_exists_arc_zero_and_arc_one h0 ⟨i, e⟩

/-- In a product, the lower factor has an arc ending at a point of its top line exactly when
the upper factor has an arc starting at the corresponding point of its bottom line. -/
theorem IsProduct.exists_arc_one_iff (h : IsProduct T₁ T₂ T) (x : ℝ) :
    (∃ i, T₂.arc i 1 = (x, 0, T₂.height)) ↔ ∃ i, T₁.arc i 0 = (x, 0, 0) := by
  constructor
  · rintro ⟨i, e⟩
    have hv : ((x, 0, T₂.height), deriv (T₂.arc i) 1) ∈ T₂.orientedCarrier := by
      simpa [e] using T₂.mem_orientedCarrier_arc i (t := 1) (by simp) one_pos
    refine (h.exists_arc_mid ((h.ends_iff x _).2 hv) (Or.inl rfl)).resolve_left fun h0 => ?_
    exact T₂.not_exists_arc_zero_and_arc_one h0 ⟨i, e⟩
  · rintro ⟨i, e⟩
    have hv : ((x, 0, 0), deriv (T₁.arc i) 0) ∈ T₁.orientedCarrier := by
      simpa [e] using T₁.mem_orientedCarrier_arc i (t := 0) (by simp) one_pos
    refine (h.exists_arc_mid hv (Or.inr rfl)).resolve_right fun h1 => ?_
    exact T₁.not_exists_arc_zero_and_arc_one ⟨i, e⟩ h1

/-- The arcs of a tensor product that start (end) at a point of the top or the bottom line are
those of its left factor and, moved to the right by the width of the left factor, those of its
right factor. -/
theorem IsTensor.exists_arc_iff (h : IsTensor T₁ T₂ T) (x : ℝ) {z : ℝ}
    (hz : z = 0 ∨ z = T.height) {t₀ : ℝ} (ht₀ : t₀ = 0 ∨ t₀ = 1) :
    (∃ i, T.arc i t₀ = (x, 0, z)) ↔
      (∃ i, T₁.arc i t₀ = (x, 0, z)) ∨ ∃ i, T₂.arc i t₀ = (x - T₁.width, 0, z) := by
  have hmem : t₀ ∈ Icc (0 : ℝ) 1 := by rcases ht₀ with rfl | rfl <;> simp
  have hsub : ((x, 0, z) : ℝ × ℝ × ℝ) - (T₁.width, 0, 0) = (x - T₁.width, 0, z) := by simp
  have hz₁ : z = 0 ∨ z = T₁.height := by rwa [← h.height_left]
  have hz₂ : z = 0 ∨ z = T₂.height := by rwa [← h.height_right]
  have hno₁ : T₁.width ≤ x → ∀ v, ((x, 0, z), v) ∉ T₁.orientedCarrier := fun hx v hv =>
    absurd (T₁.fst_mem_Ioo_of_mem_orientedCarrier hv).2 (not_lt.2 hx)
  have hno₂ : x ≤ T₁.width → ∀ v, ((x - T₁.width, 0, z), v) ∉ T₂.orientedCarrier :=
    fun hx v hv =>
      absurd (T₂.fst_mem_Ioo_of_mem_orientedCarrier hv).1 (not_lt.2 (sub_nonpos.2 hx))
  have harc₁ : T₁.width ≤ x → ¬ ∃ i, T₁.arc i t₀ = (x, 0, z) := by
    rintro hx ⟨i, e⟩
    have := (T₁.arc_fst_mem_Ioo i hmem).2
    rw [e] at this
    exact absurd this (not_lt.2 hx)
  have harc₂ : x ≤ T₁.width → ¬ ∃ i, T₂.arc i t₀ = (x - T₁.width, 0, z) := by
    rintro hx ⟨i, e⟩
    have := (T₂.arc_fst_mem_Ioo i hmem).1
    rw [e] at this
    exact absurd this (not_lt.2 (sub_nonpos.2 hx))
  rcases lt_trichotomy x T₁.width with hx | hx | hx
  · rw [or_iff_left (harc₂ hx.le)]
    have hO : ∀ v, ((x, 0, z), v) ∈ T.orientedCarrier ↔
        ((x, 0, z), v) ∈ T₁.orientedCarrier := by
      intro v
      rw [h.mem_orientedCarrier_iff, hsub]
      exact or_iff_left (hno₂ hx.le v)
    have hL : ∀ ℓ, IsLimitAhead T.carrier ℓ (x, 0, z) ↔
        IsLimitAhead T₁.carrier ℓ (x, 0, z) := by
      intro ℓ
      rw [h.carrier_eq, isLimitAhead_union]
      refine or_iff_left (T₂.not_isLimitAhead_image_add_carrier fun hm => ?_)
      obtain ⟨v, hv⟩ := T₂.mem_carrier_iff_exists.1 hm
      rw [hsub] at hv
      exact hno₂ hx.le v hv
    exact ⟨exists_arc_eq_of_isLimitAhead hz hz₁ (fun v => (hO v).1) (fun ℓ => (hL ℓ).1) ht₀,
      exists_arc_eq_of_isLimitAhead hz₁ hz (fun v => (hO v).2) (fun ℓ => (hL ℓ).2) ht₀⟩
  · rw [or_iff_left (harc₂ hx.le)]
    refine iff_of_false ?_ (harc₁ hx.ge)
    rintro ⟨i, e⟩
    have hv : ((x, 0, z), deriv (T.arc i) t₀) ∈ T.orientedCarrier := by
      simpa [e] using T.mem_orientedCarrier_arc i hmem one_pos
    rw [h.mem_orientedCarrier_iff, hsub] at hv
    exact hv.elim (hno₁ hx.ge _) (hno₂ hx.le _)
  · rw [or_iff_right (harc₁ hx.le)]
    have hO : ∀ v, ((x, 0, z), v) ∈ T.orientedCarrier ↔
        ((x - T₁.width, 0, z), v) ∈ T₂.orientedCarrier := by
      intro v
      rw [h.mem_orientedCarrier_iff, hsub]
      exact or_iff_right (hno₁ hx.le v)
    have hL : ∀ ℓ, IsLimitAhead T.carrier ℓ (x, 0, z) ↔
        IsLimitAhead T₂.carrier ℓ (x - T₁.width, 0, z) := by
      intro ℓ
      rw [h.carrier_eq, isLimitAhead_union, isLimitAhead_image_add, hsub]
      refine or_iff_right (T₁.not_isLimitAhead_carrier fun hm => ?_)
      obtain ⟨v, hv⟩ := T₁.mem_carrier_iff_exists.1 hm
      exact hno₁ hx.le v hv
    exact ⟨exists_arc_eq_of_isLimitAhead hz hz₂ (fun v => (hO v).1) (fun ℓ => (hL ℓ).1) ht₀,
      exists_arc_eq_of_isLimitAhead hz₂ hz (fun v => (hO v).2) (fun ℓ => (hL ℓ).2) ht₀⟩

end Product

/-! ### The words -/

open Classical in
/-- The end points on a face with a given `x`-coordinate and a given sign are the initial points
of the arcs there when the sign is `+` on the top face or `-` on the bottom face, and the final
points otherwise. -/
theorem exists_end_iff_exists_arc (T : TangleB a c) (top : Bool) (x : ℝ) (s : Bool) :
    (∃ e, (T.IsTopEnd e ↔ top = true) ∧ (T.endPoint e).1 = x ∧ T.endSign e = s) ↔
      ∃ i, T.arc i (if s = top then 0 else 1) = (x, 0, if top = true then T.height else 0) := by
  have hp := T.height_pos
  have hd : ∀ e, (T.IsTopEnd e ↔ top = true) → decide (T.IsTopEnd e) = top := by
    intro e hface
    cases top
    · exact decide_eq_false fun h => by simpa using hface.1 h
    · exact decide_eq_true (hface.2 rfl)
  constructor
  · rintro ⟨⟨i, b⟩, hface, hx, hs⟩
    refine ⟨i, ?_⟩
    obtain ⟨-, -, hy, -⟩ := T.endPoint_mem_endLines (i, b)
    have hz : (T.endPoint (i, b)).2.2 = if top = true then T.height else 0 := by
      by_cases ht : top = true
      · rw [if_pos ht]
        exact hface.2 ht
      · rw [if_neg ht]
        exact (T.not_isTopEnd_iff _).1 fun h => ht (hface.1 h)
    have hb : (if s = top then (0 : ℝ) else 1) = if b = true then 1 else 0 := by
      rw [← hs, endSign, hd _ hface]
      cases b <;> cases top <;> simp
    rw [hb]
    exact Prod.ext hx (Prod.ext hy hz)
  · rintro ⟨i, e⟩
    have he : T.endPoint (i, s != top) = (x, 0, if top = true then T.height else 0) := by
      rw [← e, endPoint]
      cases s <;> cases top <;> simp
    have hface : T.IsTopEnd (i, s != top) ↔ top = true := by
      rw [IsTopEnd, he]
      cases top
      · simp [hp.ne]
      · simp
    refine ⟨(i, s != top), hface, by rw [he], ?_⟩
    rw [endSign, hd _ hface]
    cases s <;> cases top <;> simp

open Classical in
/-- The word of a face is the list of signs in any list of pairs `(x, s)` that is strictly
increasing in `x` and consists of the pairs for which an arc starts or ends, according to the
sign `s`, at the point of the face with first coordinate `x`. -/
theorem faceWord_eq_map_snd (T : TangleB a c) (top : Bool) {L : List (ℝ × Bool)}
    (hsorted : L.Pairwise fun p q => p.1 < q.1)
    (hmem : ∀ x s, (x, s) ∈ L ↔
      ∃ i, T.arc i (if s = top then 0 else 1) = (x, 0, if top = true then T.height else 0)) :
    T.faceWord top = L.map Prod.snd := by
  obtain ⟨M, hM⟩ : ∃ M : List (Lex (ℝ × Bool)), M = L.map toLex := ⟨_, rfl⟩
  have hlt : M.Pairwise (· < ·) := by
    rw [hM, List.pairwise_map]
    exact hsorted.imp fun {p q} h => (Prod.Lex.toLex_lt_toLex (x := p) (y := q)).2 (Or.inl h)
  have hnodup : M.Nodup := List.nodup_iff_pairwise_ne.2 (hlt.imp fun h => ne_of_lt h)
  have hle : M.Pairwise (· ≤ ·) := hlt.imp fun h => le_of_lt h
  have hfin : ((Finset.univ.filter fun e : Fin a × Bool => T.IsTopEnd e ↔ top = true).image
      fun e => toLex ((T.endPoint e).1, T.endSign e)) = M.toFinset := by
    ext p
    obtain ⟨⟨x, s⟩, rfl⟩ := toLex.surjective p
    have h1 := T.exists_end_iff_exists_arc top x s
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset,
      hM, List.mem_map, EmbeddingLike.apply_eq_iff_eq, exists_eq_right, hmem, Prod.mk.injEq]
    exact h1
  have hsort : M.toFinset.sort (· ≤ ·) = M := (List.toFinset_sort (· ≤ ·) hnodup).2 hle
  unfold faceWord
  rw [hfin, hsort, hM, List.map_map]
  rfl

/-- The word of a face is read off a list of pairs `(x, s)` as in `faceWord_eq_map_snd`. -/
theorem exists_list_faceWord_eq_map_snd (T : TangleB a c) (top : Bool) :
    ∃ L : List (ℝ × Bool), (L.Pairwise fun p q => p.1 < q.1) ∧
      (∀ x s, (x, s) ∈ L ↔
        ∃ i, T.arc i (if s = top then 0 else 1) = (x, 0, if top = true then T.height else 0)) ∧
      T.faceWord top = L.map Prod.snd := by
  obtain ⟨Le, hmem, hsorted⟩ := T.exists_list_faceWord top
  have hs : (Le.map fun e => ((T.endPoint e).1, T.endSign e)).Pairwise
      fun p q => p.1 < q.1 := by
    rw [List.pairwise_map]
    exact hsorted
  have hm : ∀ x s, (x, s) ∈ Le.map (fun e => ((T.endPoint e).1, T.endSign e)) ↔
      ∃ i, T.arc i (if s = top then 0 else 1) = (x, 0, if top = true then T.height else 0) := by
    intro x s
    rw [← T.exists_end_iff_exists_arc top x s]
    simp only [List.mem_map, hmem, Prod.mk.injEq]
  exact ⟨_, hs, hm, T.faceWord_eq_map_snd top hs hm⟩

/-- A real number chosen between `0` and `1` by a condition is `0` or `1`. -/
theorem ite_zero_one_eq (P : Prop) [Decidable P] :
    (if P then (0 : ℝ) else 1) = 0 ∨ (if P then (0 : ℝ) else 1) = 1 := by
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

section Product

variable {a₁ c₁ a₂ c₂ : ℕ} {T₁ : TangleB a₁ c₁} {T₂ : TangleB a₂ c₂} {T : TangleB a c}

/-- The word on the top line of a product is the word on the top line of its upper factor. -/
theorem IsProduct.topWord_eq (h : IsProduct T₁ T₂ T) : T.topWord = T₁.topWord := by
  obtain ⟨L, hs, hm, hw⟩ := T₁.exists_list_faceWord_eq_map_snd true
  unfold topWord
  rw [hw]
  refine T.faceWord_eq_map_snd true hs fun x s => ?_
  rw [hm, if_pos rfl, if_pos rfl]
  exact (h.exists_arc_top_iff x (ite_zero_one_eq _)).symm

/-- The word on the bottom line of a product is the word on the bottom line of its lower
factor. -/
theorem IsProduct.botWord_eq (h : IsProduct T₁ T₂ T) : T.botWord = T₂.botWord := by
  obtain ⟨L, hs, hm, hw⟩ := T₂.exists_list_faceWord_eq_map_snd false
  unfold botWord
  rw [hw]
  refine T.faceWord_eq_map_snd false hs fun x s => ?_
  rw [hm, if_neg Bool.false_ne_true, if_neg Bool.false_ne_true]
  exact (h.exists_arc_bot_iff x (ite_zero_one_eq _)).symm

/-- The factors of a product match: the word on the bottom line of the upper factor is the word
on the top line of the lower factor. -/
theorem IsProduct.botWord_eq_topWord (h : IsProduct T₁ T₂ T) : T₁.botWord = T₂.topWord := by
  obtain ⟨L, hs, hm, hw⟩ := T₂.exists_list_faceWord_eq_map_snd true
  unfold botWord topWord
  rw [hw]
  refine T₁.faceWord_eq_map_snd false hs fun x s => ?_
  rw [hm, if_pos rfl, if_neg Bool.false_ne_true]
  cases s
  · simpa using h.exists_arc_one_iff x
  · simpa using h.exists_arc_zero_iff x

/-- The word on a face of a tensor product is the word of the left factor followed by the word
of the right factor. -/
theorem IsTensor.faceWord_eq (h : IsTensor T₁ T₂ T) (top : Bool) :
    T.faceWord top = T₁.faceWord top ++ T₂.faceWord top := by
  obtain ⟨L₁, hs₁, hm₁, hw₁⟩ := T₁.exists_list_faceWord_eq_map_snd top
  obtain ⟨L₂, hs₂, hm₂, hw₂⟩ := T₂.exists_list_faceWord_eq_map_snd top
  have hz : (if top = true then T.height else 0) = 0 ∨
      (if top = true then T.height else 0) = T.height := by
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hm : ∀ x s, (x, s) ∈ L₁ ++ L₂.map (fun p => (p.1 + T₁.width, p.2)) ↔
      ∃ i, T.arc i (if s = top then 0 else 1) = (x, 0, if top = true then T.height else 0) := by
    intro x s
    rw [h.exists_arc_iff x hz (ite_zero_one_eq _), List.mem_append, hm₁, ← h.height_left]
    refine or_congr Iff.rfl ?_
    rw [h.height_right, ← hm₂]
    simp only [List.mem_map, Prod.mk.injEq, Prod.exists]
    constructor
    · rintro ⟨x', s', hmem, rfl, rfl⟩
      simpa using hmem
    · intro hmem
      exact ⟨x - T₁.width, s, hmem, by ring, rfl⟩
  have hs : (L₁ ++ L₂.map (fun p => (p.1 + T₁.width, p.2))).Pairwise
      fun p q => p.1 < q.1 := by
    rw [List.pairwise_append, List.pairwise_map]
    refine ⟨hs₁, hs₂.imp fun hpq => by simpa using hpq, ?_⟩
    rintro ⟨x, s⟩ hp q hq
    obtain ⟨⟨x', s'⟩, hq', rfl⟩ := List.mem_map.1 hq
    obtain ⟨i, e⟩ := (hm₁ x s).1 hp
    obtain ⟨i', e'⟩ := (hm₂ x' s').1 hq'
    have h1 := (T₁.arc_fst_mem_Ioo i (t := if s = top then 0 else 1) (by split_ifs <;> simp)).2
    have h2 := (T₂.arc_fst_mem_Ioo i' (t := if s' = top then 0 else 1)
      (by split_ifs <;> simp)).1
    rw [e] at h1
    rw [e'] at h2
    simp only at h1 h2 ⊢
    linarith
  rw [T.faceWord_eq_map_snd top hs hm, hw₁, hw₂, List.map_append, List.map_map]
  rfl

/-- The word on the top line of a tensor product is the word of the left factor followed by the
word of the right factor. -/
theorem IsTensor.topWord_eq (h : IsTensor T₁ T₂ T) : T.topWord = T₁.topWord ++ T₂.topWord :=
  h.faceWord_eq true

/-- The word on the bottom line of a tensor product is the word of the left factor followed by
the word of the right factor. -/
theorem IsTensor.botWord_eq (h : IsTensor T₁ T₂ T) : T.botWord = T₁.botWord ++ T₂.botWord :=
  h.faceWord_eq false

end Product

end TangleB
