import Canon.Other.Proofs.Lemmas.Knot.PlaneSumGroup
import Canon.Other.Proofs.Lemmas.Knot.PlaneSum.Shear
import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.Spliced
import Mathlib.Topology.Order.IntermediateValue

/-!
# A diagram of a connected sum is a splice of diagrams of the summands

A knot cut along a plane and its two summands are put in general position by one small shear.
The crossings of the summands are then those of the knot on either side of the plane and are
visited in the same order, so the diagram of the knot is spliced from those of the summands.

## Main results

* `Canon.Knot.exists_diagrams_of_isConnectedSum`
-/

noncomputable section

open Set Filter Topology

namespace Canon

namespace LinkDiagram.FollowsOrder

variable {D : LinkDiagram} {ι : Type*} [Subsingleton ι] {v : Fin D.numCrossings × Bool → ι × ℝ}
  {p : ℝ}

/-- For times within one turn, the distance forwards is the difference, one turn being added
when it is not positive. -/
lemma circleGap_of_mem_Ioo {a b : ℝ} (ha : a ∈ Ioo p (p + 1)) (hb : b ∈ Ioo p (p + 1)) :
    (a < b → circleGap a b = b - a) ∧ (b ≤ a → circleGap a b = b + 1 - a) :=
  ⟨fun h => circleGap_eq (by linarith) (by linarith [ha.1, hb.2]) ⟨0, by simp⟩,
    fun h => circleGap_eq (by linarith [ha.2, hb.1]) (by linarith) ⟨1, by push_cast; ring⟩⟩

/-- A visit is followed by the next later one. -/
lemma edge_of_lt (hv : D.FollowsOrder v) (hp : ∀ z, (v z).2 ∈ Ioo p (p + 1))
    {x y : Fin D.numCrossings × Bool} (hlt : (v x).2 < (v y).2)
    (h : ∀ z, (v x).2 < (v z).2 → (v y).2 ≤ (v z).2) :
    D.edge (x.1, D.outSlot x.1 x.2) = (y.1, D.inSlot y.1 y.2) := by
  refine hv.edge_eq (Subsingleton.elim _ _) fun z _ hzy => ?_
  have hne : (v z).2 ≠ (v y).2 := fun e =>
    hzy (hv.1 z y (Subsingleton.elim _ _) ⟨0, by simpa using e⟩)
  rw [(circleGap_of_mem_Ioo (hp x) (hp y)).1 hlt]
  rcases lt_or_ge (v x).2 (v z).2 with hz | hz
  · rw [(circleGap_of_mem_Ioo (hp x) (hp z)).1 hz]
    linarith [lt_of_le_of_ne (h z hz) hne.symm]
  · rw [(circleGap_of_mem_Ioo (hp x) (hp z)).2 hz]
    linarith [(hp y).2, (hp z).1]

/-- The last visit is followed by the first. -/
lemma edge_of_max (hv : D.FollowsOrder v) (hp : ∀ z, (v z).2 ∈ Ioo p (p + 1))
    {x y : Fin D.numCrossings × Bool} (hx : ∀ z, (v z).2 ≤ (v x).2)
    (hy : ∀ z, (v y).2 ≤ (v z).2) :
    D.edge (x.1, D.outSlot x.1 x.2) = (y.1, D.inSlot y.1 y.2) := by
  refine hv.edge_eq (Subsingleton.elim _ _) fun z _ hzy => ?_
  have hne : (v z).2 ≠ (v y).2 := fun e =>
    hzy (hv.1 z y (Subsingleton.elim _ _) ⟨0, by simpa using e⟩)
  rw [(circleGap_of_mem_Ioo (hp x) (hp y)).2 (hx y), (circleGap_of_mem_Ioo (hp x) (hp z)).2 (hx z)]
  linarith [lt_of_le_of_ne (hy z) hne.symm]

/-- Times in the same linear order give the same circular order. -/
lemma of_lt_iff {w : Fin D.numCrossings × Bool → ℝ} {q : ℝ} (hv : D.FollowsOrder v)
    (hp : ∀ z, (v z).2 ∈ Ioo p (p + 1)) (hq : ∀ z, w z ∈ Ioo q (q + 1))
    (h : ∀ x y, (v x).2 < (v y).2 ↔ w x < w y) :
    D.FollowsOrder fun z => (((), w z) : Unit × ℝ) := by
  refine ⟨fun x y _ ⟨k, hk⟩ => hv.1 x y (Subsingleton.elim _ _) ⟨0, ?_⟩, fun x => ?_⟩
  · have h1 : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [(hq x).2, (hq y).1]
    have h2 : ((-1 : ℤ) : ℝ) < k := by push_cast; linarith [(hq x).1, (hq y).2]
    obtain rfl : k = 0 := by rw [Int.cast_lt] at h1 h2; omega
    simp only [Int.cast_zero, add_zero] at hk ⊢
    exact le_antisymm (not_lt.1 fun e => ((h y x).1 e).ne' hk)
      (not_lt.1 fun e => ((h x y).1 e).ne hk)
  · obtain ⟨y, he, -, hy⟩ := hv.2 x
    refine ⟨y, he, rfl, fun z _ => ?_⟩
    have hz := hy z (Subsingleton.elim _ _)
    rcases lt_or_ge (v x).2 (v y).2 with hxy | hxy <;> rcases lt_or_ge (v x).2 (v z).2 with hxz | hxz
    all_goals
      first
      | rw [(circleGap_of_mem_Ioo (hp x) (hp y)).1 hxy] at hz
        rw [(circleGap_of_mem_Ioo (hq x) (hq y)).1 ((h x y).1 hxy)]
      | rw [(circleGap_of_mem_Ioo (hp x) (hp y)).2 hxy] at hz
        rw [(circleGap_of_mem_Ioo (hq x) (hq y)).2 (not_lt.1 fun e => hxy.not_gt ((h x y).2 e))]
      first
      | rw [(circleGap_of_mem_Ioo (hp x) (hp z)).1 hxz] at hz
        rw [(circleGap_of_mem_Ioo (hq x) (hq z)).1 ((h x z).1 hxz)]
      | rw [(circleGap_of_mem_Ioo (hp x) (hp z)).2 hxz] at hz
        rw [(circleGap_of_mem_Ioo (hq x) (hq z)).2 (not_lt.1 fun e => hxz.not_gt ((h x z).2 e))]
    · linarith [not_lt.1 fun e : w z < w y => ((h z y).2 e).not_ge (by linarith)]
    · linarith [(hq y).2, (hq z).1]
    · linarith [(hp y).1, (hp z).2]
    · linarith [not_lt.1 fun e : w z < w y => ((h z y).2 e).not_ge (by linarith)]

end LinkDiagram.FollowsOrder

namespace Knot

open GeneralPosition

/-- In `σ x > 0`, the image of `J` is the part of `M` run through by `(p, p')`, with the same
directions; elsewhere `J` is flat. -/
structure IsSidePart (σ : ℝ) (J M : Knot) (p p' : ℝ) : Prop where
  lt : p < p'
  le : p' < p + 1
  pos : ∀ t ∈ Ioo p p', 0 < σ * M.curve t 0
  nonpos : ∀ t ∈ Icc p' (p + 1), σ * M.curve t 0 ≤ 0
  image : range J.curve ∩ {q | 0 < σ * q 0} = range M.curve ∩ {q | 0 < σ * q 0}
  dir : ∀ s t, J.curve s = M.curve t → 0 < σ * M.curve t 0 →
    ∃ c : ℝ, 0 < c ∧ deriv M.curve t = c • deriv J.curve s
  flat : ∀ s, σ * J.curve s 0 ≤ 0 → J.curve s 2 = 0

/-- Two parameters of one point differ by an integer. -/
lemma exists_int_of_curve_eq (K : Knot) {s t : ℝ} (h : K.curve s = K.curve t) :
    ∃ k : ℤ, t = s + k := by
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1
    ((QuotientAddGroup.eq).1 (K.coe_eq_of_curve_eq h))
  simp only [zsmul_eq_mul, mul_one] at hk
  exact ⟨k, by linarith⟩

/-- Two parameters of one point within one turn are equal. -/
lemma eq_of_curve_eq (K : Knot) {s t s₀ : ℝ} (hs : s ∈ Ioo s₀ (s₀ + 1))
    (ht : t ∈ Ioo s₀ (s₀ + 1)) (h : K.curve s = K.curve t) : s = t := by
  obtain ⟨k, hk⟩ := K.exists_int_of_curve_eq h
  have h1 : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [ht.2, hs.1]
  have h2 : ((-1 : ℤ) : ℝ) < k := by push_cast; linarith [ht.1, hs.2]
  obtain rfl : k = 0 := by rw [Int.cast_lt] at h1 h2; omega
  simpa using hk.symm

lemma deriv_shadow_eq (K : Knot) (i : Fin K.1.numComponents) (t : ℝ) :
    deriv (K.1.shadow i) t = (deriv K.curve t 0, deriv K.curve t 1) := by
  rw [Link.deriv_shadow, curve_apply]

namespace IsSidePart

variable {σ p p' : ℝ} {J M : Knot}

lemma mem_range (h : IsSidePart σ J M p p') {t : ℝ} (ht : t ∈ Ioo p p') :
    M.curve t ∈ range J.curve :=
  ((Set.ext_iff.1 h.image _).2 ⟨mem_range_self t, h.pos t ht⟩).1

lemma exists_param_of_pos (h : IsSidePart σ J M p p') {u : ℝ} (hu : 0 < σ * M.curve u 0) :
    ∃ t ∈ Ioo p p', M.curve t = M.curve u := by
  obtain ⟨t, ht, he⟩ := M.periodic_curve.exists_mem_Ico one_pos u p
  rw [he] at hu
  refine ⟨t, ⟨lt_of_le_of_ne ht.1 fun e => ?_, lt_of_not_ge fun e => ?_⟩, he.symm⟩
  · have := h.nonpos (p + 1) ⟨h.le.le, le_rfl⟩
    rw [M.periodic_curve p, e] at this
    linarith
  · linarith [h.nonpos t ⟨e, ht.2.le⟩]

lemma exists_left (h : IsSidePart σ J M p p') :
    ∃ s, J.curve s = M.curve p ∧ σ * J.curve s 0 ≤ 0 ∧ M.curve p 2 = 0 := by
  obtain ⟨s, hs⟩ : M.curve p ∈ range J.curve :=
    ((Function.Periodic.compact_of_continuous J.periodic_curve one_ne_zero
      J.contDiff_curve.continuous).isClosed).mem_of_tendsto
      ((M.contDiff_curve.continuous.continuousAt (x := p)).mono_left
        (nhdsWithin_le_nhds (s := Ioi p)))
      (Filter.Eventually.mono (Ioo_mem_nhdsGT h.lt : ∀ᶠ t in 𝓝[>] p, t ∈ Ioo p p')
        fun t ht => h.mem_range ht)
  have hn : σ * J.curve s 0 ≤ 0 := by
    have := h.nonpos (p + 1) ⟨h.le.le, le_rfl⟩
    rwa [M.periodic_curve p, ← hs] at this
  exact ⟨s, hs, hn, by rw [← hs]; exact h.flat s hn⟩

/-- The part of `M` on the side is run through by `J` in the same order. -/
lemma exists_strictMonoOn (h : IsSidePart σ J M p p') :
    ∃ (s₀ : ℝ) (φ : ℝ → ℝ), σ * J.curve s₀ 0 ≤ 0 ∧ StrictMonoOn φ (Ioo p p') ∧
      (∀ t ∈ Ioo p p', φ t ∈ Ioo s₀ (s₀ + 1) ∧ J.curve (φ t) = M.curve t) ∧
      ∀ r ∈ Ioo s₀ (s₀ + 1), 0 < σ * J.curve r 0 → ∃ t ∈ Ioo p p', φ t = r := by
  classical
  obtain ⟨s₀, -, hs₀, -⟩ := h.exists_left
  let φ : ℝ → ℝ := fun t =>
    if ht : M.curve t ∈ range J.curve then toIcoMod one_pos s₀ ht.choose else 0
  have hφ : ∀ t ∈ Ioo p p', φ t ∈ Ioo s₀ (s₀ + 1) ∧ J.curve (φ t) = M.curve t := fun t ht => by
    have hm := h.mem_range ht
    have he : J.curve (φ t) = M.curve t := by
      simp only [φ, dif_pos hm, toIcoMod, J.periodic_curve.sub_zsmul_eq]
      exact hm.choose_spec
    have hI : φ t ∈ Ico s₀ (s₀ + 1) := by
      simp only [φ, dif_pos hm]
      exact toIcoMod_mem_Ico one_pos s₀ _
    refine ⟨⟨lt_of_le_of_ne hI.1 fun e => ?_, hI.2⟩, he⟩
    have := h.pos t ht
    rw [← he, ← e] at this
    linarith
  have hI : ∀ t ∈ Ioo p p', t ∈ Ioo p (p + 1) := fun t ht => ⟨ht.1, ht.2.trans h.le⟩
  have hinj : InjOn φ (Ioo p p') := fun t ht t' ht' e =>
    M.eq_of_curve_eq (hI t ht) (hI t' ht') (by rw [← (hφ t ht).2, ← (hφ t' ht').2, e])
  have hcont : ContinuousOn φ (Ioo p p') := fun t ht => by
    refine ContinuousAt.continuousWithinAt (tendsto_def.2 fun W hW => ?_)
    filter_upwards [eventually_lift (hφ t ht).2 (fun u hu => h.mem_range (t := u) hu)
      (inter_mem hW (Ioo_mem_nhds (hφ t ht).1.1 (hφ t ht).1.2)),
      Ioo_mem_nhds ht.1 ht.2] with u hl hu
    obtain ⟨r, ⟨hrW, hr⟩, he⟩ := hl hu
    show φ u ∈ W
    rwa [J.eq_of_curve_eq (hφ u hu).1 hr ((hφ u hu).2.trans he.symm)]
  have hmono : StrictMonoOn φ (Ioo p p') := by
    refine (ContinuousOn.strictMonoOn_of_injOn_Ioo h.lt hcont hinj).resolve_right fun hanti => ?_
    obtain ⟨t, ht⟩ := exists_between h.lt
    obtain ⟨c, hc, hd⟩ := h.dir _ t (hφ t ht).2 (h.pos t ht)
    obtain ⟨u, ⟨⟨r, hr, he⟩, hu⟩, hlt⟩ := ((((eventually_lift_side (hφ t ht).2
      (fun u hu => h.mem_range (t := u) hu) (Ioo_mem_nhds ht.1 ht.2) hc hd
      (W := Ioo (φ t) (s₀ + 1))).2 (Ioo_mem_nhdsGT (hφ t ht).1.2)).and
      (nhdsWithin_le_nhds (Ioo_mem_nhds ht.1 ht.2))).and self_mem_nhdsWithin).exists
    have := J.eq_of_curve_eq (hφ u hu).1 ⟨(hφ t ht).1.1.trans hr.1, hr.2⟩
      ((hφ u hu).2.trans he.symm)
    exact lt_asymm (this ▸ hr.1) (hanti ht hu hlt)
  refine ⟨s₀, φ, hs₀, hmono, hφ, fun r hr hpos => ?_⟩
  obtain ⟨⟨u, hu⟩, -⟩ := (Set.ext_iff.1 h.image _).1 ⟨mem_range_self r, hpos⟩
  obtain ⟨t, ht, he⟩ := h.exists_param_of_pos (u := u) (by rw [hu]; exact hpos)
  exact ⟨t, ht, J.eq_of_curve_eq (hφ t ht).1 hr ((hφ t ht).2.trans (he.trans hu))⟩

/-- The crossings of the summand, placed on the knot. -/
structure IsPlacement (σ p p' : ℝ) (M : Knot) (D : LinkDiagram)
    (w : Fin D.numCrossings × Bool → ℝ) : Prop where
  mem : ∀ x, w x ∈ Ioo p p'
  order : D.FollowsOrder fun x => (((), w x) : Unit × ℝ)
  meets : ∀ c, (M.curve (w (c, true)) 0, M.curve (w (c, true)) 1) =
    (M.curve (w (c, false)) 0, M.curve (w (c, false)) 1)
  higher : ∀ c, M.curve (w (c, false)) 2 < M.curve (w (c, true)) 2
  positive : ∀ c, D.isPositive c = true ↔ 0 < Link.planeCross
    (deriv M.curve (w (c, true)) 0, deriv M.curve (w (c, true)) 1)
    (deriv M.curve (w (c, false)) 0, deriv M.curve (w (c, false)) 1)
  complete : ∀ u u', 0 < σ * M.curve u 0 →
    (M.curve u 0, M.curve u 1) = (M.curve u' 0, M.curve u' 1) →
    M.curve u' 2 < M.curve u 2 →
    ∃ c, M.curve (w (c, true)) = M.curve u ∧ M.curve (w (c, false)) = M.curve u'

/-- Every diagram of the summand is placed on the side of the knot. -/
lemma exists_isPlacement (h : IsSidePart σ J M p p') {D : LinkDiagram}
    (hD : D.IsProjectionOf J.1) : ∃ w, IsPlacement σ p p' M D w := by
  obtain ⟨s₀, φ, hs₀, hmono, hφ, hsurj⟩ := h.exists_strictMonoOn
  obtain ⟨v, hlist, hv, -, hsign⟩ := hD.exists_crossingList
  have hmeet : ∀ c, (J.curve (v (c, true)).2 0, J.curve (v (c, true)).2 1) =
      (J.curve (v (c, false)).2 0, J.curve (v (c, false)).2 1) := fun c => by
    simpa [shadow_eq] using hlist.shadow_eq c
  have hhigh : ∀ c, J.curve (v (c, false)).2 2 < J.curve (v (c, true)).2 2 := fun c => by
    simpa [curve_apply] using hlist.height_lt c
  have hpos : ∀ x, 0 < σ * J.curve (v x).2 0 := by
    intro x
    have hx0 : J.curve (v (x.1, true)).2 0 = J.curve (v (x.1, false)).2 0 :=
      congrArg Prod.fst (hmeet x.1)
    obtain ⟨c, b⟩ := x
    by_contra hn
    push Not at hn
    have ht : σ * J.curve (v (c, true)).2 0 ≤ 0 := by cases b <;> simpa [hx0] using hn
    have := hhigh c
    rw [h.flat _ ht, h.flat _ (hx0 ▸ ht)] at this
    exact lt_irrefl _ this
  have hper : ∀ r : ℝ, J.curve (toIcoMod one_pos s₀ r) = J.curve r := fun r => by
    rw [toIcoMod, J.periodic_curve.sub_zsmul_eq]
  let r : Fin D.numCrossings × Bool → ℝ := fun x => toIcoMod one_pos s₀ (v x).2
  have hr : ∀ x, r x ∈ Ioo s₀ (s₀ + 1) := fun x => by
    obtain ⟨h1, h2⟩ := toIcoMod_mem_Ico one_pos s₀ (v x).2
    refine ⟨lt_of_le_of_ne h1 fun e => ?_, h2⟩
    have hx : 0 < σ * J.curve (toIcoMod one_pos s₀ (v x).2) 0 := by rw [hper]; exact hpos x
    rw [← show s₀ = toIcoMod one_pos s₀ (v x).2 from e] at hx
    linarith
  choose w hw hwr using fun x => hsurj (r x) (hr x) (by rw [hper]; exact hpos x)
  have hMJ : ∀ x, J.curve (v x).2 = M.curve (w x) := fun x => by
    rw [← hper, ← (hφ _ (hw x)).2, hwr]
  have hordr : D.FollowsOrder fun x => ((v x).1, r x) := by
    have hk : ∀ t : ℝ, ∃ k : ℤ, toIcoMod one_pos s₀ t = t + k := fun t =>
      ⟨-toIcoDiv one_pos s₀ t, by simp [toIcoMod, sub_eq_add_neg]⟩
    refine ⟨fun x y h1 ⟨k, hk'⟩ => hv.1 x y h1 ?_, fun x => ?_⟩
    · obtain ⟨k₁, e₁⟩ := hk (v x).2
      obtain ⟨k₂, e₂⟩ := hk (v y).2
      exact ⟨k + k₂ - k₁, by simp only [r] at hk'; push_cast; linarith⟩
    · obtain ⟨y, he, h1, hy⟩ := hv.2 x
      refine ⟨y, he, h1, fun z hz => ?_⟩
      obtain ⟨k₁, e₁⟩ := hk (v x).2
      obtain ⟨k₂, e₂⟩ := hk (v y).2
      obtain ⟨k₃, e₃⟩ := hk (v z).2
      simp only [r, e₁, e₂, e₃, circleGap_add_int_left, circleGap_add_int_right]
      exact hy z hz
  refine ⟨w, hw, hordr.of_lt_iff (q := p) hr (fun z => ⟨(hw z).1, (hw z).2.trans h.le⟩) fun x y => ?_,
    fun c => ?_, fun c => ?_, fun c => ?_, fun u u' hu hsh hz => ?_⟩
  · show r x < r y ↔ _
    rw [← hwr x, ← hwr y, hmono.lt_iff_lt (hw x) (hw y)]
  · rw [← hMJ, ← hMJ]; exact hmeet c
  · rw [← hMJ, ← hMJ]; exact hhigh c
  · obtain ⟨a, ha, hd⟩ := h.dir _ _ (hMJ (c, true)) (hMJ (c, true) ▸ hpos _)
    obtain ⟨a', ha', hd'⟩ := h.dir _ _ (hMJ (c, false)) (hMJ (c, false) ▸ hpos _)
    rw [hsign]
    simp only [deriv_shadow_eq, Link.planeCross]
    rw [hd, hd']
    simp only [PiLp.smul_apply, smul_eq_mul]
    rw [show ∀ x y m n : ℝ, a * x * (a' * y) - a * m * (a' * n) = a * a' * (x * y - m * n) from
      fun x y m n => by ring, mul_pos_iff_of_pos_left (mul_pos ha ha')]
  · have hu' : 0 < σ * M.curve u' 0 := by
      rw [← show M.curve u 0 = M.curve u' 0 from congrArg Prod.fst hsh]; exact hu
    obtain ⟨⟨s, hs⟩, -⟩ := (Set.ext_iff.1 h.image _).2 ⟨mem_range_self u, hu⟩
    obtain ⟨⟨s', hs'⟩, -⟩ := (Set.ext_iff.1 h.image _).2 ⟨mem_range_self u', hu'⟩
    obtain ⟨i, -⟩ : ∃ i : Fin J.1.numComponents, True :=
      ⟨⟨0, by rw [show J.1.numComponents = 1 from J.2]; exact one_pos⟩, trivial⟩
    obtain ⟨c, hc, hc'⟩ := hlist.exists_of_meet (i, s) (i, s')
      (by rw [shadow_eq, shadow_eq, hs, hs']; exact hsh)
      (by simp only [curve_apply]; rw [hs, hs']; exact hz)
    refine ⟨c, ?_, ?_⟩
    · have := J.1.curve_eq_of_sameParam hc
      simp only [curve_apply] at this
      rw [← hMJ, ← this, hs]
    · have := J.1.curve_eq_of_sameParam hc'
      simp only [curve_apply] at this
      rw [← hMJ, ← this, hs']

/-- A small shear keeps the side part. -/
lemma shear (h : IsSidePart σ J M p p') {v : ℝ × ℝ}
    (hs : ∀ u, 0 < σ * shearBy v (M.curve u) 0 ↔ 0 < σ * M.curve u 0) :
    IsSidePart σ (shearKnot J v) (shearKnot M v) p p' := by
  have hinj : Function.Injective (shearBy v) := fun x y e => by
    simpa [shearBy_shearBy, shearBy_zero] using congrArg (shearBy (-v)) e
  have hsJ : ∀ s, 0 < σ * shearBy v (J.curve s) 0 ↔ 0 < σ * J.curve s 0 := fun s => by
    by_cases hpos : 0 < σ * J.curve s 0
    · obtain ⟨⟨u, hu⟩, -⟩ := (Set.ext_iff.1 h.image _).1 ⟨mem_range_self s, hpos⟩
      rw [← hu]
      exact hs u
    · simp [shearBy, h.flat s (not_lt.1 hpos)]
  refine ⟨h.lt, h.le, fun t ht => (hs t).2 (h.pos t ht),
    fun t ht => not_lt.1 fun hc => (h.nonpos t ht).not_gt ((hs t).1 hc), ?_,
    fun s t hst hpos => ?_, fun s hs' => ?_⟩
  · ext q
    constructor
    · rintro ⟨⟨s, rfl⟩, hq⟩
      obtain ⟨⟨u, hu⟩, -⟩ := (Set.ext_iff.1 h.image _).1 ⟨mem_range_self s, (hsJ s).1 hq⟩
      exact ⟨⟨u, congrArg (shearBy v) hu⟩, hq⟩
    · rintro ⟨⟨u, rfl⟩, hq⟩
      obtain ⟨⟨s, hs'⟩, -⟩ := (Set.ext_iff.1 h.image _).2 ⟨mem_range_self u, (hs u).1 hq⟩
      exact ⟨⟨s, congrArg (shearBy v) hs'⟩, hq⟩
  · obtain ⟨c, hc, hd⟩ := h.dir s t (hinj hst) ((hs t).1 hpos)
    refine ⟨c, hc, ?_⟩
    rw [shearKnot_curve, shearKnot_curve, deriv_shearBy_comp (M.contDiff_curve.differentiable
      (by simp) t), deriv_shearBy_comp (J.contDiff_curve.differentiable (by simp) s), hd]
    ext j; fin_cases j <;> simp [shearBy] <;> ring
  · rw [shearKnot_curve] at hs' ⊢
    simpa [shearBy] using h.flat s (not_lt.1 fun hc => hs'.not_gt ((hsJ s).2 hc))

end IsSidePart

section Splice

open IsSidePart LinkDiagram

variable {D D' : LinkDiagram} {p q q' : ℝ} {ι : Type*} [Subsingleton ι]
  {T : Fin D.numCrossings × Bool → ℝ} {w : Fin D'.numCrossings × Bool → ℝ}
  {f : Fin D'.numCrossings → Fin D.numCrossings}

/-- The edges of a part of the visits that are consecutive are edges of the whole. -/
lemma edge_map_of_ne_max {i : ι} (hD : D.FollowsOrder fun z => (i, T z))
    (hT : ∀ z, T z ∈ Ioo p (p + 1)) (hD' : D'.FollowsOrder fun z => (((), w z) : Unit × ℝ))
    (hsign : ∀ c, D.isPositive (f c) = D'.isPositive c)
    (hwT : ∀ z, T (f z.1, z.2) = w z) (hrange : ∀ z, w z ∈ Ioo q q')
    (hgap : ∀ z, T z ∈ Ioo q q' → ∃ z' : Fin D'.numCrossings × Bool, (f z'.1, z'.2) = z) {x m : Fin D'.numCrossings × Bool}
    (hm : ∀ z, w z ≤ w m) {y : Fin D'.numCrossings × Fin 4} (hy₁ : y ≠ (m.1, D'.outSlot m.1 m.2))
    (hy₂ : y ≠ D'.edge (m.1, D'.outSlot m.1 m.2))
    (hx : y = (x.1, D'.outSlot x.1 x.2) ∨ y = D'.edge (x.1, D'.outSlot x.1 x.2)) :
    D.edge (f y.1, y.2) = (f (D'.edge y).1, (D'.edge y).2) := by
  have hp' : ∀ z, w z ∈ Ioo p (p + 1) := fun z => hwT z ▸ hT _
  have hlt : w x < w m := lt_of_le_of_ne (hm x) fun e => by
    obtain rfl := hD'.1 x m rfl ⟨0, by simpa using e⟩
    exact hx.elim hy₁ hy₂
  classical
  obtain ⟨z, hz, hmin⟩ := (Finset.univ.filter fun z => w x < w z).exists_min_image w
    ⟨m, by simpa using hlt⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz hmin
  have e' : D'.edge (x.1, D'.outSlot x.1 x.2) = (z.1, D'.inSlot z.1 z.2) :=
    hD'.edge_of_lt hp' hz fun u hu => hmin u hu
  have e : D.edge (f x.1, D.outSlot (f x.1) x.2) = (f z.1, D.inSlot (f z.1) z.2) := by
    refine hD.edge_of_lt hT (x := (f x.1, x.2)) (y := (f z.1, z.2)) ?_ fun u hu => ?_
    · show T _ < T _
      rw [hwT, hwT]; exact hz
    · show T (f z.1, z.2) ≤ T u
      rw [hwT]
      replace hu : w x < T u := hwT x ▸ hu
      by_contra hc
      push Not at hc
      obtain ⟨u', rfl⟩ := hgap u ⟨(hrange x).1.trans hu, hc.trans (hrange z).2⟩
      rw [hwT] at hu hc
      exact hc.not_ge (hmin u' hu)
  have ho : ∀ c b, D.outSlot (f c) b = D'.outSlot c b ∧ D.inSlot (f c) b = D'.inSlot c b :=
    fun c b => by simp [outSlot, inSlot, hsign]
  rw [(ho _ _).1, (ho _ _).2] at e
  rcases hx with rfl | rfl
  · rw [e']; exact e
  · rw [D'.edge_edge, e']
    show D.edge (f z.1, _) = (f x.1, _)
    rw [← e, D.edge_edge]

omit [Subsingleton ι] in
/-- A code with the same visits as another in the same order is isomorphic to it. -/
lemma isIso_of_same_times {i : ι} (hD : D.FollowsOrder fun z => (i, T z))
    (hD' : D'.FollowsOrder fun z => (((), w z) : Unit × ℝ))
    (e : Fin D.numCrossings ≃ Fin D'.numCrossings)
    (hsign : ∀ c, D'.isPositive (e c) = D.isPositive c) (hwT : ∀ z, w (e z.1, z.2) = T z)
    (hc : D.numComponents = D'.numComponents) : D.IsIso D' := by
  refine isIso_of_keepsOrder (e := e) hD hD' hsign ⟨fun x y => by simp, ?_⟩ hc
  intro x y z _ _ h
  simpa [Prod.map, hwT] using h

variable {M₁ M₂ M : Knot} {p' : ℝ} {D₁ D₂ : LinkDiagram}

/-- The diagram of the knot is spliced from those of its two parts. -/
lemma isSplice_or_isIso (h₁ : IsSidePart (-1) M₁ M p p') (h₂ : IsSidePart 1 M₂ M p' (p + 1))
    (hD₁ : D₁.IsProjectionOf M₁.1) (hD₂ : D₂.IsProjectionOf M₂.1) (hD : D.IsProjectionOf M.1) :
    D.IsSplice D₁ D₂ ∨ (D₁.numCrossings = 0 ∧ D.IsIso D₂) ∨
      (D₂.numCrossings = 0 ∧ D.IsIso D₁) := by
  classical
  obtain ⟨w₁, hw₁⟩ := h₁.exists_isPlacement hD₁
  obtain ⟨w₂, hw₂⟩ := h₂.exists_isPlacement hD₂
  obtain ⟨i, -⟩ : ∃ i : Fin M.1.numComponents, True :=
    ⟨⟨0, by rw [show M.1.numComponents = 1 from M.2]; exact one_pos⟩, trivial⟩
  let W : (Fin D₁.numCrossings ⊕ Fin D₂.numCrossings) × Bool → ℝ := fun x =>
    Sum.elim (fun c => w₁ (c, x.2)) (fun c => w₂ (c, x.2)) x.1
  have hW : ∀ x, W x ∈ Ioo p (p + 1) := by
    rintro ⟨c | c, b⟩
    · exact ⟨(hw₁.mem (c, b)).1, (hw₁.mem (c, b)).2.trans h₁.le⟩
    · exact ⟨h₁.lt.trans (hw₂.mem (c, b)).1, (hw₂.mem (c, b)).2⟩
  have hWinj : ∀ x y, W x = W y → x = y := by
    rintro ⟨c | c, b⟩ ⟨d | d, b'⟩ h
    · cases hw₁.order.1 (c, b) (d, b') rfl ⟨0, by simpa [W] using h⟩; rfl
    · exact absurd h ((hw₁.mem (c, b)).2.trans (hw₂.mem (d, b')).1).ne
    · exact absurd h.symm ((hw₁.mem (d, b')).2.trans (hw₂.mem (c, b)).1).ne
    · cases hw₂.order.1 (c, b) (d, b') rfl ⟨0, by simpa [W] using h⟩; rfl
  -- the crossings of the parts are those of the knot
  have hQ : M.1.IsCrossingList fun x => (i, W x) := by
    refine ⟨?_, ?_, fun x y h => ?_, fun a b hsh hz => ?_⟩
    · rintro (c | c) <;> simp only [shadow_eq]
      exacts [hw₁.meets c, hw₂.meets c]
    · rintro (c | c) <;> simp only [curve_apply]
      exacts [hw₁.higher c, hw₂.higher c]
    · obtain ⟨-, k, hk⟩ := h
      refine hWinj x y (M.eq_of_curve_eq (hW x) (hW y) ?_)
      rw [show W y = W x + k from hk]
      simpa using (M.periodic_curve.int_mul k (W x)).symm
    · rw [shadow_eq, shadow_eq] at hsh
      simp only [curve_apply] at hz
      have hsame : ∀ {x : (Fin D₁.numCrossings ⊕ Fin D₂.numCrossings) × Bool}
          {a : Fin M.1.numComponents × ℝ}, M.curve (W x) = M.curve a.2 →
          SameParam (i, W x) a := fun {x a} h =>
        ⟨Subsingleton.elim _ _, M.exists_int_of_curve_eq h⟩
      rcases lt_trichotomy (M.curve a.2 0) 0 with h | h | h
      · obtain ⟨c, e, e'⟩ := hw₁.complete a.2 b.2 (by linarith) hsh hz
        exact ⟨.inl c, hsame e, hsame e'⟩
      · have hzero : ∀ u, M.curve u 0 = 0 → M.curve u 2 = 0 := fun u hu => by
          obtain ⟨t, ht, he⟩ := M.periodic_curve.exists_mem_Ico one_pos u p
          obtain ⟨-, -, -, hp0⟩ := h₁.exists_left
          obtain ⟨-, -, -, hp0'⟩ := h₂.exists_left
          rw [he] at hu ⊢
          rcases lt_trichotomy t p' with h' | h' | h'
          · rcases ht.1.eq_or_lt with h'' | h''
            · rw [← h'']; exact hp0
            · have := h₁.pos t ⟨h'', h'⟩; rw [hu] at this; linarith
          · rw [h']; exact hp0'
          · have := h₂.pos t ⟨h', ht.2⟩; rw [hu] at this; linarith
        rw [hzero a.2 h, hzero b.2 ((show M.curve a.2 0 = M.curve b.2 0 from congrArg Prod.fst hsh).symm.trans h)] at hz
        exact absurd hz (lt_irrefl _)
      · obtain ⟨c, e, e'⟩ := hw₂.complete a.2 b.2 (by linarith) hsh hz
        exact ⟨.inr c, hsame e, hsame e'⟩
  obtain ⟨e, hord, -, hsign⟩ := hD.exists_equiv hQ
  let T : Fin D.numCrossings × Bool → ℝ := fun z => W (e z.1, z.2)
  have hord' : D.FollowsOrder fun z => (i, T z) := hord
  have hT : ∀ z, T z ∈ Ioo p (p + 1) := fun z => hW _
  have hsign₁ : ∀ c, D.isPositive (e.symm (.inl c)) = D₁.isPositive c := fun c => by
    rw [Bool.eq_iff_iff, hsign, hw₁.positive]; simp [deriv_shadow_eq, W]
  have hsign₂ : ∀ c, D.isPositive (e.symm (.inr c)) = D₂.isPositive c := fun c => by
    rw [Bool.eq_iff_iff, hsign, hw₂.positive]; simp [deriv_shadow_eq, W]
  have hcomp : ∀ {E : LinkDiagram} {J : Knot}, E.IsProjectionOf J.1 →
      D.numComponents = E.numComponents := fun {E J} hE => by
    rw [hD.numComponents_eq, hE.numComponents_eq, show M.1.numComponents = 1 from M.2,
      show J.1.numComponents = 1 from J.2]
  by_cases he₁ : D₁.numCrossings = 0
  · refine Or.inr (Or.inl ⟨he₁, ?_⟩)
    have : IsEmpty (Fin D₁.numCrossings) := by rw [he₁]; infer_instance
    refine isIso_of_same_times hord' hw₂.order (e.trans (Equiv.emptySum _ _)) (fun c => ?_)
      (fun z => ?_) (hcomp hD₂)
    · obtain ⟨x, rfl⟩ := e.symm.surjective c
      rcases x with x | x
      · exact isEmptyElim x
      · simpa using (hsign₂ x).symm
    · rcases hc : e z.1 with x | x
      · exact isEmptyElim x
      · simp [T, W, hc]
  by_cases he₂ : D₂.numCrossings = 0
  · refine Or.inr (Or.inr ⟨he₂, ?_⟩)
    have : IsEmpty (Fin D₂.numCrossings) := by rw [he₂]; infer_instance
    refine isIso_of_same_times hord' hw₁.order (e.trans (Equiv.sumEmpty _ _)) (fun c => ?_)
      (fun z => ?_) (hcomp hD₁)
    · obtain ⟨x, rfl⟩ := e.symm.surjective c
      rcases x with x | x
      · simpa using (hsign₁ x).symm
      · exact isEmptyElim x
    · rcases hc : e z.1 with x | x
      · simp [T, W, hc]
      · exact isEmptyElim x
  have : Nonempty (Fin D₁.numCrossings) := Fin.pos_iff_nonempty.1 (Nat.pos_of_ne_zero he₁)
  have : Nonempty (Fin D₂.numCrossings) := Fin.pos_iff_nonempty.1 (Nat.pos_of_ne_zero he₂)
  obtain ⟨m₁, hm₁⟩ := Finite.exists_max w₁
  obtain ⟨n₁, hn₁⟩ := Finite.exists_min w₁
  obtain ⟨m₂, hm₂⟩ := Finite.exists_max w₂
  obtain ⟨n₂, hn₂⟩ := Finite.exists_min w₂
  have hp₁ : ∀ z, w₁ z ∈ Ioo p (p + 1) := fun z => hW (.inl z.1, z.2)
  have hp₂ : ∀ z, w₂ z ∈ Ioo p (p + 1) := fun z => hW (.inr z.1, z.2)
  have E₁ : D₁.edge (m₁.1, D₁.outSlot m₁.1 m₁.2) = (n₁.1, D₁.inSlot n₁.1 n₁.2) :=
    hw₁.order.edge_of_max hp₁ hm₁ hn₁
  have E₂ : D₂.edge (m₂.1, D₂.outSlot m₂.1 m₂.2) = (n₂.1, D₂.inSlot n₂.1 n₂.2) :=
    hw₂.order.edge_of_max hp₂ hm₂ hn₂
  have ho₁ : ∀ c b, D.outSlot (e.symm (.inl c)) b = D₁.outSlot c b ∧
      D.inSlot (e.symm (.inl c)) b = D₁.inSlot c b :=
    fun c b => by simp [outSlot, inSlot, hsign₁]
  have ho₂ : ∀ c b, D.outSlot (e.symm (.inr c)) b = D₂.outSlot c b ∧
      D.inSlot (e.symm (.inr c)) b = D₂.inSlot c b :=
    fun c b => by simp [outSlot, inSlot, hsign₂]
  have hT₁ : ∀ z : Fin D₁.numCrossings × Bool, T (e.symm (.inl z.1), z.2) = w₁ z := fun z => by
    simp [T, W]
  have hT₂ : ∀ z : Fin D₂.numCrossings × Bool, T (e.symm (.inr z.1), z.2) = w₂ z := fun z => by
    simp [T, W]
  have hcases : ∀ z, (∃ z' : Fin D₁.numCrossings × Bool, z = (e.symm (.inl z'.1), z'.2)) ∨
      ∃ z' : Fin D₂.numCrossings × Bool, z = (e.symm (.inr z'.1), z'.2) := by
    rintro ⟨c, b⟩
    obtain ⟨x | x, rfl⟩ := e.symm.surjective c
    exacts [Or.inl ⟨(x, b), rfl⟩, Or.inr ⟨(x, b), rfl⟩]
  refine Or.inl ⟨e.symm, (m₁.1, D₁.outSlot m₁.1 m₁.2), (m₂.1, D₂.outSlot m₂.1 m₂.2), hsign₁,
    hsign₂, ?_, ?_, fun x hx₁ hx₂ => ?_, fun x hx₁ hx₂ => ?_⟩
  · rw [E₂]
    have := hord'.edge_of_lt hT (x := (e.symm (.inl m₁.1), m₁.2)) (y := (e.symm (.inr n₂.1), n₂.2))
      (by show T _ < T _; rw [hT₁, hT₂]; exact (hw₁.mem m₁).2.trans (hw₂.mem n₂).1)
      fun z hz => by
        show T _ ≤ T z
        replace hz : w₁ m₁ < T z := hT₁ m₁ ▸ hz
        rcases hcases z with ⟨z', rfl⟩ | ⟨z', rfl⟩
        · rw [hT₁] at hz; exact absurd hz (hm₁ z').not_gt
        · rw [hT₂, hT₂]; exact hn₂ z'
    rwa [(ho₁ _ _).1, (ho₂ _ _).2] at this
  · rw [E₁]
    have := hord'.edge_of_max hT (x := (e.symm (.inr m₂.1), m₂.2)) (y := (e.symm (.inl n₁.1), n₁.2))
      (fun z => by
        show T z ≤ T _
        rcases hcases z with ⟨z', rfl⟩ | ⟨z', rfl⟩
        · rw [hT₁, hT₂]; exact ((hw₁.mem z').2.trans (hw₂.mem m₂).1).le
        · rw [hT₂, hT₂]; exact hm₂ z')
      fun z => by
        show T _ ≤ T z
        rcases hcases z with ⟨z', rfl⟩ | ⟨z', rfl⟩
        · rw [hT₁, hT₁]; exact hn₁ z'
        · rw [hT₁, hT₂]; exact ((hw₁.mem n₁).2.trans (hw₂.mem z').1).le
    rwa [(ho₂ _ _).1, (ho₁ _ _).2] at this
  · obtain ⟨z, hz⟩ := exists_outgoing x
    refine edge_map_of_ne_max (f := fun c => e.symm (.inl c)) hord' hT hw₁.order hsign₁ hT₁
      hw₁.mem (fun u hu => ?_) hm₁ hx₁ hx₂ hz
    rcases hcases u with ⟨u', rfl⟩ | ⟨u', rfl⟩
    · exact ⟨u', rfl⟩
    · rw [hT₂] at hu; exact absurd hu.2 (hw₂.mem u').1.not_gt
  · obtain ⟨z, hz⟩ := exists_outgoing x
    refine edge_map_of_ne_max (f := fun c => e.symm (.inr c)) hord' hT hw₂.order hsign₂ hT₂
      hw₂.mem (fun u hu => ?_) hm₂ hx₁ hx₂ hz
    rcases hcases u with ⟨u', rfl⟩ | ⟨u', rfl⟩
    · rw [hT₁] at hu; exact absurd hu.1 (hw₁.mem u').2.not_gt
    · exact ⟨u', rfl⟩

end Splice

/-- The two parts of a knot cut along a plane. -/
lemma exists_isSidePart {M₁ M₂ M : Knot} (h : Link.IsPlaneSum M₁.1 M₂.1 M.1) :
    ∃ p p', IsSidePart (-1) M₁ M p p' ∧ IsSidePart 1 M₂ M p' (p + 1) := by
  obtain ⟨hn, -, hl, hr⟩ := isPlaneSum_iff.1 h
  obtain ⟨hi₁, hd₁, hz₁, s₁, hs₁⟩ := isPlanarClosure_iff.1 hl
  obtain ⟨hi₂, hd₂, hz₂, s₂, hs₂⟩ := isPlanarClosure_iff.1 hr
  set f : ℝ → ℝ := fun t => M.curve t 0
  have hc : Continuous f := (contDiff_euclidean.1 M.contDiff_curve 0).continuous
  have hper : Function.Periodic f 1 := fun t => congrArg (fun q => q 0) (M.periodic_curve t)
  obtain ⟨a, b, hab, hset⟩ : ∃ a b, a < b ∧ {s ∈ Ico (0 : ℝ) 1 | M.curve s 0 = 0} = {a, b} := by
    obtain ⟨a, b, hne, h⟩ := ncard_eq_two.1 hn
    rcases lt_or_gt_of_ne hne with h' | h'
    · exact ⟨a, b, h', h⟩
    · exact ⟨b, a, h', h.trans (pair_comm a b)⟩
  have ha : a ∈ {s ∈ Ico (0 : ℝ) 1 | M.curve s 0 = 0} := hset ▸ by simp
  have hb : b ∈ {s ∈ Ico (0 : ℝ) 1 | M.curve s 0 = 0} := hset ▸ by simp
  have hb1 : b < a + 1 := by linarith [hb.1.2, ha.1.1]
  have hzero : ∀ t ∈ Ioo a (a + 1), f t = 0 → t = b := by
    intro t ht h0
    rcases lt_or_ge t 1 with h1 | h1
    · have : t ∈ ({a, b} : Set ℝ) := hset ▸ ⟨⟨ha.1.1.trans ht.1.le, h1⟩, h0⟩
      simp only [mem_insert_iff, mem_singleton_iff] at this
      exact this.resolve_left ht.1.ne'
    · have : t - 1 ∈ ({a, b} : Set ℝ) := hset ▸
        ⟨⟨by linarith, by linarith [ht.2, ha.1.2]⟩, by rw [M.periodic_curve.sub_eq]; exact h0⟩
      simp only [mem_insert_iff, mem_singleton_iff] at this
      rcases this with h | h <;> linarith [ht.2]
  have hconst : ∀ p q, Ioo p q ⊆ Ioo a (a + 1) → b ∉ Ioo p q →
      (∀ t ∈ Ioo p q, f t < 0) ∨ ∀ t ∈ Ioo p q, 0 < f t := by
    intro p q hsub hbn
    by_contra hno
    push Not at hno
    obtain ⟨⟨u, hu, hfu⟩, v, hv, hfv⟩ := hno
    obtain ⟨w, hw, hw0⟩ := intermediate_value_uIcc (a := v) (b := u) hc.continuousOn
      (mem_uIcc_of_le hfv hfu)
    have hwI : w ∈ Ioo p q :=
      ⟨lt_of_lt_of_le (lt_min hv.1 hu.1) hw.1, lt_of_le_of_lt hw.2 (max_lt hv.2 hu.2)⟩
    exact hbn (hzero w (hsub hwI) hw0 ▸ hwI)
  -- the points of either side are among the parameters between the crossings
  have hside : ∀ {σ : ℝ} {J : Knot} {s : ℝ}, range J.curve ∩ {q | 0 < σ * q 0} =
      range M.curve ∩ {q | 0 < σ * q 0} → 0 < σ * J.curve s 0 →
      ∃ t ∈ Ioo a b ∪ Ioo b (a + 1), 0 < σ * f t := by
    intro σ J s hi hs
    obtain ⟨⟨u, hu⟩, -⟩ := (Set.ext_iff.1 hi _).1 ⟨mem_range_self s, hs⟩
    obtain ⟨t, ht, he⟩ := M.periodic_curve.exists_mem_Ico one_pos u a
    have hf : f t = J.curve s 0 := by show M.curve t 0 = _; rw [← he, hu]
    refine ⟨t, ?_, hf ▸ hs⟩
    have h0 : f t ≠ 0 := fun h0 => by rw [← hf, h0, mul_zero] at hs; exact lt_irrefl _ hs
    rcases lt_trichotomy t b with h | h | h
    · exact Or.inl ⟨lt_of_le_of_ne ht.1 fun e => h0 (e ▸ ha.2), h⟩
    · exact absurd (h ▸ hb.2) h0
    · exact Or.inr ⟨h, ht.2⟩
  obtain ⟨p, p', hp, hp', hp0, hp'0, hneg, hpos⟩ : ∃ p p', p < p' ∧ p' < p + 1 ∧ f p = 0 ∧
      f p' = 0 ∧ (∀ t ∈ Ioo p p', f t < 0) ∧ ∀ t ∈ Ioo p' (p + 1), 0 < f t := by
    rcases hconst a b (Ioo_subset_Ioo_right hb1.le) (fun h => lt_irrefl _ h.2) with h₁ | h₁ <;>
      rcases hconst b (a + 1) (Ioo_subset_Ioo_left hab.le) (fun h => lt_irrefl _ h.1) with h₂ | h₂
    · obtain ⟨t, ht, h⟩ := hside hi₂ hs₂
      rcases ht with ht | ht
      exacts [absurd h (by linarith [h₁ t ht]), absurd h (by linarith [h₂ t ht])]
    · exact ⟨a, b, hab, hb1, ha.2, hb.2, h₁, h₂⟩
    · refine ⟨b, a + 1, hb1, by linarith, hb.2, (hper a).trans ha.2, h₂, fun t ht => ?_⟩
      have := h₁ (t - 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rwa [hper.sub_eq] at this
    · obtain ⟨t, ht, h⟩ := hside hi₁ hs₁
      rcases ht with ht | ht
      exacts [absurd h (by linarith [h₁ t ht]), absurd h (by linarith [h₂ t ht])]
  refine ⟨p, p', ⟨hp, hp', fun t ht => by linarith [hneg t ht], fun t ht => ?_, hi₁, hd₁, hz₁⟩,
    ⟨hp', by linarith, fun t ht => by linarith [hpos t ht], fun t ht => ?_, hi₂, hd₂, hz₂⟩⟩
  · show (-1 : ℝ) * f t ≤ 0
    rcases ht.1.eq_or_lt with h | h
    · rw [← h, hp'0, mul_zero]
    rcases ht.2.eq_or_lt with h' | h'
    · rw [h', hper, hp0, mul_zero]
    · linarith [hpos t ⟨h, h'⟩]
  · show (1 : ℝ) * f t ≤ 0
    rcases ht.1.eq_or_lt with h | h
    · rw [← h, hper, hp0, mul_zero]
    rcases ht.2.eq_or_lt with h' | h'
    · rw [h', hper, hp'0, mul_zero]
    · have := hneg (t - 1) ⟨by linarith, by linarith⟩
      rw [hper.sub_eq] at this
      linarith

/-- A connected sum of knots and its summands have diagrams of which the first is spliced from
the other two; if one of these has no crossing, the first is the other one. -/
theorem exists_diagrams_of_isConnectedSum {K₁ K₂ K : Knot} (h : IsConnectedSum K₁ K₂ K) :
    ∃ D D₁ D₂ : LinkDiagram, D₁.Represents K₁.1 ∧ D₂.Represents K₂.1 ∧ D.Represents K.1 ∧
      (D.IsSplice D₁ D₂ ∨ (D₁.numCrossings = 0 ∧ D.IsIso D₂) ∨
        (D₂.numCrossings = 0 ∧ D.IsIso D₁)) := by
  obtain ⟨L₁, L₂, L, hi₁, hi₂, hi, hs⟩ := h
  have key : ∀ {J : Knot} {J' : Link}, J.1.IsIsotopic J' → J'.IsKnot := by
    rintro J J' ⟨e, -⟩
    have := Fintype.card_congr e
    simp only [Fintype.card_fin] at this
    exact this.symm.trans J.2
  obtain ⟨p, p', h₁, h₂⟩ := exists_isSidePart
    (M₁ := ⟨L₁, key hi₁⟩) (M₂ := ⟨L₂, key hi₂⟩) (M := ⟨L, key hi⟩) hs
  set M : Knot := ⟨L, key hi⟩
  obtain ⟨-, ht, -, -⟩ := isPlaneSum_iff.1
    (show Link.IsPlaneSum (⟨L₁, key hi₁⟩ : Knot).1 (⟨L₂, key hi₂⟩ : Knot).1 M.1 from hs)
  have hflat : ∀ u, M.curve u 0 = 0 → M.curve u 2 = 0 := fun u hu => by
    obtain ⟨t, htI, he⟩ := M.periodic_curve.exists_mem_Ico one_pos u p
    obtain ⟨-, -, -, hp0⟩ := h₁.exists_left
    obtain ⟨-, -, -, hp0'⟩ := h₂.exists_left
    rw [he] at hu ⊢
    rcases lt_trichotomy t p' with h' | h' | h'
    · rcases htI.1.eq_or_lt with h'' | h''
      · rw [← h'']; exact hp0
      · have := h₁.pos t ⟨h'', h'⟩; rw [hu] at this; linarith
    · rw [h']; exact hp0'
    · have := h₂.pos t ⟨h', htI.2⟩; rw [hu] at this; linarith
  obtain ⟨C, hC0, hC⟩ := exists_abs_height_le M ht hflat
  set U : Set (ℝ × ℝ) := {v | |v.1| * (C + 1) < 1}
  have hU : IsOpen U := isOpen_lt (by fun_prop) continuous_const
  obtain ⟨v, hv, hg₁, hg₂, hg⟩ : ∃ v ∈ U, (shearLink L₁ v).IsGeneric ∧
      (shearLink L₂ v).IsGeneric ∧ (shearLink L v).IsGeneric := by
    by_contra hno
    simp only [not_exists, not_and] at hno
    refine (hU.measure_pos MeasureTheory.volume ⟨0, by simp [U]⟩).ne'
      (MeasureTheory.measure_mono_null (fun v hv => ?_) (MeasureTheory.measure_union_null
        (MeasureTheory.measure_union_null (volume_not_isGeneric_shearLink L₁)
          (volume_not_isGeneric_shearLink L₂)) (volume_not_isGeneric_shearLink L)))
    by_cases e₁ : (shearLink L₁ v).IsGeneric
    · by_cases e₂ : (shearLink L₂ v).IsGeneric
      · exact Or.inr (hno v hv e₁ e₂)
      · exact Or.inl (Or.inr e₂)
    · exact Or.inl (Or.inl e₁)
  replace hv : |v.1| * (C + 1) < 1 := hv
  have hsign : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∀ u,
      (0 < σ * shearBy v (M.curve u) 0 ↔ 0 < σ * M.curve u 0) := fun σ hσ u => by
    rcases eq_or_ne (M.curve u 0) 0 with h0 | h0
    · simp [shearBy, h0, hflat u h0]
    have hlt : |v.1 * M.curve u 2| < |M.curve u 0| := by
      rw [abs_mul]
      nlinarith [hC u, abs_pos.2 h0, abs_nonneg v.1, abs_nonneg (M.curve u 2)]
    have := abs_lt.1 hlt
    simp [shearBy]
    rcases hσ with rfl | rfl <;> rcases lt_or_gt_of_ne h0 with h' | h' <;>
      [rw [abs_of_neg h'] at this; rw [abs_of_pos h'] at this; rw [abs_of_neg h'] at this;
        rw [abs_of_pos h'] at this] <;>
      constructor <;> intro <;> linarith [this.1, this.2]
  obtain ⟨D₁, hD₁⟩ := hg₁.exists_isProjectionOf
  obtain ⟨D₂, hD₂⟩ := hg₂.exists_isProjectionOf
  obtain ⟨D, hD⟩ := hg.exists_isProjectionOf
  exact ⟨D, D₁, D₂, ⟨_, hi₁.trans (isIsotopic_shearLink L₁ v), hD₁⟩,
    ⟨_, hi₂.trans (isIsotopic_shearLink L₂ v), hD₂⟩, ⟨_, hi.trans (isIsotopic_shearLink L v), hD⟩,
    isSplice_or_isIso (h₁.shear (hsign _ (Or.inr rfl))) (h₂.shear (hsign _ (Or.inl rfl)))
      hD₁ hD₂ hD⟩

end Knot

end Canon

end
