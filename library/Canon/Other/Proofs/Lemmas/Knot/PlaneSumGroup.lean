import Canon.Other.Proofs.Knot.Framed.Blackboard
import Canon.Other.Proofs.Lemmas.Knot.GenericProjection
import Canon.Other.Proofs.Lemmas.Knot.PlaneSum
import Canon.Other.Proofs.Lemmas.Knot.PlaneSum.Shear
import Canon.Other.Proofs.Lemmas.Knot.ProjectionCode
import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.KnotGroup
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The group of a summand

If the group of a connected sum is commutative then so is the group of a summand. After a small
shear the knot cut along a plane and its summand are both in general position. Their diagrams
agree on one side and the summand has no crossing on the other, so that the Wirtinger labelling
of the summand extends to the sum with one value on the other side.

## Main results

* `Canon.Knot.commute_knotGroup_of_isConnectedSum`

## See more

* R. H. Crowell and R. H. Fox, *Introduction to Knot Theory*, Chapter VI.
-/

noncomputable section

open Set Filter Topology

namespace Canon.Knot

/-- Near the image of a parameter a knot is only the image of the nearby parameters. -/
lemma exists_nhds_mem_of_curve_mem (K : Knot) {s : ℝ} {W : Set ℝ} (hW : W ∈ 𝓝 s) :
    ∃ U ∈ 𝓝 (K.curve s), ∀ r, K.curve r ∈ U → ∃ k : ℤ, r + k ∈ W := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hW
  set C := Icc (s - 1 / 2) (s + 1 / 2) \ Metric.ball s (min ε (1 / 4))
  have hC : IsCompact C := isCompact_Icc.diff Metric.isOpen_ball
  refine ⟨(K.curve '' C)ᶜ, (hC.image K.contDiff_curve.continuous).isClosed.isOpen_compl.mem_nhds ?_,
    fun r hr => ?_⟩
  · rintro ⟨c, ⟨hc, hcb⟩, he⟩
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1
      ((QuotientAddGroup.eq).1 (K.coe_eq_of_curve_eq he))
    simp only [zsmul_eq_mul, mul_one] at hk
    have h1 : (k : ℝ) < 1 := by linarith [hc.1]
    have h2 : (-1 : ℝ) < k := by linarith [hc.2]
    norm_cast at h1 h2
    obtain rfl : k = 0 := by omega
    refine hcb ?_
    rw [show c = s by simpa [eq_neg_iff_add_eq_zero, neg_add_eq_zero] using hk.symm]
    exact Metric.mem_ball_self (lt_min hε (by norm_num))
  · obtain ⟨c, hc, hce⟩ := K.periodic_curve.exists_mem_Ico one_pos r (s - 1 / 2)
    have hcb : c ∈ Metric.ball s (min ε (1 / 4)) := by
      by_contra h
      exact hr ⟨c, ⟨⟨hc.1, by linarith [hc.2]⟩, h⟩, hce.symm⟩
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1
      ((QuotientAddGroup.eq).1 (K.coe_eq_of_curve_eq hce))
    exact ⟨k, hball (Metric.ball_subset_ball (min_le_left _ _)
      (by simp only [zsmul_eq_mul, mul_one] at hk; rw [show r + k = c by linarith]; exact hcb))⟩

variable {M M₁ : Knot}

/-- Near a common point the parameters of the common part of two knots correspond, in the same
order where the directions agree. -/
lemma eventually_lift {s t : ℝ} (hst : M₁.curve s = M.curve t) {P : Set ℝ}
    (hP : ∀ u ∈ P, M.curve u ∈ range M₁.curve) {W : Set ℝ} (hW : W ∈ 𝓝 s) :
    ∀ᶠ u in 𝓝 t, u ∈ P → ∃ r ∈ W, M₁.curve r = M.curve u := by
  obtain ⟨U, hU, hr⟩ := M₁.exists_nhds_mem_of_curve_mem hW
  rw [hst] at hU
  filter_upwards [M.contDiff_curve.continuous.continuousAt hU] with u hu hp
  obtain ⟨r, he⟩ := hP u hp
  obtain ⟨k, hk⟩ := hr r (he.symm ▸ hu)
  exact ⟨r + k, hk, by simpa using (M₁.periodic_curve.int_mul k r).trans he⟩

/-- Where the directions agree the correspondence of parameters keeps the order. -/
lemma eventually_lift_side {s t : ℝ} (hst : M₁.curve s = M.curve t) {P : Set ℝ}
    (hP : ∀ u ∈ P, M.curve u ∈ range M₁.curve) (hPt : P ∈ 𝓝 t) {c : ℝ} (hc : 0 < c)
    (hd : deriv M.curve t = c • deriv M₁.curve s) {W : Set ℝ} :
    (W ∈ 𝓝[<] s → ∀ᶠ u in 𝓝[<] t, ∃ r ∈ W, M₁.curve r = M.curve u) ∧
      (W ∈ 𝓝[>] s → ∀ᶠ u in 𝓝[>] t, ∃ r ∈ W, M₁.curve r = M.curve u) := by
  set w := deriv M₁.curve s
  have hww : 0 < inner ℝ w w := real_inner_self_pos.2 (M₁.deriv_curve_ne_zero s)
  have hmono : ∀ (J : Knot) (x : ℝ), 0 < inner ℝ w (deriv J.curve x) →
      ∃ I ∈ 𝓝 x, StrictMonoOn (fun u => inner ℝ w (J.curve u)) I := fun J x hx => by
    have hdv : ∀ u, HasDerivAt (fun u => inner ℝ w (J.curve u)) (inner ℝ w (deriv J.curve u)) u :=
      fun u => (innerSL ℝ w).hasFDerivAt.comp_hasDerivAt u
        (J.contDiff_curve.differentiable (by simp) u).hasDerivAt
    have hcd : Continuous fun u => inner ℝ w (deriv J.curve u) :=
      continuous_const.inner (J.contDiff_curve.continuous_deriv (by simp))
    obtain ⟨δ, hδ, hpos⟩ := Metric.eventually_nhds_iff.1
      (hcd.continuousAt.eventually (lt_mem_nhds hx))
    refine ⟨Ioo (x - δ) (x + δ), Ioo_mem_nhds (by linarith) (by linarith),
      strictMonoOn_of_deriv_pos (convex_Ioo _ _)
        (fun u _ => (hdv u).continuousAt.continuousWithinAt) fun u hu => ?_⟩
    rw [interior_Ioo] at hu
    rw [(hdv u).deriv]
    exact hpos (abs_sub_lt_iff.2 ⟨by linarith [hu.2], by linarith [hu.1]⟩)
  obtain ⟨I₁, hI₁, hm₁⟩ := hmono M₁ s hww
  obtain ⟨I, hI, hm⟩ := hmono M t (by rw [hd, inner_smul_right]; positivity)
  have key : ∀ u r, u ∈ I → r ∈ I₁ → M₁.curve r = M.curve u → (u < t ↔ r < s) := by
    intro u r hu hr he
    rw [← hm.lt_iff_lt hu (mem_of_mem_nhds hI), ← hm₁.lt_iff_lt hr (mem_of_mem_nhds hI₁), he, hst]
  constructor
  · intro hW
    filter_upwards [nhdsWithin_le_nhds (eventually_lift hst hP
      (W := I₁ ∩ {r | r < s → r ∈ W}) (inter_mem hI₁ (eventually_nhdsWithin_iff.1 hW))),
      nhdsWithin_le_nhds hI, nhdsWithin_le_nhds hPt, self_mem_nhdsWithin] with u hl hu hp hlt
    obtain ⟨r, hr, he⟩ := hl hp
    exact ⟨r, hr.2 ((key u r hu hr.1 he).1 hlt), he⟩
  · intro hW
    filter_upwards [nhdsWithin_le_nhds (eventually_lift hst hP
      (W := I₁ ∩ {r | s < r → r ∈ W}) (inter_mem hI₁ (eventually_nhdsWithin_iff.1 hW))),
      nhdsWithin_le_nhds hI, nhdsWithin_le_nhds hPt, self_mem_nhdsWithin] with u hl hu hp hlt
    obtain ⟨r, hr, he⟩ := hl hp
    refine ⟨r, hr.2 (lt_of_le_of_ne (le_of_not_gt fun h =>
      lt_asymm hlt ((key u r hu hr.1 he).2 h)) fun e => ?_), he⟩
    refine (ne_of_gt hlt) (hm.injOn hu (mem_of_mem_nhds hI) ?_)
    show inner ℝ w (M.curve u) = inner ℝ w (M.curve t)
    rw [← he, ← hst, e]

/-- A knot `M₁` agrees with the knot `M` in `x < 0` and is flat in `x ≥ 0`, where it is
connected; the plane `x = 0` meets `M` only in points of `M₁`. -/
private structure IsLeftPart (M₁ M : Knot) : Prop where
  mem : ∀ u, M.curve u 0 ≤ 0 → M.curve u ∈ range M₁.curve
  mem' : ∀ r, M₁.curve r 0 < 0 → M₁.curve r ∈ range M.curve
  dir : ∀ s t, M₁.curve s = M.curve t → M.curve t 0 < 0 →
    ∃ c : ℝ, 0 < c ∧ deriv M.curve t = c • deriv M₁.curve s
  flat : ∀ s, 0 ≤ M₁.curve s 0 → M₁.curve s 2 = 0
  join : ∀ s w, 0 ≤ M₁.curve s 0 → 0 ≤ M₁.curve w 0 →
    ∃ k : ℤ, ∀ u ∈ uIcc s (w + k), 0 ≤ M₁.curve u 0
  nonneg : ∃ t, 0 ≤ M.curve t 0

lemma shadow_eq (K : Knot) (i : Fin K.1.numComponents) (t : ℝ) :
    K.1.shadow i t = (K.curve t 0, K.curve t 1) := by
  simp [Link.shadow, curve_apply]

instance (K : Knot) : Subsingleton (Fin K.1.numComponents) := by
  rw [show K.1.numComponents = 1 from K.2]; infer_instance

/-- Two points of a knot in general position with one shadow and unequal heights are a crossing. -/
lemma exists_crossing {D : LinkDiagram} {K : Knot} (V : D.Visits K.1) {s s' : ℝ}
    (h : (K.curve s 0, K.curve s 1) = (K.curve s' 0, K.curve s' 1))
    (hz : K.curve s 2 < K.curve s' 2) :
    ∃ c, (∃ k : ℤ, s = V.time (c, false) + k) ∧ ∃ k : ℤ, s' = V.time (c, true) + k := by
  have : Nonempty (Fin K.1.numComponents) :=
    Fin.pos_iff_nonempty.1 (by rw [show K.1.numComponents = 1 from K.2]; exact one_pos)
  obtain ⟨i⟩ := ‹Nonempty (Fin K.1.numComponents)›
  have hf : ∀ x, Int.fract x ∈ Ico (0 : ℝ) 1 := fun x => ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩
  have hcf : ∀ x, K.curve (Int.fract x) = K.curve x := fun x => by
    rw [← Int.self_sub_floor]; simpa using K.periodic_curve.sub_int_mul_eq ⌊x⌋ (x := x)
  have hsh : K.1.shadow i (Int.fract s) = K.1.shadow i (Int.fract s') := by
    simp only [shadow_eq, hcf]; exact h
  have hdp : K.1.IsDoublePoint (i, Int.fract s) := by
    refine ⟨(i, Int.fract s'), hf s', ?_, hsh.symm⟩
    rintro ⟨-, k, hk⟩
    refine hz.ne ?_
    have : K.curve (Int.fract s) = K.curve (Int.fract s') := by
      rw [show Int.fract s = Int.fract s' + k from hk]
      simpa using K.periodic_curve.int_mul k (Int.fract s')
    rw [hcf, hcf] at this
    rw [this]
  obtain ⟨⟨c, b⟩, hc⟩ := (V.mem_range (i, Int.fract s)).2 ⟨hf s, hdp⟩
  have hcb : V.time (c, b) = Int.fract s := congrArg Prod.snd hc
  have hmeet : K.1.shadow i (V.time (c, b)) = K.1.shadow i (V.time (c, !b)) := by
    have := V.meets c
    rw [Subsingleton.elim (V.strand (c, true)).1 i, Subsingleton.elim (V.strand (c, false)).1 i]
      at this
    cases b <;> first | exact this | exact this.symm
  have hne : Int.fract s ≠ V.time (c, !b) := fun he => by
    have := V.injective (a₁ := (c, b)) (a₂ := (c, !b))
      (Prod.ext (Subsingleton.elim _ _) (hcb.trans he))
    simp at this
  have hother : V.time (c, !b) = Int.fract s' := by
    rcases V.generic.double (i, Int.fract s) (i, Int.fract s') (i, V.time (c, !b)) (hf s) (hf s')
      (V.time_mem (c, !b)) hsh (hcb ▸ hmeet) with h1 | h1 | h1
    · exact absurd (by rw [← hcf s, ← hcf s', show Int.fract s = Int.fract s' from congrArg Prod.snd h1]) hz.ne
    · exact absurd (congrArg Prod.snd h1) hne
    · exact (congrArg Prod.snd h1).symm
  have hfs : ∀ x : ℝ, x = Int.fract x + ⌊x⌋ := fun x => (Int.fract_add_floor x).symm
  cases b
  · exact ⟨c, ⟨⌊s⌋, by rw [hcb]; exact hfs s⟩, ⌊s'⌋, by
      rw [show V.time (c, true) = Int.fract s' from hother]; exact hfs s'⟩
  · exfalso
    have := V.higher c
    rw [curve_apply, curve_apply, show (V.strand (c, false)).2 = Int.fract s' from hother,
      show (V.strand (c, true)).2 = Int.fract s from hcb, hcf, hcf] at this
    exact lt_asymm hz this

section Labelling

variable {G : Type*} [Group G] {D D₁ : LinkDiagram} {N₁ : Fin M₁.1.numComponents → ℝ → G}

/-- The values of a labelling of the left part commute when the group of the knot does. -/
private lemma IsLeftPart.commute (h : IsLeftPart M₁ M) (V : D.Visits M.1) (V₁ : D₁.Visits M₁.1)
    {g₁ : Fin D₁.numCrossings × Fin 4 → G} (hN₁ : V₁.IsArcFunction N₁)
    (hg₁ : V₁.HasEndValues N₁ g₁) (hl₁ : D₁.IsWirtingerLabelling g₁)
    {x₀ : ↥M.1.complement} (hx₀ : x₀ ∈ M.1.upperRegion)
    (hcomm : ∀ a b : FundamentalGroup ↥M.1.complement x₀, a * b = b * a) {i₁ : Fin M₁.1.numComponents}
    {r r' : ℝ} (hr : ¬ V₁.IsUnder i₁ r) (hr' : ¬ V₁.IsUnder i₁ r') :
    N₁ i₁ r * N₁ i₁ r' = N₁ i₁ r' * N₁ i₁ r := by
  classical
  have hN₁' : ∀ (i : Fin M₁.1.numComponents) u, N₁ i u = N₁ i₁ u := fun i u => by
    rw [Subsingleton.elim i i₁]
  have hper : ∀ {u u' : ℝ}, M₁.curve u = M₁.curve u' → N₁ i₁ u = N₁ i₁ u' := fun {u u'} e => by
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1
      ((QuotientAddGroup.eq).1 (M₁.coe_eq_of_curve_eq e))
    simp only [zsmul_eq_mul, mul_one] at hk
    rw [show u' = u + k by linarith, hN₁.add_int]
  -- the flat part of `M₁` has no crossing, so the labelling is constant there
  have hflat : ∀ s, 0 ≤ M₁.curve s 0 → ¬ V₁.IsUnder i₁ s := by
    rintro s hs ⟨c, k, -, rfl⟩
    have hm := V₁.meets c
    have hz := V₁.higher c
    rw [shadow_eq, shadow_eq, Prod.mk.injEq] at hm
    rw [curve_apply, curve_apply] at hz
    have h0 : M₁.curve (V₁.time (c, false) + k) = M₁.curve (V₁.time (c, false)) := by
      simpa using M₁.periodic_curve.int_mul k (V₁.time (c, false))
    rw [h0] at hs
    have e0 := h.flat _ hs
    have e1 := h.flat (V₁.strand (c, true)).2 (by rw [hm.1]; exact hs)
    exact hz.ne (e0.trans e1.symm)
  obtain ⟨t₀, ht₀⟩ := h.nonneg
  obtain ⟨s₀, hs₀⟩ : ∃ s, 0 ≤ M₁.curve s 0 := by
    by_contra hno
    simp only [not_exists, not_le] at hno
    obtain ⟨u, hu⟩ := h.mem' 0 (hno 0)
    obtain ⟨t, -, ht⟩ := intermediate_value_uIcc (a := u) (b := t₀)
      (contDiff_euclidean.1 M.contDiff_curve 0).continuous.continuousOn
      (mem_uIcc_of_le (by rw [hu]; exact (hno 0).le) ht₀)
    obtain ⟨r, hr⟩ := h.mem t ht.le
    have := hno r
    rw [hr] at this; simp only at ht; rw [ht] at this
    exact lt_irrefl _ this
  have hconst : ∀ w, 0 ≤ M₁.curve w 0 → N₁ i₁ w = N₁ i₁ s₀ := by
    intro w hw
    obtain ⟨k, hk⟩ := h.join s₀ w hs₀ hw
    have : PreconnectedSpace (uIcc s₀ (w + k)) := Subtype.preconnectedSpace isPreconnected_uIcc
    have hl : IsLocallyConstant fun u : uIcc s₀ (w + k) => N₁ i₁ u :=
      (IsLocallyConstant.iff_eventually_eq _).2 fun u =>
        (continuous_subtype_val.tendsto u).eventually (hN₁.eventually_eq _ _ (hflat _ (hk _ u.2)))
    rw [← hN₁.add_int i₁ w k]
    exact hl.apply_eq_of_preconnectedSpace ⟨w + k, right_mem_uIcc⟩ ⟨s₀, left_mem_uIcc⟩
  -- the labelling of `M`
  let N : ℝ → G := fun u =>
    if hu : M.curve u 0 < 0 then N₁ i₁ (h.mem u hu.le).choose else N₁ i₁ s₀
  have hNneg : ∀ {u r}, M.curve u 0 < 0 → M₁.curve r = M.curve u → N u = N₁ i₁ r :=
    fun {u r} hu he => by
      simp only [N, dif_pos hu]
      exact hper ((h.mem u hu.le).choose_spec.trans he.symm)
  have hNpos : ∀ {u}, 0 ≤ M.curve u 0 → N u = N₁ i₁ s₀ := fun {u} hu =>
    dif_neg (not_lt.2 hu)
  have hxc : Continuous fun u => M.curve u 0 :=
    (contDiff_euclidean.1 M.contDiff_curve 0).continuous
  -- crossings of the two knots correspond in `x < 0`
  have hpair : ∀ c, M.curve (V.time (c, false)) 0 < 0 → ∃ c₁ s s',
      (∃ k : ℤ, s = V₁.time (c₁, false) + k) ∧ (∃ k : ℤ, s' = V₁.time (c₁, true) + k) ∧
      M₁.curve s = M.curve (V.time (c, false)) ∧ M₁.curve s' = M.curve (V.time (c, true)) := by
    intro c hc
    have hm := V.meets c
    have hz := V.higher c
    rw [shadow_eq, shadow_eq, Prod.mk.injEq] at hm
    rw [curve_apply, curve_apply] at hz
    obtain ⟨s, hs⟩ := h.mem _ hc.le
    obtain ⟨s', hs'⟩ := h.mem (V.time (c, true)) (hm.1 ▸ hc).le
    obtain ⟨c₁, hk, hk'⟩ := exists_crossing V₁ (s := s) (s' := s')
      (by rw [hs, hs', Prod.mk.injEq]; exact ⟨hm.1.symm, hm.2.symm⟩) (by rw [hs, hs']; exact hz)
    exact ⟨c₁, s, s', hk, hk', hs, hs'⟩
  have hcross0 : ∀ c, M.curve (V.time (c, false)) 0 ≠ 0 := by
    intro c hc
    have hm := V.meets c
    have hz := V.higher c
    rw [shadow_eq, shadow_eq, Prod.mk.injEq] at hm
    rw [curve_apply, curve_apply] at hz
    obtain ⟨s, hs⟩ := h.mem _ hc.le
    obtain ⟨s', hs'⟩ := h.mem (V.time (c, true)) (hm.1.trans hc).le
    have e := h.flat s (by rw [hs, hc])
    have e' := h.flat s' (by rw [hs', hm.1, hc])
    rw [hs] at e
    rw [hs'] at e'
    exact hz.ne (e.trans e'.symm)
  have hN : V.IsArcFunction fun _ => N := by
    refine ⟨fun i u => ?_, fun i t ht => ?_⟩
    · have he : M.curve (u + 1) = M.curve u := M.periodic_curve u
      rcases lt_or_ge (M.curve u 0) 0 with hu | hu
      · obtain ⟨r, hr⟩ := h.mem u hu.le
        rw [hNneg hu hr, hNneg (by rwa [he]) (hr.trans he.symm)]
      · rw [hNpos hu, hNpos (by rwa [he])]
    · rcases lt_trichotomy (M.curve t 0) 0 with hneg | hzero | hpos
      · obtain ⟨s, hs⟩ := h.mem t hneg.le
        have hsu : ¬ V₁.IsUnder i₁ s := by
          rintro ⟨c₁, k, -, rfl⟩
          have hm := V₁.meets c₁
          have hz := V₁.higher c₁
          rw [shadow_eq, shadow_eq, Prod.mk.injEq] at hm
          rw [curve_apply, curve_apply] at hz
          rw [show M₁.curve (V₁.time (c₁, false) + k) = M₁.curve (V₁.time (c₁, false)) by
            simpa using M₁.periodic_curve.int_mul k (V₁.time (c₁, false))] at hs
          obtain ⟨t', ht'⟩ := h.mem' (V₁.time (c₁, true)) (by rw [hm.1, hs]; exact hneg)
          obtain ⟨c, ⟨k', hk'⟩, -⟩ := exists_crossing V (s := t) (s' := t')
            (by rw [← hs, ht', Prod.mk.injEq]; exact ⟨hm.1.symm, hm.2.symm⟩)
            (by rw [← hs, ht']; exact hz)
          exact ht ⟨c, k', Subsingleton.elim _ _, hk'⟩
        filter_upwards [eventually_lift hs (fun u (hu : M.curve u 0 < 0) => h.mem u hu.le)
          (hN₁.eventually_eq i₁ s hsu), hxc.continuousAt.eventually (gt_mem_nhds hneg)] with u hl hu
        obtain ⟨r, hr, he⟩ := hl hu
        rw [hNneg hu he, hNneg hneg hs, hr]
      · obtain ⟨s, hs⟩ := h.mem t hzero.le
        have hs0 : 0 ≤ M₁.curve s 0 := by rw [hs, hzero]
        filter_upwards [eventually_lift hs (fun u (hu : M.curve u 0 < 0) => h.mem u hu.le)
          (hN₁.eventually_eq i₁ s (hflat s hs0))] with u hl
        rw [hNpos hzero.ge]
        rcases lt_or_ge (M.curve u 0) 0 with hu | hu
        · obtain ⟨r, hr, he⟩ := hl hu
          rw [hNneg hu he, hr, hconst s hs0]
        · exact hNpos hu
      · filter_upwards [hxc.continuousAt.eventually (lt_mem_nhds hpos)] with u hu
        rw [hNpos hu.le, hNpos hpos.le]
  obtain ⟨g, hg⟩ := hN.exists_hasEndValues
  have hl : D.IsWirtingerLabelling g := by
    refine ⟨hg.edge_eq hN, hg.upper, fun c => ?_⟩
    rcases lt_or_gt_of_ne (hcross0 c) with hneg | hpos
    · obtain ⟨c₁, s, s', ⟨k, hk⟩, ⟨k', hk'⟩, hs, hs'⟩ := hpair c hneg
      have hm := V.meets c
      rw [shadow_eq, shadow_eq, Prod.mk.injEq] at hm
      have hneg' : M.curve (V.time (c, true)) 0 < 0 := by rw [hm.1]; exact hneg
      obtain ⟨a, ha, hd⟩ := h.dir s _ hs hneg
      obtain ⟨a', ha', hd'⟩ := h.dir s' _ hs' hneg'
      have hup : g (c, 1) = g₁ (c₁, 1) := by
        rw [hg.upper_left c, hg₁.upper_left c₁, hN₁']
        show N (V.time (c, true)) = _
        rw [hNneg hneg' hs', hk', hN₁.add_int]
      have hP : {u | M.curve u 0 < 0} ∈ 𝓝 (V.time (c, false)) :=
        hxc.continuousAt.eventually (gt_mem_nhds hneg)
      have hLR := fun W => eventually_lift_side (W := W) hs
        (fun u (hu : M.curve u 0 < 0) => h.mem u hu.le) hP ha hd
      have hbefore : g (c, 0) = g₁ (c₁, 0) := by
        have hW : {r | N₁ i₁ r = g₁ (c₁, 0)} ∈ 𝓝[<] s := by
          rw [hk]
          have := (hg₁.before c₁)
          rw [← map_add_right_nhdsLT, mem_map]
          filter_upwards [this] with r hr
          show N₁ i₁ (r + k) = _
          rw [hN₁.add_int, ← hN₁', hr]
        obtain ⟨u, ⟨⟨r, hr, he⟩, hb⟩, hu⟩ := ((((hLR _).1 hW).and (hg.before c)).and
          (nhdsWithin_le_nhds hP)).exists
        rw [← hb, hNneg hu he]
        exact hr
      have hafter : g (c, 2) = g₁ (c₁, 2) := by
        have hW : {r | N₁ i₁ r = g₁ (c₁, 2)} ∈ 𝓝[>] s := by
          rw [hk]
          have := (hg₁.after c₁)
          rw [← map_add_right_nhdsGT, mem_map]
          filter_upwards [this] with r hr
          show N₁ i₁ (r + k) = _
          rw [hN₁.add_int, ← hN₁', hr]
        obtain ⟨u, ⟨⟨r, hr, he⟩, hb⟩, hu⟩ := ((((hLR _).2 hW).and (hg.after c)).and
          (nhdsWithin_le_nhds hP)).exists
        rw [← hb, hNneg hu he]
        exact hr
      have hsign : D.isPositive c = D₁.isPositive c₁ := by
        rw [Bool.eq_iff_iff, V.positive, V₁.positive]
        have hcurve : ∀ (J : Knot) i u, deriv (J.1.shadow i) u =
            (deriv J.curve u 0, deriv J.curve u 1) := fun J i u => by
          rw [Link.deriv_shadow, curve_apply]
        have hint : ∀ (u : ℝ) (j : ℤ), deriv M₁.curve (u + j) = deriv M₁.curve u := fun u j => by
          have : (fun v => M₁.curve (v + j)) = M₁.curve :=
            funext fun v => by simpa using M₁.periodic_curve.int_mul j v
          rw [← deriv_comp_add_const M₁.curve (j : ℝ) u, this]
        rw [hk, hint] at hd
        rw [hk', hint] at hd'
        simp only [hcurve, Link.planeCross]
        rw [hd, hd']
        simp only [PiLp.smul_apply, smul_eq_mul]
        rw [show ∀ p q m n : ℝ, a' * p * (a * q) - a' * m * (a * n) = a' * a * (p * q - m * n) from
          fun p q m n => by ring, mul_pos_iff_of_pos_left (mul_pos ha' ha)]
      rw [hsign, hup, hbefore, hafter]
      exact hl₁.lower c₁
    · have hm := V.meets c
      rw [shadow_eq, shadow_eq, Prod.mk.injEq] at hm
      have hP : ∀ᶠ u in 𝓝 (V.time (c, false)), 0 < M.curve u 0 :=
        hxc.continuousAt.eventually (lt_mem_nhds hpos)
      obtain ⟨u, hb, hu⟩ := ((hg.before c).and (nhdsWithin_le_nhds hP)).exists
      obtain ⟨v, ha, hv⟩ := ((hg.after c).and (nhdsWithin_le_nhds hP)).exists
      rw [hNpos hu.le] at hb
      rw [hNpos hv.le] at ha
      have hup : g (c, 1) = N₁ i₁ s₀ :=
        (hg.upper_left c).trans (hNpos (by rw [hm.1]; exact hpos.le))
      rw [← hb, ← ha, hup]
      split_ifs <;> group
  obtain ⟨ψ, hψ⟩ := V.exists_hom_of_isWirtingerLabelling hN hg hl hx₀
  have hval : ∀ i u, ¬ V.IsUnder i u → N u ∈ ψ.range := by
    intro i u hu
    obtain ⟨q, hq⟩ := V.exists_onlyUnder hu
    obtain ⟨S, hqS, -, hSp, hSs⟩ := Link.exists_simpleBox V.generic hq (O := univ) univ_mem
    obtain ⟨a, b, ha, hb, hab⟩ := S.isMeridianLoop_meridian hx₀
    exact ⟨_, by rw [← hSp]; exact hψ i S q a b _ hqS hSs ha hb hab⟩
  have : Nonempty (Fin M.1.numComponents) :=
    Fin.pos_iff_nonempty.1 (by rw [show M.1.numComponents = 1 from M.2]; exact one_pos)
  obtain ⟨i⟩ := ‹Nonempty (Fin M.1.numComponents)›
  -- every value of the summand off its lower visits is a value of the sum
  have hrange : ∀ w, ¬ V₁.IsUnder i₁ w → N₁ i₁ w ∈ ψ.range := by
    intro w hw
    rcases lt_or_ge (M₁.curve w 0) 0 with hneg | hge
    · obtain ⟨t, ht⟩ := h.mem' w hneg
      rw [← hNneg (by rw [ht]; exact hneg) ht.symm]
      refine hval i t ?_
      rintro ⟨c, k, -, rfl⟩
      have hce : M.curve (V.time (c, false) + k) = M.curve (V.time (c, false)) := by
        simpa using M.periodic_curve.int_mul k (V.time (c, false))
      obtain ⟨c₁, s, -, ⟨k₁, hk₁⟩, -, hs, -⟩ := hpair c (by rw [← hce, ht]; exact hneg)
      obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 ((QuotientAddGroup.eq).1
        (M₁.coe_eq_of_curve_eq (hs.trans (hce.symm.trans ht))))
      simp only [zsmul_eq_mul, mul_one] at hm
      exact hw ⟨c₁, k₁ + m, Subsingleton.elim _ _, by push_cast; linarith⟩
    · obtain ⟨u, hu, hu'⟩ : ∃ u, 0 ≤ M.curve u 0 ∧ ¬ V.IsUnder i u := by
        by_cases hd : V.IsUnder i t₀
        · obtain ⟨c, k, -, htk⟩ := hd
          have hpos : 0 < M.curve t₀ 0 := lt_of_le_of_ne ht₀ fun e => hcross0 c (by
            rw [e, htk]; simpa using (congrArg (fun p => p 0)
              (M.periodic_curve.int_mul k (V.time (c, false)))).symm)
          obtain ⟨u, hu, hu'⟩ := ((V.eventually_not_isUnder i t₀).and
            (nhdsWithin_le_nhds (hxc.continuousAt.eventually (lt_mem_nhds hpos)))).exists
          exact ⟨u, hu'.le, hu⟩
        · exact ⟨t₀, ht₀, hd⟩
      rw [hconst w hge, ← hNpos hu]
      exact hval i u hu'
  obtain ⟨a, ha⟩ := hrange r hr
  obtain ⟨b, hb⟩ := hrange r' hr'
  rw [← ha, ← hb, ← map_mul, ← map_mul, hcomm]

end Labelling

open GeneralPosition

/-- Small shears of a plane sum leave the first summand the left part. -/
private lemma exists_isOpen_isLeftPart {M₂ : Knot} (h : Link.IsPlaneSum M₁.1 M₂.1 M.1) :
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧ U.Nonempty ∧
      ∀ v ∈ U, IsLeftPart (shearKnot M₁ v) (shearKnot M v) := by
  obtain ⟨hn, ht, hl, -⟩ := isPlaneSum_iff.1 h
  obtain ⟨hr, hd, hz, -⟩ := isPlanarClosure_iff.1 hl
  have hzc : ∀ s, 0 ≤ M₁.curve s 0 → M₁.curve s 2 = 0 := fun s hs =>
    hz s (by linarith)
  have hcl : IsClosed (range M₁.curve) :=
    (Function.Periodic.compact_of_continuous M₁.periodic_curve one_ne_zero
      M₁.contDiff_curve.continuous).isClosed
  have hneg : ∀ u, M.curve u 0 < 0 → M.curve u ∈ range M₁.curve := fun u hu =>
    ((Set.ext_iff.1 hr _).2 ⟨mem_range_self u, show 0 < -1 * M.curve u 0 by linarith⟩).1
  have hneg' : ∀ r, M₁.curve r 0 < 0 → M₁.curve r ∈ range M.curve := fun r hr' =>
    ((Set.ext_iff.1 hr _).1 ⟨mem_range_self r, show 0 < -1 * M₁.curve r 0 by linarith⟩).1
  have hxc : Continuous fun u => M.curve u 0 :=
    (contDiff_euclidean.1 M.contDiff_curve 0).continuous
  have hmem : ∀ u, M.curve u 0 ≤ 0 → M.curve u ∈ range M₁.curve := by
    intro u hu
    rcases hu.lt_or_eq with hu | hu
    · exact hneg u hu
    · refine hcl.mem_of_frequently_of_tendsto ?_ M.contDiff_curve.continuous.continuousAt
      by_contra hf
      rw [not_frequently] at hf
      exact ht u hu (IsLocalMin.deriv_eq_zero (hf.mono fun w hw =>
        hu.le.trans (not_lt.1 fun hw' => hw (hneg w hw'))))
  have hflat0 : ∀ u, M.curve u 0 = 0 → M.curve u 2 = 0 := fun u hu => by
    obtain ⟨s, hs⟩ := hmem u hu.le
    rw [← hs] at hu ⊢
    exact hzc s hu.ge
  -- the height is bounded by a multiple of the distance from the plane
  obtain ⟨C, hC0, hC'⟩ := exists_abs_height_le M ht hflat0
  refine ⟨{v | |v.1| * (C + 1) < 1}, isOpen_lt (by fun_prop) continuous_const, ⟨0, by simp⟩,
    fun v hv => ?_⟩
  replace hv : |v.1| * (C + 1) < 1 := hv
  -- such a shear keeps the side of each point
  have hsmall : ∀ u, M.curve u 0 ≠ 0 → |v.1 * M.curve u 2| < |M.curve u 0| := fun u hu => by
    rw [abs_mul]
    nlinarith [hC' u, abs_pos.2 hu, abs_nonneg v.1, abs_nonneg (M.curve u 2)]
  have hsign : ∀ u, (shearBy v (M.curve u) 0 < 0 ↔ M.curve u 0 < 0) ∧
      (shearBy v (M.curve u) 0 ≤ 0 ↔ M.curve u 0 ≤ 0) := fun u => by
    rcases eq_or_ne (M.curve u 0) 0 with h0 | h0
    · simp [shearBy, h0, hflat0 u h0]
    · have := abs_lt.1 (hsmall u h0)
      simp [shearBy]
      rcases lt_or_gt_of_ne h0 with h1 | h1
      · rw [abs_of_neg h1] at this
        exact ⟨⟨fun _ => h1, fun _ => by linarith [this.2]⟩, fun _ => h1.le,
          fun _ => by linarith [this.2]⟩
      · rw [abs_of_pos h1] at this
        exact ⟨⟨fun h => by linarith [this.1], fun h => by linarith⟩, fun h => by linarith [this.1],
          fun h => by linarith⟩
  have hsign₁ : ∀ s, shearBy v (M₁.curve s) 0 < 0 ↔ M₁.curve s 0 < 0 := fun s => by
    by_cases hs : M₁.curve s 0 < 0
    · obtain ⟨u, hu⟩ := hneg' s hs
      rw [← hu]; exact (hsign u).1
    · simp [shearBy, hzc s (not_lt.1 hs)]
  have hinj : Function.Injective (shearBy v) := fun x y e => by
    simpa [shearBy_shearBy, shearBy_zero] using congrArg (shearBy (-v)) e
  have hle : ∀ s, 0 ≤ (shearKnot M₁ v).curve s 0 ↔ 0 ≤ M₁.curve s 0 := fun s => by
    rw [← not_lt, ← not_lt, shearKnot_curve, hsign₁]
  refine ⟨fun u hu => ?_, fun r hr' => ?_, fun s t hst hlt => ?_, fun s hs => ?_,
    fun s w hs hw => ?_, ?_⟩
  · obtain ⟨s, hs⟩ := hmem u ((hsign u).2.1 hu)
    exact ⟨s, congrArg (shearBy v) hs⟩
  · obtain ⟨u, hu⟩ := hneg' r ((hsign₁ r).1 hr')
    exact ⟨u, congrArg (shearBy v) hu⟩
  · obtain ⟨c, hc, hcd⟩ := hd s t (hinj hst) (by linarith [(hsign t).1.1 hlt])
    refine ⟨c, hc, ?_⟩
    rw [shearKnot_curve, shearKnot_curve, deriv_shearBy_comp (M.contDiff_curve.differentiable
      (by simp) t), deriv_shearBy_comp (M₁.contDiff_curve.differentiable (by simp) s), hcd]
    ext j; fin_cases j <;> simp [shearBy] <;> ring
  · rw [shearKnot_curve]
    simpa [shearBy] using hzc s ((hle s).1 hs)
  · -- the part of the summand in `x < 0` is connected
    simp only [hle] at hs hw ⊢
    have hpre := isPreconnected_side (σ := -1) (by norm_num) M hn ht
    rw [← hr] at hpre
    obtain ⟨j, hj, -⟩ := existsUnique_add_zsmul_mem_Ico one_pos w s
    simp only [zsmul_eq_mul, mul_one] at hj
    set w' := w + j
    have hw' : 0 ≤ M₁.curve w' 0 := by
      rw [show M₁.curve w' = M₁.curve w by simpa using M₁.periodic_curve.int_mul j w]; exact hw
    by_cases hA : ∀ u ∈ Icc s w', 0 ≤ M₁.curve u 0
    · exact ⟨j, fun u hu => hA u (by rwa [uIcc_of_le hj.1] at hu)⟩
    · refine ⟨j - 1, fun u hu => ?_⟩
      rw [show w + ((j - 1 : ℤ) : ℝ) = w' - 1 by push_cast; ring,
        uIcc_of_ge (by linarith [hj.2])] at hu
      by_contra hu'
      push Not at hA hu'
      obtain ⟨a, ha, ha'⟩ := hA
      rw [← M₁.periodic_curve u] at hu'
      obtain ⟨q, ⟨-, hq⟩, ⟨a', ha1, rfl⟩, b', hb1, he⟩ := isPreconnected_closed_iff.1 hpre
        (M₁.curve '' Icc s w') (M₁.curve '' Icc w' (s + 1))
        (isCompact_Icc.image M₁.contDiff_curve.continuous).isClosed
        (isCompact_Icc.image M₁.contDiff_curve.continuous).isClosed
        (by
          rintro _ ⟨⟨r, rfl⟩, -⟩
          obtain ⟨c, hc, hce⟩ := M₁.periodic_curve.exists_mem_Ico one_pos r s
          rcases le_total c w' with hcw | hcw
          · exact Or.inl ⟨c, ⟨hc.1, hcw⟩, hce.symm⟩
          · exact Or.inr ⟨c, ⟨hcw, hc.2.le⟩, hce.symm⟩)
        ⟨_, ⟨mem_range_self a, show 0 < -1 * M₁.curve a 0 by linarith⟩, a, ha, rfl⟩
        ⟨_, ⟨mem_range_self (u + 1), show 0 < -1 * M₁.curve (u + 1) 0 by linarith⟩, u + 1,
          ⟨by linarith [hu.1], by linarith [hu.2]⟩, rfl⟩
      replace hq : M₁.curve a' 0 < 0 := by
        have hq : 0 < -1 * M₁.curve a' 0 := hq
        linarith
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1
        ((QuotientAddGroup.eq).1 (M₁.coe_eq_of_curve_eq he))
      simp only [zsmul_eq_mul, mul_one] at hk
      rcases ha1.1.eq_or_lt with h1 | h1
      · rw [← h1] at hq; linarith
      rcases ha1.2.eq_or_lt with h2 | h2
      · rw [h2] at hq; linarith
      have k1 : (k : ℝ) < 0 := by linarith [hb1.1]
      have k2 : (-1 : ℝ) < k := by linarith [hb1.2]
      norm_cast at k1 k2
      omega
  · obtain ⟨a, b, -, hab⟩ := ncard_eq_two.1 hn
    have ha : a ∈ {s ∈ Ico (0 : ℝ) 1 | M.curve s 0 = 0} := hab ▸ by simp
    exact ⟨a, by simp [shearKnot_curve, shearBy, ha.2, hflat0 a ha.2]⟩

/-- If the group of a connected sum of knots is commutative then so is the group of the first
summand. -/
theorem commute_knotGroup_of_isConnectedSum {K₁ K₂ K : Knot} (h : IsConnectedSum K₁ K₂ K)
    (hK : ∀ x, ∀ a b : knotGroup K.1.sphereImage x, a * b = b * a)
    (x : ↥(K₁.1.sphereImage)ᶜ) (a b : knotGroup K₁.1.sphereImage x) : a * b = b * a := by
  obtain ⟨L₁, L₂, L, hi₁, hi₂, hi, hs⟩ := h
  have key : ∀ {J : Knot} {J' : Link}, J.1.IsIsotopic J' → J'.IsKnot := by
    rintro J J' ⟨e, -⟩
    have := Fintype.card_congr e
    simp only [Fintype.card_fin] at this
    exact this.symm.trans J.2
  obtain ⟨U, hUo, hUne, hU⟩ :=
    exists_isOpen_isLeftPart (M₁ := ⟨L₁, key hi₁⟩) (M₂ := ⟨L₂, key hi₂⟩) (M := ⟨L, key hi⟩) hs
  obtain ⟨v, hvU, hgen₁, hgen⟩ :
      ∃ v ∈ U, (shearLink L₁ v).IsGeneric ∧ (shearLink L v).IsGeneric := by
    by_contra hno
    simp only [not_exists, not_and] at hno
    refine (hUo.measure_pos MeasureTheory.volume hUne).ne' (MeasureTheory.measure_mono_null
      (fun v hv => ?_) (MeasureTheory.measure_union_null (volume_not_isGeneric_shearLink L₁)
        (volume_not_isGeneric_shearLink L)))
    by_cases h1 : (shearLink L₁ v).IsGeneric
    · exact Or.inr (hno v hv h1)
    · exact Or.inl h1
  have hpart := hU v hvU
  obtain ⟨D₁, hD₁⟩ := hgen₁.exists_isProjectionOf
  obtain ⟨D, hD⟩ := hgen.exists_isProjectionOf
  obtain ⟨V₁⟩ := hD₁.nonempty_visits
  obtain ⟨V⟩ := hD.nonempty_visits
  obtain ⟨x₀, hx₀⟩ := (shearLink L v).isPathConnected_upperRegion.nonempty
  -- the group of the sum is commutative at a point above the diagram
  obtain ⟨q, hq⟩ := (K.1.pathConnectedSpace_compl_sphereImage).nonempty
  obtain ⟨e⟩ := (show D.Represents K.1 from ⟨_, hi.trans (isIsotopic_shearLink L v), hD⟩
    ).nonempty_wirtingerGroup_mulEquiv ⟨q, hq⟩
  obtain ⟨e'⟩ := V.nonempty_mulEquiv_wirtingerGroup hx₀
  have hcomm : ∀ a b : FundamentalGroup ↥(shearLink L v).complement x₀, a * b = b * a :=
    fun a b => (e'.trans e.symm).injective (by simp only [map_mul]; exact hK _ _ _)
  -- so the generators of the group of the summand commute
  obtain ⟨e₁⟩ := (show D₁.Represents K₁.1 from ⟨_, hi₁.trans (isIsotopic_shearLink L₁ v), hD₁⟩
    ).nonempty_wirtingerGroup_mulEquiv x
  suffices hW : ∀ a b : D₁.WirtingerGroup, a * b = b * a from
    e₁.injective (by simp only [map_mul]; exact hW _ _)
  classical
  let f : {i : Fin (shearLink L₁ v).numComponents // ∀ z, (V₁.strand z).1 ≠ i} ≃
      Fin D₁.numFreeCircles := Finite.equivFinOfCardEq V₁.free.symm
  obtain ⟨N₁, hN₁, hg₁, hfree⟩ := V₁.exists_isArcFunction D₁.arcGen
    D₁.isWirtingerLabelling_arcGen.edge D₁.isWirtingerLabelling_arcGen.upper
    fun i => D₁.circleGen (f i)
  have hval : ∀ i r r', ¬ V₁.IsUnder i r → ¬ V₁.IsUnder i r' →
      N₁ i r * N₁ i r' = N₁ i r' * N₁ i r := fun i r r' hr hr' =>
    hpart.commute V V₁ hN₁ hg₁ D₁.isWirtingerLabelling_arcGen hx₀ hcomm hr hr'
  have i₀ : Fin (shearLink L₁ v).numComponents := ⟨0, by
    rw [show (shearLink L₁ v).numComponents = 1 from (key hi₁ :)]; exact one_pos⟩
  have : Subsingleton (Fin (shearLink L₁ v).numComponents) := by
    rw [show (shearLink L₁ v).numComponents = 1 from (key hi₁ :)]; infer_instance
  have hgenval : ∀ s : D₁.WirtingerIndex, ∃ r, ¬ V₁.IsUnder i₀ r ∧
      N₁ i₀ r = Sum.elim D₁.arcGen D₁.circleGen s := by
    rintro (⟨c, s⟩ | k)
    · have hside : ∀ {l : Filter ℝ}, l.NeBot → l ≤ 𝓝[≠] V₁.time (c, false) → ∀ {y},
          (∀ᶠ u in l, N₁ (V₁.comp (c, false)) u = y) → ∃ r, ¬ V₁.IsUnder i₀ r ∧ N₁ i₀ r = y := by
        intro l _ hle y hy
        obtain ⟨u, hu, hu'⟩ := (hy.and ((V₁.eventually_not_isUnder _ _).filter_mono hle)).exists
        exact ⟨u, Subsingleton.elim (V₁.comp (c, false)) i₀ ▸ hu',
          Subsingleton.elim (V₁.comp (c, false)) i₀ ▸ hu⟩
      have hup : ¬ V₁.IsUnder i₀ (V₁.time (c, true)) := by
        have := V₁.not_isUnder_upper c 0
        rwa [Int.cast_zero, add_zero, Subsingleton.elim (V₁.comp (c, true)) i₀] at this
      fin_cases s
      · exact hside (nhdsLT_neBot _) (nhdsWithin_mono _ fun u (hu : u < _) => hu.ne) (hg₁.before c)
      · exact ⟨_, hup, by rw [Subsingleton.elim i₀ (V₁.comp (c, true))]; exact (hg₁.upper_left c).symm⟩
      · exact hside (nhdsGT_neBot _) (nhdsWithin_mono _ fun u (hu : _ < u) => hu.ne') (hg₁.after c)
      · exact ⟨_, hup, by
          rw [Subsingleton.elim i₀ (V₁.comp (c, true))]; exact (hg₁.upper_right c).symm⟩
    · refine ⟨0, ?_, ?_⟩
      · rintro ⟨c, -, hc, -⟩
        exact (f.symm k).2 (c, false) (hc.trans (Subsingleton.elim _ _))
      · rw [Subsingleton.elim i₀ (f.symm k).1, hfree (f.symm k), Equiv.apply_symm_apply]
        rfl
  have hgens : ∀ s t, Sum.elim D₁.arcGen D₁.circleGen s * Sum.elim D₁.arcGen D₁.circleGen t =
      Sum.elim D₁.arcGen D₁.circleGen t * Sum.elim D₁.arcGen D₁.circleGen s := fun s t => by
    obtain ⟨r, hr, hrs⟩ := hgenval s
    obtain ⟨r', hr', hrt⟩ := hgenval t
    rw [← hrs, ← hrt]
    exact hval i₀ r r' hr hr'
  have hconj : ∀ a : D₁.WirtingerGroup, (∀ s, a * Sum.elim D₁.arcGen D₁.circleGen s =
      Sum.elim D₁.arcGen D₁.circleGen s * a) → ∀ b, a * b = b * a := fun a ha b => by
    have := DFunLike.congr_fun (LinkDiagram.WirtingerGroup.hom_ext
      (φ := (MulAut.conj a).toMonoidHom) (ψ := MonoidHom.id _)
      (fun z => mul_inv_eq_iff_eq_mul.2 (ha (.inl z)))
      (fun k => mul_inv_eq_iff_eq_mul.2 (ha (.inr k)))) b
    exact mul_inv_eq_iff_eq_mul.1 this
  exact fun a b => hconj a (fun s => (hconj _ (hgens s) a).symm) b

end Canon.Knot
