import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Sphere.SweptCrossings
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Sphere.BentPassage
import Canon.Other.Proofs.LinkHomology.Khovanov.Resolution

/-!
# The top of a bent arc in a drawing

While the sine of the angle is positive the top of a bent arc passes over all that it meets, so at
each switched crossing it is the upper strand. The switched crossings thus follow each other along
the top in the order of their places on the axis, and the slots by which the top enters the first
and leaves the last of them are its ends.

## Main definitions

* `Link.FarArc.topTime`: the parameter of a switched crossing on the top;
* `Link.FarArc.IsTopNext`, `Link.FarArc.IsTopEnd`.

## Main results

* `Link.FarArc.IsTurnPair.onTop_strand_iff`, `Link.FarArc.IsTurnPair.topTime_lt_iff`;
* `Link.FarArc.IsTurnPair.oddPlace_ne_of_isTopNext`.
-/

noncomputable section

open Set Function Filter
open scoped ContDiff Topology
open Real (sin cos)

namespace Canon

open LinkHomology

namespace Link.FarArc

variable {L : Link} (F : L.FarArc) {D D' : LinkDiagram}

/-- The parameter of the upper strand of a crossing, counted from the start of the arc. -/
def topTime {K : Link} (V : D.Drawing K) (c : Fin D.numCrossings) : ℝ :=
  F.first + Int.fract ((V.strand (c, true)).2 - F.first)

/-- Two switched crossings follow each other along the top. -/
structure IsTopNext {K : Link} (V : D.Drawing K) (c c' : Fin D.numCrossings) : Prop where
  mem : c ∈ F.switched V
  mem' : c' ∈ F.switched V
  lt : F.topTime V c < F.topTime V c'
  notMem : ∀ c'' ∈ F.switched V, F.topTime V c'' ∉ Ioo (F.topTime V c) (F.topTime V c')

/-- The slot by which the top enters the first switched crossing or, with `e`, leaves the
last. -/
def IsTopEnd {K : Link} (V : D.Drawing K) (e : Bool)
    (p : MarkedPoint D.toUnorientedDiagram) : Prop :=
  ∃ c ∈ F.switched V,
    (∀ c' ∈ F.switched V,
      if e then F.topTime V c' ≤ F.topTime V c else F.topTime V c ≤ F.topTime V c') ∧
      p = .inl (c, if e then D.outSlot c true else D.inSlot c true)

/-- A top that has switched crossings has both ends. -/
theorem exists_isTopEnd {K : Link} (V : D.Drawing K) (h : (F.switched V).Nonempty) (e : Bool) :
    ∃ p, F.IsTopEnd V e p := by
  cases e
  · obtain ⟨c, hc, hmin⟩ := Finset.exists_min_image _ (F.topTime V) h
    exact ⟨_, c, hc, hmin, rfl⟩
  · obtain ⟨c, hc, hmax⟩ := Finset.exists_max_image _ (F.topTime V) h
    exact ⟨_, c, hc, hmax, rfl⟩

variable {F} {a b θ : ℝ} {d : ℝ → ℝ} {hd : ContDiff ℝ ∞ d} {hf : F.Fits θ d}

/-- A map of crossings that keeps signs, switched crossings and their order along the top carries
the ends of the top along. -/
theorem IsTopEnd.map {K K' : Link} {V : D.Drawing K} {V' : D'.Drawing K'} {e : Bool}
    {p : MarkedPoint D.toUnorientedDiagram} (hp : F.IsTopEnd V e p)
    (σ : Fin D.numCrossings → Fin D'.numCrossings)
    (f : Fin D.numFreeCircles → MarkedPoint D'.toUnorientedDiagram)
    (hσ : (F.switched V).image σ = F.switched V')
    (hpos : ∀ c ∈ F.switched V, D'.isPositive (σ c) = D.isPositive c)
    (hord : ∀ c ∈ F.switched V, ∀ c' ∈ F.switched V,
      F.topTime V c ≤ F.topTime V c' → F.topTime V' (σ c) ≤ F.topTime V' (σ c')) :
    F.IsTopEnd V' e (mapPoint σ f p) := by
  obtain ⟨c, hc, hext, rfl⟩ := hp
  refine ⟨σ c, hσ ▸ Finset.mem_image_of_mem σ hc, fun c' hc' => ?_, ?_⟩
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (hσ.symm ▸ hc')
    cases e
    · exact hord c hc x hx (hext x hx)
    · exact hord x hx c hc (hext x hx)
  · simp [mapPoint, LinkDiagram.inSlot, LinkDiagram.outSlot, hpos c hc]

namespace IsTurnPair

variable (h : F.IsTurnPair a b)

include h

theorem injOn_top : InjOn (fun t => L.curve F.component t 0) (Icc a b) := by
  rcases h.strictMonoOn_or_strictAntiOn (p := a) (q := b) h.first_lt.le h.lt_last.le
    (fun ha => lt_irrefl _ ha.1) (fun hb => lt_irrefl _ hb.2) with hm | hm <;> exact hm.injOn

/-- Off the turns a leg and the top are apart, and the top is higher at the end. -/
private theorem lt_of_leg {e p q : ℝ} (he : e ∈ ({F.first, F.last} : Set ℝ))
    (hS : ∀ t ∈ uIcc e p, t ∈ Icc F.first F.last ∧ t ∉ Icc a b)
    (hex : ∀ t ∈ uIcc e p, ∃ r ∈ Icc a b, L.curve F.component r 0 = L.curve F.component t 0)
    (hq : q ∈ Icc a b) (hpq : L.curve F.component p 0 = L.curve F.component q 0) :
    L.curve F.component p 1 < L.curve F.component q 1 := by
  set x := fun t => L.curve F.component t 0 with hxdef
  set y := fun t => L.curve F.component t 1 with hydef
  have harc : ∀ {r}, r ∈ Icc a b → r ∈ Ioo F.first F.last := fun hr =>
    ⟨h.first_lt.trans_le hr.1, hr.2.trans_lt h.lt_last⟩
  have hne : ∀ t ∈ uIcc e p, ∀ r ∈ Icc a b, x r = x t → y r ≠ y t := by
    intro t ht r hr hxe hye
    obtain ⟨ht₁, ht₂⟩ := hS t ht
    have hz : L.curve F.component t 2 = 0 := by
      rcases ht₁.1.eq_or_lt with e₁ | e₁
      · exact e₁ ▸ (F.eventually_on_axis _ (.inl rfl)).self_of_nhds.2
      rcases ht₁.2.eq_or_lt with e₂ | e₂
      · exact e₂ ▸ (F.eventually_on_axis _ (.inr rfl)).self_of_nhds.2
      exact F.apply_two t ⟨e₁, e₂⟩
    obtain ⟨-, k, hk⟩ := L.eq_imp F.component F.component r t (by
      ext l
      fin_cases l
      exacts [hxe, hye, (F.apply_two r (harc hr)).trans hz.symm])
    have hk₁ : (-1 : ℝ) < k := by linarith [(harc hr).2, ht₁.1, F.last_lt]
    have hk₂ : (k : ℝ) < 1 := by linarith [(harc hr).1, ht₁.2, F.last_lt]
    norm_cast at hk₁ hk₂
    obtain rfl : k = 0 := by omega
    exact ht₂ (by rwa [show t = r by simpa using hk])
  have hcont : ∀ j : Fin 3, Continuous fun t => L.curve F.component t j := fun j =>
    (contDiff_euclidean.1 (L.smooth F.component) j).continuous
  set K : (ℝ → ℝ → Prop) → Set ℝ := fun R =>
    Prod.fst '' {z : ℝ × ℝ | z ∈ uIcc e p ×ˢ Icc a b ∧ x z.2 = x z.1 ∧ R (y z.1) (y z.2)}
  have hclosed : ∀ R : ℝ → ℝ → Prop, IsClosed {z : ℝ × ℝ | R (y z.1) (y z.2)} →
      IsClosed (K R) := fun R hR => by
    refine (IsCompact.image ?_ continuous_fst).isClosed
    exact (isCompact_uIcc.prod isCompact_Icc).inter_right
      ((isClosed_eq ((hcont 0).comp continuous_snd) ((hcont 0).comp continuous_fst)).inter hR)
  have h₁ : IsClosed (K fun u v => u ≤ v) := hclosed (fun u v => u ≤ v) (isClosed_le
    ((hcont 1).comp continuous_fst) ((hcont 1).comp continuous_snd))
  have h₂ : IsClosed (K fun u v => v ≤ u) := hclosed (fun u v => v ≤ u) (isClosed_le
    ((hcont 1).comp continuous_snd) ((hcont 1).comp continuous_fst))
  by_contra hlt
  obtain ⟨t, -, ⟨⟨t₁, r₁⟩, ⟨⟨ht₁, hr₁⟩, hx₁, hy₁⟩, rfl⟩,
      ⟨⟨t₂, r₂⟩, ⟨⟨ht₂, hr₂⟩, hx₂, hy₂⟩, rfl⟩⟩ :=
    isPreconnected_closed_iff.1 isPreconnected_uIcc (K fun u v => u ≤ v) (K fun u v => v ≤ u)
      h₁ h₂ (fun t ht => by
        obtain ⟨r, hr, hrx⟩ := hex t ht
        exact (le_total (y t) (y r)).imp (fun hy => ⟨(t, r), ⟨⟨ht, hr⟩, hrx, hy⟩, rfl⟩)
          fun hy => ⟨(t, r), ⟨⟨ht, hr⟩, hrx, hy⟩, rfl⟩)
      (by
        obtain ⟨r, hr, hrx⟩ := hex e left_mem_uIcc
        refine ⟨e, left_mem_uIcc, (e, r), ⟨⟨left_mem_uIcc, hr⟩, hrx, ?_⟩, rfl⟩
        show y e ≤ y r
        rw [show y e = 0 from (F.eventually_on_axis e he).self_of_nhds.1]
        exact F.apply_one_nonneg r (harc hr))
      ⟨p, right_mem_uIcc, (p, q), ⟨⟨right_mem_uIcc, hq⟩, hpq.symm, not_lt.1 hlt⟩, rfl⟩
  obtain rfl : r₂ = r₁ := h.injOn_top hr₂ hr₁ (hx₂.trans hx₁.symm)
  exact hne _ ht₁ _ hr₁ hx₁ (le_antisymm hy₂ hy₁)

/-- Over each place that it reaches a leg is nearer to the axis than the top. -/
theorem apply_one_lt {p q : ℝ} (hp : p ∈ Ioo F.first F.last) (hp' : p ∉ Ioo a b)
    (hq : q ∈ Ioo a b) (he : L.curve F.component p 0 = L.curve F.component q 0) :
    L.curve F.component p 1 < L.curve F.component q 1 := by
  set x := fun t => L.curve F.component t 0 with hxdef
  have hqI := Ioo_subset_Icc_self hq
  have hxc : Continuous x := F.contDiff_axisCoord.continuous
  have hf₀ : |x F.first| = F.radius := F.abs_apply_zero_ends (.inl rfl)
  have ha := h.radius_lt_abs_left (t := a) ⟨h.first_lt, le_rfl⟩
  have hb := h.radius_lt_abs_right (t := b) ⟨le_rfl, h.lt_last⟩
  rw [F.apply_zero_last] at hb
  have hmid : x F.first ∈ uIcc (x a) (x b) := by
    rcases (abs_eq F.radius_pos.le).1 hf₀ with e | e
    · refine mem_uIcc.2 (.inr ⟨?_, ?_⟩)
      · nlinarith [hb.2, F.radius_pos]
      · have : 0 < x a := by nlinarith [ha.2, F.radius_pos]
        linarith [ha.1, abs_of_pos this]
    · refine mem_uIcc.2 (.inl ⟨?_, ?_⟩)
      · have : x a < 0 := by nlinarith [ha.2, F.radius_pos]
        linarith [ha.1, abs_of_neg this]
      · nlinarith [hb.2, F.radius_pos]
  have hmid' : x F.last ∈ uIcc (x a) (x b) := by
    rw [show x F.last = -x F.first from F.apply_zero_last]
    rcases (abs_eq F.radius_pos.le).1 hf₀ with e | e
    · refine mem_uIcc.2 (.inr ⟨?_, ?_⟩)
      · have : x b < 0 := by nlinarith [hb.2, F.radius_pos]
        linarith [hb.1, abs_of_neg this]
      · nlinarith [ha.2, F.radius_pos]
    · refine mem_uIcc.2 (.inl ⟨?_, ?_⟩)
      · nlinarith [ha.2, F.radius_pos]
      · have : 0 < x b := by nlinarith [hb.2, F.radius_pos]
        linarith [hb.1, abs_of_pos this]
  have hex : ∀ {v : ℝ}, v ∈ uIcc (x a) (x b) → ∃ r ∈ Icc a b, x r = v := fun hv => by
    obtain ⟨r, hr, hrv⟩ := intermediate_value_uIcc hxc.continuousOn hv
    exact ⟨r, uIcc_of_le h.lt.le ▸ hr, hrv⟩
  rcases le_or_gt p a with hpa | hpa
  · have hlt : p < a := hpa.lt_of_ne fun e => hq.1.ne'
      (h.injOn_top hqI ⟨le_rfl, h.lt.le⟩ (by rw [← e]; exact he.symm))
    refine h.lt_of_leg (e := F.first) (.inl rfl) (fun t ht => ?_) (fun t ht => ?_) hqI he <;>
      rw [uIcc_of_le hp.1.le] at ht
    · exact ⟨⟨ht.1, ht.2.trans hp.2.le⟩, fun h' => (ht.2.trans_lt hlt).not_ge h'.1⟩
    · refine hex (uIcc_subset_uIcc hmid left_mem_uIcc ?_)
      have hm := h.mono_left
      rcases hm with hm | hm
      · exact Icc_subset_uIcc (hm.monotoneOn.mapsTo_Icc ⟨ht.1, ht.2.trans hlt.le⟩)
      · exact Icc_subset_uIcc' (hm.antitoneOn.mapsTo_Icc ⟨ht.1, ht.2.trans hlt.le⟩)
  · have hbp : b ≤ p := not_lt.1 fun h' => hp' ⟨hpa, h'⟩
    have hlt : b < p := hbp.lt_of_ne fun e => hq.2.ne
      (h.injOn_top hqI ⟨h.lt.le, le_rfl⟩ (by rw [e]; exact he.symm))
    refine h.lt_of_leg (e := F.last) (.inr rfl) (fun t ht => ?_) (fun t ht => ?_) hqI he <;>
      rw [uIcc_of_ge hp.2.le] at ht
    · exact ⟨⟨hp.1.le.trans ht.1, ht.2⟩, fun h' => (hlt.trans_le ht.1).not_ge h'.2⟩
    · refine hex (uIcc_subset_uIcc hmid' right_mem_uIcc ?_)
      rcases h.mono_right with hm | hm
      · exact Icc_subset_uIcc' (hm.monotoneOn.mapsTo_Icc ⟨hlt.le.trans ht.1, ht.2⟩)
      · exact Icc_subset_uIcc (hm.antitoneOn.mapsTo_Icc ⟨hlt.le.trans ht.1, ht.2⟩)

/-- Where the sine of the angle is positive the top passes over all that it meets. -/
theorem bentCurve_lt_of_onTop (hd : ContDiff ℝ ∞ d) (hf : F.Fits θ d) (hs : 0 < sin θ)
    {u w : Fin L.numComponents × ℝ} (hu : F.OnTop a b u.1 u.2) (hne : ¬SameParam u w)
    (he : (F.bentLink θ d hd hf).shadow u.1 u.2 = (F.bentLink θ d hd hf).shadow w.1 w.2) :
    F.bentCurve θ d w.1 w.2 2 < F.bentCurve θ d u.1 u.2 2 := by
  have hua := h.onArc_of_onTop hu
  rw [F.bentCurve_apply_two_of_onArc hua]
  by_cases hwa : F.OnArc w.1 w.2
  · obtain ⟨he₀, -, -, -⟩ := h.zero_of_meets hua hwa hne he
    obtain ⟨hui, k, hk⟩ := hu
    obtain ⟨hwi, m, hm, hmL⟩ := F.exists_eq_of_onArc hwa
    have hui' : u.1 = F.component := Fin.ext hui
    have hkL : L.curve u.1 u.2 = L.curve F.component (u.2 + k) := by
      rw [L.curve_add_int, hui']
    rw [hkL, hmL] at he₀
    rw [F.bentCurve_apply_two_of_onArc hwa, hkL, hmL]
    refine mul_lt_mul_of_pos_left (h.apply_one_lt hm (fun hm' => hne ?_) hk he₀.symm) hs
    have e := h.injOn_top (Ioo_subset_Icc_self hk) (Ioo_subset_Icc_self hm') he₀
    exact ⟨hui'.trans hwi.symm, k - m, by push_cast; linarith⟩
  · obtain ⟨-, -, hy, -, -⟩ := F.top_of_meets hua hwa he
    have hsq := F.sq_lt_sq_of_meets hf hua hwa (congrArg Prod.fst he) (congrArg Prod.snd he)
    rw [F.bentCurve_apply_two_of_onArc hua, hy] at hsq
    rw [hy]
    exact (le_abs_self _).trans_lt
      (abs_lt_of_sq_lt_sq hsq (mul_pos hs (F.radius_pos.trans F.radius_lt_height)).le)

variable (hs : 0 < sin θ) (V : D.Drawing (F.bentLink θ d hd hf))

include hs

/-- At a switched crossing the top is the upper strand. -/
theorem onTop_strand_iff {c : Fin D.numCrossings} (hc : c ∈ F.switched V) {β : Bool} :
    F.OnTop a b (V.strand (c, β)).1 (V.strand (c, β)).2 ↔ β = true := by
  have key : ∀ γ, F.OnTop a b (V.strand (c, γ)).1 (V.strand (c, γ)).2 → γ = true := by
    intro γ hγ
    by_contra hne
    obtain rfl : γ = false := by simpa using hne
    refine (h.bentCurve_lt_of_onTop hd hf hs (u := V.strand (c, false))
      (w := V.strand (c, true)) hγ (fun e => ?_) (V.meets c).symm).not_gt (V.higher c)
    simpa using V.injective (Link.param_eq_of_mem_Ico (V.strand_mem _) (V.strand_mem _) e)
  refine ⟨key β, ?_⟩
  rintro rfl
  obtain ⟨γ, hγ⟩ := (h.isTopCrossing_iff V).2 hc
  exact key γ hγ ▸ hγ

omit hs in
private theorem topTime_eq {c : Fin D.numCrossings} {k : ℤ}
    (hk : (V.strand (c, true)).2 + k ∈ Ioo a b) :
    F.topTime V c = (V.strand (c, true)).2 + k := by
  have hfr : Int.fract ((V.strand (c, true)).2 - F.first) =
      (V.strand (c, true)).2 + k - F.first := by
    rw [← Int.fract_add_intCast _ k, Int.fract_eq_self.2 ⟨?_, ?_⟩]
    · ring
    · linarith [h.first_lt, hk.1]
    · linarith [h.lt_last, hk.2, F.last_lt]
  rw [topTime, hfr]
  ring

/-- The time of a switched crossing is that of its upper strand, on the top. -/
theorem topTime_spec {c : Fin D.numCrossings} (hc : c ∈ F.switched V) :
    F.topTime V c ∈ Ioo a b ∧
      SameParam (n := L.numComponents) (V.strand (c, true)) (F.component, F.topTime V c) := by
  obtain ⟨hi, k, hk⟩ := (h.onTop_strand_iff hs V hc).2 rfl
  rw [h.topTime_eq V hk]
  exact ⟨hk, Fin.ext hi, k, rfl⟩

/-- At its time the top is over its crossing. -/
theorem apply_zero_topTime {c : Fin D.numCrossings} (hc : c ∈ F.switched V) :
    L.curve F.component (F.topTime V c) 0 = (V.crossingPoint c).1 := by
  obtain ⟨-, h₁, k, hk⟩ := h.topTime_spec hs V hc
  simp only at h₁ hk
  rw [← V.shadow_strand c true, hk, L.curve_add_int, ← h₁]
  exact (F.bentCurve_apply_zero θ d _ _).symm

/-- Switched crossings have different times. -/
theorem topTime_injOn : InjOn (F.topTime V) (F.switched V) := fun c hc c' hc' e =>
  h.crossingPoint_fst_injOn V hc hc' (by
    show (V.crossingPoint c).1 = (V.crossingPoint c').1
    rw [← h.apply_zero_topTime hs V hc, ← h.apply_zero_topTime hs V hc', e])

/-- The order along the top is that along the axis, in the direction from `a` to `b`. -/
theorem topTime_lt_iff {c c' : Fin D.numCrossings} (hc : c ∈ F.switched V)
    (hc' : c' ∈ F.switched V) : F.topTime V c < F.topTime V c' ↔
      0 < ((V.crossingPoint c').1 - (V.crossingPoint c).1) *
        (L.curve F.component b 0 - L.curve F.component a 0) := by
  rw [← h.apply_zero_topTime hs V hc, ← h.apply_zero_topTime hs V hc']
  have hu := Ioo_subset_Icc_self (h.topTime_spec hs V hc).1
  have hu' := Ioo_subset_Icc_self (h.topTime_spec hs V hc').1
  have hla : a ∈ Icc a b := left_mem_Icc.2 h.lt.le
  have hlb : b ∈ Icc a b := right_mem_Icc.2 h.lt.le
  rcases h.strictMonoOn_or_strictAntiOn (p := a) (q := b) h.first_lt.le h.lt_last.le
    (fun ha => lt_irrefl _ ha.1) (fun hb => lt_irrefl _ hb.2) with hm | hm
  · rw [mul_pos_iff_of_pos_right (sub_pos.2 (hm hla hlb h.lt)), sub_pos]
    exact (hm.lt_iff_lt hu hu').symm
  · have hneg : L.curve F.component b 0 - L.curve F.component a 0 < 0 :=
      sub_neg.2 (hm hla hlb h.lt)
    rw [← hm.lt_iff_gt hu' hu, ← sub_neg]
    refine ⟨fun hlt => mul_pos_of_neg_of_neg hlt hneg, fun hpos => ?_⟩
    exact ((mul_pos_iff.1 hpos).resolve_left fun hp => hp.2.not_ge hneg.le).1

/-- Switched crossings at the same place on the axis have the same time. -/
theorem topTime_eq_of_fst_eq {θ' : ℝ} {d' : ℝ → ℝ} {hd' : ContDiff ℝ ∞ d'}
    {hf' : F.Fits θ' d'} (hs' : 0 < sin θ') (V' : D'.Drawing (F.bentLink θ' d' hd' hf'))
    {c : Fin D.numCrossings} {c' : Fin D'.numCrossings} (hc : c ∈ F.switched V)
    (hc' : c' ∈ F.switched V') (he : (V'.crossingPoint c').1 = (V.crossingPoint c).1) :
    F.topTime V' c' = F.topTime V c :=
  h.injOn_top (Ioo_subset_Icc_self (h.topTime_spec hs' V' hc').1)
    (Ioo_subset_Icc_self (h.topTime_spec hs V hc).1)
    ((h.apply_zero_topTime hs' V' hc').trans (he.trans (h.apply_zero_topTime hs V hc).symm))

/-- Drawings with the same order of switched crossings along the axis have the same order along
the top. -/
theorem topTime_lt_iff_of_fst_lt_iff {θ' : ℝ} {d' : ℝ → ℝ} {hd' : ContDiff ℝ ∞ d'}
    {hf' : F.Fits θ' d'} (hs' : 0 < sin θ') (V' : D'.Drawing (F.bentLink θ' d' hd' hf'))
    {c c₁ : Fin D.numCrossings} {c' c₁' : Fin D'.numCrossings} (hc : c ∈ F.switched V)
    (hc₁ : c₁ ∈ F.switched V) (hc' : c' ∈ F.switched V') (hc₁' : c₁' ∈ F.switched V')
    (hlt : (V'.crossingPoint c').1 < (V'.crossingPoint c₁').1 ↔
      (V.crossingPoint c).1 < (V.crossingPoint c₁).1)
    (hgt : (V'.crossingPoint c₁').1 < (V'.crossingPoint c').1 ↔
      (V.crossingPoint c₁).1 < (V.crossingPoint c).1) :
    F.topTime V' c' < F.topTime V' c₁' ↔ F.topTime V c < F.topTime V c₁ := by
  rw [h.topTime_lt_iff hs V hc hc₁, h.topTime_lt_iff hs' V' hc' hc₁', mul_pos_iff, mul_pos_iff]
  simp only [sub_pos, sub_neg, hlt, hgt]

/-- Each end of the top is unique. -/
theorem isTopEnd_unique {e : Bool} {p q : MarkedPoint D.toUnorientedDiagram}
    (hp : F.IsTopEnd V e p) (hq : F.IsTopEnd V e q) : p = q := by
  obtain ⟨c, hc, hcm, rfl⟩ := hp
  obtain ⟨c', hc', hcm', rfl⟩ := hq
  have h₁ := hcm c' hc'
  have h₂ := hcm' c hc
  obtain rfl : c = c' := h.topTime_injOn hs V hc hc' (by
    cases e
    · exact le_antisymm h₁ h₂
    · exact le_antisymm h₂ h₁)
  rfl

/-- A visit on the top is that of the upper strand of a switched crossing, at its time. -/
theorem visit_of_mem_top {x : Fin D.numCrossings × Bool} {u : ℝ} (hu : u ∈ Ioo a b)
    (hx : SameParam (n := L.numComponents) (V.strand x) (F.component, u)) :
    x.1 ∈ F.switched V ∧ x.2 = true ∧ F.topTime V x.1 = u := by
  obtain ⟨h₁, k, hk⟩ := hx
  simp only at h₁ hk
  have hon : F.OnTop a b (V.strand x).1 (V.strand x).2 := ⟨congrArg Fin.val h₁, k, hk ▸ hu⟩
  have hsw : x.1 ∈ F.switched V :=
    (F.mem_switched_iff_onArc V).2 ⟨x.2, h.onArc_of_onTop hon⟩
  have htrue := (h.onTop_strand_iff hs V hsw).1 hon
  obtain ⟨c, β⟩ := x
  obtain rfl : β = true := htrue
  exact ⟨hsw, rfl, (h.topTime_eq V (hk ▸ hu)).trans hk.symm⟩

/-- Switched crossings that follow each other along the top are at places of different parity. -/
theorem oddPlace_ne_of_isTopNext {c c' : Fin D.numCrossings} (hn : F.IsTopNext V c c') :
    F.oddPlace V c ≠ F.oddPlace V c' := by
  set P := L.curve F.component b 0 - L.curve F.component a 0
  set x := fun c => (V.crossingPoint c).1
  have hbetween : ∀ z ∈ F.switched V, (x z - x c) * (x c' - x z) ≤ 0 := by
    intro z hz
    by_contra hpos
    have hP : 0 < (x c' - x c) * P := (h.topTime_lt_iff hs V hn.mem hn.mem').1 hn.lt
    have h₁ : 0 < (x z - x c) * P := by
      rcases mul_pos_iff.1 (not_le.1 hpos) with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;> nlinarith
    have h₂ : 0 < (x c' - x z) * P := by
      rcases mul_pos_iff.1 (not_le.1 hpos) with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;> nlinarith
    exact hn.notMem z hz
      ⟨(h.topTime_lt_iff hs V hn.mem hz).2 h₁, (h.topTime_lt_iff hs V hz hn.mem').2 h₂⟩
  have hodd : ∀ u v, u ∈ F.switched V → x u < x v →
      (∀ z ∈ F.switched V, (x z - x u) * (x v - x z) ≤ 0) →
      F.oddPlace V v = !F.oddPlace V u := by
    intro u v hu huv hbtw
    have hins : (F.switched V).filter (fun z => x z < x v) =
        insert u ((F.switched V).filter fun z => x z < x u) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_insert]
      refine ⟨fun ⟨hz, hzv⟩ => or_iff_not_imp_left.2 fun hne => ⟨hz, ?_⟩, ?_⟩
      · have hne' : x z ≠ x u := fun e => hne (h.crossingPoint_fst_injOn V hz hu e)
        rcases hne'.lt_or_gt with hlt | hgt
        · exact hlt
        · exact absurd (hbtw z hz) (not_le.2 (mul_pos (sub_pos.2 hgt) (sub_pos.2 hzv)))
      · rintro (rfl | ⟨hz, hzu⟩)
        exacts [⟨hu, huv⟩, ⟨hz, hzu.trans huv⟩]
    rw [oddPlace, oddPlace, hins, Finset.card_insert_of_notMem (by simp), ← decide_not]
    exact decide_eq_decide.2 Nat.odd_add_one
  have hne : x c ≠ x c' := fun e =>
    hn.lt.ne (congrArg (F.topTime V) (h.crossingPoint_fst_injOn V hn.mem hn.mem' e))
  rcases hne.lt_or_gt with hlt | hgt
  · rw [hodd c c' hn.mem hlt hbetween]
    simp
  · rw [hodd c' c hn.mem' hgt fun z hz => by linarith [hbetween z hz]]
    simp

end IsTurnPair

end Link.FarArc

end Canon
