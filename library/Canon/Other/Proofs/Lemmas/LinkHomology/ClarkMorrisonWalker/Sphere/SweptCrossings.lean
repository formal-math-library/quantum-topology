import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Sphere.SweepPlan
import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.SwitchedDrawing
import Canon.Other.Proofs.Lemmas.Knot.Drawing.Edges
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.DrawingPiece

/-!
# The crossings of a bent arc

In a drawing of a link with a bent far arc the crossings are those of the rest, at the same places
at all times, and those of the arc, which lie on the image `y = H A(x)` of the top. The bend with
the opposite angle has the same projection and, at the crossings of the arc alone, the opposite
order of heights.

## Main definitions

* `Link.FarArc.restCrossings`, `Link.FarArc.switched`;
* `Link.FarArc.oddPlace`, `Link.FarArc.switchedWrithe`;
* `Link.FarArc.switching`, `Link.FarArc.IsBend.switching`.

## Main results

* `Link.FarArc.mem_switched_iff_onArc`, `Link.FarArc.IsTurnPair.isTopCrossing_iff`;
* `Link.FarArc.IsTurnPair.eq_height_of_mem_switched`;
* `Link.FarArc.IsTurnPair.switched_eq_empty`.
-/

noncomputable section

open Set Function
open scoped ContDiff
open Real (sin cos)

namespace Canon

namespace Link.FarArc

variable {L : Link} (F : L.FarArc) {D D' : LinkDiagram}

/-- The places where the rest of the link crosses itself. -/
def restCrossings : Set (ℝ × ℝ) :=
  {q | ∃ u v : Fin L.numComponents × ℝ, ¬F.OnArc u.1 u.2 ∧ ¬F.OnArc v.1 v.2 ∧ ¬SameParam u v ∧
    L.shadow u.1 u.2 = q ∧ L.shadow v.1 v.2 = q}

open Classical in
/-- The crossings that are not crossings of the rest. -/
def switched {K : Link} (V : D.Drawing K) : Finset (Fin D.numCrossings) :=
  Finset.univ.filter fun c => V.crossingPoint c ∉ F.restCrossings

/-- Whether a crossing has an odd number of switched ones before it along the axis. -/
def oddPlace {K : Link} (V : D.Drawing K) (c : Fin D.numCrossings) : Bool :=
  decide (Odd ((F.switched V).filter fun c' => (V.crossingPoint c').1 < (V.crossingPoint c).1).card)

/-- The sum of the signs of the switched crossings. -/
def switchedWrithe {K : Link} (V : D.Drawing K) : ℤ :=
  ∑ c ∈ F.switched V, if D.isPositive c then 1 else -1

theorem mem_switched {K : Link} (V : D.Drawing K) {c : Fin D.numCrossings} :
    c ∈ F.switched V ↔ V.crossingPoint c ∉ F.restCrossings := by
  simp [switched]

/-- A crossing at the same place is switched alike. -/
theorem mem_switched_congr {K K' : Link} (V : D.Drawing K) (V' : D'.Drawing K')
    {c : Fin D.numCrossings} {c' : Fin D'.numCrossings}
    (h : V'.crossingPoint c' = V.crossingPoint c) : c' ∈ F.switched V' ↔ c ∈ F.switched V := by
  rw [mem_switched, mem_switched, h]

section Corresponding

variable {K K' : Link} (V : D.Drawing K) (V' : D'.Drawing K')
  (e : Fin D.numCrossings ≃ Fin D'.numCrossings)

/-- Drawings with crossings at the same places have the same switched ones. -/
theorem switched_map (he : ∀ c, V'.crossingPoint (e c) = V.crossingPoint c) :
    F.switched V' = (F.switched V).map e.toEmbedding := by
  ext c
  obtain ⟨c, rfl⟩ := e.surjective c
  rw [F.mem_switched_congr V V' (he c), Finset.mem_map_equiv, e.symm_apply_apply]

/-- They have them at places of the same parity. -/
theorem oddPlace_map (he : ∀ c, V'.crossingPoint (e c) = V.crossingPoint c)
    (c : Fin D.numCrossings) : F.oddPlace V' (e c) = F.oddPlace V c := by
  refine decide_eq_decide.2 (Iff.of_eq (congrArg Odd ?_))
  rw [F.switched_map V V' e he, Finset.filter_map, Finset.card_map]
  exact congrArg Finset.card (Finset.filter_congr fun c' _ => by simp [he])

end Corresponding

/-- Arc and rest are kept by whole turns. -/
theorem onArc_congr {u v : Fin L.numComponents × ℝ} (h : SameParam u v) :
    F.OnArc v.1 v.2 ↔ F.OnArc u.1 u.2 := by
  obtain ⟨h₁, k, hk⟩ := h
  rw [← h₁, hk]
  refine and_congr_right fun _ => ⟨fun ⟨m, hm⟩ => ⟨k + m, ?_⟩, fun ⟨m, hm⟩ => ⟨m - k, ?_⟩⟩
  · convert hm using 1
    push_cast
    ring
  · convert hm using 1
    push_cast
    ring

variable {θ : ℝ} {d : ℝ → ℝ} {hd : ContDiff ℝ ∞ d} {hf : F.Fits θ d}
  (V : D.Drawing (F.bentLink θ d hd hf))

/-- In a drawing of a bent arc the switched crossings are those with a strand on the arc. -/
theorem mem_switched_iff_onArc {c : Fin D.numCrossings} :
    c ∈ F.switched V ↔ ∃ β, F.OnArc (V.strand (c, β)).1 (V.strand (c, β)).2 := by
  rw [mem_switched]
  refine ⟨fun h => ?_, fun ⟨β, hβ⟩ hq => ?_⟩
  · by_contra hno
    push Not at hno
    refine h ⟨V.strand (c, true), V.strand (c, false), hno _, hno _, fun hs => ?_, ?_, ?_⟩
    · have e := Link.param_eq_of_mem_Ico (V.strand_mem (c, true)) (V.strand_mem (c, false)) hs
      simpa using V.injective e
    · rw [← V.shadow_strand c true]
      exact (F.shadow_bentLink_of_not_onArc (hno _)).symm
    · rw [← V.shadow_strand c false]
      exact (F.shadow_bentLink_of_not_onArc (hno _)).symm
  · obtain ⟨u, v, hu, hv, hne, hu', hv'⟩ := hq
    have key : ∀ w : Fin L.numComponents × ℝ, ¬F.OnArc w.1 w.2 →
        L.shadow w.1 w.2 = V.crossingPoint c →
        ∃ γ, γ ≠ β ∧ SameParam (V.strand (c, γ)) w := by
      intro w hw he
      obtain ⟨γ, hγ₁, n, hn⟩ := V.exists_strand_of_shadow_eq (i := w.1) (s := w.2) (x := c)
        ((F.shadow_bentLink_of_not_onArc hw).trans he)
      exact ⟨γ, fun e => hw ((F.onArc_congr ⟨hγ₁, n, hn⟩).2 (e ▸ hβ)), hγ₁, n, hn⟩
    obtain ⟨γ, hγ, hγu⟩ := key u hu hu'
    obtain ⟨γ', hγ', hγv⟩ := key v hv hv'
    obtain rfl : γ = γ' := by cases β <;> cases γ <;> cases γ' <;> simp_all
    exact hne (hγu.symm.trans hγv)

/-- At every crossing of the rest there is a crossing of the drawing. -/
theorem exists_crossingPoint_eq {q : ℝ × ℝ} (hq : q ∈ F.restCrossings) :
    ∃ c, V.crossingPoint c = q := by
  obtain ⟨u, v, hu, hv, hne, hu', hv'⟩ := hq
  have he : ∀ w : Fin L.numComponents × ℝ, ¬F.OnArc w.1 w.2 →
      (F.bentLink θ d hd hf).shadow w.1 w.2 = L.shadow w.1 w.2 :=
    fun w hw => F.shadow_bentLink_of_not_onArc hw
  obtain ⟨x, hx⟩ := V.exists_sameParam_strand (i := u.1) (t := u.2)
    ((F.bentLink θ d hd hf).isDoublePoint_of_eq (q := v) (p := u)
      (by rw [he u hu, he v hv, hu', hv'])
      fun ⟨e, k, hk⟩ => hne (SameParam.symm ⟨e, k, hk⟩))
  refine ⟨x.1, ?_⟩
  rw [← V.shadow_strand x.1 x.2, ← (F.bentLink θ d hd hf).shadow_eq_of_sameParam hx, ← hu', he u hu]

section Switching

theorem bentCurve_apply_two_of_onArc {i : Fin L.numComponents} {t : ℝ} (h : F.OnArc i t) :
    F.bentCurve θ d i t 2 = sin θ * L.curve i t 1 := by
  classical
  rw [bentCurve, if_pos h]
  simp [bendPoint]

theorem bentCurve_of_not_onArc {i : Fin L.numComponents} {t : ℝ} (h : ¬F.OnArc i t) :
    F.bentCurve θ d i t = L.curve i t := by
  classical
  rw [bentCurve, if_neg h]

/-- Where the arc is over a point of the rest it is the farther one from the plane. -/
theorem sq_lt_sq_of_meets (hf : F.Fits θ d) {i j : Fin L.numComponents} {s t : ℝ}
    (hi : F.OnArc i s) (hj : ¬F.OnArc j t)
    (h₀ : F.bentCurve θ d i s 0 = F.bentCurve θ d j t 0)
    (h₁ : F.bentCurve θ d i s 1 = F.bentCurve θ d j t 1) :
    F.bentCurve θ d j t 2 ^ 2 < F.bentCurve θ d i s 2 ^ 2 := by
  have hlt : ‖F.bentCurve θ d j t‖ < ‖F.bentCurve θ d i s‖ := by
    rw [F.bentCurve_of_not_onArc hj]
    exact (F.norm_le_of_not_onArc hj).trans_lt (F.norm_lt_norm_bentCurve hf hi)
  have := pow_lt_pow_left₀ hlt (norm_nonneg _) two_ne_zero
  simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, h₀, h₁]
    at this
  linarith

variable {θ' : ℝ} {hf' : F.Fits θ' d}

/-- The opposite angle reverses the order of heights at a meeting with the arc. -/
theorem bentCurve_lt_of_neg (hs : sin θ' = -sin θ) (hf : F.Fits θ d)
    {u w : Fin L.numComponents × ℝ}
    (h₀ : F.bentCurve θ d u.1 u.2 0 = F.bentCurve θ d w.1 w.2 0)
    (h₁ : F.bentCurve θ d u.1 u.2 1 = F.bentCurve θ d w.1 w.2 1)
    (hlt : F.bentCurve θ d u.1 u.2 2 < F.bentCurve θ d w.1 w.2 2)
    (harc : F.OnArc u.1 u.2 ∨ F.OnArc w.1 w.2) :
    F.bentCurve θ' d w.1 w.2 2 < F.bentCurve θ' d u.1 u.2 2 := by
  have hneg : ∀ {v : Fin L.numComponents × ℝ}, F.OnArc v.1 v.2 →
      F.bentCurve θ' d v.1 v.2 2 = -F.bentCurve θ d v.1 v.2 2 := fun hv => by
    rw [F.bentCurve_apply_two_of_onArc hv, F.bentCurve_apply_two_of_onArc hv, hs, neg_mul]
  have hkeep : ∀ {v : Fin L.numComponents × ℝ}, ¬F.OnArc v.1 v.2 →
      F.bentCurve θ' d v.1 v.2 2 = F.bentCurve θ d v.1 v.2 2 := fun hv => by
    rw [F.bentCurve_of_not_onArc hv, F.bentCurve_of_not_onArc hv]
  by_cases hu : F.OnArc u.1 u.2 <;> by_cases hw : F.OnArc w.1 w.2
  · rw [hneg hu, hneg hw]
    linarith
  · have := F.sq_lt_sq_of_meets hf hu hw h₀ h₁
    rw [hneg hu, hkeep hw]
    nlinarith
  · have := F.sq_lt_sq_of_meets hf hw hu h₀.symm h₁.symm
    rw [hkeep hu, hneg hw]
    nlinarith
  · exact absurd harc (by tauto)

/-- The link bent with the opposite angle switches the crossings of the arc. -/
def switching {U : Finset (Fin D.numCrossings)} (hU : F.switched V = U) (hc : cos θ' = cos θ)
    (hs : sin θ' = -sin θ) : V.Switching U (F.bentLink θ' d hd hf') where
  component := Equiv.refl (Fin L.numComponents)
  shadow_eq i := funext fun t => by
    classical
    show (F.bentCurve θ' d i t 0, F.bentCurve θ' d i t 1) =
      (F.bentCurve θ d i t 0, F.bentCurve θ d i t 1)
    unfold bentCurve
    split_ifs <;> simp [bendPoint, hc]
  lt c := by
    subst hU
    obtain ⟨hx, hy⟩ := Prod.ext_iff.1 (V.meets c)
    show F.bentCurve θ' d (V.strand _).1 (V.strand _).2 2 <
      F.bentCurve θ' d (V.strand _).1 (V.strand _).2 2
    by_cases hmem : c ∈ F.switched V
    · rw [show LinkDiagram.switchVisits (F.switched V) (c, false) = (c, true) by
          simp [LinkDiagram.switchVisits, hmem],
        show LinkDiagram.switchVisits (F.switched V) (c, true) = (c, false) by
          simp [LinkDiagram.switchVisits, hmem]]
      obtain ⟨β, hβ⟩ := (F.mem_switched_iff_onArc V).1 hmem
      refine F.bentCurve_lt_of_neg hs hf hx.symm hy.symm (V.higher c) ?_
      cases β
      exacts [.inl hβ, .inr hβ]
    · rw [show LinkDiagram.switchVisits (F.switched V) (c, false) = (c, false) by
          simp [LinkDiagram.switchVisits, hmem],
        show LinkDiagram.switchVisits (F.switched V) (c, true) = (c, true) by
          simp [LinkDiagram.switchVisits, hmem]]
      have hno : ∀ β, ¬F.OnArc (L := L) (V.strand (c, β)).1 (V.strand (c, β)).2 := fun β hβ =>
        hmem ((F.mem_switched_iff_onArc V).2 ⟨β, hβ⟩)
      have e : ∀ β, F.bentCurve θ' d (V.strand (c, β)).1 (V.strand (c, β)).2 =
          (F.bentLink θ d hd hf).curve (V.strand (c, β)).1 (V.strand (c, β)).2 := fun β =>
        (F.bentCurve_of_not_onArc (hno β)).trans (F.bentCurve_of_not_onArc (hno β)).symm
      rw [e, e]
      exact V.higher c

end Switching

namespace IsTurnPair

variable {F} {a b : ℝ} (h : F.IsTurnPair a b)

include h

/-- Of two points of the arc in one place on the axis one is on the top. -/
theorem mem_Ioo_of_apply_zero_eq {p q : ℝ} (hp : p ∈ Ioo F.first F.last)
    (hq : q ∈ Ioo F.first F.last) (hne : p ≠ q)
    (he : L.curve F.component p 0 = L.curve F.component q 0) : p ∈ Ioo a b ∨ q ∈ Ioo a b := by
  have hopp : ∀ {u v : ℝ}, u ∈ Ioo F.first F.last → v ∈ Ioo F.first F.last → u ≤ a → b ≤ v →
      L.curve F.component u 0 ≠ L.curve F.component v 0 := by
    intro u v hu hv hua hvb he'
    have h₁ := (h.radius_lt_abs_left ⟨hu.1, hua⟩).2
    have h₂ := (h.radius_lt_abs_right ⟨hvb, hv.2⟩).2
    rw [F.apply_zero_last, ← he'] at h₂
    nlinarith
  by_contra hno
  simp only [Set.mem_Ioo, not_or, not_and_or, not_lt] at hno
  obtain ⟨hpa | hpb, hqa | hqb⟩ := hno
  · rcases h.mono_left with hm | hm <;>
      exact hne (hm.injOn ⟨hp.1.le, hpa⟩ ⟨hq.1.le, hqa⟩ he)
  · exact hopp hp hq hpa hqb he
  · exact hopp hq hp hqa hpb he.symm
  · rcases h.mono_right with hm | hm <;>
      exact hne (hm.injOn ⟨hpb, hp.2.le⟩ ⟨hqb, hq.2.le⟩ he)

/-- The switched crossings are those of the top. -/
theorem isTopCrossing_iff {c : Fin D.numCrossings} :
    F.IsTopCrossing a b V c ↔ c ∈ F.switched V := by
  rw [mem_switched_iff_onArc]
  refine ⟨fun ⟨β, hi, k, hk⟩ => ⟨β, Fin.ext hi, k, h.first_lt.trans hk.1, hk.2.trans h.lt_last⟩,
    fun ⟨β, hβ⟩ => ?_⟩
  have hv : ∀ γ, ((V.strand (c, γ)).2 : ℝ) ∈ Ico (0 : ℝ) 1 := fun γ => V.strand_mem _
  obtain ⟨e₁, k, hk, hkL⟩ := F.exists_eq_of_onArc hβ
  have hmeet : (F.bentLink θ d hd hf).shadow (V.strand (c, β)).1 (V.strand (c, β)).2 =
      (F.bentLink θ d hd hf).shadow (V.strand (c, !β)).1 (V.strand (c, !β)).2 :=
    (V.shadow_strand c β).trans (V.shadow_strand c !β).symm
  have top : ∀ γ (m : ℤ), (V.strand (c, γ)).1 = F.component →
      (V.strand (c, γ)).2 + m ∈ Ioo a b → F.IsTopCrossing a b V c :=
    fun γ m hi hm => ⟨γ, congrArg Fin.val hi, m, hm⟩
  by_cases hγ : F.OnArc (L := L) (V.strand (c, !β)).1 (V.strand (c, !β)).2
  · obtain ⟨e₂, m, hm, hmL⟩ := F.exists_eq_of_onArc hγ
    have hne : ¬((V.strand (c, β)).1 = (V.strand (c, !β)).1 ∧
        ∃ n : ℤ, (V.strand (c, !β)).2 = (V.strand (c, β)).2 + n) := fun e => by
      simpa using V.injective (Link.param_eq_of_mem_Ico (hv β) (hv !β) e)
    have hx := (h.zero_of_meets hβ hγ hne hmeet).1
    rw [hkL, hmL] at hx
    refine (h.mem_Ioo_of_apply_zero_eq hk hm (fun e => hne ⟨e₁.trans e₂.symm, k - m, ?_⟩)
      hx).elim (top β k e₁) (top (!β) m e₂)
    push_cast
    linarith
  · refine top β k e₁ (h.mem_Ioo_of_abs_le hk ?_)
    rw [← congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) hkL, (F.top_of_meets hβ hγ hmeet).1]
    exact F.abs_apply_zero_le hγ

/-- The switched crossings lie on the image of the top. -/
theorem eq_height_of_mem_switched {c : Fin D.numCrossings} (hc : c ∈ F.switched V) :
    (V.crossingPoint c).2 = F.height * (cos θ + d (V.crossingPoint c).1) := by
  obtain ⟨β, hβ⟩ := (F.mem_switched_iff_onArc V).1 hc
  have hmeet : (F.bentLink θ d hd hf).shadow (V.strand (c, β)).1 (V.strand (c, β)).2 =
      (F.bentLink θ d hd hf).shadow (V.strand (c, !β)).1 (V.strand (c, !β)).2 :=
    (V.shadow_strand c β).trans (V.shadow_strand c !β).symm
  rw [← V.shadow_strand c β]
  by_cases hγ : F.OnArc (L := L) (V.strand (c, !β)).1 (V.strand (c, !β)).2
  · have hne : ¬((V.strand (c, β)).1 = (V.strand (c, !β)).1 ∧
        ∃ n : ℤ, (V.strand (c, !β)).2 = (V.strand (c, β)).2 + n) := fun e => by
      simpa using V.injective (Link.param_eq_of_mem_Ico (V.strand_mem (c, β))
        (V.strand_mem (c, !β)) e)
    have hz := (h.zero_of_meets hβ hγ hne hmeet).2.1
    rw [F.shadow_bentLink_of_onArc hβ]
    show _ * _ = _ * _
    rw [hz, zero_mul, mul_zero]
  · obtain ⟨e₀, hy, hH, -, -⟩ := F.top_of_meets hβ hγ hmeet
    rw [F.shadow_bentLink_of_onArc hβ]
    show _ * _ = _ * _
    rw [hH]
    ring

/-- Switched crossings of a drawing are told apart along the axis. -/
theorem crossingPoint_fst_injOn :
    Set.InjOn (fun c => (V.crossingPoint c).1) (F.switched V : Set (Fin D.numCrossings)) :=
  fun c hc c' hc' (e : (V.crossingPoint c).1 = (V.crossingPoint c').1) =>
    V.crossingPoint_injective (Prod.ext e (by
      rw [h.eq_height_of_mem_switched V hc, h.eq_height_of_mem_switched V hc', e]))

/-- Without bending in the plane of projection no crossing is switched. -/
theorem switched_eq_empty (hsin : sin θ = 0) (hd0 : ∀ x, d x = 0) : F.switched V = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun c hc => ?_
  obtain ⟨β, hβ⟩ := (F.mem_switched_iff_onArc V).1 hc
  have hcos : cos θ ≠ 0 := fun e => by
    simpa [hsin, e] using Real.sin_sq_add_cos_sq θ
  have hmeet : (F.bentLink θ d hd hf).shadow (V.strand (c, β)).1 (V.strand (c, β)).2 =
      (F.bentLink θ d hd hf).shadow (V.strand (c, !β)).1 (V.strand (c, !β)).2 :=
    (V.shadow_strand c β).trans (V.shadow_strand c !β).symm
  by_cases hγ : F.OnArc (L := L) (V.strand (c, !β)).1 (V.strand (c, !β)).2
  · have hz := (h.zero_of_meets hβ hγ (fun e => by
      simpa using V.injective (Link.param_eq_of_mem_Ico (V.strand_mem (c, β))
        (V.strand_mem (c, !β)) e)) hmeet).2.1
    exact hcos (by simpa [hd0] using hz)
  · obtain ⟨-, hy, -, -, -⟩ := F.top_of_meets hβ hγ hmeet
    have hy' : |L.curve (V.strand (c, !β)).1 (V.strand (c, !β)).2 1| ≤ F.radius :=
      (PiLp.norm_apply_le (L.curve _ _) 1).trans (F.norm_le_of_not_onArc hγ)
    rw [hy, hd0, add_zero, abs_mul, Real.abs_cos_eq_sqrt_one_sub_sin_sq, hsin,
      abs_of_pos (F.radius_pos.trans F.radius_lt_height)] at hy'
    norm_num at hy'
    linarith [F.radius_lt_height]

end IsTurnPair

variable {F} in
/-- At each time of a bend the opposite bend switches the crossings of the arc. -/
def IsBend.switching {β : ℝ} {θ : ℝ → ℝ} {d : ℝ → ℝ → ℝ} (h : F.IsBend β θ d) {s : ℝ}
    (V : D.Drawing (h.stage s)) {U : Finset (Fin D.numCrossings)} (hU : F.switched V = U) :
    V.Switching U (h.neg.stage s) :=
  F.switching (θ := θ s) V hU (Real.cos_neg _) (Real.sin_neg _)

end Link.FarArc

end Canon

end
