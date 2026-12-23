/-
The corners of a cut surface at one point.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.Labels.CutSurface
import Mathlib.Data.Finset.Max

/-!
# The count at one point

A corner of a surface cut at the support of a flow scores four, less one at the end of an arc in
the lakes, less two between sides of both signs and less one for each inner cut side. Round every
point of the surface the corners score at least as much as the point, because of the least and the
greatest level there.

## Main definitions

* `NormalSurfaces.Knottedness.IsMixed`: a point between sides of both signs.
* `NormalSurfaces.Knottedness.cornerScore`: the score of a corner.

## Main results

* `NormalSurfaces.Knottedness.four_le_sum_score`: the count at one point.
-/

namespace NormalSurfaces.Knottedness

open Equiv StateCircles FlagSurface

variable {Φ : Type*}

/-! ### The count at one point -/

section Point

variable (r₁ r₂ : Perm Φ) (h₂ : ∀ φ, r₂ (r₂ φ) = φ) (c : Φ → ℤ)

/-- A point of the cut surface between sides of both signs. -/
def IsMixed (r₁ r : Perm Φ) (c : Φ → ℤ) (v : Quotient (circleSetoid r₁ r)) : Prop :=
  (∃ x, Quotient.mk _ x = v ∧ 0 < c x) ∧ ∃ y, Quotient.mk _ y = v ∧ c y < 0

open Classical in
/-- Four, less the ends of arcs, twice the changes of sign and the cut flags, at a point of the
cut surface. -/
noncomputable def cornerScore [Fintype Φ] (v : Quotient (circleSetoid r₁ (cutPerm r₂ h₂ c))) :
    ℤ :=
  4 - (if IsLakeEnd r₁ r₂ _ c v then 1 else 0) -
    2 * (if IsMixed r₁ _ c v then 1 else 0) -
    (Finset.univ.filter fun x => Quotient.mk _ x = v ∧ r₂ x ≠ x ∧ c x ≠ 0).card

variable {r₀ r₁ r₂ h₂ c} {L : Φ → ℤ} [Fintype Φ]

/-- The two cut flags at a point of the cut surface. -/
private theorem exists_pair (hf : IsFlowOn r₀ r₁ r₂ c L) (h : IsBorderedSurface r₀ r₁ r₂)
    {x : Φ} (hx : cutPerm r₂ h.invol₂ c x = x) :
    ∃ y, y ≠ x ∧ cutPerm r₂ h.invol₂ c y = y ∧
      circleSetoid r₁ (cutPerm r₂ h.invol₂ c) x y ∧
      ∀ z, cutPerm r₂ h.invol₂ c z = z → circleSetoid r₁ (cutPerm r₂ h.invol₂ c) x z →
        z = x ∨ z = y := by
  obtain ⟨y, ⟨hyx, hy, hxy⟩, huniq⟩ := existsUnique_other_fixed h.invol₁ h.ne₁
    (hf.isBorderedSurface_cut h).invol₂ hx
  exact ⟨y, hyx, hy, hxy, fun z hz hxz => by
    by_cases e : z = x
    · exact Or.inl e
    · exact Or.inr (huniq z ⟨e, hz, hxz⟩)⟩

open Classical in
/-- The score at the point of two cut flags. -/
private theorem score_eq (hf : IsFlowOn r₀ r₁ r₂ c L) (h : IsBorderedSurface r₀ r₁ r₂)
    {x y : Φ} (hx : cutPerm r₂ h.invol₂ c x = x) (hyx : y ≠ x)
    (hy : cutPerm r₂ h.invol₂ c y = y) (hxy : circleSetoid r₁ (cutPerm r₂ h.invol₂ c) x y) :
    cornerScore r₁ r₂ h.invol₂ c (Quotient.mk _ x) =
      4 - (if ((r₂ x = x ∧ c x = 0) ∨ (r₂ y = y ∧ c y = 0)) ∧ (c x ≠ 0 ∨ c y ≠ 0) then 1 else 0) -
      2 * (if (0 < c x ∨ 0 < c y) ∧ (c x < 0 ∨ c y < 0) then 1 else 0) -
      ((if r₂ x ≠ x then 1 else 0) + if r₂ y ≠ y then 1 else 0) := by
  obtain ⟨y', -, -, hxy', huniq⟩ := exists_pair hf h hx
  obtain rfl : y = y' := ((huniq y hy hxy).resolve_left hyx)
  have hiff : ∀ P : Φ → Prop, (∀ z, P z → cutPerm r₂ h.invol₂ c z = z) →
      ((∃ z, Quotient.mk (circleSetoid r₁ (cutPerm r₂ h.invol₂ c)) z = Quotient.mk _ x ∧ P z) ↔
        P x ∨ P y) := fun P hP =>
    ⟨fun ⟨z, hz, hPz⟩ => (huniq z (hP z hPz) (Setoid.symm' _ (Quotient.exact hz))).imp
      (fun (e : z = x) => e ▸ hPz) fun (e : z = y) => e ▸ hPz,
      fun e => e.elim (fun hP => ⟨x, rfl, hP⟩)
        fun hP => ⟨y, Quotient.sound (Setoid.symm' _ hxy), hP⟩⟩
  have hfix : ∀ z, c z ≠ 0 → cutPerm r₂ h.invol₂ c z = z := fun z hz =>
    (hf.cutPerm_eq_self_iff _ z).2 (Or.inr hz)
  have hset : (Finset.univ.filter fun z => Quotient.mk (circleSetoid r₁ (cutPerm r₂ h.invol₂ c)) z =
      Quotient.mk _ x ∧ r₂ z ≠ z ∧ c z ≠ 0) =
      ({x, y} : Finset Φ).filter fun z => r₂ z ≠ z := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun ⟨hz, hr, hc⟩ => ⟨huniq z (hfix z hc) (Setoid.symm' _ (Quotient.exact hz)), hr⟩,
      ?_⟩
    rintro ⟨rfl | rfl, hr⟩
    · exact ⟨rfl, hr, ((hf.cutPerm_eq_self_iff _ z).1 hx).resolve_left hr⟩
    · exact ⟨Quotient.sound (Setoid.symm' _ hxy), hr,
        ((hf.cutPerm_eq_self_iff _ z).1 hy).resolve_left hr⟩
  simp only [cornerScore, IsLakeEnd, IsMixed, hset,
    hiff (fun z => r₂ z = z ∧ c z = 0) fun z hz => (hf.cutPerm_eq_self_iff _ z).2 (Or.inl hz.1),
    hiff (fun z => c z ≠ 0) hfix, hiff (fun z => 0 < c z) fun z hz => hfix z hz.ne',
    hiff (fun z => c z < 0) fun z hz => hfix z hz.ne]
  congr 1
  rw [Finset.card_filter, Finset.sum_pair hyx.symm]
  push_cast
  rfl

open Classical in
/-- No point of the cut surface scores less than nothing. -/
private theorem score_nonneg (hf : IsFlowOn r₀ r₁ r₂ c L) (h : IsBorderedSurface r₀ r₁ r₂)
    (v : Quotient (circleSetoid r₁ (cutPerm r₂ h.invol₂ c))) :
    0 ≤ cornerScore r₁ r₂ h.invol₂ c v := by
  by_cases hex : ∃ x, Quotient.mk _ x = v ∧ cutPerm r₂ h.invol₂ c x = x
  · obtain ⟨x, rfl, hx⟩ := hex
    obtain ⟨y, hyx, hy, hxy, -⟩ := exists_pair hf h hx
    rw [score_eq hf h hx hyx hy hxy]
    have := hf.nonneg x
    have := hf.nonneg y
    split_ifs <;> grind
  · have hno : ∀ y, Quotient.mk _ y = v → c y = 0 := fun y hy => by_contra fun hc =>
      hex ⟨y, hy, (hf.cutPerm_eq_self_iff _ y).2 (Or.inr hc)⟩
    rw [cornerScore, if_neg fun e => by obtain ⟨y, hy, hc⟩ := e.2; exact hc (hno y hy),
      if_neg fun e => by obtain ⟨y, hy, hc⟩ := e.1; exact hc.ne' (hno y hy),
      Finset.filter_false_of_mem fun y _ e => e.2.2 (hno y e.1)]
    simp

/-- The other end of the corner of a boundary side at a point with cut inner sides is cut. -/
private theorem exists_cut_pair (hf : IsFlowOn r₀ r₁ r₂ c L) (h : IsBorderedSurface r₀ r₁ r₂)
    {z a : Φ} (hz : r₂ z = z) (hza : circleSetoid r₁ r₂ z a) (ha : r₂ a ≠ a) (hca : c a ≠ 0) :
    ∃ w, w ≠ z ∧ r₂ w ≠ w ∧ c w ≠ 0 ∧ cutPerm r₂ h.invol₂ c w = w ∧
      circleSetoid r₁ (cutPerm r₂ h.invol₂ c) z w ∧
      ∀ u, cutPerm r₂ h.invol₂ c u = u → circleSetoid r₁ (cutPerm r₂ h.invol₂ c) z u →
        u = z ∨ u = w := by
  obtain ⟨w, hwz, hw, hzw, hzu⟩ := exists_pair hf h ((hf.cutPerm_eq_self_iff _ z).2 (Or.inl hz))
  suffices r₂ w ≠ w from
    ⟨w, hwz, this, ((hf.cutPerm_eq_self_iff _ w).1 hw).resolve_left this, hw, hzw, hzu⟩
  intro hfw
  -- otherwise the corner is the whole point
  set s := circleSetoid r₁ (cutPerm r₂ h.invol₂ c)
  have hclosed : ∀ u, s z u → r₂ u = cutPerm r₂ h.invol₂ c u := fun u hu => by
    by_cases hu' : cutPerm r₂ h.invol₂ c u = u
    · rcases hzu u hu' hu with rfl | rfl <;> rw [hu'] <;> assumption
    · rw [cutPerm_apply] at hu' ⊢
      split_ifs at hu' with hc <;> simp [hc] at hu' ⊢
  suffices ∀ {u u'}, circleSetoid r₁ r₂ u u' → (s z u ↔ s z u') by
    rcases hzu a ((hf.cutPerm_eq_self_iff _ a).2 (Or.inr hca))
      ((this hza).1 (Setoid.refl' _ _)) with rfl | rfl
    · exact ha hz
    · exact ha hfw
  intro u u' huu'
  induction huu' with
  | rel u u' e =>
    rcases e with e | e <;> subst e
    · exact ⟨fun e => Setoid.trans' _ e (circleSetoid_left _ _ u),
        fun e => Setoid.trans' _ e (Setoid.symm' _ (circleSetoid_left _ _ u))⟩
    · refine ⟨fun e => ?_, fun e => ?_⟩
      · rw [hclosed u e]
        exact Setoid.trans' _ e (circleSetoid_right _ _ u)
      · have h' := hclosed _ e
        rw [h.invol₂] at h'
        rw [h']
        exact Setoid.trans' _ e (circleSetoid_right _ _ _)
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

open Classical in
/-- The least score at the corner of a boundary side and a cut inner side. -/
private theorem le_score_boundary (hf : IsFlowOn r₀ r₁ r₂ c L) (h : IsBorderedSurface r₀ r₁ r₂)
    {z w : Φ} (hz : r₂ z = z) (hwz : w ≠ z) (hw : r₂ w ≠ w) (hcw : c w ≠ 0)
    (hzw : circleSetoid r₁ (cutPerm r₂ h.invol₂ c) z w) :
    (if c z = 0 then 2 else if 0 < c w then 3 else 1) ≤
      cornerScore r₁ r₂ h.invol₂ c (Quotient.mk _ z) := by
  have := hf.nonneg z hz
  rw [score_eq hf h ((hf.cutPerm_eq_self_iff _ z).2 (Or.inl hz)) hwz
    ((hf.cutPerm_eq_self_iff _ w).2 (Or.inr hcw)) hzw]
  simp only [hz, hw, ne_eq, not_true_eq_false, not_false_eq_true, if_true, if_false, true_and,
    false_and, or_false]
  split_ifs <;> omega

open Classical in
/-- The least score at the corner of two cut inner sides seen with one sign. -/
private theorem le_score_inner (hf : IsFlowOn r₀ r₁ r₂ c L) (h : IsBorderedSurface r₀ r₁ r₂)
    {x y : Φ} (hx : r₂ x ≠ x) (hy : r₂ y ≠ y) (hyx : y ≠ x)
    (hxy : circleSetoid r₁ (cutPerm r₂ h.invol₂ c) x y)
    (hsign : (0 < c x ∧ 0 < c y) ∨ (c x < 0 ∧ c y < 0)) :
    2 ≤ cornerScore r₁ r₂ h.invol₂ c (Quotient.mk _ x) := by
  rw [score_eq hf h ((hf.cutPerm_eq_self_iff _ x).2 (Or.inr (by omega))) hyx
    ((hf.cutPerm_eq_self_iff _ y).2 (Or.inr (by omega))) hxy]
  simp only [hx, hy, ne_eq, not_false_eq_true, if_true, false_and, or_self, if_false]
  split_ifs <;> omega

open Classical in
/-- Where no inner side at a point is cut, the point scores four, less one where a lake side meets
a side with a value. -/
private theorem score_eq_of_uncut (hf : IsFlowOn r₀ r₁ r₂ c L) (h : IsBorderedSurface r₀ r₁ r₂)
    {x₀ : Φ} (hS : ∀ x, Quotient.mk (circleSetoid r₁ r₂) x = Quotient.mk _ x₀ → ¬ r₂ x = x →
      c x = 0) :
    cornerScore r₁ r₂ h.invol₂ c (Quotient.mk _ x₀) =
      4 - if (∃ x, Quotient.mk (circleSetoid r₁ r₂) x = Quotient.mk _ x₀ ∧ r₂ x = x ∧ c x = 0) ∧
        ∃ y, Quotient.mk (circleSetoid r₁ r₂) y = Quotient.mk _ x₀ ∧ r₂ y = y ∧ c y ≠ 0
        then 1 else 0 := by
  set s := circleSetoid r₁ (cutPerm r₂ h.invol₂ c)
  have hsame : ∀ {x y}, circleSetoid r₁ r₂ x y →
      Quotient.mk (circleSetoid r₁ r₂) x = Quotient.mk _ x₀ → s x y := by
    intro x y hxy
    induction hxy with
    | rel x y e =>
      intro hx
      rcases e with e | e <;> subst e
      · exact circleSetoid_left _ _ x
      · have := circleSetoid_right r₁ (cutPerm r₂ h.invol₂ c) x
        by_cases hfx : r₂ x = x
        · rw [hfx]
        · rwa [cutPerm_apply, hf.apply₂ h.invol₂ hfx, hS x hx hfx, neg_zero, if_pos ⟨rfl, rfl⟩]
            at this
    | refl => exact fun _ => Setoid.refl' _ _
    | symm x y hxy ih =>
      intro hy
      exact Setoid.symm' _ (ih ((Quotient.sound hxy).trans hy))
    | trans x y z hxy _ ih ih' =>
      intro hx
      exact Setoid.trans' _ (ih hx) (ih' ((Quotient.sound (Setoid.symm' _ hxy)).trans hx))
  have hback : ∀ x, Quotient.mk (circleSetoid r₁ r₂) x = Quotient.mk _ x₀ →
      Quotient.mk s x = Quotient.mk s x₀ := fun x hx =>
    Quotient.sound (Setoid.symm' _ (hsame (Setoid.symm' _ (Quotient.exact hx)) rfl))
  have hforth : ∀ x, Quotient.mk s x = Quotient.mk s x₀ →
      Quotient.mk (circleSetoid r₁ r₂) x = Quotient.mk _ x₀ := fun x hx =>
    Quotient.sound (IsFlowOn.circleSetoid_cut_le h.invol₂ (Quotient.exact hx))
  have hval : ∀ x, Quotient.mk s x = Quotient.mk s x₀ → c x ≠ 0 → r₂ x = x := fun x hx hc =>
    by_contra fun e => hc (hS x (hforth x hx) e)
  have e₁ : IsLakeEnd r₁ r₂ _ c (Quotient.mk s x₀) ↔
      ((∃ x, Quotient.mk (circleSetoid r₁ r₂) x = Quotient.mk _ x₀ ∧ r₂ x = x ∧ c x = 0) ∧
      ∃ y, Quotient.mk (circleSetoid r₁ r₂) y = Quotient.mk _ x₀ ∧ r₂ y = y ∧ c y ≠ 0) :=
    ⟨fun ⟨⟨x, hx, hx'⟩, y, hy, hcy⟩ => ⟨⟨x, hforth x hx, hx'⟩, y, hforth y hy, hval y hy hcy,
      hcy⟩, fun ⟨⟨x, hx, hx'⟩, y, hy, hy'⟩ => ⟨⟨x, hback x hx, hx'⟩, y, hback y hy, hy'.2⟩⟩
  have e₂ : ¬IsMixed r₁ _ c (Quotient.mk s x₀) := fun ⟨_, y, hy, hcy⟩ => by
    have := hf.nonneg y (hval y hy hcy.ne)
    omega
  rw [cornerScore, if_congr e₁ rfl rfl, if_neg e₂,
    Finset.filter_false_of_mem fun y _ e => e.2.2 (hS y (hforth y e.1) e.2.1)]
  simp

open Classical in
/-- The count at a boundary point with a cut inner side: the corners of its boundary sides and
that of the cut side of least level. -/
private theorem four_le_sum_boundary (hf : IsFlowOn r₀ r₁ r₂ c L) (h : IsBorderedSurface r₀ r₁ r₂)
    {F : Finset (Quotient (circleSetoid r₁ (cutPerm r₂ h.invol₂ c)))} {x₀ p a a' : Φ}
    (hmem : ∀ x, Quotient.mk (circleSetoid r₁ (cutPerm r₂ h.invol₂ c)) x ∈ F ↔
      Quotient.mk (circleSetoid r₁ r₂) x = Quotient.mk _ x₀)
    (hp : Quotient.mk (circleSetoid r₁ r₂) p = Quotient.mk _ x₀) (hfp : r₂ p = p)
    (hav : Quotient.mk (circleSetoid r₁ r₂) a = Quotient.mk _ x₀) (har : r₂ a ≠ a) (hac : c a ≠ 0)
    (hapos : 0 < c a) (haa : a' ≠ a) (hsa : circleSetoid r₁ (cutPerm r₂ h.invol₂ c) a a')
    (ha' : r₂ a' = a' ∨ (r₂ a' ≠ a' ∧ 0 < c a')) :
    4 - (if (∃ x, Quotient.mk _ x = Quotient.mk (circleSetoid r₁ r₂) x₀ ∧ r₂ x = x ∧ c x = 0) ∧
        ∃ y, Quotient.mk _ y = Quotient.mk (circleSetoid r₁ r₂) x₀ ∧ r₂ y = y ∧ c y ≠ 0
      then (1 : ℤ) else 0) ≤ ∑ u ∈ F, cornerScore r₁ r₂ h.invol₂ c u := by
  let s := circleSetoid r₁ (cutPerm r₂ h.invol₂ c)
  have hsub : ∀ G : Finset (Quotient s), G ⊆ F →
      ∑ u ∈ G, cornerScore r₁ r₂ h.invol₂ c u ≤ ∑ u ∈ F, cornerScore r₁ r₂ h.invol₂ c u :=
    fun G hG =>
    Finset.sum_le_sum_of_subset_of_nonneg hG fun u _ _ => score_nonneg hf h u
  obtain ⟨q, ⟨hqp, hfq, hpq⟩, huniq⟩ :=
    existsUnique_other_fixed h.invol₁ h.ne₁ h.invol₂ hfp
  have hq : Quotient.mk (circleSetoid r₁ r₂) q = Quotient.mk _ x₀ :=
    (Quotient.sound (Setoid.symm' _ hpq)).trans hp
  obtain ⟨w, hwp, hwr, hwc, -, hpw, hup⟩ :=
    exists_cut_pair hf h hfp (Quotient.exact (hp.trans hav.symm)) har hac
  obtain ⟨w', hwq, hwr', hwc', -, hqw, huq⟩ :=
    exists_cut_pair hf h hfq (Quotient.exact (hq.trans hav.symm)) har hac
  have hne : Quotient.mk s p ≠ Quotient.mk s q := fun e => by
    rcases hup q ((hf.cutPerm_eq_self_iff _ q).2 (Or.inl hfq)) (Quotient.exact e) with e' | e'
    · exact hqp e'
    · exact hwr (e' ▸ hfq)
  have hbp : _ ≤ cornerScore r₁ r₂ h.invol₂ c (Quotient.mk s p) :=
    le_score_boundary hf h hfp hwp hwr hwc hpw
  have hbq : _ ≤ cornerScore r₁ r₂ h.invol₂ c (Quotient.mk s q) :=
    le_score_boundary hf h hfq hwq hwr' hwc' hqw
  have hcp := hf.nonneg p hfp
  have hcq := hf.nonneg q hfq
  have hpair := hsub {Quotient.mk s p, Quotient.mk s q}
    (by simp [s, Finset.insert_subset_iff, hmem, hp, hq])
  rw [Finset.sum_pair hne] at hpair
  by_cases h0 : c p = 0
  · by_cases h1 : c q = 0
    · rw [if_pos h0] at hbp
      rw [if_pos h1] at hbq
      split_ifs <;> omega
    · rw [if_pos ⟨⟨p, hp, hfp, h0⟩, q, hq, hfq, h1⟩]
      rw [if_pos h0] at hbp
      split_ifs at hbq <;> omega
  by_cases h1 : c q = 0
  · rw [if_pos ⟨⟨q, hq, hfq, h1⟩, p, hp, hfp, h0⟩]
    rw [if_pos h1] at hbq
    split_ifs at hbp <;> omega
  -- both boundary sides cut: the corner of least level has one sign
  rw [if_neg h0] at hbp
  rw [if_neg h1] at hbq
  have hza := (hf.cutPerm_eq_self_iff h.invol₂ a).2 (Or.inr hac)
  by_cases hap : Quotient.mk s p = Quotient.mk s a
  · rcases hup a hza (Quotient.exact hap) with e | e
    · exact absurd (e ▸ hfp) har
    · rw [← e, if_pos hapos] at hbp
      split_ifs at hbq ⊢ <;> omega
  by_cases haq : Quotient.mk s q = Quotient.mk s a
  · rcases huq a hza (Quotient.exact haq) with e | e
    · exact absurd (e ▸ hfq) har
    · rw [← e, if_pos hapos] at hbq
      split_ifs at hbp ⊢ <;> omega
  rcases ha' with hfa' | ⟨hfa', ha'pos⟩
  · exfalso
    have hv' : circleSetoid r₁ r₂ p a' := Setoid.trans' _
      (Quotient.exact (hp.trans hav.symm)) (IsFlowOn.circleSetoid_cut_le h.invol₂ hsa)
    by_cases e : a' = p
    · exact hap (Quotient.sound (Setoid.symm' _ (e ▸ hsa)))
    · exact haq (Quotient.sound (Setoid.symm' _ (huniq a' ⟨e, hfa', hv'⟩ ▸ hsa)))
  · have hsc : _ ≤ cornerScore r₁ r₂ h.invol₂ c (Quotient.mk s a) :=
      le_score_inner hf h har hfa' haa hsa (Or.inl ⟨hapos, ha'pos⟩)
    have htri := hsub {Quotient.mk s a, Quotient.mk s p, Quotient.mk s q}
      (by simp [s, Finset.insert_subset_iff, hmem, hp, hq, hav])
    rw [Finset.sum_insert (by simp [Ne.symm hap, Ne.symm haq]), Finset.sum_pair hne] at htri
    split_ifs at hbp hbq ⊢ <;> omega

open Classical in
/-- **The count at one point.** The points of the cut surface at a point of the surface score at
least four, less one where a lake side meets a side with a value. -/
theorem four_le_sum_score (hf : IsFlowOn r₀ r₁ r₂ c L) (h : IsBorderedSurface r₀ r₁ r₂)
    (v : Quotient (circleSetoid r₁ r₂)) :
    4 - (if (∃ x, Quotient.mk _ x = v ∧ r₂ x = x ∧ c x = 0) ∧
        ∃ y, Quotient.mk _ y = v ∧ r₂ y = y ∧ c y ≠ 0 then (1 : ℤ) else 0) ≤
      ∑ u with Quotient.map' id (fun _ _ e => IsFlowOn.circleSetoid_cut_le h.invol₂ e) u = v,
        cornerScore r₁ r₂ h.invol₂ c u := by
  set s := circleSetoid r₁ (cutPerm r₂ h.invol₂ c) with hs
  set F := Finset.univ.filter fun u : Quotient s =>
    Quotient.map' id (fun _ _ e => IsFlowOn.circleSetoid_cut_le h.invol₂ e) u = v with hF
  have hmem : ∀ x, Quotient.mk s x ∈ F ↔ Quotient.mk (circleSetoid r₁ r₂) x = v := fun x => by
    simp [hF]; rfl
  obtain ⟨x₀, rfl⟩ := Quotient.exists_rep v
  have hsub : ∀ G : Finset (Quotient s), G ⊆ F →
      ∑ u ∈ G, cornerScore r₁ r₂ h.invol₂ c u ≤ ∑ u ∈ F, cornerScore r₁ r₂ h.invol₂ c u :=
    fun G hG =>
    Finset.sum_le_sum_of_subset_of_nonneg hG fun u _ _ => score_nonneg hf h u
  show _ ≤ ∑ u ∈ F, cornerScore r₁ r₂ h.invol₂ c u
  by_cases hS : ∃ x, Quotient.mk (circleSetoid r₁ r₂) x = Quotient.mk _ x₀ ∧ r₂ x ≠ x ∧ c x ≠ 0
  · -- some inner side at the point is cut
    let S := Finset.univ.filter fun x =>
      Quotient.mk (circleSetoid r₁ r₂) x = Quotient.mk _ x₀ ∧ r₂ x ≠ x ∧ c x ≠ 0
    have hmemS : ∀ {x}, x ∈ S ↔
        Quotient.mk (circleSetoid r₁ r₂) x = Quotient.mk _ x₀ ∧ r₂ x ≠ x ∧ c x ≠ 0 := by
      simp [S]
    have hSne : S.Nonempty := hS.imp fun x hx => hmemS.2 hx
    have hflip : ∀ x, x ∈ S → r₂ x ∈ S := fun x hx => by
      obtain ⟨hv, hr, hcx⟩ := hmemS.1 hx
      refine hmemS.2 ⟨(Quotient.sound (Setoid.symm' _ (circleSetoid_right _ _ x))).trans hv,
        fun e => hr (r₂.injective e), ?_⟩
      rw [hf.apply₂ h.invol₂ hr]
      exact neg_ne_zero.2 hcx
    obtain ⟨a, ha, hmin⟩ := S.exists_min_image L hSne
    obtain ⟨b, hb, hmax⟩ := S.exists_max_image L hSne
    obtain ⟨hav, har, hac⟩ := hmemS.1 ha
    -- a cut flag of least level is seen positive, one of greatest negative
    have hpos : ∀ x ∈ S, L x = L a → 0 < c x := fun x hx e => by
      have := hmin _ (hflip x hx)
      have := hf.jump x (hmemS.1 hx).2.1
      have := (hmemS.1 hx).2.2
      omega
    have hneg : ∀ x ∈ S, L x = L b → c x < 0 := fun x hx e => by
      have := hmax _ (hflip x hx)
      have := hf.jump x (hmemS.1 hx).2.1
      have := (hmemS.1 hx).2.2
      omega
    -- the corners at the flags of least and greatest level
    have hcorner : ∀ x ∈ S, ∃ y, y ≠ x ∧ s x y ∧ (r₂ y = y ∨ (y ∈ S ∧ L y = L x)) ∧
        ∀ u, cutPerm r₂ h.invol₂ c u = u → s x u → u = x ∨ u = y := by
      intro x hx
      obtain ⟨y, hyx, hy, hxy, hu⟩ :=
        exists_pair hf h ((hf.cutPerm_eq_self_iff _ x).2 (Or.inr (hmemS.1 hx).2.2))
      refine ⟨y, hyx, hxy, ?_, hu⟩
      by_cases hfy : r₂ y = y
      · exact Or.inl hfy
      · exact Or.inr ⟨hmemS.2 ⟨(Quotient.sound (Setoid.symm' _
          (IsFlowOn.circleSetoid_cut_le h.invol₂ hxy))).trans (hmemS.1 hx).1, hfy,
          ((hf.cutPerm_eq_self_iff _ y).1 hy).resolve_left hfy⟩, (hf.level_eq _ hxy).symm⟩
    obtain ⟨a', haa, hsa, ha', -⟩ := hcorner a ha
    by_cases hB : ∃ x, Quotient.mk (circleSetoid r₁ r₂) x = Quotient.mk _ x₀ ∧ r₂ x = x
    · -- a boundary point: the corners of its two boundary sides
      obtain ⟨p, hp, hfp⟩ := hB
      exact four_le_sum_boundary hf h hmem hp hfp hav har hac (hpos a ha rfl) haa hsa
        (ha'.imp_right fun ⟨hm, e⟩ => ⟨(hmemS.1 hm).2.1, hpos a' hm e⟩)
    · -- an inner point: the corners of least and of greatest level
      simp only [not_exists, not_and] at hB
      obtain ⟨b', hbb, hsb, hb', -⟩ := hcorner b hb
      have hin : ∀ {x x'}, x ∈ S → s x x' → (r₂ x' = x' ∨ (x' ∈ S ∧ L x' = L x)) →
          x' ∈ S ∧ L x' = L x := fun {x x'} hx hxx e => e.resolve_left (hB x'
        ((Quotient.sound (Setoid.symm' _ (IsFlowOn.circleSetoid_cut_le h.invol₂ hxx))).trans
          (hmemS.1 hx).1))
      obtain ⟨ha'S, hLa⟩ := hin ha hsa ha'
      obtain ⟨hb'S, hLb⟩ := hin hb hsb hb'
      have hA : _ ≤ cornerScore r₁ r₂ h.invol₂ c (Quotient.mk s a) :=
        le_score_inner hf h har (hmemS.1 ha'S).2.1 haa hsa
        (Or.inl ⟨hpos a ha rfl, hpos a' ha'S hLa⟩)
      have hB' : _ ≤ cornerScore r₁ r₂ h.invol₂ c (Quotient.mk s b) :=
        le_score_inner hf h (hmemS.1 hb).2.1 (hmemS.1 hb'S).2.1 hbb hsb
        (Or.inr ⟨hneg b hb rfl, hneg b' hb'S hLb⟩)
      have hne : Quotient.mk s a ≠ Quotient.mk s b := fun e => by
        have h1 := hf.level_eq h.invol₂ (Quotient.exact e)
        have := hpos a ha rfl
        have := hneg a ha h1
        omega
      have hpair := hsub {Quotient.mk s a, Quotient.mk s b}
        (by simp [Finset.insert_subset_iff, hmem, hav, (hmemS.1 hb).1])
      rw [Finset.sum_pair hne] at hpair
      split_ifs <;> omega
  · -- no inner side at the point is cut
    simp only [not_exists, not_and, not_not] at hS
    rw [← score_eq_of_uncut hf h hS]
    exact Finset.single_le_sum (fun u _ => score_nonneg hf h u) ((hmem x₀).2 rfl)

end Point

end NormalSurfaces.Knottedness
