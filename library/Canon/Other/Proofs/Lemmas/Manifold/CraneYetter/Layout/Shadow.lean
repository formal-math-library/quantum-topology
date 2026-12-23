import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.BlockShadow
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.Layout.Arcs

/-!
# The shadow of the ten arcs

At each of the ten crossings the deeper staple goes upright through the course of the shallower
one. The sense of the crossing and its order along both arcs follow from the sides to which the
staples go and the order of their depths.

## Main results

* `Canon.CraneYetter.hasBlockShadow_positiveArcs`: the shadow of a positive block;
* `Canon.CraneYetter.positiveArcs_visit_lt`: the order of the crossings along an arc.
-/

open Set

noncomputable section

namespace Canon.CraneYetter

private abbrev shallowStaple (c : Fin 10) : Staple := layoutStaple (crossingShallow c)

private abbrev deepStaple (c : Fin 10) : Staple := layoutStaple (crossingDeep c)

theorem groundPoint_point (S : Staple) (t : ℝ) :
    groundPoint (S.point t) = (S.posX t, S.posY t) := by simp [groundPoint, Staple.point]

/-- The velocity of the shadow of a staple. -/
theorem deriv_groundPoint_curve (S : Staple) (s : ℝ) :
    deriv (fun r => groundPoint (S.curve r)) s =
      ((1 + (S.length - 1) * deriv Real.smoothTransition s) * S.velX (S.time s),
        (1 + (S.length - 1) * deriv Real.smoothTransition s) * S.velY (S.time s)) := by
  have h := ((S.hasDerivAt_posX _).comp s (S.hasDerivAt_time s)).prodMk
    ((S.hasDerivAt_posY _).comp s (S.hasDerivAt_time s))
  simp only [Staple.curve, groundPoint_point]
  refine HasDerivAt.deriv ?_
  simpa [mul_comm, Function.comp_def] using! h

theorem layoutRight_crossing (c : Fin 10) :
    (layoutRight (crossingShallow c) = true ∧
      slotRank (arcEnd true (crossingShallow c) false) <
        slotRank (arcEnd true (crossingDeep c) (crossingSide c)) ∧
      slotRank (arcEnd true (crossingDeep c) (crossingSide c)) <
        slotRank (arcEnd true (crossingShallow c) true)) ∨
    (layoutRight (crossingShallow c) = false ∧
      slotRank (arcEnd true (crossingShallow c) true) <
        slotRank (arcEnd true (crossingDeep c) (crossingSide c)) ∧
      slotRank (arcEnd true (crossingDeep c) (crossingSide c)) <
        slotRank (arcEnd true (crossingShallow c) false)) := by
  revert c; decide

/-- The sense of a crossing by the sides of the staples and the arc on top. -/
theorem crossingLeft_true (c : Fin 10) :
    crossingLeft true c = (decide ((arcCrossing c).1 = crossingShallow c) ==
      (layoutRight (crossingShallow c) == crossingSide c)) := by
  revert c; decide

theorem crossing_unique (c c' : Fin 10) (h : crossingShallow c = crossingShallow c')
    (h' : crossingDeep c = crossingDeep c') : c = c' := by
  revert h h' c c'; decide

theorem crossingShallow_ne (c : Fin 10) : crossingShallow c ≠ crossingDeep c := by
  revert c; decide

namespace IsLayoutMeet

variable {c : Fin 10} {t t' : ℝ} (h : IsLayoutMeet c t t')

include h

/-- The deeper arc at a crossing is upright at its end. -/
theorem deep :
    (deepStaple c).posX t' = slotPlace (arcEnd true (crossingDeep c) (crossingSide c)) ∧
      (deepStaple c).velX t' = 0 ∧
      (deepStaple c).velY t' = (if crossingSide c then 1 else -1) ∧
      (deepStaple c).posY t' = (if crossingSide c then 45 / 2 + (t' - (deepStaple c).length)
        else 45 / 2 - t') := by
  obtain ⟨-, u⟩ := h
  cases hs : crossingSide c <;> simp only [hs, Bool.false_eq_true, if_false, if_true] at u ⊢
  · exact ⟨by rw [Staple.posX_of_le _ u.2.le, layoutStaple_start],
      (Staple.velX_velY_of_le _ u.2.le).1, (Staple.velX_velY_of_le _ u.2.le).2,
      Staple.posY_of_le _ u.2.le⟩
  · exact ⟨by rw [Staple.posX_of_ge _ u.1.le, layoutStaple_finish],
      (Staple.velX_velY_of_ge _ u.1.le).1, (Staple.velX_velY_of_ge _ u.1.le).2,
      Staple.posY_of_ge _ u.1.le⟩

theorem mem_Ioo : t ∈ Ioo 0 (shallowStaple c).length ∧ t' ∈ Ioo 0 (deepStaple c).length := by
  obtain ⟨hl, -⟩ := turnLoss_mem
  have a := (shallowStaple c).three_le_depth
  have b := (deepStaple c).three_le_depth
  have w := (deepStaple c).two_le_width
  have eS : (shallowStaple c).length =
      2 * (shallowStaple c).depth + (shallowStaple c).width + 2 * turnLoss := rfl
  have eT : (deepStaple c).length =
      2 * (deepStaple c).depth + (deepStaple c).width + 2 * turnLoss := rfl
  obtain ⟨⟨h1, h2⟩, u⟩ := h
  refine ⟨⟨by linarith, by linarith⟩, ?_⟩
  cases hs : crossingSide c <;> simp only [hs, Bool.false_eq_true, if_false, if_true] at u <;>
    exact ⟨by linarith [u.1, u.2], by linarith [u.1, u.2]⟩

theorem band : (shallowStaple c).posY t ∈ Icc (45 / 2 - (shallowStaple c).depth - 1 / 2)
    (45 / 2 - (shallowStaple c).depth + 1 / 2) :=
  Staple.posY_mem_band _ h.course.1.le h.course.2.le

/-- The two points over each other determine the times. -/
theorem unique {u u' : ℝ} (h' : IsLayoutMeet c u u')
    (ht : groundPoint ((shallowStaple c).point t) = groundPoint ((deepStaple c).point t'))
    (hu : groundPoint ((shallowStaple c).point u) = groundPoint ((deepStaple c).point u')) :
    t = u ∧ t' = u' := by
  simp only [groundPoint_point, Prod.ext_iff] at ht hu
  have ex : (shallowStaple c).posX t = (shallowStaple c).posX u := by
    rw [ht.1, hu.1, h.deep.1, h'.deep.1]
  have e : t = u := (shallowStaple c).strictMonoOn_progress.injOn
    (Ioo_subset_Icc_self h.course) (Ioo_subset_Icc_self h'.course) (by simp [ex])
  subst e
  refine ⟨rfl, ?_⟩
  have ey := ht.2.symm.trans hu.2
  rw [h.deep.2.2.2, h'.deep.2.2.2] at ey
  cases hs : crossingSide c <;> simp only [hs, Bool.false_eq_true, if_false, if_true] at ey <;>
    linarith

end IsLayoutMeet

/-- Two arcs of a crossing over each other are in the position of the crossing. -/
theorem isLayoutMeet_of_eq {c : Fin 10} {t t' : ℝ}
    (e : groundPoint ((shallowStaple c).point t) = groundPoint ((deepStaple c).point t')) :
    IsLayoutMeet c t t' := by
  simp only [groundPoint_point, Prod.ext_iff] at e
  obtain ⟨c', h1, h2, h⟩ := exists_layoutMeet (layoutRank_crossing c) (t := t) (t' := t')
    (by simp [e.1]; norm_num) (by simp [e.2]; norm_num)
  rwa [crossing_unique c' c h1 h2] at h

/-- Arcs over each other are those of a crossing. -/
theorem exists_isLayoutMeet {i j : Fin 10} (hij : i ≠ j) {t t' : ℝ}
    (e : groundPoint ((layoutStaple i).point t) = groundPoint ((layoutStaple j).point t')) :
    ∃ c, (crossingShallow c = i ∧ crossingDeep c = j ∧ IsLayoutMeet c t t') ∨
      (crossingShallow c = j ∧ crossingDeep c = i ∧ IsLayoutMeet c t' t) := by
  simp only [groundPoint_point, Prod.ext_iff] at e
  rcases (layoutRank_injective.ne hij).lt_or_gt with h | h
  · obtain ⟨c, hc⟩ := exists_layoutMeet h (t := t) (t' := t') (by simp [e.1]; norm_num)
      (by simp [e.2]; norm_num)
    exact ⟨c, .inl hc⟩
  · obtain ⟨c, hc⟩ := exists_layoutMeet h (t := t') (t' := t) (by simp [e.1]; norm_num)
      (by simp [e.2]; norm_num)
    exact ⟨c, .inr hc⟩

/-- At every crossing the two arcs are over each other. -/
theorem exists_meet_eq (c : Fin 10) :
    ∃ t t', IsLayoutMeet c t t' ∧
      groundPoint ((shallowStaple c).point t) = groundPoint ((deepStaple c).point t') := by
  set S := shallowStaple c with hS
  set T := deepStaple c with hT
  have hle : S.depth ≤ S.depth + S.width + 1 / 2 := by linarith [S.two_le_width]
  have hc : ContinuousOn (fun t => sideSign S.right * S.posX t)
      (Icc S.depth (S.depth + S.width + 1 / 2)) :=
    fun t _ => ((S.hasDerivAt_posX t).const_mul _).continuousAt.continuousWithinAt
  obtain ⟨t, ht, e⟩ := intermediate_value_Ioo hle hc
    (show sideSign S.right * slotPlace (arcEnd true (crossingDeep c) (crossingSide c)) ∈ _ by
      simp only [S.posX_of_le le_rfl, S.posX_of_ge le_rfl]
      simp only [S, layoutStaple_start, layoutStaple_finish]
      rw [show (layoutStaple (crossingShallow c)).right = layoutRight (crossingShallow c) from rfl]
      rcases layoutRight_crossing c with ⟨hr, h1, h2⟩ | ⟨hr, h1, h2⟩ <;>
        (have a := slotPlace_add_le h1; have b := slotPlace_add_le h2
         rw [hr]; simp only [sideSign, cond_true, cond_false]; constructor <;> linarith))
  have ex : S.posX t = slotPlace (arcEnd true (crossingDeep c) (crossingSide c)) := by
    have : sideSign S.right ≠ 0 := by cases S.right <;> simp [sideSign]
    exact mul_left_cancel₀ this e
  obtain ⟨y1, y2⟩ := S.posY_mem_band ht.1.le ht.2.le
  have hd : S.depth + 3 ≤ T.depth := layoutStaple_depth_add (layoutRank_crossing c)
  have h3 := S.three_le_depth
  obtain ⟨hl, -⟩ := turnLoss_mem
  have eT : T.length = 2 * T.depth + T.width + 2 * turnLoss := rfl
  let t' := if crossingSide c then T.length + (S.posY t - 45 / 2) else 45 / 2 - S.posY t
  have hm : IsLayoutMeet c t t' := by
    refine ⟨ht, ?_⟩
    cases hs : crossingSide c <;> simp [t', hs] <;>
      constructor <;> linarith
  refine ⟨t, t', hm, ?_⟩
  simp only [groundPoint_point, Prod.mk.injEq]
  refine ⟨ex.trans hm.deep.1.symm, ?_⟩
  rw [hm.deep.2.2.2]
  cases hs : crossingSide c <;> simp [t', hs, ← hT]

/-- The place of a crossing along one of its arcs, as a number that orders them. -/
def crossingKey (j c : Fin 10) : ℕ :=
  if crossingShallow c = j then
    100 + (if layoutRight j then slotRank (arcEnd true (crossingDeep c) (crossingSide c))
      else 19 - slotRank (arcEnd true (crossingDeep c) (crossingSide c)))
  else if crossingSide c then 200 + (9 - layoutRank (crossingShallow c))
  else layoutRank (crossingShallow c)

/-- The crossings along an arc are met in the order of their keys. -/
theorem layout_visit_lt {c c' j : Fin 10} (hc : j = crossingShallow c ∨ j = crossingDeep c)
    (hc' : j = crossingShallow c' ∨ j = crossingDeep c')
    (hk : crossingKey j c < crossingKey j c') {t t' u u' : ℝ}
    (ht : groundPoint ((shallowStaple c).point t) = groundPoint ((deepStaple c).point t'))
    (hu : groundPoint ((shallowStaple c').point u) = groundPoint ((deepStaple c').point u')) :
    (if crossingShallow c = j then t else t') < if crossingShallow c' = j then u else u' := by
  have A := isLayoutMeet_of_eq ht
  have B := isLayoutMeet_of_eq hu
  have bA := A.band
  have bB := B.band
  have yA := A.deep.2.2.2
  have yB := B.deep.2.2.2
  simp only [groundPoint_point, Prod.ext_iff] at ht hu
  rw [← ht.2] at yA
  rw [← hu.2] at yB
  have hrle : ∀ i, layoutRank i ≤ 9 := by decide
  unfold crossingKey at hk
  by_cases h1 : crossingShallow c = j <;> by_cases h2 : crossingShallow c' = j <;>
    simp only [h1, h2, if_true, if_false] at hk ⊢
  · have ej : shallowStaple c = shallowStaple c' := by simp [shallowStaple, h1, h2]
    have p1 : (shallowStaple c).posX t =
        slotPlace (arcEnd true (crossingDeep c) (crossingSide c)) := ht.1.trans A.deep.1
    have p2 : (shallowStaple c').posX u =
        slotPlace (arcEnd true (crossingDeep c') (crossingSide c')) := hu.1.trans B.deep.1
    rw [← ej] at p2
    have hr : (shallowStaple c).right = layoutRight j := by simp [shallowStaple, h1, layoutStaple]
    have hb : ∀ p, slotRank p ≤ 19 := by decide
    refine (shallowStaple c).strictMonoOn_progress.lt_iff_lt (Ioo_subset_Icc_self A.course)
      (ej ▸ Ioo_subset_Icc_self B.course) |>.1 ?_
    simp only [p1, p2, hr]
    cases hj : layoutRight j <;> simp only [hj, Bool.false_eq_true, if_false, if_true] at hk <;>
      simp only [sideSign, cond_true, cond_false]
    · have := slotPlace_add_le (show slotRank (arcEnd true (crossingDeep c') (crossingSide c')) <
        slotRank (arcEnd true (crossingDeep c) (crossingSide c)) by
          have := hb (arcEnd true (crossingDeep c) (crossingSide c)); omega)
      linarith
    · linarith [slotPlace_add_le (Nat.lt_of_add_lt_add_left hk)]
  · obtain rfl := hc'.resolve_left (Ne.symm h2)
    have u2 := B.upright
    have e : shallowStaple c = deepStaple c' := by simp [shallowStaple, deepStaple, h1]
    have a := A.course
    rw [show layoutStaple (crossingShallow c) = layoutStaple (crossingDeep c') from e] at a
    cases hs : crossingSide c' <;> simp only [hs, Bool.false_eq_true, if_false, if_true] at hk u2
    · have := hrle (crossingShallow c'); omega
    · linarith [a.2, u2.1]
  · obtain rfl := hc.resolve_left (Ne.symm h1)
    have u1 := A.upright
    have e : shallowStaple c' = deepStaple c := by simp [shallowStaple, deepStaple, h2]
    have b := B.course
    rw [show layoutStaple (crossingShallow c') = layoutStaple (crossingDeep c) from e] at b
    cases hs : crossingSide c <;> simp only [hs, Bool.false_eq_true, if_false, if_true] at hk u1
    · linarith [b.1, u1.2]
    · split at hk <;> have := (show ∀ p, slotRank p ≤ 19 by decide)
        (arcEnd true (crossingDeep c') (crossingSide c')) <;> omega
  · obtain rfl := hc.resolve_left (Ne.symm h1)
    have e2 : crossingDeep c' = crossingDeep c := (hc'.resolve_left (Ne.symm h2)).symm
    have u1 := A.upright
    have u2 := B.upright
    simp only [deepStaple, e2] at yB u2
    cases hs : crossingSide c <;> cases hs' : crossingSide c' <;>
      simp only [hs, hs', Bool.false_eq_true, if_false, if_true] at hk u1 u2 yA yB
    · have := layoutStaple_depth_add hk
      linarith [bA.1, bB.2]
    · linarith [u1.2, u2.1, (layoutStaple (crossingDeep c)).two_le_width]
    · have := hrle (crossingShallow c'); omega
    · have := hrle (crossingShallow c)
      have := layoutStaple_depth_add (show layoutRank (crossingShallow c') <
        layoutRank (crossingShallow c) by omega)
      linarith [bA.2, bB.1]

theorem groundPoint_positiveArcs (j : Fin 10) (s : ℝ) :
    groundPoint (positiveArcs.arc j s) =
      groundPoint ((layoutStaple j).point ((layoutStaple j).time s)) := rfl

/-- The order of the crossings along an arc. -/
theorem positiveArcs_visit_lt {c c' j i i' : Fin 10}
    (hc : arcCrossing c = (j, i) ∨ arcCrossing c = (i, j))
    (hc' : arcCrossing c' = (j, i') ∨ arcCrossing c' = (i', j))
    (hk : crossingKey j c < crossingKey j c') {s s' r r' : ℝ}
    (e : groundPoint (positiveArcs.arc j s) = groundPoint (positiveArcs.arc i r))
    (e' : groundPoint (positiveArcs.arc j s') = groundPoint (positiveArcs.arc i' r')) :
    s < s' := by
  rw [groundPoint_positiveArcs, groundPoint_positiveArcs] at e e'
  have key : ∀ {d k : Fin 10} {a b : ℝ}, arcCrossing d = (j, k) ∨ arcCrossing d = (k, j) →
      groundPoint ((layoutStaple j).point a) = groundPoint ((layoutStaple k).point b) →
      (j = crossingShallow d ∨ j = crossingDeep d) ∧ ∃ t t',
        groundPoint ((shallowStaple d).point t) = groundPoint ((deepStaple d).point t') ∧
        (if crossingShallow d = j then t else t') = a := by
    intro d k a b hd he
    rcases crossing_pair d with p | p <;> rcases hd with q | q <;> rw [p] at q <;>
      simp only [Prod.mk.injEq] at q <;> obtain ⟨rfl, rfl⟩ := q
    · exact ⟨.inl rfl, a, b, he, if_pos rfl⟩
    · exact ⟨.inr rfl, b, a, he.symm, if_neg (crossingShallow_ne d)⟩
    · exact ⟨.inr rfl, b, a, he.symm, if_neg (crossingShallow_ne d)⟩
    · exact ⟨.inl rfl, a, b, he, if_pos rfl⟩
  obtain ⟨h1, t, t', ht, ea⟩ := key hc e
  obtain ⟨h2, u, u', hu, eb⟩ := key hc' e'
  have := layout_visit_lt h1 h2 hk ht hu
  rw [ea, eb] at this
  exact (layoutStaple j).strictMono_time.lt_iff_lt.1 this

/-- The shadow of a positive block. -/
theorem hasBlockShadow_positiveArcs : HasBlockShadow true positiveArcs := by
  have hcross : ∀ {a b σ : ℝ} {C C' : ℝ},
      Link.planeCross (C * a, C * b) (C' * 0, C' * σ) = C * C' * (a * σ) ∧
      Link.planeCross (C' * 0, C' * σ) (C * a, C * b) = -(C * C' * (a * σ)) :=
          fun {a b σ C C'} => by
    simp only [Link.planeCross]; constructor <;> ring
  refine ⟨fun c => ?_, fun j j' s t e => ?_, fun j c c' hsub i i' s s' t t' hc hc' e e' => ?_,
    fun j j' s t s' t' hj e e' => ?_⟩
  · obtain ⟨t, t', hm, he⟩ := exists_meet_eq c
    obtain ⟨s, hs, es⟩ := (shallowStaple c).exists_time hm.mem_Ioo.1
    obtain ⟨r, hr, er⟩ := (deepStaple c).exists_time hm.mem_Ioo.2
    obtain ⟨z1, z2⟩ := hm.posZ_eq
    have hlayer : (layoutLayer (arcCrossing c).2 : ℝ) < layoutLayer (arcCrossing c).1 := by
      exact_mod_cast layoutLayer_crossing c
    have hv : 0 < sideSign (layoutRight (crossingShallow c)) * (shallowStaple c).velX t :=
      (shallowStaple c).velX_pos hm.course.1 hm.course.2
    have dS := deriv_groundPoint_curve (shallowStaple c) s
    have dT := deriv_groundPoint_curve (deepStaple c) r
    rw [es] at dS
    rw [er, hm.deep.2.1, hm.deep.2.2.1] at dT
    have hC : 0 < (1 + ((shallowStaple c).length - 1) * deriv Real.smoothTransition s) *
        (1 + ((deepStaple c).length - 1) * deriv Real.smoothTransition r) :=
      mul_pos ((shallowStaple c).deriv_time_pos s) ((deepStaple c).deriv_time_pos r)
    have hL := crossingLeft_true c
    have hz := hm.posZ_eq
    rcases crossing_pair c with p | p <;> simp only [p] at hlayer hL ⊢
    · refine ⟨s, r, hs, hr, by rw [← es, ← er] at he; exact he, ?_, ?_, ?_⟩
      · simp [positiveArcs, Staple.curve, Staple.point, es, er, hz.1, hz.2, hlayer]
      all_goals
        simp only [positiveArcs]
        rw [dS, dT, hcross.1]
      · rw [hL]
        cases hr' : layoutRight (crossingShallow c) <;> cases hs' : crossingSide c <;>
          simp [hr', sideSign] at hv ⊢ <;> nlinarith
      · refine mul_ne_zero hC.ne' (mul_ne_zero (fun h0 => by simp [h0] at hv) ?_)
        cases crossingSide c <;> norm_num
    · refine ⟨r, s, hr, hs, by rw [← es, ← er] at he; exact he.symm, ?_, ?_, ?_⟩
      · simp [positiveArcs, Staple.curve, Staple.point, es, er, hz.1, hz.2, hlayer]
      all_goals
        simp only [positiveArcs]
        rw [dS, dT, hcross.2]
      · rw [hL]
        cases hr' : layoutRight (crossingShallow c) <;> cases hs' : crossingSide c <;>
          simp [hr', sideSign, (crossingShallow_ne c).symm] at hv ⊢ <;> nlinarith
      · refine neg_ne_zero.2 (mul_ne_zero hC.ne' (mul_ne_zero (fun h0 => by simp [h0] at hv) ?_))
        cases crossingSide c <;> norm_num
  · rw [groundPoint_positiveArcs, groundPoint_positiveArcs] at e
    rcases eq_or_ne j j' with rfl | hne
    · left
      simp only [groundPoint_point, Prod.ext_iff] at e
      obtain ⟨h, -⟩ := (layoutStaple j).shadowOffset_inj (u := 0) (u' := 0) (by norm_num)
        (by norm_num) (by simpa using e.1) (by simpa using e.2)
      exact ⟨rfl, (layoutStaple j).strictMono_time.injective h⟩
    · right
      have inside : ∀ {k : Fin 10} {v : ℝ}, (layoutStaple k).time v ∈
          Ioo 0 (layoutStaple k).length → v ∈ Ioo (0 : ℝ) 1 := fun {k v} hv => by
        refine ⟨(layoutStaple k).strictMono_time.lt_iff_lt.1 ?_,
          (layoutStaple k).strictMono_time.lt_iff_lt.1 ?_⟩
        · rw [Staple.time_of_nonpos _ le_rfl]; exact hv.1
        · rw [Staple.time_of_one_le _ le_rfl, sub_self, add_zero]; exact hv.2
      obtain ⟨c, ⟨rfl, rfl, hm⟩ | ⟨rfl, rfl, hm⟩⟩ := exists_isLayoutMeet hne e
      · exact ⟨c, crossing_pair c, inside hm.mem_Ioo.1⟩
      · exact ⟨c, (crossing_pair c).symm, inside hm.mem_Ioo.2⟩
  · simp only [if_true]
    exact positiveArcs_visit_lt hc hc' ((show ∀ j c c' : Fin 10, [c, c'].Sublist (arcVisits j) →
      crossingKey j c < crossingKey j c' by decide) j c c' hsub) e e'
  · rw [groundPoint_positiveArcs, groundPoint_positiveArcs] at e e'
    obtain ⟨c, ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩⟩ := exists_isLayoutMeet hj e
    · obtain ⟨h1, h2⟩ := (isLayoutMeet_of_eq e).unique (isLayoutMeet_of_eq e') e e'
      exact ⟨(shallowStaple c).strictMono_time.injective h1,
        (deepStaple c).strictMono_time.injective h2⟩
    · obtain ⟨h1, h2⟩ :=
        (isLayoutMeet_of_eq e.symm).unique (isLayoutMeet_of_eq e'.symm) e.symm e'.symm
      exact ⟨(deepStaple c).strictMono_time.injective h2,
        (shallowStaple c).strictMono_time.injective h1⟩

end Canon.CraneYetter

end
