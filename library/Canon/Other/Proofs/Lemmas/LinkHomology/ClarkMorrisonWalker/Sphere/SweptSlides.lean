import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Sphere.SweptSides
import Canon.Other.Proofs.Lemmas.LinkHomology.ReidemeisterTwo.Circles
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister

/-!
# Second moves in which the top slides

In a second move drawn over the strip in which the top slides, the two new crossings are switched
and follow each other along the top. So they are at places of different parity, the others keep
their parity, the sum of the signs is kept, and the ends of the top stay on their circles.

## Main results

* `Link.FarArc.IsTurnPair.switched_two`, `Link.FarArc.IsTurnPair.oddPlace_old_two`;
* `Link.FarArc.IsTurnPair.switchedWrithe_two`, `Link.FarArc.IsTurnPair.isTopEnd_two`.
-/

noncomputable section

open Set
open scoped ContDiff
open Real (sin cos)

namespace Canon

open LinkHomology
open LinkDiagram (isUpper)

namespace LinkHomology.ReidemeisterTwoData

variable {D D' : LinkDiagram} (M : ReidemeisterTwoData D D')

/-- The outer upper slots at the two new crossings are on one circle where `a` is `0`- and `b` is
`1`-smoothed. -/
theorem markedCircle_outer_upper (B : Finset (Fin D.numCrossings)) :
    markedCircle (.inl (M.crossingA, M.s + 1)) (M.liftState B) =
      markedCircle (.inl (M.crossingB, M.t + 3)) (M.liftState B) := by
  rw [markedCircle_inl_eq_iff]
  have pa := (smoothPartner_even (M.liftState B) M.crossingA M.s_even).2
    (M.crossingA_not_mem_liftState B)
  have pb := (smoothPartner_even (M.liftState B) M.crossingB M.t_even).1
    (M.crossingB_mem_liftState B)
  exact .trans _ _ _ (.rel _ _ (Or.inr pa.2.1))
    (.trans _ _ _ (.rel _ _ (Or.inl M.edge_s)) (.rel _ _ (Or.inr pb.1)))

/-- The upper slots at the new crossings off the bigon are on one circle. -/
theorem markedCircle_eq_of_upper {x y : Fin D'.numCrossings × Fin 4}
    (hx : x.1 = M.crossingA ∨ x.1 = M.crossingB) (hy : y.1 = M.crossingA ∨ y.1 = M.crossingB)
    (hxu : isUpper x = true) (hyu : isUpper y = true) (hxi : ¬M.IsInner x) (hyi : ¬M.IsInner y)
    (B : Finset (Fin D.numCrossings)) :
    markedCircle (.inl x) (M.liftState B) = markedCircle (.inl y) (M.liftState B) := by
  have key : ∀ {z : Fin D'.numCrossings × Fin 4}, (z.1 = M.crossingA ∨ z.1 = M.crossingB) →
      isUpper z = true → ¬M.IsInner z →
      markedCircle (.inl z) (M.liftState B) =
        markedCircle (.inl (M.crossingA, M.s + 1)) (M.liftState B) := by
    rintro ⟨c, j⟩ hc hu hi
    rcases hc with rfl | rfl
    · rw [M.isInner_crossingA_iff] at hi
      have h : ∀ s j : Fin 4, (s : ℕ) % 2 = 0 → ![false, true, false, true] j = true →
          ¬(j = s ∨ j = s + 3) → j = s + 1 := by decide
      obtain rfl : j = M.s + 1 := h _ _ M.s_even hu hi
      rfl
    · rw [M.isInner_crossingB_iff] at hi
      have h : ∀ s j : Fin 4, (s : ℕ) % 2 = 0 → ![false, true, false, true] j = true →
          ¬(j = s ∨ j = s + 1) → j = s + 3 := by decide
      obtain rfl : j = M.t + 3 := h _ _ M.t_even hu hi
      exact (M.markedCircle_outer_upper B).symm
  rw [key hx hxu hxi, key hy hyu hyi]

theorem isInner_edge {x : Fin D'.numCrossings × Fin 4} (h : M.IsInner x) :
    M.IsInner (D'.edge x) := by
  rcases h with rfl | rfl | rfl | rfl
  · rw [M.edge_s]; simp [IsInner]
  · rw [M.edge_s_add_three]; simp [IsInner]
  · rw [M.edge_t]; simp [IsInner]
  · rw [M.edge_t_add_one]; simp [IsInner]

end LinkHomology.ReidemeisterTwoData

namespace Link.FarArc.IsTurnPair

variable {L : Link} {F : L.FarArc} {a b θ θ' : ℝ} {d d' : ℝ → ℝ} {hd : ContDiff ℝ ∞ d}
  {hf : F.Fits θ d} {hd' : ContDiff ℝ ∞ d'} {hf' : F.Fits θ' d'} {D D' : LinkDiagram}
  (hT : F.IsTurnPair a b) (hs : 0 < sin θ) (hs' : 0 < sin θ')
  {V : D.Drawing (F.bentLink θ d hd hf)} {V' : D'.Drawing (F.bentLink θ' d' hd' hf')}
  {U : Set (ℝ × ℝ)} (hU : ∀ p ∈ U, |p.1| < F.radius) {M : ReidemeisterTwoData D D'}
  (hm : (ReidemeisterMove.two M).IsDrawnOver V V' U)
  (htop : F.SlidesTop a b V V' (.two M))

include hT hm htop

/-- The two new crossings are switched, and of the old ones the same as before. -/
theorem switched_two :
    F.switched V' = insert M.crossingA (insert M.crossingB ((F.switched V).image M.old)) := by
  have hA : M.crossingA ∈ F.switched V' := (hT.isTopCrossing_iff V').1 htop.1
  have hB : M.crossingB ∈ F.switched V' := (hT.isTopCrossing_iff V').1 htop.2
  have hold : ∀ c, M.old c ∈ F.switched V' ↔ c ∈ F.switched V := fun c =>
    F.mem_switched_congr V V' (hm.1.1 c (by simp)).2.2
  ext z
  simp only [Finset.mem_insert, Finset.mem_image]
  constructor
  · intro hz
    by_cases h₁ : z = M.crossingA
    · exact .inl h₁
    by_cases h₂ : z = M.crossingB
    · exact .inr (.inl h₂)
    obtain ⟨c, rfl⟩ := M.exists_old_of_ne h₁ h₂
    exact .inr (.inr ⟨c, (hold c).1 hz, rfl⟩)
  · rintro (rfl | rfl | ⟨c, hc, rfl⟩)
    exacts [hA, hB, (hold c).2 hc]

/-- The sum of the signs of the switched crossings is kept. -/
theorem switchedWrithe_two : F.switchedWrithe V' = F.switchedWrithe V := by
  rw [switchedWrithe, switchedWrithe, hT.switched_two hm htop, Finset.sum_insert (by
    simp [M.crossingA_ne_crossingB, M.old_ne_crossingA]), Finset.sum_insert (by
    simp [M.old_ne_crossingB]), Finset.sum_image fun x _ y _ e => M.old_injective e]
  have hbig : D'.isPositive M.crossingB = !D'.isPositive M.crossingA :=
    LinkDiagram.isPositive_of_isBigon M.isBigon
  have hold : ∀ c, D'.isPositive (M.old c) = D.isPositive c := fun c => (M.isPositive_eq c).symm
  simp only [hbig, hold]
  cases D'.isPositive M.crossingA <;> simp

include hs' hU

/-- The two new crossings follow each other along the top. -/
theorem isTopNext_two :
    F.IsTopNext V' M.crossingA M.crossingB ∨ F.IsTopNext V' M.crossingB M.crossingA := by
  have h : ∀ s : Fin 4, (s : ℕ) % 2 = 0 → ![false, true, false, true] (s + 3) = true := by decide
  obtain ⟨-, hn⟩ := hT.isTopNext_of_side F V' hs' hU (x := (M.crossingA, M.s + 3))
    ((hT.isTopCrossing_iff V').1 htop.1) (h _ M.s_even)
    (hm.2.2.1 _ (by simp [ReidemeisterMove.newSides]))
  rw [M.edge_s_add_three] at hn
  cases hflag : D'.isOutgoing (M.crossingA, M.s + 3) <;> rw [hflag] at hn
  exacts [.inr hn, .inl hn]

/-- The old switched crossings keep the parity of their places. -/
theorem oddPlace_old_two {c : Fin D.numCrossings} (hc : c ∈ F.switched V) :
    F.oddPlace V' (M.old c) = F.oddPlace V c := by
  have hpt : ∀ z, V'.crossingPoint (M.old z) = V.crossingPoint z := fun z =>
    (hm.1.1 z (by simp)).2.2
  have hzmem : M.old c ∈ F.switched V' := (F.mem_switched_congr V V' (hpt c)).2 hc
  have hside : (V'.crossingPoint M.crossingA).1 < (V'.crossingPoint (M.old c)).1 ↔
      (V'.crossingPoint M.crossingB).1 < (V'.crossingPoint (M.old c)).1 := by
    rcases hT.isTopNext_two hs' hU hm htop with hn | hn
    · exact hT.fst_lt_iff_of_isTopNext F V' hs' hn hzmem (M.old_ne_crossingA c)
        (M.old_ne_crossingB c)
    · exact (hT.fst_lt_iff_of_isTopNext F V' hs' hn hzmem (M.old_ne_crossingB c)
        (M.old_ne_crossingA c)).symm
  classical
  refine decide_eq_decide.2 ?_
  rw [hT.switched_two hm htop, Finset.filter_insert, Finset.filter_insert, Finset.filter_image,
    Finset.filter_congr (p := fun z => (V'.crossingPoint (M.old z)).1 <
      (V'.crossingPoint (M.old c)).1) (q := fun z => (V.crossingPoint z).1 < (V.crossingPoint c).1)
      (fun z _ => by rw [hpt, hpt])]
  by_cases hlt : (V'.crossingPoint M.crossingB).1 < (V'.crossingPoint (M.old c)).1
  · rw [if_pos hlt, if_pos (hside.2 hlt), Finset.card_insert_of_notMem (by
      simp [M.crossingA_ne_crossingB, M.old_ne_crossingA]), Finset.card_insert_of_notMem (by
      simp [M.old_ne_crossingB]), Finset.card_image_of_injective _ M.old_injective,
      Nat.odd_add_one, Nat.odd_add_one, not_not]
  · rw [if_neg hlt, if_neg (mt hside.1 hlt), Finset.card_image_of_injective _ M.old_injective]

/-- The new crossings are at places of both parities. -/
theorem oddPlace_ne_two : F.oddPlace V' M.crossingA ≠ F.oddPlace V' M.crossingB := by
  rcases hT.isTopNext_two hs' hU hm htop with hn | hn
  · exact hT.oddPlace_ne_of_isTopNext hs' V' hn
  · exact (hT.oddPlace_ne_of_isTopNext hs' V' hn).symm

include hs

omit htop in
/-- The ends of the top stay on their circles, off the bigon. -/
theorem isTopEnd_two {e : Bool} {p : MarkedPoint D.toUnorientedDiagram}
    {p' : MarkedPoint D'.toUnorientedDiagram} (hp : F.IsTopEnd V e p)
    (hp' : F.IsTopEnd V' e p') :
    ¬M.IsInnerPoint p' ∧ ∀ B, markedCircle p' (M.liftState B) =
      markedCircle (M.identify p) (M.liftState B) := by
  obtain ⟨c, hc, hext, rfl⟩ := hp
  obtain ⟨c', hc', hext', rfl⟩ := hp'
  have hpt : ∀ z, V'.crossingPoint (M.old z) = V.crossingPoint z := fun z =>
    (hm.1.1 z (by simp)).2.2
  have hmem : ∀ z, M.old z ∈ F.switched V' ↔ z ∈ F.switched V := fun z =>
    F.mem_switched_congr V V' (hpt z)
  have htime : ∀ z ∈ F.switched V, F.topTime V' (M.old z) = F.topTime V z := fun z hz =>
    hT.topTime_eq_of_fst_eq hs V hs' V' hz ((hmem z).2 hz) (congrArg Prod.fst (hpt z))
  have hidentify : ∀ x, M.identify (.inl x) = .inl (M.old x.1, x.2) := fun _ => rfl
  rcases em (∃ z, M.old z = c') with ⟨z, rfl⟩ | hnew
  · -- the end is at an old crossing
    have hz := (hmem z).1 hc'
    obtain rfl : z = c := hT.topTime_injOn hs V hz hc (by
      have h₁ := hext z hz
      have h₂ := hext' (M.old c) ((hmem c).2 hc)
      cases e <;> simp only [Bool.false_eq_true, if_false, if_true, htime _ hz, htime _ hc]
        at h₁ h₂ <;> linarith)
    refine ⟨fun ⟨x, hx, hi⟩ => M.not_isInner_old z _ (Sum.inl.inj hx ▸ hi), fun B => ?_⟩
    rw [hidentify]
    simp only [LinkDiagram.outSlot, LinkDiagram.inSlot, M.isPositive_eq z]
    rfl
  have hnew' : ∀ {z : Fin D'.numCrossings}, (∀ w, M.old w ≠ z) →
      z = M.crossingA ∨ z = M.crossingB := fun {z} h => by
    by_contra hno
    push Not at hno
    obtain ⟨w, hw⟩ := M.exists_old_of_ne hno.1 hno.2
    exact h w hw
  have hc'AB := hnew' fun w hw => hnew ⟨w, hw⟩
  -- no inner slot leads on along the top
  have hinner : ∀ {x : Fin D'.numCrossings × Fin 4}, M.IsInner x → V'.EdgeInside x U := by
    intro x hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact hm.2.2.1 _ (by simp [ReidemeisterMove.newSides])
    · exact hm.2.2.1 _ (by simp [ReidemeisterMove.newSides])
    · rw [← M.edge_s]
      exact (V'.edgeInside_edge _ U).2 (hm.2.2.1 _ (by simp [ReidemeisterMove.newSides]))
    · rw [← M.edge_s_add_three]
      exact (V'.edgeInside_edge _ U).2 (hm.2.2.1 _ (by simp [ReidemeisterMove.newSides]))
  have hold : M.old c ∈ F.switched V' := (hmem c).2 hc
  cases e
  · simp only [Bool.false_eq_true, if_false] at hext hext' ⊢
    have hlt : F.topTime V' c' < F.topTime V' (M.old c) := (hext' _ hold).lt_of_ne fun e =>
      hnew ⟨c, (hT.topTime_injOn hs' V' hc' hold e).symm⟩
    have hni : ¬M.IsInner (c', D'.inSlot c' true) := fun hi => by
      obtain ⟨w, hw, -⟩ :=
        hT.exists_isTopNext_of_edgeInside_inSlot hs' V' hU hc' (hinner hi)
      exact (hext' w hw.mem).not_gt hw.lt
    classical
    obtain ⟨w, hw, hwmax⟩ := Finset.exists_max_image
      ((F.switched V').filter fun z => F.topTime V' z < F.topTime V' (M.old c)) (F.topTime V')
      ⟨c', Finset.mem_filter.2 ⟨hc', hlt⟩⟩
    obtain ⟨hwmem, hwlt⟩ := Finset.mem_filter.1 hw
    have hn : F.IsTopNext V' w (M.old c) := ⟨hwmem, hold, hwlt, fun z hz hzI =>
      (hwmax z (Finset.mem_filter.2 ⟨hz, hzI.2⟩)).not_gt hzI.1⟩
    have hwAB : w = M.crossingA ∨ w = M.crossingB := hnew' fun u hu => by
      subst hu
      have := hext u ((hmem u).1 hwmem)
      rw [htime u ((hmem u).1 hwmem), htime c hc] at hwlt
      linarith
    have hedge := hT.edge_outSlot_of_isTopNext hs' V' hn
    refine ⟨fun ⟨x, hx, hi⟩ => hni (Sum.inl.inj hx ▸ hi), fun B => ?_⟩
    rw [hidentify, show D.inSlot c true = D'.inSlot (M.old c) true by
      simp only [LinkDiagram.inSlot, M.isPositive_eq c]
      rfl]
    refine Eq.trans (M.markedCircle_eq_of_upper hc'AB hwAB (LinkDiagram.isUpper_inSlot c' true)
      (LinkDiagram.isUpper_outSlot w true) hni (fun hi => ?_) B) ?_
    · exact M.not_isInner_old c _ (hedge ▸ M.isInner_edge hi)
    · rw [markedCircle_inl_eq_iff]
      exact .rel _ _ (Or.inl hedge)
  · simp only [if_true] at hext hext' ⊢
    have hlt : F.topTime V' (M.old c) < F.topTime V' c' := (hext' _ hold).lt_of_ne fun e =>
      hnew ⟨c, hT.topTime_injOn hs' V' hold hc' e⟩
    have hni : ¬M.IsInner (c', D'.outSlot c' true) := fun hi => by
      obtain ⟨w, hw, -⟩ := hT.exists_isTopNext_of_edgeInside hs' V' hU hc' (hinner hi)
      exact (hext' w hw.mem').not_gt hw.lt
    classical
    obtain ⟨w, hw, hwmin⟩ := Finset.exists_min_image
      ((F.switched V').filter fun z => F.topTime V' (M.old c) < F.topTime V' z) (F.topTime V')
      ⟨c', Finset.mem_filter.2 ⟨hc', hlt⟩⟩
    obtain ⟨hwmem, hwlt⟩ := Finset.mem_filter.1 hw
    have hn : F.IsTopNext V' (M.old c) w := ⟨hold, hwmem, hwlt, fun z hz hzI =>
      (hwmin z (Finset.mem_filter.2 ⟨hz, hzI.1⟩)).not_gt hzI.2⟩
    have hwAB : w = M.crossingA ∨ w = M.crossingB := hnew' fun u hu => by
      subst hu
      have := hext u ((hmem u).1 hwmem)
      rw [htime u ((hmem u).1 hwmem), htime c hc] at hwlt
      linarith
    have hedge := hT.edge_outSlot_of_isTopNext hs' V' hn
    refine ⟨fun ⟨x, hx, hi⟩ => hni (Sum.inl.inj hx ▸ hi), fun B => ?_⟩
    rw [hidentify, show D.outSlot c true = D'.outSlot (M.old c) true by
      simp only [LinkDiagram.outSlot, M.isPositive_eq c]
      rfl]
    refine Eq.trans (M.markedCircle_eq_of_upper hc'AB hwAB (LinkDiagram.isUpper_outSlot c' true)
      (LinkDiagram.isUpper_inSlot w true) hni (fun hi => ?_) B) ?_
    · exact M.not_isInner_old c (D'.outSlot (M.old c) true)
        (by simpa only [← hedge, D'.edge_edge] using M.isInner_edge hi)
    · rw [markedCircle_inl_eq_iff, ← hedge]
      exact .rel _ _ (Or.inl (D'.edge_edge _))

end Link.FarArc.IsTurnPair

end Canon

end
