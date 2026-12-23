import Canon.Lyubashenko.Proofs.Bichrome.KeptMoves

/-!
# The isotopy moves give related middles

A move of crossings, maxima and red minima is a move of the words that are left; a kept generator
passes a lowered one; every other move is read in the category on each recolouring of its red
ends.

## Main results

* `Lyubashenko.Bichrome.relatedMiddles_of_move`: the two sides of a move are related.
-/

open CategoryTheory MonoidalCategory Limits
open Canon Canon.SlicedTangle Canon.RibbonCategory TensorCat Lyubashenko.Contraction

noncomputable section

namespace Lyubashenko.Bichrome

universe w v u

section Copies

variable {κ : Type w} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v} {red : κ → Prop}

theorem Alike.whisker {x y : Slice κ Coupon} (h : Alike red x y) {l r l' r' : List (TangleEnd κ)}
    (hl : l.length = l'.length) (hr : r.length = r'.length) :
    Alike red (x.whisker l r) (y.whisker l' r') := by
  cases h with
  | lowered hk h₁ h₂ => exact .lowered hk (by simp [hl, h₁]) (by simp [hr, h₂])
  | crossing a b a' b' o h₁ h₂ =>
    exact .crossing a b a' b' o (by simp [hl, h₁]) (by simp [hr, h₂])
  | cap a a' h₁ h₂ => exact .cap a a' (by simp [hl, h₁]) (by simp [hr, h₂])

theorem alike_map_whisker {W W' : List (Slice κ Coupon)} (h : List.Forall₂ (Alike red) W W')
    {l r l' r' : List (TangleEnd κ)} (hl : l.length = l'.length) (hr : r.length = r'.length) :
    List.Forall₂ (Alike red) (W.map (Slice.whisker · l r)) (W'.map (Slice.whisker · l' r')) :=
  List.rel_map (R := Alike red) (fun _ _ hxy => hxy.whisker hl hr) h

/-- A word without red minima is a copy of itself. -/
theorem alike_self : ∀ {W : List (Slice κ Coupon)},
    (∀ x ∈ W, ∀ a, x.gen = .cup a → ¬ red a.1) → List.Forall₂ (Alike red) W W
  | [], _ => .nil
  | ⟨l, g, r⟩ :: W, h => by
    refine .cons ?_ (alike_self fun y hy => h y (List.mem_cons_of_mem _ hy))
    cases g with
    | crossing a b o => exact .crossing a b a b o rfl rfl
    | cap a => exact .cap a a rfl rfl
    | cup a => exact .lowered (by simp [keep, h _ List.mem_cons_self a rfl]) rfl rfl
    | coupon box => exact .lowered rfl rfl rfl

theorem alike_passRight (x x' : TangleEnd κ) (o : Bool) : ∀ s : List (TangleEnd κ),
    List.Forall₂ (Alike (Coupon := Coupon) red) (passRight x o s) (passRight x' o s)
  | [] => .nil
  | b :: s => by
    simp only [passRight]
    exact .cons (.crossing _ _ _ _ o rfl rfl) (alike_map_whisker (alike_passRight x x' o s) rfl rfl)

theorem mem_of_cup_mem_cupsWord : ∀ {s : List (TangleEnd κ)} {x : Slice κ Coupon},
    x ∈ cupsWord s → ∀ a, x.gen = .cup a → a ∈ s
  | [], _, h, _, _ => by simp [cupsWord] at h
  | b :: s, x, h, a, ha => by
    simp only [cupsWord, List.mem_cons, List.mem_map] at h
    rcases h with rfl | ⟨y, hy, rfl⟩
    · simp only [Generator.cup.injEq] at ha
      simp [ha]
    · exact List.mem_cons_of_mem b (mem_of_cup_mem_cupsWord hy a ha)

theorem gen_ne_cup_of_mem_capsWord : ∀ {s : List (TangleEnd κ)} {x : Slice κ Coupon},
    x ∈ capsWord s → ∀ a, x.gen ≠ .cup a
  | [], _, h, _ => by simp [capsWord] at h
  | b :: s, x, h, a => by
    simp only [capsWord, List.mem_append, List.mem_map, List.mem_singleton] at h
    rcases h with ⟨y, hy, rfl⟩ | rfl
    · exact gen_ne_cup_of_mem_capsWord hy a
    · simp

theorem blue_of_lowered {g : Generator κ Coupon} (h : ∀ a ∈ block g, ¬ red a.1) :
    (∀ a ∈ g.src, ¬ red a.1) ∧ ∀ a ∈ g.tgt, ¬ red a.1 :=
  ⟨fun a ha => h a.flip (List.mem_append_left _ (by
      simp only [dualEnds, List.mem_reverse, List.mem_map]
      exact ⟨a, ha, rfl⟩)),
    fun a ha => h a (List.mem_append_right _ ha)⟩

end Copies

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] [HasZeroMorphisms C]
  {F : C} {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F} {α : 𝟙_ C ⟶ F} {red : C → Prop}

variable (j α red) in
/-- The two middles are related below the upper word `a`. -/
def RelatedMiddles (S : List (TangleEnd C)) (u₁ u₂ a : List (Sl C)) : Prop :=
  Related j α red S (nf red a).ends (nf red (u₁ ++ a)).ends (nf red (u₂ ++ a)).ends
    ((nf red u₁).vec.map (Slice.whisker · [] (nf red a).ends))
    ((nf red u₂).vec.map (Slice.whisker · [] (nf red a).ends))
    (nf red (u₁ ++ a)).word (nf red (u₂ ++ a)).word

theorem RelatedMiddles.symm {S : List (TangleEnd C)} {u₁ u₂ a : List (Sl C)}
    (h : RelatedMiddles j α red S u₁ u₂ a) : RelatedMiddles j α red S u₂ u₁ a :=
  Related.symm h

/-- A kept move. -/
theorem relatedMiddles_kept (hj : IsRightDualCoend F j) {v v' : List (Slice C (NoCoupon C))}
    {s t : List (TangleEnd C)} {w w' : List (Sl C)} (hm : Move v v') (hv : IsPath s v t)
    (hv' : IsPath s v' t) (hc : ∀ x ∈ v, ∀ a, x.gen = .cup a → red a.1)
    (hc' : ∀ x ∈ v', ∀ a, x.gen = .cup a → red a.1) (e : v.map Slice.liftNoCoupon = w)
    (e' : v'.map Slice.liftNoCoupon = w') (l r : List (TangleEnd C)) {a : List (Sl C)}
    (ha : IsPath (l ++ (t ++ r)) a []) (sa : IsSeparated red a) :
    RelatedMiddles j α red (l ++ (s ++ r)) (w.map (Slice.whisker · l r))
      (w'.map (Slice.whisker · l r)) a := by
  subst e e'
  exact related_kept_move hj hm hv hv' hc hc' l r ha sa

/-- A move read on the recolourings of its red ends. -/
theorem relatedMiddles_of_same {s t : List (TangleEnd C)} {w w' : List (Sl C)}
    (hw : IsPath s w t) (hw' : IsPath s w' t) (l r : List (TangleEnd C)) {a : List (Sl C)}
    (ha : IsPath (l ++ (t ++ r)) a []) (sw : IsSeparated red (w.map (Slice.whisker · l r)))
    (sw' : IsSeparated red (w'.map (Slice.whisker · l r))) (sa : IsSeparated red a)
    (h : ∀ s', Recoloured red s s' → ∃ (t' : List (TangleEnd C)) (v v' : List (Sl C)),
      List.Forall₂ (Alike red) w v ∧ List.Forall₂ (Alike red) w' v' ∧
      IsPath s' v t' ∧ IsPath s' v' t' ∧ Same v v') :
    RelatedMiddles j α red (l ++ (s ++ r)) (w.map (Slice.whisker · l r))
      (w'.map (Slice.whisker · l r)) a := by
  refine related_of_alike (hw.whisker l r) (hw'.whisker l r) ha sw sw' sa fun L hL => ?_
  obtain ⟨l', q, rfl, hl, hq⟩ := hL.of_append
  obtain ⟨s', r', rfl, hs, hr⟩ := hq.of_append
  obtain ⟨t', v, v', av, av', pv, pv', e⟩ := h s' hs
  refine ⟨l' ++ (t' ++ r'), v.map (Slice.whisker · l' r'), v'.map (Slice.whisker · l' r'),
    alike_map_whisker av hl.length_eq.symm hr.length_eq.symm,
    alike_map_whisker av' hl.length_eq.symm hr.length_eq.symm,
    pv.whisker l' r', pv'.whisker l' r', fun R K => ?_⟩
  simp only [map_whisker_map_whisker, List.nil_append]
  refine pullW_eq_of_evalEq e l' (r' ++ R) (t := l' ++ (t' ++ (r' ++ R)))
    (t' := l' ++ (t' ++ (r' ++ R))) ?_ ?_ K
  · simpa using pv.whisker l' (r' ++ R)
  · simpa using pv'.whisker l' (r' ++ R)

/-- A Turaev move gives related middles. -/
theorem relatedMiddles_of_turaev (hj : IsRightDualCoend F j) {w w' : List (Sl C)}
    (hm : Move w w') {s t : List (TangleEnd C)} (hw : IsPath s w t) (hw' : IsPath s w' t)
    (l r : List (TangleEnd C)) {a : List (Sl C)} (ha : IsPath (l ++ (t ++ r)) a [])
    (sw : IsSeparated red (w.map (Slice.whisker · l r)))
    (sw' : IsSeparated red (w'.map (Slice.whisker · l r))) (sa : IsSeparated red a) :
    RelatedMiddles j α red (l ++ (s ++ r)) (w.map (Slice.whisker · l r))
      (w'.map (Slice.whisker · l r)) a := by
  have same := evalEq_of_move (id : C → C) boxMap hm
  -- without red minima and with blue first line nothing is recoloured
  have plain : (∀ c ∈ s, ¬ red c.1) → (∀ x ∈ w, ∀ c, x.gen = .cup c → ¬ red c.1) →
      (∀ x ∈ w', ∀ c, x.gen = .cup c → ¬ red c.1) →
      RelatedMiddles j α red (l ++ (s ++ r)) (w.map (Slice.whisker · l r))
        (w'.map (Slice.whisker · l r)) a := fun hs hc hc' =>
    relatedMiddles_of_same hw hw' l r ha sw sw' sa fun s' hs' => by
      obtain rfl := hs'.eq_of_blue hs
      exact ⟨t, w, w', alike_self hc, alike_self hc', hw, hw', same⟩
  cases hm with
  | interchange g h m =>
    obtain rfl : s = g.src ++ (m ++ h.src) := by simpa [Slice.src] using hw.1.symm
    obtain rfl : g.tgt ++ (m ++ h.tgt) = t := by simpa [Slice.tgt, IsPath] using hw.2.2
    rcases hg : keep red g with _ | y <;> rcases hh : keep red h with _ | y'
    · have bg := blue_of_lowered (sw (Slice.whisker ⟨[], g, m ++ h.src⟩ l r) (by simp) hg)
      have bh := blue_of_lowered (sw (Slice.whisker ⟨g.tgt ++ m, h, []⟩ l r) (by simp) hh)
      refine relatedMiddles_of_same hw hw' l r ha sw sw' sa fun s' hs' => ?_
      obtain ⟨p, q, rfl, hp, hq⟩ := hs'.of_append
      obtain ⟨m', z, rfl, hm', hz⟩ := hq.of_append
      obtain rfl := hp.eq_of_blue bg.1
      obtain rfl := hz.eq_of_blue bh.1
      refine ⟨g.tgt ++ (m' ++ h.tgt), [⟨[], g, m' ++ h.src⟩, ⟨g.tgt ++ m', h, []⟩],
        [⟨g.src ++ m', h, []⟩, ⟨[], g, m' ++ h.tgt⟩], ?_, ?_, ?_, ?_,
        evalEq_interchange id boxMap g h m'⟩
      · exact .cons (.lowered hg rfl (by simp [hm'.length_eq]))
          (.cons (.lowered hh (by simp [hm'.length_eq]) rfl) .nil)
      · exact .cons (.lowered hh (by simp [hm'.length_eq]) rfl)
          (.cons (.lowered hg rfl (by simp [hm'.length_eq])) .nil)
      all_goals simp [IsPath, Slice.src, Slice.tgt]
    · obtain rfl := liftNoCoupon_of_keep hh
      obtain ⟨h₁, h₂⟩ := src_tgt_lift (Coupon := Box C) y'
      have hb := sw (Slice.whisker ⟨[], g, m ++ (y'.liftNoCoupon : Generator C (Box C)).src⟩ l r)
        (by simp) hg
      have := related_kept_right (j := j) (α := α) hj (y := y')
        (fun c hc => red_of_keep_cup (hh.trans (congrArg some hc))) hg hb l m r (a := a)
        (by simpa [h₂] using ha) sa rfl rfl
      simpa [RelatedMiddles, Slice.whisker, h₁, h₂] using this
    · obtain rfl := liftNoCoupon_of_keep hg
      obtain ⟨h₁, h₂⟩ := src_tgt_lift (Coupon := Box C) y
      have hb := sw (Slice.whisker ⟨(y.liftNoCoupon : Generator C (Box C)).tgt ++ m, h, []⟩ l r)
        (by simp) hh
      have := related_kept_left (j := j) (α := α) hj (y := y)
        (fun c hc => red_of_keep_cup (hg.trans (congrArg some hc))) hh hb l m r (a := a)
        (by simpa [h₂] using ha) sa rfl rfl
      simpa [RelatedMiddles, Slice.whisker, h₁, h₂] using this
    · obtain rfl := liftNoCoupon_of_keep hg
      obtain rfl := liftNoCoupon_of_keep hh
      obtain ⟨g₁, g₂⟩ := src_tgt_lift (Coupon := Box C) y
      obtain ⟨h₁, h₂⟩ := src_tgt_lift (Coupon := Box C) y'
      have hy : ∀ c, y = .cup c → red c.1 := fun c hc =>
        red_of_keep_cup (hg.trans (congrArg some hc))
      have hy' : ∀ c, y' = .cup c → red c.1 := fun c hc =>
        red_of_keep_cup (hh.trans (congrArg some hc))
      refine relatedMiddles_kept hj (Move.interchange y y' m) ?_ ?_ ?_ ?_ ?_ ?_ l r ha sa
      · simp [IsPath, Slice.src, Slice.tgt, g₁, g₂, h₁, h₂]
      · simp [IsPath, Slice.src, Slice.tgt, g₁, g₂, h₁, h₂]
      · simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro x (rfl | rfl) c hc
        exacts [hy c hc, hy' c hc]
      · simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro x (rfl | rfl) c hc
        exacts [hy' c hc, hy c hc]
      · simp [Slice.liftNoCoupon, h₁, g₂]
      · simp [Slice.liftNoCoupon, g₁, h₂]
  | curl c o =>
    obtain rfl : s = [c] := by simpa [Slice.src, Generator.src] using hw.1.symm
    by_cases hc : red c.1
    · exact relatedMiddles_kept hj (Move.curl c o) hw hw' (by simp [hc, -Prod.forall])
        (by simp [TangleEnd.flip, hc, -Prod.forall]) rfl rfl l r ha sa
    · exact plain (by simp [hc]) (by simp [hc, -Prod.forall])
        (by simp [TangleEnd.flip, hc, -Prod.forall])
  | crossingPair x y o =>
    exact relatedMiddles_kept hj (Move.crossingPair x y o) hw hw' (by simp) (by simp) rfl rfl l r
      ha sa
  | triangle x y z =>
    exact relatedMiddles_kept hj (Move.triangle x y z) hw hw' (by simp) (by simp) rfl rfl l r
      ha sa
  | zigzagLeft c =>
    obtain rfl : s = [c] := by simpa [Slice.src, Generator.src] using hw.1.symm
    by_cases hc : red c.1
    · exact relatedMiddles_kept hj (Move.zigzagLeft c) hw hw'
        (by simp [TangleEnd.flip, hc, -Prod.forall]) (by simp) rfl rfl l r ha sa
    · exact plain (by simp [hc]) (by simp [TangleEnd.flip, hc, -Prod.forall]) (by simp)
  | zigzagRight c =>
    obtain rfl : s = [c] := by simpa [Slice.src, Generator.src] using hw.1.symm
    by_cases hc : red c.1
    · exact relatedMiddles_kept hj (Move.zigzagRight c) hw hw'
        (by simp [hc, -Prod.forall]) (by simp) rfl rfl l r ha sa
    · exact plain (by simp [hc]) (by simp [hc, -Prod.forall]) (by simp)
  | slideCup x c o =>
    obtain rfl : s = [x] := by simpa [Slice.src, Generator.src] using hw.1.symm
    by_cases hc : red c.1
    · exact relatedMiddles_kept hj (Move.slideCup x c o) hw hw'
        (by simp [hc, -Prod.forall]) (by simp [hc, -Prod.forall]) rfl rfl l r ha sa
    · refine relatedMiddles_of_same hw hw' l r ha sw sw' sa fun s' hs' => ?_
      match s', hs' with
      | _, .cons (b := x') _ .nil =>
        refine ⟨[c, c.flip, x'], _, _, ?_, ?_, ?_, ?_, evalEq_slideCup id boxMap x' c o⟩
        · exact .cons (.lowered (by simp [keep, hc]) rfl rfl)
            (.cons (.crossing _ _ _ _ o rfl rfl) (.cons (.crossing _ _ _ _ o rfl rfl) .nil))
        · exact .cons (.lowered (by simp [keep, hc]) rfl rfl) .nil
        all_goals simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  | slideCap x c o =>
    exact relatedMiddles_kept hj (Move.slideCap x c o) hw hw' (by simp) (by simp) rfl rfl l r ha sa

/-- A coupon rule gives related middles. -/
theorem relatedMiddles_of_rule {w w' : List (Sl C)} (hm : CouponRule w w')
    {s t : List (TangleEnd C)} (hw : IsPath s w t) (hw' : IsPath s w' t)
    (l r : List (TangleEnd C)) {a : List (Sl C)} (ha : IsPath (l ++ (t ++ r)) a [])
    (sw : IsSeparated red (w.map (Slice.whisker · l r)))
    (sw' : IsSeparated red (w'.map (Slice.whisker · l r))) (sa : IsSeparated red a) :
    RelatedMiddles j α red (l ++ (s ++ r)) (w.map (Slice.whisker · l r))
      (w'.map (Slice.whisker · l r)) a := by
  rcases hm with ⟨p, q, box, x, o, rfl, rfl⟩ | ⟨p, q, box, rfl, rfl⟩
  · obtain rfl : s = x :: p := by simpa [Slice.src, Generator.src] using hw.1.symm
    have bb := blue_of_lowered
      (sw (Slice.whisker ⟨[x], .coupon box, []⟩ l r) (by simp) rfl)
    refine relatedMiddles_of_same hw hw' l r ha sw sw' sa fun s' hs' => ?_
    match s', hs' with
    | _, .cons (b := x') (l₂ := p') _ hp =>
      obtain rfl := Recoloured.eq_of_blue hp bb.1
      refine ⟨q ++ [x'], ⟨[x'], .coupon box, []⟩ :: passRight x' o q,
        passRight x' o p' ++ [⟨[], .coupon box, [x']⟩], ?_, ?_, ?_, ?_,
        respectsCouponMoves (id : C → C) boxMap _ _ (CouponRule.slide box x' o)⟩
      · exact .cons (.lowered rfl rfl rfl) (alike_passRight _ _ o q)
      · exact List.rel_append (alike_passRight _ _ o p') (.cons (.lowered rfl rfl rfl) .nil)
      · refine ⟨by simp [Slice.src, Generator.src], ?_⟩
        simpa [Slice.tgt, Generator.tgt] using isPath_passRight (Coupon := Box C) x' o q
      · exact IsPath.append (isPath_passRight (Coupon := Box C) x' o p')
          (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
  · have bb := blue_of_lowered
      (sw (Slice.whisker ⟨dualEnds q, .coupon box, dualEnds p⟩ l r) (by simp) rfl)
    simp only [Generator.src, Generator.tgt] at bb
    have hd : ∀ {z : List (TangleEnd C)}, (∀ c ∈ z, ¬ red c.1) →
        ∀ c ∈ dualEnds z, ¬ red c.1 := by
      intro z hz c hc
      simp only [dualEnds, List.mem_reverse, List.mem_map] at hc
      obtain ⟨b, hb, rfl⟩ := hc
      exact hz b hb
    obtain rfl : s = dualEnds q := by
      refine IsPath.src_unique (by simp) hw (t' := dualEnds p) ?_
      refine IsPath.append (t := dualEnds q ++ (p ++ dualEnds p)) ?_ ⟨rfl, ?_⟩
      · simpa using (isPath_cupsWord (Coupon := Box C) p).whisker (dualEnds q) []
      · simpa [Slice.tgt, Generator.tgt, dualEnds_dualEnds] using
          (isPath_capsWord (Coupon := Box C) (dualEnds q)).whisker [] (dualEnds p)
    refine relatedMiddles_of_same hw hw' l r ha sw sw' sa fun s' hs' => ?_
    obtain rfl := hs'.eq_of_blue (hd bb.2)
    refine ⟨t, _, _, alike_self ?_, alike_self ?_, hw, hw',
      respectsCouponMoves (id : C → C) boxMap _ _ (CouponRule.turn box)⟩
    all_goals
      simp only [List.mem_append, List.mem_cons, List.mem_map]
      rintro y (⟨z, hz, rfl⟩ | rfl | ⟨z, hz, rfl⟩) c hc
    · exact bb.1 c (mem_of_cup_mem_cupsWord hz c hc)
    · simp at hc
    · exact absurd hc (gen_ne_cup_of_mem_capsWord hz c)
    · exact hd bb.1 c (mem_of_cup_mem_cupsWord hz c hc)
    · simp at hc
    · exact absurd hc (gen_ne_cup_of_mem_capsWord hz c)

end Lyubashenko.Bichrome
