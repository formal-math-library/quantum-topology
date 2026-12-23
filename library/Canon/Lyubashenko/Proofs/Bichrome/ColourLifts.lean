import Canon.Lyubashenko.Proofs.Bichrome.CutDrawing

/-!
# Isotopies of words lift along a change of colours

Every strand in the window of a move ends on the boundary of the window or at a coupon. So finer
colours of one word of a move give finer colours of the other one.

## Main results

* `Canon.SlicedTangle.exists_equivalent_mapColours_eq`
-/

namespace Canon.SlicedTangle

universe u u' v v'

variable {κ : Type u} {κ' : Type u'} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {Coupon' : List (TangleEnd κ') → List (TangleEnd κ') → Type v'} {f : κ → κ'}
  {g : ∀ {s t : List (TangleEnd κ)}, Coupon s t →
    Coupon' (s.map (Prod.map f _root_.id)) (t.map (Prod.map f _root_.id))}

theorem flip_inj {a b : TangleEnd κ} : a.flip = b.flip ↔ a = b :=
  ⟨fun h => by rw [← TangleEnd.flip_flip a, h, TangleEnd.flip_flip], fun h => h ▸ rfl⟩

theorem flip_map (a : TangleEnd κ) :
    TangleEnd.flip (Prod.map f _root_.id a) = Prod.map f _root_.id a.flip := rfl

theorem Slice.mapColours_eq_crossing {x : Slice κ Coupon} {l r : List (TangleEnd κ')}
    {a b : TangleEnd κ'} {o : Bool} :
    x.mapColours f g = ⟨l, .crossing a b o, r⟩ ↔ ∃ l' a' b' r', x = ⟨l', .crossing a' b' o, r'⟩ ∧
      l'.map (Prod.map f _root_.id) = l ∧ Prod.map f _root_.id a' = a ∧
        Prod.map f _root_.id b' = b ∧ r'.map (Prod.map f _root_.id) = r := by
  obtain ⟨l', c, r'⟩ := x
  cases c <;> simp [mapColours, Generator.mapColours, and_assoc, and_left_comm, -Prod.exists]

theorem Slice.mapColours_eq_cup {x : Slice κ Coupon} {l r : List (TangleEnd κ')}
    {a : TangleEnd κ'} :
    x.mapColours f g = ⟨l, .cup a, r⟩ ↔ ∃ l' a' r', x = ⟨l', .cup a', r'⟩ ∧
      l'.map (Prod.map f _root_.id) = l ∧ Prod.map f _root_.id a' = a ∧
        r'.map (Prod.map f _root_.id) = r := by
  obtain ⟨l', c, r'⟩ := x
  cases c <;> simp [mapColours, Generator.mapColours, and_assoc, -Prod.exists]

theorem Slice.mapColours_eq_cap {x : Slice κ Coupon} {l r : List (TangleEnd κ')}
    {a : TangleEnd κ'} :
    x.mapColours f g = ⟨l, .cap a, r⟩ ↔ ∃ l' a' r', x = ⟨l', .cap a', r'⟩ ∧
      l'.map (Prod.map f _root_.id) = l ∧ Prod.map f _root_.id a' = a ∧
        r'.map (Prod.map f _root_.id) = r := by
  obtain ⟨l', c, r'⟩ := x
  cases c <;> simp [mapColours, Generator.mapColours, and_assoc, -Prod.exists]

variable (f g) in
/-- The word `w` may be replaced by `w'` in every lift along the change of colours. -/
def Lifts (w w' : List (Slice κ' Coupon')) : Prop :=
  ∀ ⦃s t : List (TangleEnd κ)⦄ ⦃v : List (Slice κ Coupon)⦄, IsPath s v t →
    v.map (Slice.mapColours f g) = w →
      IsPath (s.map (Prod.map f _root_.id)) w' (t.map (Prod.map f _root_.id)) →
        ∃ v', v'.map (Slice.mapColours f g) = w' ∧ WordIsotopic s t v v'

/-- A lift of a word with vertical strands on both sides is a word with vertical strands on both
sides. -/
theorem exists_eq_whisker_of_map_eq {l r : List (TangleEnd κ)} :
    ∀ {w : List (Slice κ' Coupon')} {s t : List (TangleEnd κ)} {t' : List (TangleEnd κ')}
      {v : List (Slice κ Coupon)}, IsPath (l ++ (s ++ r)) v t →
      IsPath (s.map (Prod.map f _root_.id)) w t' → v.map (Slice.mapColours f g) =
        w.map (Slice.whisker · (l.map (Prod.map f _root_.id)) (r.map (Prod.map f _root_.id))) →
      ∃ v' t₁, v'.map (Slice.mapColours f g) = w ∧ v = v'.map (Slice.whisker · l r) ∧
        IsPath s v' t₁ ∧ t = l ++ (t₁ ++ r)
  | [], s, _, _, _, hv, _, e => by
    obtain rfl := List.map_eq_nil_iff.1 e
    exact ⟨[], s, rfl, rfl, rfl, hv.symm⟩
  | ⟨x, c', y⟩ :: w, s, t, t', v, hv, hw, e' => by
    obtain ⟨⟨L, c, R⟩, v, rfl, hy, e⟩ := List.map_eq_cons_iff.1 e'
    simp only [Slice.mapColours, Slice.whisker, Slice.mk.injEq] at hy
    obtain ⟨hL, rfl, hR⟩ := hy
    obtain ⟨l', L, rfl, hl, rfl⟩ := List.map_eq_append_iff.1 hL
    obtain ⟨R, r', rfl, rfl, hr⟩ := List.map_eq_append_iff.1 hR
    have hs : l' ++ (L ++ (c.src ++ R) ++ r') = l ++ (s ++ r) := by simpa [Slice.src] using hv.1
    obtain ⟨rfl, hs'⟩ := List.append_inj hs (by simpa using congrArg List.length hl)
    obtain ⟨rfl, rfl⟩ := List.append_inj' hs' (by simpa using congrArg List.length hr)
    obtain ⟨v, t₁, rfl, rfl, hv₁, ht⟩ := exists_eq_whisker_of_map_eq (l := l') (r := r')
      (s := L ++ (c.tgt ++ R)) (by simpa [Slice.tgt] using hv.2) (t' := t')
      (by simpa [Slice.tgt, Generator.tgt_mapColours f g] using hw.2) e
    exact ⟨⟨L, c, R⟩ :: v, t₁, rfl, by simp [Slice.whisker], ⟨rfl, hv₁⟩, ht⟩

/-- Distant events commute in every lift. -/
theorem lifts_interchange (x y : Generator κ' Coupon') (k : List (TangleEnd κ')) :
    Lifts f g [⟨[], x, k ++ y.src⟩, ⟨x.tgt ++ k, y, []⟩]
        [⟨x.src ++ k, y, []⟩, ⟨[], x, k ++ y.tgt⟩] ∧
      Lifts f g [⟨x.src ++ k, y, []⟩, ⟨[], x, k ++ y.tgt⟩]
        [⟨[], x, k ++ y.src⟩, ⟨x.tgt ++ k, y, []⟩] := by
  constructor <;> intro s t v hv e _ <;>
    obtain ⟨⟨l₁, p, r₁⟩, _, rfl, e₁, e⟩ := List.map_eq_cons_iff.1 e <;>
    obtain ⟨⟨l₂, q, r₂⟩, _, rfl, e₂, e⟩ := List.map_eq_cons_iff.1 e <;>
    obtain rfl := List.map_eq_nil_iff.1 e <;>
    simp only [Slice.mapColours, Slice.mk.injEq, List.map_eq_nil_iff] at e₁ e₂
  · obtain ⟨rfl, rfl, e₁⟩ := e₁
    obtain ⟨-, rfl, rfl⟩ := e₂
    obtain ⟨k, m, rfl, rfl, hm⟩ := List.map_eq_append_iff.1 e₁
    obtain ⟨rfl, h, rfl⟩ := hv
    simp only [Slice.src, Slice.tgt, List.nil_append, List.append_nil, ← List.append_assoc] at h
    obtain ⟨rfl, rfl⟩ := List.append_inj' h (by
      simpa [Generator.src_mapColours f g] using (congrArg List.length hm).symm)
    exact ⟨_, by simp [Slice.mapColours, Generator.src_mapColours f g,
      Generator.tgt_mapColours f g],
      .of_move (.inl (.interchange p q k)) (by simp [IsPath, Slice.src, Slice.tgt])
        (by simp [IsPath, Slice.src, Slice.tgt])⟩
  · obtain ⟨e₁, rfl, rfl⟩ := e₁
    obtain ⟨rfl, rfl, -⟩ := e₂
    obtain ⟨m, k, rfl, hm, rfl⟩ := List.map_eq_append_iff.1 e₁
    obtain ⟨rfl, h, rfl⟩ := hv
    simp only [Slice.src, Slice.tgt, List.nil_append, List.append_nil, List.append_assoc] at h
    obtain ⟨rfl, rfl⟩ := List.append_inj h (by
      simpa [Generator.src_mapColours f g] using (congrArg List.length hm).symm)
    exact ⟨_, by simp [Slice.mapColours, Generator.src_mapColours f g,
      Generator.tgt_mapColours f g],
      .symm (.of_move (.inl (.interchange q p k)) (by simp [IsPath, Slice.src, Slice.tgt])
        (by simp [IsPath, Slice.src, Slice.tgt]))⟩

/-- A lift of the word of a strand that passes to the right. -/
theorem eq_passRight_of_map_eq {x : TangleEnd κ} {o : Bool} : ∀ {s l t : List (TangleEnd κ)}
    {v : List (Slice κ Coupon)}, IsPath (l ++ x :: s) v t → v.map (Slice.mapColours f g) =
      (passRight (Prod.map f _root_.id x) o (s.map (Prod.map f _root_.id))).map
        (Slice.whisker · (l.map (Prod.map f _root_.id)) []) →
      v = (passRight x o s).map (Slice.whisker · l [])
  | [], _, _, _, _, e => List.map_eq_nil_iff.1 e
  | a :: s, l, t, v, hv, e' => by
    obtain ⟨y, v, rfl, hy, e⟩ := List.map_eq_cons_iff.1 e'
    obtain ⟨l', x', a', r', rfl, hl, -, -, hr⟩ := Slice.mapColours_eq_crossing.1 hy
    obtain ⟨hs, hv⟩ := hv
    simp only [Slice.src, Generator.src] at hs
    obtain ⟨rfl, h⟩ := List.append_inj hs (by simpa using congrArg List.length hl)
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    obtain rfl := eq_passRight_of_map_eq (l := l' ++ [a'])
      (by simpa [Slice.tgt, Generator.tgt] using hv)
      (by simpa [Function.comp_def, Slice.whisker_whisker] using e)
    simp [passRight, Slice.whisker, Function.comp_def]

/-- A lift of a word of nested minima. -/
theorem exists_eq_cupsWord_of_map_eq : ∀ {s' : List (TangleEnd κ')} {l r t : List (TangleEnd κ)}
    {v : List (Slice κ Coupon)}, IsPath (l ++ r) v t → v.map (Slice.mapColours f g) =
      (cupsWord s').map (Slice.whisker · (l.map (Prod.map f _root_.id))
        (r.map (Prod.map f _root_.id))) →
      ∃ s, s.map (Prod.map f _root_.id) = s' ∧ v = (cupsWord s).map (Slice.whisker · l r) ∧
        t = l ++ (s ++ (dualEnds s ++ r))
  | [], _, _, _, _, hv, e => by
    obtain rfl := List.map_eq_nil_iff.1 e
    exact ⟨[], rfl, rfl, hv.symm⟩
  | a :: s, l, r, t, v, hv, e' => by
    obtain ⟨y, v, rfl, hy, e⟩ := List.map_eq_cons_iff.1 e'
    obtain ⟨l', a', r', rfl, hl, rfl, hr⟩ := Slice.mapColours_eq_cup.1 hy
    obtain ⟨hs, hv⟩ := hv
    simp only [Slice.src, Generator.src] at hs
    obtain ⟨rfl, rfl⟩ := List.append_inj hs (by simpa using congrArg List.length hl)
    obtain ⟨s, rfl, rfl, rfl⟩ := exists_eq_cupsWord_of_map_eq (s' := s) (l := l' ++ [a'])
      (r := a'.flip :: r') (by simpa [Slice.tgt, Generator.tgt] using hv)
      (by simpa [Function.comp_def, Slice.whisker_whisker, flip_map] using e)
    exact ⟨a' :: s, rfl, by simp [cupsWord, Slice.whisker, Function.comp_def], by simp⟩

/-- A lift of a word of nested maxima. -/
theorem exists_eq_capsWord_of_map_eq : ∀ {s' : List (TangleEnd κ')} {l r t : List (TangleEnd κ)}
    {v : List (Slice κ Coupon)}, IsPath t v (l ++ r) → v.map (Slice.mapColours f g) =
      (capsWord s').map (Slice.whisker · (l.map (Prod.map f _root_.id))
        (r.map (Prod.map f _root_.id))) →
      ∃ s, s.map (Prod.map f _root_.id) = s' ∧ v = (capsWord s).map (Slice.whisker · l r) ∧
        t = l ++ (s ++ (dualEnds s ++ r))
  | [], _, _, _, _, hv, e => by
    obtain rfl := List.map_eq_nil_iff.1 e
    exact ⟨[], rfl, rfl, hv⟩
  | a :: s, l, r, t, v, hv', e' => by
    rw [capsWord, List.map_append] at e'
    obtain ⟨v, _, rfl, e, h⟩ := List.map_eq_append_iff.1 e'
    obtain ⟨y, _, rfl, hy, h⟩ := List.map_eq_cons_iff.1 h
    obtain rfl := List.map_eq_nil_iff.1 h
    obtain ⟨l', a', r', rfl, hl, rfl, hr⟩ := Slice.mapColours_eq_cap.1 hy
    obtain ⟨u, hv, rfl, hs⟩ := isPath_append_iff.1 hv'
    simp only [IsPath, Slice.tgt, Generator.tgt, List.nil_append] at hs
    obtain ⟨rfl, rfl⟩ := List.append_inj hs (by simpa using congrArg List.length hl)
    obtain ⟨s, rfl, rfl, rfl⟩ := exists_eq_capsWord_of_map_eq (s' := s) (l := l' ++ [a'])
      (r := a'.flip :: r') (by simpa [Slice.src, Generator.src] using hv)
      (by simpa [Function.comp_def, Slice.whisker_whisker, flip_map] using e)
    exact ⟨a' :: s, rfl, by simp [capsWord, Slice.whisker, Function.comp_def], by simp⟩

theorem Slice.exists_of_mapColours_eq_coupon {x : Slice κ Coupon} {l r s' t' : List (TangleEnd κ')}
    {box' : Coupon' s' t'} (h : x.mapColours f g = ⟨l, .coupon box', r⟩) :
    ∃ (l₁ s t r₁ : List (TangleEnd κ)) (box : Coupon s t), x = ⟨l₁, .coupon box, r₁⟩ ∧
      l₁.map (Prod.map f _root_.id) = l ∧ r₁.map (Prod.map f _root_.id) = r ∧
        s.map (Prod.map f _root_.id) = s' ∧ t.map (Prod.map f _root_.id) = t' ∧
          HEq (g box) box' := by
  obtain ⟨l₁, c, r₁⟩ := x
  cases c with
  | coupon box =>
    simp only [mapColours, Generator.mapColours, mk.injEq, Generator.coupon.injEq] at h
    obtain ⟨hl, ⟨hs, ht, hb⟩, hr⟩ := h
    exact ⟨l₁, _, _, r₁, box, rfl, hl, hr, hs, ht, hb⟩
  | _ => simp [mapColours, Generator.mapColours] at h

/-- The ends of an isotopy of words are those of either word. -/
theorem WordIsotopic.of_isPath {s t s₁ t₁ : List (TangleEnd κ)} {w w' : List (Slice κ Coupon)}
    (e : WordIsotopic s t w w') (hw : w ≠ []) (h : IsPath s₁ w t₁) : WordIsotopic s₁ t₁ w w' := by
  obtain ⟨x, w, rfl⟩ := List.exists_cons_of_ne_nil hw
  obtain rfl : s = s₁ := e.isPath_left.1.symm.trans h.1
  exact e.isPath_left.tgt_unique h ▸ e

theorem wordIsotopic_coupon_slide {s t : List (TangleEnd κ)} (box : Coupon s t) (x : TangleEnd κ)
    (o : Bool) : WordIsotopic (x :: s) (t ++ [x]) (⟨[x], .coupon box, []⟩ :: passRight x o t)
      (passRight x o s ++ [⟨[], .coupon box, [x]⟩]) := by
  simpa [CanPass, Slice.whisker, Generator.src, Generator.tgt] using
    canPass_generator x o (.coupon box)

theorem wordIsotopic_coupon_turn {s t : List (TangleEnd κ)} (box : Coupon s t) :
    WordIsotopic (dualEnds t) (dualEnds s)
      ((cupsWord s).map (Slice.whisker · (dualEnds t) []) ++
        ⟨dualEnds t, .coupon box, dualEnds s⟩ ::
          (capsWord (dualEnds t)).map (Slice.whisker · [] (dualEnds s)))
      ((cupsWord (dualEnds s)).map (Slice.whisker · [] (dualEnds t)) ++
        ⟨dualEnds s, .coupon box, dualEnds t⟩ ::
          (capsWord t).map (Slice.whisker · (dualEnds s) [])) := by
  simpa [Turnable, rightTurn, leftTurn, Slice.whisker, Generator.src, Generator.tgt] using
    turnable_generator (.coupon box)

/-- The words of a move of coupons may be replaced by each other in every lift. -/
theorem lifts_of_couponRule {w w' : List (Slice κ' Coupon')} (h : CouponRule w w') :
    Lifts f g w w' ∧ Lifts f g w' w := by
  obtain ⟨s', t', box', x', o, rfl, rfl⟩ | ⟨s', t', box', rfl, rfl⟩ := h
  · constructor <;> intro s t v hv e' hw
    · obtain ⟨y, v, rfl, hy, e⟩ := List.map_eq_cons_iff.1 e'
      obtain ⟨l, s₁, t₁, r, box, rfl, hl, hr, rfl, rfl, hbox⟩ :=
        Slice.exists_of_mapColours_eq_coupon hy
      obtain rfl := eq_of_heq hbox
      obtain ⟨x, _, rfl, rfl, h⟩ := List.map_eq_cons_iff.1 hl
      obtain rfl := List.map_eq_nil_iff.1 h
      obtain rfl := List.map_eq_nil_iff.1 hr
      obtain rfl := eq_passRight_of_map_eq (s := t₁) (l := []) (o := o) (x := x)
        (by simpa [Slice.tgt, Generator.tgt] using hv.2) (by simpa using e)
      refine ⟨_, ?_, .of_isPath (by simpa using wordIsotopic_coupon_slide box x o) (by simp) hv⟩
      simp [map_mapColours_passRight f g, Slice.mapColours, Generator.mapColours]
    · obtain ⟨v, _, rfl, e, h⟩ := List.map_eq_append_iff.1 e'
      obtain ⟨y, _, rfl, hy, h⟩ := List.map_eq_cons_iff.1 h
      obtain rfl := List.map_eq_nil_iff.1 h
      obtain ⟨l, s₁, t₁, r, box, rfl, hl, hr, rfl, rfl, hbox⟩ :=
        Slice.exists_of_mapColours_eq_coupon hy
      obtain rfl := eq_of_heq hbox
      obtain rfl := List.map_eq_nil_iff.1 hl
      obtain ⟨x, _, rfl, hx, h⟩ := List.map_eq_cons_iff.1 hr
      obtain rfl := List.map_eq_nil_iff.1 h
      obtain ⟨x₀, s₀, rfl, rfl, hs₀⟩ := List.map_eq_cons_iff.1 hw.1.symm
      obtain ⟨u, hv₁, hu, -⟩ := isPath_append_iff.1 hv
      have hs₀ : s₀.map (Prod.map f _root_.id) = s₁.map (Prod.map f _root_.id) := by
        simpa [Generator.src] using hs₀
      obtain rfl := eq_passRight_of_map_eq (f := f) (g := g) (s := s₀) (l := []) (o := o) (x := x₀)
        (by simpa using hv₁) (by simpa [hs₀] using e)
      have h := hu.trans ((isPath_passRight x₀ o s₀).tgt_unique (by simpa using hv₁)).symm
      simp only [Slice.src, Generator.src, List.nil_append] at h
      obtain ⟨rfl, h'⟩ := List.append_inj' h rfl
      obtain rfl := List.singleton_injective h'
      refine ⟨_, ?_, .of_isPath (by simpa using (wordIsotopic_coupon_slide box x o).symm)
        (by simp) hv⟩
      simp [map_mapColours_passRight f g, Slice.mapColours, Generator.mapColours]
  · constructor <;> intro s t v hv e' hw <;>
      obtain ⟨v₁, _, rfl, e₁, h⟩ := List.map_eq_append_iff.1 e' <;>
      obtain ⟨y, v₂, rfl, hy, e₂⟩ := List.map_eq_cons_iff.1 h <;>
      obtain ⟨l, s₁, t₁, r, box, rfl, hl, hr, rfl, rfl, hbox⟩ :=
        Slice.exists_of_mapColours_eq_coupon hy <;>
      obtain rfl := eq_of_heq hbox <;>
      obtain ⟨u, hv₁, hu, hv₂⟩ := isPath_append_iff.1 hv
    · have hs := IsPath.src_unique (by simp) hw (wordIsotopic_coupon_turn (g box)).isPath_right
      have ht := (hs ▸ hw).tgt_unique (wordIsotopic_coupon_turn (g box)).isPath_right
      obtain ⟨s₂, hs₂, rfl, rfl⟩ := exists_eq_cupsWord_of_map_eq (f := f) (g := g) (l := s)
        (r := []) (by simpa using hv₁) (by simpa [hs] using e₁)
      obtain ⟨s₃, hs₃, rfl, h₃⟩ := exists_eq_capsWord_of_map_eq (f := f) (g := g) (l := []) (r := t)
        (by simpa using hv₂) (by simpa [ht] using e₂)
      simp only [Slice.src, Slice.tgt, Generator.src, Generator.tgt, List.nil_append,
        List.append_nil] at hu h₃
      obtain ⟨rfl, hu'⟩ := List.append_inj hu (by
        simpa using congrArg List.length (hl.trans hs.symm))
      obtain ⟨rfl, rfl⟩ := List.append_inj hu' (by simpa using (congrArg List.length hs₂).symm)
      obtain ⟨rfl, h₃'⟩ := List.append_inj h₃ (by
        simpa using congrArg List.length (hl.trans hs₃.symm))
      obtain ⟨rfl, rfl⟩ := List.append_inj h₃' (by
        simpa [dualEnds] using (congrArg List.length hl).symm)
      refine ⟨_, ?_, .of_isPath (by simpa using wordIsotopic_coupon_turn box) (by simp) hv⟩
      simp [map_mapColours_cupsWord f g, map_mapColours_capsWord f g, map_mapColours_whisker f g,
        dualEnds_map f, Slice.mapColours, Generator.mapColours]
    · have hs := IsPath.src_unique (by simp) hw (wordIsotopic_coupon_turn (g box)).isPath_left
      have ht := (hs ▸ hw).tgt_unique (wordIsotopic_coupon_turn (g box)).isPath_left
      obtain ⟨s₂, hs₂, rfl, rfl⟩ := exists_eq_cupsWord_of_map_eq (f := f) (g := g) (l := [])
        (r := s) (by simpa using hv₁) (by simpa [hs] using e₁)
      obtain ⟨s₃, hs₃, rfl, h₃⟩ := exists_eq_capsWord_of_map_eq (f := f) (g := g) (l := t) (r := [])
        (by simpa using hv₂) (by simpa [ht] using e₂)
      simp only [Slice.src, Slice.tgt, Generator.src, Generator.tgt, List.nil_append,
        List.append_nil] at hu h₃
      obtain ⟨rfl, hu'⟩ := List.append_inj hu (by
        simpa using congrArg List.length (hl.trans hs₂.symm))
      obtain ⟨rfl, rfl⟩ := List.append_inj hu' (by
        simpa [dualEnds] using (congrArg List.length hl).symm)
      obtain ⟨rfl, h₃'⟩ := List.append_inj h₃ (by
        simpa using congrArg List.length (hl.trans ht.symm))
      obtain ⟨rfl, rfl⟩ := List.append_inj h₃' (by simpa using (congrArg List.length hs₃).symm)
      refine ⟨_, ?_, .of_isPath (by simpa using (wordIsotopic_coupon_turn box).symm) (by simp) hv⟩
      simp [map_mapColours_cupsWord f g, map_mapColours_capsWord f g, map_mapColours_whisker f g,
        dualEnds_map f, Slice.mapColours, Generator.mapColours]

attribute [local simp] IsPath Slice.src Slice.tgt Generator.src Generator.tgt
  Slice.mapColours_eq_crossing Slice.mapColours_eq_cup Slice.mapColours_eq_cap
  List.map_eq_cons_iff flip_inj flip_map

attribute [-simp] Prod.exists

/-- The words of a move of strands may be replaced by each other in every lift. -/
theorem lifts_of_move {w w' : List (Slice κ' Coupon')} (m : Move w w') :
    Lifts f g w w' ∧ Lifts f g w' w := by
  cases m with
  | interchange x y k => exact lifts_interchange x y k
  | curl a o =>
    constructor <;> intro s t v hv e _ <;> simp at e
    · obtain ⟨_, _, _, _, _, _, _, rfl, ⟨rfl, -⟩, -⟩ := e
      simp at hv
      obtain ⟨rfl, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, h⟩, rfl⟩ := hv
      obtain rfl := flip_inj.1 h
      exact ⟨_, rfl, .of_move (.inl (.curl _ _)) (by simp) (by simp)⟩
    · obtain ⟨_, _, _, _, _, b, c, rfl, ⟨-, rfl⟩, -⟩ := e
      obtain ⟨b, rfl⟩ : ∃ c : TangleEnd κ, b = c.flip := ⟨_, (TangleEnd.flip_flip b).symm⟩
      simp at hv
      obtain ⟨rfl, ⟨rfl, rfl, rfl⟩, ⟨rfl, h, rfl⟩, rfl⟩ := hv
      obtain rfl := (TangleEnd.flip_flip _).symm.trans h
      exact ⟨_, rfl, .symm (.of_move (.inl (.curl _ _)) (by simp) (by simp))⟩
  | crossingPair a b o =>
    constructor <;> intro s t v hv e h <;> simp at e
    · obtain ⟨_, _, _, _, rfl, -⟩ := e
      simp at hv
      obtain ⟨rfl, ⟨rfl, rfl⟩, rfl⟩ := hv
      exact ⟨_, rfl, .of_move (.inl (.crossingPair _ _ _)) (by simp) (by simp)⟩
    · obtain rfl := e
      obtain rfl : s = t := hv
      obtain ⟨_, _, rfl, rfl, h⟩ := List.map_eq_cons_iff.1 h.1.symm
      obtain ⟨_, _, rfl, rfl, h⟩ := List.map_eq_cons_iff.1 h
      obtain rfl := List.map_eq_nil_iff.1 h
      exact ⟨_, rfl, .symm (.of_move (.inl (.crossingPair _ _ _)) (by simp) (by simp))⟩
  | triangle a b c =>
    constructor <;> intro s t v hv e _ <;> simp at e
    · obtain ⟨_, _, _, _, _, _, _, _, _, rfl, ⟨rfl, rfl, rfl⟩, -⟩ := e
      simp at hv
      obtain ⟨rfl, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl⟩ := hv
      exact ⟨_, rfl, .of_move (.inl (.triangle _ _ _)) (by simp) (by simp)⟩
    · obtain ⟨_, _, _, _, _, _, _, _, _, rfl, ⟨rfl, rfl, rfl⟩, -⟩ := e
      simp at hv
      obtain ⟨rfl, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl⟩ := hv
      exact ⟨_, rfl, .symm (.of_move (.inl (.triangle _ _ _)) (by simp) (by simp))⟩
  | zigzagLeft a =>
    constructor <;> intro s t v hv e h <;> simp at e
    · obtain ⟨_, _, _, _, rfl, -⟩ := e
      simp at hv
      obtain ⟨rfl, ⟨rfl, rfl, h'⟩, rfl⟩ := hv
      obtain rfl := h'.trans (TangleEnd.flip_flip _)
      exact ⟨_, rfl, .of_move (.inl (.zigzagLeft _)) (by simp) (by simp)⟩
    · obtain rfl := e
      obtain rfl : s = t := hv
      obtain ⟨_, _, rfl, rfl, h'⟩ := List.map_eq_cons_iff.1 h.1.symm
      obtain rfl := List.map_eq_nil_iff.1 h'
      exact ⟨_, rfl, .symm (.of_move (.inl (.zigzagLeft _)) (by simp) (by simp))⟩
  | zigzagRight a =>
    constructor <;> intro s t v hv e h <;> simp at e
    · obtain ⟨_, _, _, _, rfl, -⟩ := e
      simp at hv
      obtain ⟨rfl, ⟨rfl, rfl, h'⟩, rfl⟩ := hv
      obtain rfl := (TangleEnd.flip_flip _).symm.trans h'
      exact ⟨_, rfl, .of_move (.inl (.zigzagRight _)) (by simp) (by simp)⟩
    · obtain rfl := e
      obtain rfl : s = t := hv
      obtain ⟨_, _, rfl, rfl, h'⟩ := List.map_eq_cons_iff.1 h.1.symm
      obtain rfl := List.map_eq_nil_iff.1 h'
      exact ⟨_, rfl, .symm (.of_move (.inl (.zigzagRight _)) (by simp) (by simp))⟩
  | slideCup x a o =>
    constructor <;> intro s t v hv e _ <;> simp at e
    · obtain ⟨_, _, _, _, _, _, _, _, rfl, ⟨rfl, rfl⟩, -⟩ := e
      simp at hv
      obtain ⟨rfl, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl⟩ := hv
      exact ⟨_, rfl, .of_move (.inl (.slideCup _ _ _)) (by simp) (by simp)⟩
    · obtain ⟨_, _, rfl, rfl, rfl⟩ := e
      simp at hv
      obtain ⟨rfl, rfl⟩ := hv
      exact ⟨_, rfl, .symm (.of_move (.inl (.slideCup _ _ o)) (by simp) (by simp))⟩
  | slideCap x a o =>
    constructor <;> intro s t v hv e _ <;> simp at e
    · obtain ⟨_, _, _, _, _, _, _, _, rfl, ⟨rfl, rfl, -⟩, -⟩ := e
      simp at hv
      obtain ⟨rfl, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl⟩ := hv
      exact ⟨_, rfl, .of_move (.inl (.slideCap _ _ _)) (by simp) (by simp)⟩
    · obtain ⟨_, _, rfl, rfl, rfl⟩ := e
      simp at hv
      obtain ⟨rfl, rfl⟩ := hv
      exact ⟨_, rfl, .symm (.of_move (.inl (.slideCap _ _ o)) (by simp) (by simp))⟩

/-- The two words of a move run between the same lines. -/
theorem exists_isPath_of_isotopyMove {w w' : List (Slice κ Coupon)} (h : IsotopyMove w w') :
    ∃ s t, IsPath s w t ∧ IsPath s w' t := by
  rcases h with m | ⟨s, t, box, x, o, rfl, rfl⟩ | ⟨s, t, box, rfl, rfl⟩
  · cases m with
    | interchange x y k =>
      exact ⟨x.src ++ (k ++ y.src), x.tgt ++ (k ++ y.tgt), by simp, by simp⟩
    | curl a o => exact ⟨[a], [a], by simp, by simp⟩
    | crossingPair a b o => exact ⟨[a, b], [a, b], by simp, by simp⟩
    | triangle a b c => exact ⟨[a, b, c], [c, b, a], by simp, by simp⟩
    | zigzagLeft a => exact ⟨[a], [a], by simp, by simp⟩
    | zigzagRight a => exact ⟨[a], [a], by simp, by simp⟩
    | slideCup x a o => exact ⟨[x], [a, a.flip, x], by simp, by simp⟩
    | slideCap x a o => exact ⟨[x, a, a.flip], [x], by simp, by simp⟩
  · exact ⟨_, _, (wordIsotopic_coupon_slide box x o).isPath_left,
      (wordIsotopic_coupon_slide box x o).isPath_right⟩
  · exact ⟨_, _, (wordIsotopic_coupon_turn box).isPath_left,
      (wordIsotopic_coupon_turn box).isPath_right⟩

/-- A replacement that lifts is done in a lift of the diagram. -/
theorem exists_equivalent_of_lifts {s t : List (TangleEnd κ)} {d : SlicedTangle κ Coupon s t}
    {e : SlicedTangle κ' Coupon' (s.map (Prod.map f _root_.id)) (t.map (Prod.map f _root_.id))}
    {b a w w' : List (Slice κ' Coupon')} {l r s' t' : List (TangleEnd κ')} (h : Lifts f g w w')
    (hw : IsPath s' w t') (hw' : IsPath s' w' t') (hne : w ≠ [] ∨ w' ≠ [])
    (hd : (d.mapColours f g).slices = b ++ (w.map (Slice.whisker · l r) ++ a))
    (he : e.slices = b ++ (w'.map (Slice.whisker · l r) ++ a)) :
    ∃ d' : SlicedTangle κ Coupon s t, Equivalent d d' ∧ d'.mapColours f g = e := by
  obtain ⟨x, pd⟩ := d
  obtain ⟨b, y, rfl, rfl, hy⟩ := List.map_eq_append_iff.1 hd
  obtain ⟨v, a, rfl, hv, rfl⟩ := List.map_eq_append_iff.1 hy
  obtain ⟨u, hb, pd'⟩ := isPath_append_iff.1 pd
  obtain ⟨u', hvu, ha⟩ := isPath_append_iff.1 pd'
  have hu : u.map (Prod.map f _root_.id) = l ++ (s' ++ r) := by
    rcases hne with hne | hne
    · exact IsPath.src_unique (by simpa using hne) (hv ▸ hvu.mapColours f g) (hw.whisker l r)
    · obtain ⟨u₂, hb₂, h₂⟩ := isPath_append_iff.1 (he ▸ e.isPath)
      obtain ⟨_, h₂, -⟩ := isPath_append_iff.1 h₂
      exact (hb.mapColours f g).tgt_unique hb₂ ▸ IsPath.src_unique (by simpa using hne) h₂
        (hw'.whisker l r)
  obtain ⟨l, m, rfl, rfl, hm⟩ := List.map_eq_append_iff.1 hu
  obtain ⟨s₁, r, rfl, rfl, rfl⟩ := List.map_eq_append_iff.1 hm
  obtain ⟨v, t₁, rfl, rfl, hv₁, rfl⟩ := exists_eq_whisker_of_map_eq hvu hw hv
  obtain rfl := (hv₁.mapColours f g).tgt_unique hw
  obtain ⟨v', rfl, hv'⟩ := h hv₁ rfl hw'
  obtain ⟨_, h', heq⟩ := ((hv'.whisker l r).appendRight ha).appendLeft hb
  exact ⟨⟨_, h'⟩, heq, SlicedTangle.ext (by simp [mapColours, he, map_mapColours_whisker f g])⟩

/-- **Isotopies of words lift along a change of colours.** -/
theorem exists_equivalent_mapColours_eq {s t : List (TangleEnd κ)} {d : SlicedTangle κ Coupon s t}
    {e : SlicedTangle κ' Coupon' (s.map (Prod.map f _root_.id)) (t.map (Prod.map f _root_.id))}
    (h : Equivalent (d.mapColours f g) e) :
    ∃ d' : SlicedTangle κ Coupon s t, Equivalent d d' ∧ d'.mapColours f g = e := by
  suffices H : ∀ x y : SlicedTangle κ' Coupon' (s.map (Prod.map f _root_.id))
      (t.map (Prod.map f _root_.id)), Equivalent x y →
      (∀ d, mapColours f g d = x → ∃ d', Equivalent d d' ∧ mapColours f g d' = y) ∧
        ∀ d, mapColours f g d = y → ∃ d', Equivalent d d' ∧ mapColours f g d' = x from
    (H _ _ h).1 d rfl
  intro x y h
  induction h with
  | rel x y h =>
    obtain ⟨b, a, w, w', l, r, m, hx, hy⟩ := h
    obtain ⟨s', t', hw, hw'⟩ := exists_isPath_of_isotopyMove m
    have hL : Lifts f g w w' ∧ Lifts f g w' w := m.elim lifts_of_move lifts_of_couponRule
    have hne : w ≠ [] := by
      rcases m with m | ⟨s, t, box, x, o, rfl, rfl⟩ | ⟨s, t, box, rfl, rfl⟩
      · cases m <;> simp
      · simp
      · simp
    exact ⟨fun d hd => exists_equivalent_of_lifts hL.1 hw hw' (.inl hne) (hd ▸ hx) hy,
      fun d hd => exists_equivalent_of_lifts hL.2 hw' hw (.inr hne) (hd ▸ hy) hx⟩
  | refl x => exact ⟨fun d hd => ⟨d, .refl _, hd⟩, fun d hd => ⟨d, .refl _, hd⟩⟩
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih ih' =>
    constructor <;> intro d hd
    · obtain ⟨d₁, h₁, hd₁⟩ := ih.1 d hd
      obtain ⟨d₂, h₂, hd₂⟩ := ih'.1 d₁ hd₁
      exact ⟨d₂, h₁.trans _ _ _ h₂, hd₂⟩
    · obtain ⟨d₁, h₁, hd₁⟩ := ih'.2 d hd
      obtain ⟨d₂, h₂, hd₂⟩ := ih.2 d₁ hd₁
      exact ⟨d₂, h₁.trans _ _ _ h₂, hd₂⟩

end Canon.SlicedTangle
