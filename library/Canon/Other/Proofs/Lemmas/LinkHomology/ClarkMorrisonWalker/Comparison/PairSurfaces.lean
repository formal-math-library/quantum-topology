import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.RigidSurfaces

/-!
# Capping a pair of marks

Two marks at the ends of one interval, on the same side of both, are removed by an arc: a diagram
is joined to the one without them, with their outer intervals joined, by a surface of Euler
characteristic zero whose only new seam is the cap between them.

## Main definitions

* `ClarkMorrisonWalker.MarkPair`: two such marks;
* `MarkPair.removed`: the diagram without them;
* `MarkPair.capPiece`, `MarkPair.capPair`, `MarkPair.cupPair`: the cap and the cup.

## Main results

* `MarkPair.exists_eq`, `MarkPair.eulerChar_capPair`, `MarkPair.capPiece_eq_iff`.
-/

noncomputable section

namespace Canon.ClarkMorrisonWalker

open BarNatan Sum Relation DisorientedSurface

/-- Two marks at the ends of one interval, on the given side of both, named by their sink bits. -/
structure MarkPair (S : DisorientedSmoothing) where
  /-- The side of both marks on which the interval lies. -/
  side : Bool
  /-- The two marks, the source under `true`. -/
  mark : Bool → S.Mark
  interval_mark : ∀ w, S.interval (mark w, side) = (mark (!w), side)
  isSink_mark : ∀ w, S.isSink (mark w) = !w

/-- If each seam has two ends, an entry and an exit, it has at most two and as many of each. -/
theorem card_ends_of_pairs {S T : DisorientedSmoothing} {Z : Type} [DecidableEq Z]
    {o : S.Mark ⊕ T.Mark → Z}
    (h : ∀ z, ∃ a c, isEntry S T a = true ∧ isEntry S T c = false ∧
      ∀ i, o i = z ↔ i = a ∨ i = c) :
    (∀ z, (Finset.univ.filter fun m => o m = z).card ≤ 2) ∧
      ∀ z, (Finset.univ.filter fun m => o m = z ∧ isEntry S T m = true).card =
        (Finset.univ.filter fun m => o m = z ∧ isEntry S T m = false).card := by
  refine ⟨fun z => ?_, fun z => ?_⟩ <;> obtain ⟨a, c, ha, hc, hi⟩ := h z
  · refine (Finset.card_le_card (t := {a, c}) fun i hi' => ?_).trans Finset.card_le_two
    simpa using (hi i).1 (Finset.mem_filter.1 hi').2
  · have h₁ : (Finset.univ.filter fun m => o m = z ∧ isEntry S T m = true) = {a} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hi]
      exact ⟨fun ⟨h, ht⟩ => h.resolve_right fun e => by simp [e, hc] at ht,
        fun e => ⟨.inl e, e ▸ ha⟩⟩
    have h₂ : (Finset.univ.filter fun m => o m = z ∧ isEntry S T m = false) = {c} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hi]
      exact ⟨fun ⟨h, ht⟩ => h.resolve_left fun e => by simp [e, ha] at ht,
        fun e => ⟨.inr e, e ▸ hc⟩⟩
    rw [h₁, h₂, Finset.card_singleton, Finset.card_singleton]

namespace MarkPair

variable {S : DisorientedSmoothing}

/-- Any two marks at the ends of an interval on the same side of both are such a pair. -/
theorem exists_eq {m m' : S.Mark} {b : Bool} (h : S.interval (m, b) = (m', b)) :
    ∃ p : MarkPair S, p.side = b ∧ p.mark (!S.isSink m) = m ∧ p.mark (S.isSink m) = m' := by
  have h' : S.interval (m', b) = (m, b) := by rw [← h, S.interval_interval]
  have hs : S.isSink m' = !S.isSink m := (congrArg (S.isSink ·.1) h).symm.trans
    (S.isSink_interval _)
  refine ⟨⟨b, fun w => if S.isSink m = !w then m else m', ?_, ?_⟩, rfl, ?_, ?_⟩
  · intro w
    cases hm : S.isSink m <;> cases w <;> simp [h, h']
  · intro w
    cases hm : S.isSink m <;> cases w <;> simp [hs, hm]
  · exact if_pos (Bool.not_not _).symm
  · exact if_neg (Bool.not_ne_self _).symm

variable (p : MarkPair S)

theorem mark_injective : Function.Injective p.mark := fun w w' h => by
  simpa [p.isSink_mark] using congrArg S.isSink h

/-- The marks other than the two. -/
abbrev Rest : Type := {x : S.Mark // ∀ w, x ≠ p.mark w}

/-- The end of an interval at an outer side of the pair, carried on past the pair. -/
def next (y : S.Mark × Bool) : S.Mark × Bool :=
  if (S.interval y).1 = p.mark true then S.interval (p.mark false, !p.side)
  else if (S.interval y).1 = p.mark false then S.interval (p.mark true, !p.side)
  else S.interval y

variable {p}

/-- An interval from another mark reaches one of the pair from outside. -/
theorem interval_eq_outer {y : S.Mark × Bool} (hy : ∀ w, y.1 ≠ p.mark w) {w : Bool}
    (h : (S.interval y).1 = p.mark w) : S.interval y = (p.mark w, !p.side) := by
  rcases Bool.eq_or_eq_not (S.interval y).2 p.side with hb | hb
  · have : S.interval y = (p.mark w, p.side) := Prod.ext h hb
    exact absurd (congrArg Prod.fst ((S.interval_interval y).symm.trans
      ((congrArg S.interval this).trans (p.interval_mark w)))) (hy _)
  · exact Prod.ext h hb

variable (p) in
/-- The pair is the whole of a circle. -/
abbrev IsLoop : Prop :=
  S.interval (p.mark true, !p.side) = (p.mark false, !p.side)

/-- An outer interval of the pair reaches the pair only if it closes up. -/
theorem isLoop_of_interval_outer {w w' : Bool}
    (h : (S.interval (p.mark w, !p.side)).1 = p.mark w') : p.IsLoop ∧ w' = !w := by
  have hw : w' = !w := by
    have := S.isSink_interval (p.mark w, !p.side)
    rw [h, p.isSink_mark, p.isSink_mark] at this
    simpa using this
  subst hw
  refine ⟨?_, rfl⟩
  rcases Bool.eq_or_eq_not (S.interval (p.mark w, !p.side)).2 p.side with hb | hb
  · exact absurd (congrArg Prod.snd ((S.interval_interval _).symm.trans ((congrArg S.interval
      (Prod.ext h hb : _ = (p.mark (!w), p.side))).trans (p.interval_mark _)))) (by simp)
  · have h' : S.interval (p.mark w, !p.side) = (p.mark (!w), !p.side) := Prod.ext h hb
    cases w
    · exact (S.interval_interval (p.mark false, !p.side) ▸ congrArg S.interval h'.symm :)
    · exact h'

/-- If the pair is a circle, both outer intervals are one. -/
theorem interval_outer_of_isLoop (h : p.IsLoop) (w : Bool) :
    S.interval (p.mark w, !p.side) = (p.mark (!w), !p.side) := by
  cases w
  · rw [Bool.not_false, ← h, S.interval_interval]
  · exact h

theorem next_ne {y : S.Mark × Bool} (hy : ∀ w, y.1 ≠ p.mark w) (w : Bool) :
    (p.next y).1 ≠ p.mark w := by
  unfold next
  split_ifs with h₁ h₂
  · intro h
    obtain ⟨hl, -⟩ := isLoop_of_interval_outer h
    exact hy false (congrArg Prod.fst ((S.interval_interval y).symm.trans
      ((congrArg S.interval (interval_eq_outer hy h₁)).trans (interval_outer_of_isLoop hl true))))
  · intro h
    obtain ⟨hl, -⟩ := isLoop_of_interval_outer h
    exact hy true (congrArg Prod.fst ((S.interval_interval y).symm.trans
      ((congrArg S.interval (interval_eq_outer hy h₂)).trans (interval_outer_of_isLoop hl false))))
  · cases w <;> assumption

theorem next_next {y : S.Mark × Bool} (hy : ∀ w, y.1 ≠ p.mark w) : p.next (p.next y) = y := by
  have key : ∀ w, (S.interval y).1 = p.mark w → p.next y = S.interval (p.mark (!w), !p.side) →
      p.next (p.next y) = y := by
    intro w h h'
    have e : S.interval y = (p.mark w, !p.side) := interval_eq_outer hy h
    have e' : S.interval (p.next y) = (p.mark (!w), !p.side) := by
      rw [h', S.interval_interval]
    show (if (S.interval (p.next y)).1 = p.mark true then _ else
      if (S.interval (p.next y)).1 = p.mark false then _ else _) = y
    rw [congrArg Prod.fst e']
    cases w <;> simp [p.mark_injective.eq_iff, ← e, S.interval_interval]
  by_cases h₁ : (S.interval y).1 = p.mark true
  · exact key true h₁ (if_pos h₁)
  by_cases h₂ : (S.interval y).1 = p.mark false
  · exact key false h₂ ((if_neg h₁).trans (if_pos h₂))
  have h' : p.next y = S.interval y := (if_neg h₁).trans (if_neg h₂)
  rw [h', next, S.interval_interval, if_neg (hy true), if_neg (hy false)]

theorem isSink_next (y : S.Mark × Bool) :
    S.isSink (p.next y).1 = !S.isSink y.1 := by
  have key : ∀ w, (S.interval y).1 = p.mark w →
      S.isSink (S.interval (p.mark (!w), !p.side)).1 = !S.isSink y.1 := fun w h => by
    have := S.isSink_interval y
    rw [h, p.isSink_mark] at this
    simp [S.isSink_interval, p.isSink_mark, ← this]
  unfold next
  split_ifs with h₁ h₂
  exacts [key true h₁, key false h₂, S.isSink_interval y]

variable (p)

/-- The diagram without the pair: the outer intervals are joined, and if they are one, they become
a circle. -/
abbrev removed : DisorientedSmoothing where
  Circle := S.Circle ⊕ {_u : Unit // p.IsLoop}
  Mark := p.Rest
  isSink x := S.isSink x.1
  interval := Function.Involutive.toPerm
    (fun y => (⟨(p.next (y.1.1, y.2)).1, next_ne y.1.2⟩, (p.next (y.1.1, y.2)).2))
    fun y => Prod.ext (Subtype.ext (congrArg Prod.fst (next_next (y := (y.1.1, y.2)) y.1.2)))
      (congrArg Prod.snd (next_next (y := (y.1.1, y.2)) y.1.2) :)
  interval_interval y :=
    Prod.ext (Subtype.ext (congrArg Prod.fst (next_next (y := (y.1.1, y.2)) y.1.2)))
      (congrArg Prod.snd (next_next (y := (y.1.1, y.2)) y.1.2) :)
  isSink_interval y := isSink_next (y.1.1, y.2)

/-- The sides on the outer intervals of the pair. -/
def joined : Finset (S.Mark × Bool) :=
  Finset.univ.image (fun w => (p.mark w, !p.side)) ∪
    Finset.univ.image fun w => S.interval (p.mark w, !p.side)

/-- The strip at a side, the two strips outside the pair being one. -/
def strip (x : S.Mark × Bool) : Finset (S.Mark × Bool) :=
  if x ∈ p.joined then p.joined else {x, S.interval x}

variable {p}

theorem interval_mem_joined {x : S.Mark × Bool} : S.interval x ∈ p.joined ↔ x ∈ p.joined := by
  suffices h : ∀ {x}, x ∈ p.joined → S.interval x ∈ p.joined from
    ⟨fun hx => S.interval_interval x ▸ h hx, h⟩
  intro x hx
  simp only [joined, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hx ⊢
  rcases hx with ⟨w, rfl⟩ | ⟨w, rfl⟩
  · exact .inr ⟨w, rfl⟩
  · exact .inl ⟨w, (S.interval_interval _).symm⟩

theorem strip_interval (x : S.Mark × Bool) : p.strip (S.interval x) = p.strip x := by
  unfold strip
  simp only [interval_mem_joined, S.interval_interval]
  split_ifs
  · rfl
  · exact Finset.pair_comm _ _

theorem outer_mem_joined (w : Bool) : (p.mark w, !p.side) ∈ p.joined :=
  Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ w))

theorem strip_of_mem {x : S.Mark × Bool} (h : x ∈ p.joined) : p.strip x = p.joined :=
  if_pos h

theorem inner_notMem_joined (w : Bool) : (p.mark w, p.side) ∉ p.joined := by
  simp only [joined, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  rintro (⟨v, hv⟩ | ⟨v, hv⟩)
  · simpa using congrArg Prod.snd hv
  · have := congrArg Prod.snd ((S.interval_interval _).symm.trans
      ((congrArg S.interval hv).trans (p.interval_mark w)))
    simp at this

theorem strip_mark (w w' t : Bool) : p.strip (p.mark w, t) = p.strip (p.mark w', t) := by
  rcases eq_or_ne w w' with rfl | h
  · rfl
  obtain rfl : w' = !w := by cases w <;> cases w' <;> simp_all
  rcases Bool.eq_or_eq_not t p.side with rfl | rfl
  · rw [← p.interval_mark w, strip_interval]
  · rw [strip_of_mem (outer_mem_joined w), strip_of_mem (outer_mem_joined (!w))]

theorem strip_next {y : S.Mark × Bool} (hy : ∀ w, y.1 ≠ p.mark w) :
    p.strip (p.next y) = p.strip y := by
  have key : ∀ w, (S.interval y).1 = p.mark w →
      p.strip (S.interval (p.mark (!w), !p.side)) = p.strip y := fun w h => by
    rw [strip_interval, ← strip_interval y, interval_eq_outer hy h]
    exact strip_mark _ _ _
  unfold next
  split_ifs with h₁ h₂
  exacts [key true h₁, key false h₂, strip_interval y]

variable (p)

/-- The seam of the cap at a mark, the new one being `none`. -/
def capSeamOf : S.Mark ⊕ p.Rest → Option p.Rest :=
  Sum.elim (fun x => if h : ∀ w, x ≠ p.mark w then some ⟨x, h⟩ else none) some

theorem capSeamOf_mark (w : Bool) : p.capSeamOf (inl (p.mark w)) = none :=
  dif_neg fun h => h w rfl

theorem capSeamOf_rest (x : p.Rest) : p.capSeamOf (inl x.1) = some x :=
  dif_pos x.2

/-- A mark below at which a seam of the cap ends. -/
def capEnd : Option p.Rest → S.Mark
  | some x => x.1
  | none => p.mark true

theorem capSeamOf_capEnd (z : Option p.Rest) : p.capSeamOf (inl (p.capEnd z)) = z := by
  cases z with
  | none => exact p.capSeamOf_mark true
  | some x => exact p.capSeamOf_rest x

theorem cap_pairs (z : Option p.Rest) : ∃ a c, isEntry S p.removed a = true ∧
    isEntry S p.removed c = false ∧ ∀ i, p.capSeamOf i = z ↔ i = a ∨ i = c := by
  rcases z with _ | x
  · refine ⟨inl (p.mark false), inl (p.mark true), by simp [isEntry, p.isSink_mark],
      by simp [isEntry, p.isSink_mark], ?_⟩
    rintro (x | x)
    · by_cases h : ∀ w, x ≠ p.mark w
      · rw [show p.capSeamOf (inl x) = some ⟨x, h⟩ from dif_pos h]
        simp [h false, h true]
      · obtain ⟨w, rfl⟩ := not_forall_not.1 h
        cases w <;> simp [capSeamOf_mark]
    · simp [capSeamOf]
  · have hi : ∀ i, p.capSeamOf i = some x ↔ i = inl x.1 ∨ i = inr x := by
      rintro (y | y)
      · by_cases h : ∀ w, y ≠ p.mark w
        · rw [show p.capSeamOf (inl y) = some ⟨y, h⟩ from dif_pos h]
          simp [Subtype.ext_iff]
        · have : y ≠ x.1 := fun e => h (e ▸ x.2)
          rw [show p.capSeamOf (inl y) = none from dif_neg h]
          simp [this]
      · simp [capSeamOf]
    cases hx : S.isSink x.1
    · exact ⟨inr x, inl x.1, by simp [isEntry, hx], by simp [isEntry, hx],
        fun i => (hi i).trans or_comm⟩
    · exact ⟨inl x.1, inr x, by simp [isEntry, hx], by simp [isEntry, hx], hi⟩

/-- The region of an atom of the cap: an annulus on each old circle, and a region of genus zero on
each strip. -/
def capPiece : SurfaceAtom S p.removed (Option p.Rest) → S.Circle ⊕ Finset (S.Mark × Bool) :=
  Sum.elim inl (Sum.elim (Sum.map id fun _ => p.joined)
    fun z => inr (p.strip (p.capEnd z.1, z.2)))

/-- The atom at a side below lies on the strip there. -/
theorem capPiece_side (x : S.Mark × Bool) :
    p.capPiece (inr (inr (p.capSeamOf (inl x.1), x.2))) = inr (p.strip x) := by
  show inr (p.strip (p.capEnd (p.capSeamOf (inl x.1)), x.2)) = _
  by_cases h : ∀ w, x.1 ≠ p.mark w
  · rw [show p.capSeamOf (inl x.1) = some ⟨x.1, h⟩ from dif_pos h]
    rfl
  · obtain ⟨w, hw⟩ := not_forall_not.1 h
    rw [show p.capSeamOf (inl x.1) = none from dif_neg h]
    refine congrArg inr ?_
    show p.strip (p.mark true, x.2) = _
    rw [show x = (p.mark w, x.2) from Prod.ext hw rfl]
    exact strip_mark _ _ _

theorem capPiece_interval (x : BoundarySide S p.removed) :
    p.capPiece (sideAtom p.capSeamOf (boundaryInterval S p.removed x)) =
      p.capPiece (sideAtom p.capSeamOf x) := by
  rcases x with ⟨x | x, b⟩
  · show p.capPiece (inr (inr (p.capSeamOf (inl (S.interval (x, b)).1), (S.interval (x, b)).2))) =
      p.capPiece (inr (inr (p.capSeamOf (inl x), b)))
    rw [p.capPiece_side, p.capPiece_side (x, b), strip_interval]
  · exact congrArg inr (strip_next (y := (x.1, b)) x.2)

/-- The cap of the pair beside a product. -/
def capPair : DisorientedSurface S p.removed :=
  ofPieces p.capSeamOf (card_ends_of_pairs p.cap_pairs).1 (card_ends_of_pairs p.cap_pairs).2
    p.capPiece p.capPiece_interval

/-- The cup of the pair beside a product: the cap upside down. -/
def cupPair : DisorientedSurface p.removed S :=
  p.capPair.reverse

/-- Seam atoms of one piece of the cap are on one boundary curve. -/
theorem eqvGen_of_strip_eq {x x' : S.Mark × Bool} (h : p.strip x = p.strip x') :
    EqvGen (IntervalStep p.capSeamOf)
      (inr (inr (p.capSeamOf (inl x.1), x.2)) : SurfaceAtom S p.removed (Option p.Rest))
      (inr (inr (p.capSeamOf (inl x'.1), x'.2))) := by
  let A : S.Mark × Bool → SurfaceAtom S p.removed (Option p.Rest) :=
    fun x => inr (inr (p.capSeamOf (inl x.1), x.2))
  have step : ∀ x, EqvGen (IntervalStep p.capSeamOf) (A x) (A (S.interval x)) :=
    fun x => .rel _ _ ⟨(inl x.1, x.2), rfl, rfl⟩
  have hJ : ∀ x ∈ p.joined, EqvGen (IntervalStep p.capSeamOf) (A x)
      (inr (inr (none, !p.side))) := by
    intro x hx
    simp only [joined, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hx
    have hw : ∀ w, A (p.mark w, !p.side) = inr (inr (none, !p.side)) := fun w =>
      congrArg (fun z => inr (inr (z, !p.side))) (p.capSeamOf_mark w)
    rcases hx with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · rw [hw]; exact .refl _
    · exact hw w ▸ (step _).symm
  show EqvGen _ (A x) (A x')
  unfold strip at h
  split_ifs at h with hx hx' hx'
  · exact (hJ x hx).trans _ _ _ (hJ x' hx').symm
  · exact absurd (show x' ∈ p.joined from h ▸ Finset.mem_insert_self _ _) hx'
  · exact absurd (show x ∈ p.joined from h ▸ Finset.mem_insert_self _ _) hx
  · rcases Finset.mem_insert.1 (h ▸ Finset.mem_insert_self x' _ : x' ∈ {x, S.interval x}) with
      rfl | hx''
    · exact .refl _
    · rw [Finset.mem_singleton.1 hx'']
      exact step x

/-- Two sides below lie on one region of the cap iff their strips are one after joining. -/
theorem capPiece_eq_iff (x x' : S.Mark × Bool) :
    p.capPiece (inr (inr (p.capSeamOf (inl x.1), x.2))) =
      p.capPiece (inr (inr (p.capSeamOf (inl x'.1), x'.2))) ↔ p.strip x = p.strip x' := by
  rw [capPiece_side, capPiece_side, Sum.inr.injEq]

/-- Twice the number of strips after joining, with the sides on the joined ones, is twice the
number of sides and two. -/
theorem two_mul_card_strips :
    2 * (Finset.univ.image p.strip).card + p.joined.card = Fintype.card (S.Mark × Bool) + 2 := by
  rw [← Finset.card_univ, Finset.card_eq_sum_card_image p.strip Finset.univ]
  have hfib : ∀ q ∈ Finset.univ.image p.strip,
      (Finset.univ.filter fun x => p.strip x = q) = q := by
    intro q hq
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hq
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    unfold strip
    split_ifs with hy hx hx
    · simp [hy]
    · refine ⟨fun h => h ▸ hy, fun h => ?_⟩
      rcases Finset.mem_insert.1 h with rfl | h
      · exact absurd hy hx
      · exact absurd (interval_mem_joined.1 (Finset.mem_singleton.1 h ▸ hy)) hx
    · exact ⟨fun h => h ▸ Finset.mem_insert_self _ _, fun h => absurd h hy⟩
    · refine ⟨fun h => h ▸ Finset.mem_insert_self _ _, fun h => ?_⟩
      rcases Finset.mem_insert.1 h with rfl | h
      · rfl
      · rw [Finset.mem_singleton.1 h, S.interval_interval, Finset.pair_comm]
  rw [Finset.sum_congr rfl fun q hq => congrArg Finset.card (hfib q hq)]
  have hJ : p.joined ∈ Finset.univ.image p.strip :=
    Finset.mem_image.2 ⟨_, Finset.mem_univ _, strip_of_mem (outer_mem_joined true)⟩
  rw [← Finset.add_sum_erase _ _ hJ, Finset.sum_const_nat (m := 2), Finset.card_erase_of_mem hJ]
  · have := Finset.card_pos.2 ⟨_, hJ⟩
    omega
  · intro q hq
    obtain ⟨hne, hq⟩ := Finset.mem_erase.1 hq
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hq
    have hx : x ∉ p.joined := fun h => hne (strip_of_mem h)
    rw [strip, if_neg hx, Finset.card_pair (S.interval_ne x).symm]

/-- The sides on the joined strips are two on a circle and four otherwise. -/
theorem card_joined :
    p.joined.card + 2 * Fintype.card {_u : Unit // p.IsLoop} = 4 := by
  have hA : Function.Injective fun w => (p.mark w, !p.side) := fun w w' h =>
    p.mark_injective (congrArg Prod.fst h)
  have hB : Function.Injective fun w => S.interval (p.mark w, !p.side) :=
    S.interval.injective.comp hA
  by_cases hl : p.IsLoop
  · have he : p.joined = Finset.univ.image fun w => (p.mark w, !p.side) := by
      refine Finset.union_eq_left.2 fun x hx => ?_
      obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hx
      exact Finset.mem_image.2 ⟨!w, Finset.mem_univ _, (interval_outer_of_isLoop hl w).symm⟩
    rw [he, Finset.card_image_of_injective _ hA, Finset.card_univ, Fintype.card_bool,
      Fintype.card_subtype, Finset.filter_true_of_mem fun _ _ => hl]
    simp
  · have hd : Disjoint (Finset.univ.image fun w => (p.mark w, !p.side))
        (Finset.univ.image fun w => S.interval (p.mark w, !p.side)) := by
      refine Finset.disjoint_left.2 fun x hx hx' => ?_
      obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨v, -, hv⟩ := Finset.mem_image.1 hx'
      exact hl (isLoop_of_interval_outer (congrArg Prod.fst hv)).1
    rw [joined, Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ hA,
      Finset.card_image_of_injective _ hB, Fintype.card_subtype,
      Finset.filter_false_of_mem fun _ _ => hl]
    simp

set_option synthInstance.maxSize 512 in
-- the atoms of the cap are a nested sum of subtypes
/-- The cap has Euler characteristic zero. -/
theorem eulerChar_capPair : p.capPair.eulerChar = 0 := by
  have hlink : ∀ z : Option p.Rest × Bool,
      (inr (inr z) : SurfaceAtom S p.removed (Option p.Rest)) =
        inr (inr (p.capSeamOf (inl (p.capEnd z.1)), z.2)) := fun z => by rw [p.capSeamOf_capEnd]
  have hsingle : ∀ (a b : SurfaceAtom S p.removed (Option p.Rest)),
      (∀ z, a ≠ inr (inr z)) → boundaryCurve p.capSeamOf a = boundaryCurve p.capSeamOf b →
        a = b := by
    intro a b ha h
    have key : ∀ u v, EqvGen (IntervalStep p.capSeamOf) u v →
        ((u = a) ↔ (v = a)) := by
      intro u v huv
      induction huv with
      | rel u v h =>
        obtain ⟨y, rfl, rfl⟩ := h
        exact iff_of_false (fun e => ha _ e.symm) fun e => ha _ e.symm
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
    exact ((key _ _ (boundaryCurve_eq_iff.1 h)).1 rfl).symm
  have himg : Finset.univ.image p.capPiece =
      (Finset.univ : Finset S.Circle).disjSum (Finset.univ.image p.strip) := by
    ext (c | q)
    · simp only [Finset.inl_mem_disjSum, Finset.mem_univ, iff_true]
      exact Finset.mem_image.2 ⟨inl c, Finset.mem_univ _, rfl⟩
    · simp only [Finset.inr_mem_disjSum, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨a | (a | a) | z, ha⟩ <;> simp [capPiece] at ha
        exacts [⟨_, (strip_of_mem (outer_mem_joined true)).trans ha⟩, ⟨_, ha⟩]
      · rintro ⟨x, rfl⟩
        exact ⟨_, p.capPiece_side x⟩
  -- the curves in each piece
  have hcircle : ∀ c, ((Finset.univ.filter fun a => p.capPiece a = inl c).image
      (boundaryCurve p.capSeamOf)).card = 2 := by
    intro c
    rw [show (Finset.univ.filter fun a => p.capPiece a = inl c) = {inl c, inr (inl (inl c))} by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases a with a | (a | a) | z <;> simp [capPiece], Finset.image_insert,
      Finset.image_singleton, Finset.card_pair fun h => by
        have := hsingle (inl c) _ (fun z => by simp) h
        simp at this]
  have hstrip : ∀ q ∈ Finset.univ.image p.strip,
      ((Finset.univ.filter fun a => p.capPiece a = inr q).image (boundaryCurve p.capSeamOf)).card =
        1 + if q = p.joined then Fintype.card {_u : Unit // p.IsLoop} else 0 := by
    intro q hq
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hq
    let loops : Finset (SurfaceAtom S p.removed (Option p.Rest)) :=
      if p.strip x = p.joined then
        (Finset.univ : Finset {_u : Unit // p.IsLoop}).image fun u => inr (inl (inr u))
      else ∅
    have he : (Finset.univ.filter fun a => p.capPiece a = inr (p.strip x)).image
        (boundaryCurve p.capSeamOf) = insert (boundaryCurve p.capSeamOf
          (inr (inr (p.capSeamOf (inl x.1), x.2)))) (loops.image (boundaryCurve p.capSeamOf)) := by
      ext C
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨a | (a | u) | z, ha, rfl⟩
        · simp [capPiece] at ha
        · simp [capPiece] at ha
        · simp [capPiece] at ha
          exact .inr ⟨inr (inl (inr u)), by simp [loops, ha.symm], rfl⟩
        · rw [hlink z] at ha ⊢
          exact .inl (boundaryCurve_eq_iff.2
            (p.eqvGen_of_strip_eq (x := (p.capEnd z.1, z.2))
              (inr_injective ((p.capPiece_side (p.capEnd z.1, z.2)).symm.trans ha))))
      · rintro (rfl | ⟨a, ha, rfl⟩)
        · exact ⟨_, p.capPiece_side x, rfl⟩
        · simp only [loops] at ha
          split_ifs at ha with hx
          · obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 ha
            exact ⟨inr (inl (inr u)), congrArg inr hx.symm, rfl⟩
          · simp at ha
    rw [he, Finset.card_insert_of_notMem, Finset.card_image_of_injOn, add_comm]
    · refine congrArg _ ?_
      simp only [loops]
      split_ifs
      · exact (Finset.card_image_of_injective _ fun u v h => by simpa using h).trans
          Finset.card_univ
      · rfl
    · intro a ha b _ h
      refine hsingle a b (fun z => ?_) h
      simp only [loops] at ha
      split_ifs at ha
      · obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 ha
        simp
      · simp at ha
    · intro h
      obtain ⟨a, ha, hC⟩ := Finset.mem_image.1 h
      simp only [loops] at ha
      split_ifs at ha
      · obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 ha
        have := hsingle _ _ (fun z => by simp) hC
        simp at this
      · simp at ha
  -- the total
  have h4 : 4 * p.capPair.eulerChar = _ := four_mul_eulerChar_ofPieces
    (card_ends_of_pairs p.cap_pairs).1 (card_ends_of_pairs p.cap_pairs).2 p.capPiece_interval
  have hsum : ∑ q ∈ Finset.univ.image p.capPiece,
      ((Finset.univ.filter fun x => p.capPiece (sideAtom p.capSeamOf x) = q).card : ℤ) =
        Fintype.card (BoundarySide S p.removed) := by
    rw [← Nat.cast_sum, ← Finset.card_univ]
    exact congrArg Nat.cast (Finset.card_eq_sum_card_fiberwise fun x _ =>
      Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ _))).symm
  simp only [pieceDegree] at h4
  rw [Finset.sum_sub_distrib, hsum, himg, Finset.sum_disjSum] at h4
  simp only [hcircle] at h4
  have hJ : p.joined ∈ Finset.univ.image p.strip :=
    Finset.mem_image.2 ⟨_, Finset.mem_univ _, strip_of_mem (outer_mem_joined true)⟩
  rw [show ∑ _x : S.Circle, (4 * (2 - ((2 : ℕ) : ℤ))) = 0 by simp, zero_add,
    Finset.sum_congr rfl (g := fun q => (4 : ℤ) -
      if q = p.joined then 4 * (Fintype.card {_u : Unit // p.IsLoop} : ℤ) else 0) fun q hq => by
        rw [hstrip q hq]
        split_ifs <;> grind,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_ite_eq', if_pos hJ, nsmul_eq_mul] at h4
  have hrest : Fintype.card p.Rest + 2 = Fintype.card S.Mark := by
    have : (Finset.univ.filter fun x : S.Mark => ∀ w, x ≠ p.mark w) =
        (Finset.univ.image p.mark)ᶜ := by
      ext x
      simp [and_comm]
    rw [Fintype.card_subtype, this, Finset.card_compl,
      Finset.card_image_of_injective _ p.mark_injective, Finset.card_univ, Fintype.card_bool]
    have := Fintype.card_le_of_injective _ p.mark_injective
    rw [Fintype.card_bool] at this
    omega
  have h₁ := p.two_mul_card_strips
  have h₂ := p.card_joined
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_bool, Nat.cast_mul, Nat.cast_add,
    Nat.cast_ofNat] at h4 h₁
  omega

/-- The cup has Euler characteristic zero. -/
theorem eulerChar_cupPair : p.cupPair.eulerChar = 0 := by
  rw [← p.eulerChar_capPair]
  simp [DisorientedSurface.eulerChar, cupPair, DisorientedSurface.reverse, Function.comp_def]

/-- The cap has no dots. -/
theorem isUndotted_capPair : p.capPair.IsUndotted := fun q hq => by
  obtain ⟨x, -, rfl⟩ := Multiset.mem_map.1 hq
  rfl

/-- The cup has no dots. -/
theorem isUndotted_cupPair : p.cupPair.IsUndotted := fun q hq => by
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hq
  exact p.isUndotted_capPair x hx

end MarkPair

end Canon.ClarkMorrisonWalker

end
