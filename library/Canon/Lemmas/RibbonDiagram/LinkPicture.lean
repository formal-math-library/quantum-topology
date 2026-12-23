import Canon.RibbonDiagram.LinkPicture
import Mathlib.Data.Multiset.MapFold
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Tactic.Abel

/-!
# The picture drawn by a diagram of a ribbon graph

Lemmas on the picture `RibbonDiagramB.draw` of a diagram.

* The strands that arrive at a row carry its signed colours, and arcs joined by caps have the
  same colour (`draw_spec`).
* In the picture of a diagram without coupons every arc has two ends, with opposite directions
  (`draw_paired`), so that in the picture of a closed diagram without coupons the arcs join the
  ends of the crossings in pairs, compatibly with the directions (`paired_draw_closed`,
  `edge_pairs`); a diagram with a coupon leaves the mark `ok` false (`draw_ok_of_coupon`).

The lemmas on the link diagram read off the picture are in
`Canon/Lemmas/RibbonDiagram/LinkCode.lean`.
-/

namespace RibbonDiagramB

namespace LinkPicture

open CategoryTheory

universe v u

section General

variable {C : Type u}

/-- Drawing a crossing does not touch the mark `ok`. -/
theorem crossOne_ok (o : Bool) (a : LinkStrand C) (m : List (LinkStrand C)) (s : LinkState C) :
    (LinkState.crossOne o a m s).2.2.ok = s.ok := by
  induction m generalizing a s with
  | nil => rfl
  | cons b m ih => exact ih _ _

/-- Drawing the crossings of two bands does not touch the mark `ok`. -/
theorem crossRows_ok (o : Bool) (l m : List (LinkStrand C)) (s : LinkState C) :
    (LinkState.crossRows o l m s).2.2.ok = s.ok := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih => exact (crossOne_ok o a _ _).trans (ih s)

/-- Drawing a full twist does not touch the mark `ok`. -/
theorem fullTwist_ok (o : Bool) (l : List (LinkStrand C)) (s : LinkState C) :
    (LinkState.fullTwist o l s).2.ok = s.ok := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih =>
    exact (crossRows_ok o _ _ _).trans ((crossRows_ok o _ _ _).trans (ih _))

/-- The signed colours of a row, from left to right. -/
def letters : FreeMonoidalCategory (C × Bool) → List (C × Bool)
  | FreeMonoidalCategory.of x => [x]
  | FreeMonoidalCategory.unit => []
  | FreeMonoidalCategory.tensor X Y => letters X ++ letters Y

/-- A row has as many signed colours as strands. -/
theorem length_letters (X : FreeMonoidalCategory (C × Bool)) : (letters X).length = width X := by
  induction X with
  | of x => rfl
  | unit => rfl
  | tensor X Y ihX ihY => simp [letters, width, ihX, ihY]

/-- Rebracketings do not change the signed colours of a row. -/
theorem letters_eq_of_hom {X Y : FreeMonoidalCategory (C × Bool)}
    (f : FreeMonoidalCategory.Hom X Y) : letters X = letters Y := by
  induction f with
  | id X => rfl
  | α_hom X Y Z => simp [letters]
  | α_inv X Y Z => simp [letters]
  | l_hom X => simp [letters]
  | l_inv X => simp [letters]
  | ρ_hom X => simp [letters]
  | ρ_inv X => simp [letters]
  | comp f g ihf ihg => exact ihf.trans ihg
  | whiskerLeft X f ih => simp [letters, ih]
  | whiskerRight f Y ih => simp [letters, ih]
  | tensor f g ihf ihg => simp [letters, ihf, ihg]

/-- A rebracketing, as a morphism of the free monoidal category, joins rows with the same
signed colours. -/
theorem letters_eq_of_struct {X Y : FreeMonoidalCategory (C × Bool)} (f : X ⟶ Y) :
    letters X = letters Y := by
  induction f using Quotient.inductionOn with
  | _ f => exact letters_eq_of_hom f

/-- The four ends of a crossing, each with the colour of the strand through it: the arc and
the colour. -/
def occs (k : LinkCrossing C) : List (ℕ × C) :=
  [(k.1.1, k.1.2.1), (k.2.1.1, k.2.1.2.1), (k.2.2.1, k.1.2.1), (k.2.2.2.1, k.2.1.2.1)]

/-- The invariant of a drawing: `Q` holds of the pairs of an arc and a colour that have been
met, at the strands and at the ends of the crossings; the arcs met are numbered below
`s.fresh`, the names of arcs not yet numbered are their numbers, and two arcs met under the
same name have the same colour. -/
def Inv (s : LinkState C) (Q : ℕ × C → Prop) : Prop :=
  (∀ x, s.fresh ≤ x → s.name x = x) ∧ (∀ x, x < s.fresh → s.name x < s.fresh) ∧
    (∀ p, Q p → p.1 < s.fresh) ∧
    (∀ p q, Q p → Q q → s.name p.1 = s.name q.1 → p.2 = q.2) ∧
    ∀ k ∈ s.crossings, ∀ p ∈ occs k, Q p

/-- Numbering new arcs, each with one colour, keeps the invariant. -/
theorem Inv.add {s s' : LinkState C} {Q Q' : ℕ × C → Prop} (h : Inv s Q) (n : ℕ)
    (hf : s'.fresh = s.fresh + n) (hn : s'.name = s.name) (col : ℕ → C)
    (hQ : ∀ p, Q' p → Q p ∨ (s.fresh ≤ p.1 ∧ p.1 < s.fresh + n ∧ p.2 = col p.1))
    (hc : ∀ k ∈ s'.crossings, ∀ p ∈ occs k, Q' p) : Inv s' Q' := by
  obtain ⟨h1, h2, h3, h4, -⟩ := h
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun p hp => ?_, fun p q hp hq hpq => ?_, hc⟩
  · rw [hn]
    exact h1 x (by omega)
  · rw [hn, hf]
    by_cases hx' : x < s.fresh
    · exact lt_of_lt_of_le (h2 x hx') (Nat.le_add_right _ _)
    · rw [h1 x (by omega)]
      omega
  · rw [hf]
    rcases hQ p hp with hp | ⟨-, hp, -⟩
    · exact lt_of_lt_of_le (h3 p hp) (Nat.le_add_right _ _)
    · exact hp
  · rw [hn] at hpq
    rcases hQ p hp with hp | ⟨hp1, hp2, hp3⟩ <;> rcases hQ q hq with hq | ⟨hq1, hq2, hq3⟩
    · exact h4 p q hp hq hpq
    · have := h2 p.1 (h3 p hp)
      rw [h1 q.1 hq1] at hpq
      omega
    · have := h2 q.1 (h3 q hq)
      rw [h1 p.1 hp1] at hpq
      omega
    · rw [h1 p.1 hp1, h1 q.1 hq1] at hpq
      rw [hp3, hq3, hpq]

/-- The arc and the colour of a strand. -/
def occ (a : LinkStrand C) : ℕ × C := (a.1, a.2.1)

/-- Drawing a crossing of two strands that have been met keeps the invariant, for a larger
set of pairs, and the two strands leave with their colours and directions. -/
theorem cross_spec (o : Bool) (a b : LinkStrand C) (s : LinkState C) (Q : ℕ × C → Prop)
    (h : Inv s Q) (ha : Q (occ a)) (hb : Q (occ b)) :
    ∃ Q' : ℕ × C → Prop, (∀ p, Q p → Q' p) ∧ Inv (LinkState.cross o a b s).2.2 Q' ∧
      Q' (occ (LinkState.cross o a b s).1) ∧ Q' (occ (LinkState.cross o a b s).2.1) ∧
      (LinkState.cross o a b s).1.2 = b.2 ∧ (LinkState.cross o a b s).2.1.2 = a.2 := by
  refine ⟨fun p => Q p ∨ p = (s.fresh, a.2.1) ∨ p = (s.fresh + 1, b.2.1), fun p hp => Or.inl hp,
    ?_, Or.inr (Or.inr rfl), Or.inr (Or.inl rfl), rfl, rfl⟩
  refine h.add 2 rfl rfl (fun x => if x = s.fresh then a.2.1 else b.2.1) ?_ ?_
  · rintro p (hp | rfl | rfl)
    · exact Or.inl hp
    · exact Or.inr ⟨le_rfl, by simp, by simp⟩
    · exact Or.inr ⟨by simp, by simp, by simp⟩
  · intro k hk p hp
    have hk' : k ∈ s.crossings ++ [(a, b, s.fresh, s.fresh + 1, o)] := hk
    rcases List.mem_append.mp hk' with hk | hk
    · exact Or.inl (h.2.2.2.2 k hk p hp)
    · obtain rfl := List.mem_singleton.mp hk
      simp only [occs, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact Or.inl ha
      · exact Or.inl hb
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)

/-- A strand that crosses a band keeps the invariant, and all strands keep their colours and
directions. -/
theorem crossOne_spec (o : Bool) (a : LinkStrand C) (m : List (LinkStrand C)) (s : LinkState C)
    (Q : ℕ × C → Prop) (h : Inv s Q) (ha : Q (occ a)) (hm : ∀ b ∈ m, Q (occ b)) :
    ∃ Q' : ℕ × C → Prop, (∀ p, Q p → Q' p) ∧ Inv (LinkState.crossOne o a m s).2.2 Q' ∧
      (∀ b ∈ (LinkState.crossOne o a m s).1, Q' (occ b)) ∧
      Q' (occ (LinkState.crossOne o a m s).2.1) ∧
      (LinkState.crossOne o a m s).1.map Prod.snd = m.map Prod.snd ∧
      (LinkState.crossOne o a m s).2.1.2 = a.2 := by
  induction m generalizing a s Q with
  | nil => exact ⟨Q, fun p hp => hp, h, fun b hb => absurd hb (List.not_mem_nil), ha, rfl, rfl⟩
  | cons b m ih =>
    obtain ⟨Q₁, hQ₁, h₁, hb₁, ha₁, tb, ta⟩ :=
      cross_spec o a b s Q h ha (hm b List.mem_cons_self)
    obtain ⟨Q₂, hQ₂, h₂, hm₂, ha₂, tm, ta₂⟩ :=
      ih (LinkState.cross o a b s).2.1 (LinkState.cross o a b s).2.2 Q₁ h₁ ha₁
        (fun c hc => hQ₁ _ (hm c (List.mem_cons_of_mem _ hc)))
    refine ⟨Q₂, fun p hp => hQ₂ p (hQ₁ p hp), h₂, ?_, ha₂, ?_, ta₂.trans ta⟩
    · intro c hc
      have hc' : c ∈ (LinkState.cross o a b s).1 ::
          (LinkState.crossOne o (LinkState.cross o a b s).2.1 m (LinkState.cross o a b s).2.2).1 :=
        hc
      rcases List.mem_cons.mp hc' with rfl | hc
      · exact hQ₂ _ hb₁
      · exact hm₂ c hc
    · exact congrArg₂ List.cons tb tm

/-- Two bands that cross keep the invariant, and all strands keep their colours and
directions. -/
theorem crossRows_spec (o : Bool) (l m : List (LinkStrand C)) (s : LinkState C)
    (Q : ℕ × C → Prop) (h : Inv s Q) (hl : ∀ a ∈ l, Q (occ a)) (hm : ∀ b ∈ m, Q (occ b)) :
    ∃ Q' : ℕ × C → Prop, (∀ p, Q p → Q' p) ∧ Inv (LinkState.crossRows o l m s).2.2 Q' ∧
      (∀ b ∈ (LinkState.crossRows o l m s).1, Q' (occ b)) ∧
      (∀ a ∈ (LinkState.crossRows o l m s).2.1, Q' (occ a)) ∧
      (LinkState.crossRows o l m s).1.map Prod.snd = m.map Prod.snd ∧
      (LinkState.crossRows o l m s).2.1.map Prod.snd = l.map Prod.snd := by
  induction l generalizing s Q with
  | nil => exact ⟨Q, fun p hp => hp, h, hm, fun b hb => absurd hb (List.not_mem_nil), rfl, rfl⟩
  | cons a l ih =>
    obtain ⟨Q₁, hQ₁, h₁, hm₁, hl₁, tm₁, tl₁⟩ :=
      ih s Q h (fun c hc => hl c (List.mem_cons_of_mem _ hc)) hm
    obtain ⟨Q₂, hQ₂, h₂, hm₂, ha₂, tm₂, ta₂⟩ :=
      crossOne_spec o a (LinkState.crossRows o l m s).1 (LinkState.crossRows o l m s).2.2 Q₁ h₁
        (hQ₁ _ (hl a List.mem_cons_self)) hm₁
    refine ⟨Q₂, fun p hp => hQ₂ p (hQ₁ p hp), h₂, hm₂, ?_, tm₂.trans tm₁, ?_⟩
    · intro c hc
      have hc' : c ∈ (LinkState.crossOne o a (LinkState.crossRows o l m s).1
          (LinkState.crossRows o l m s).2.2).2.1 :: (LinkState.crossRows o l m s).2.1 := hc
      rcases List.mem_cons.mp hc' with rfl | hc
      · exact ha₂
      · exact hQ₂ _ (hl₁ c hc)
    · exact congrArg₂ List.cons ta₂ tl₁

/-- A curl keeps the invariant, and the strand keeps its colour and direction. -/
theorem curl_spec (o : Bool) (a : LinkStrand C) (s : LinkState C) (Q : ℕ × C → Prop)
    (h : Inv s Q) (ha : Q (occ a)) :
    ∃ Q' : ℕ × C → Prop, (∀ p, Q p → Q' p) ∧ Inv (LinkState.curl o a s).2 Q' ∧
      Q' (occ (LinkState.curl o a s).1) ∧ (LinkState.curl o a s).1.2 = a.2 := by
  refine ⟨fun p => Q p ∨ p = (s.fresh, a.2.1) ∨ p = (s.fresh + 1, a.2.1), fun p hp => Or.inl hp,
    ?_, Or.inr (Or.inr rfl), rfl⟩
  refine h.add 2 rfl rfl (fun _ => a.2.1) ?_ ?_
  · rintro p (hp | rfl | rfl)
    · exact Or.inl hp
    · exact Or.inr ⟨le_rfl, by simp, rfl⟩
    · exact Or.inr ⟨by simp, by simp, rfl⟩
  · intro k hk p hp
    have hk' : k ∈ s.crossings ++ [(a, (s.fresh, a.2), s.fresh, s.fresh + 1, o)] := hk
    rcases List.mem_append.mp hk' with hk | hk
    · exact Or.inl (h.2.2.2.2 k hk p hp)
    · obtain rfl := List.mem_singleton.mp hk
      simp only [occs, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact Or.inl ha
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)

/-- A full twist of a band keeps the invariant, and the strands keep their colours and
directions. -/
theorem fullTwist_spec (o : Bool) (l : List (LinkStrand C)) (s : LinkState C)
    (Q : ℕ × C → Prop) (h : Inv s Q) (hl : ∀ a ∈ l, Q (occ a)) :
    ∃ Q' : ℕ × C → Prop, (∀ p, Q p → Q' p) ∧ Inv (LinkState.fullTwist o l s).2 Q' ∧
      (∀ b ∈ (LinkState.fullTwist o l s).1, Q' (occ b)) ∧
      (LinkState.fullTwist o l s).1.map Prod.snd = l.map Prod.snd := by
  induction l generalizing s Q with
  | nil => exact ⟨Q, fun p hp => hp, h, fun b hb => absurd hb (List.not_mem_nil), rfl⟩
  | cons a m ih =>
    obtain ⟨Q₁, hQ₁, h₁, hk, tk⟩ := curl_spec o a s Q h (hl a List.mem_cons_self)
    obtain ⟨Q₂, hQ₂, h₂, ht, tt⟩ := ih (LinkState.curl o a s).2 Q₁ h₁
      (fun c hc => hQ₁ _ (hl c (List.mem_cons_of_mem _ hc)))
    obtain ⟨Q₃, hQ₃, h₃, hr1, hr2, tr1, tr2⟩ :=
      crossRows_spec o [(LinkState.curl o a s).1]
        (LinkState.fullTwist o m (LinkState.curl o a s).2).1
        (LinkState.fullTwist o m (LinkState.curl o a s).2).2 Q₂ h₂
        (fun c hc => by
          obtain rfl := List.mem_singleton.mp hc
          exact hQ₂ _ hk) ht
    obtain ⟨Q₄, hQ₄, h₄, hr1', hr2', tr1', tr2'⟩ :=
      crossRows_spec o _ _ _ Q₃ h₃ hr1 hr2
    refine ⟨Q₄, fun p hp => hQ₄ p (hQ₃ p (hQ₂ p (hQ₁ p hp))), h₄, ?_, ?_⟩
    · intro b hb
      rcases List.mem_append.mp hb with hb | hb
      · exact hr1' b hb
      · exact hr2' b hb
    · refine (List.map_append).trans ?_
      rw [tr1', tr2', tr2, tr1, tt]
      exact congrArg (fun x => x :: m.map Prod.snd) tk

/-- The strands that arrive at a row made of two rows split into the strands of the first
row and those of the second. -/
theorem map_take_letters {X Y : FreeMonoidalCategory (C × Bool)} {l : List (LinkStrand C)}
    (hT : l.map Prod.snd = letters X ++ letters Y) :
    (l.take (width X)).map Prod.snd = letters X ∧ (l.drop (width X)).map Prod.snd = letters Y := by
  constructor
  · rw [List.map_take, hT]
    exact List.take_left' (length_letters X)
  · rw [List.map_drop, hT]
    exact List.drop_left' (length_letters X)

/-- The arc and the colour at an end of a crossing form one of the four pairs of the
crossing. -/
theorem quad_mem_occs (k : LinkCrossing C) (i : ZMod 4) :
    (quad (k.1.1, k.2.1.1, k.2.2.1, k.2.2.2.1) i,
      quad (k.1.2.1, k.2.1.2.1, k.1.2.1, k.2.1.2.1) i) ∈ occs k := by
  have key : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  rcases key i with rfl | rfl | rfl | rfl
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      List.mem_cons_self))

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- Once the mark `ok` is false it stays false: a picture that is finished with `ok` true was
started with `ok` true. -/
theorem ok_of_draw_ok {X Y : FreeMonoidalCategory (C × Bool)} (T : RibbonDiagramB C X Y)
    (l : List (LinkStrand C)) (s : LinkState C) (h : (draw T l s).2.ok = true) : s.ok = true := by
  induction T generalizing l s with
  | id X => exact h
  | comp f g ihf ihg => exact ihf _ _ (ihg _ _ h)
  | tensor f g ihf ihg => exact ihf _ _ (ihg _ _ h)
  | struct f => exact h
  | crossing X Y => exact (crossRows_ok _ _ _ s).symm.trans h
  | crossingInv X Y => exact (crossRows_ok _ _ _ s).symm.trans h
  | twist X => exact (fullTwist_ok false l s).symm.trans h
  | twistInv X => exact (fullTwist_ok true l s).symm.trans h
  | cup V => exact h
  | cap V =>
    match l, h with
    | [], h => exact absurd h (by simp [draw, LinkState.ok])
    | [_], h => exact absurd h (by simp [draw, LinkState.ok])
    | [a, b], h =>
      by_cases hab : s.name a.1 = s.name b.1
      · simpa [draw, LinkState.ok, hab] using h
      · simpa [draw, LinkState.ok, hab] using h
    | _ :: _ :: _ :: _, h => exact absurd h (by simp [draw, LinkState.ok])
  | coupon X Y f => exact absurd h (by simp [draw, LinkState.ok])

/-- Drawing a diagram keeps the invariant, and the strands that leave the diagram carry the
signed colours of its target row. -/
theorem draw_spec {X Y : FreeMonoidalCategory (C × Bool)} (f : RibbonDiagramB C X Y)
    (l : List (LinkStrand C)) (s : LinkState C) (Q : ℕ × C → Prop)
    (hT : l.map Prod.snd = letters X) (h : Inv s Q) (hl : ∀ a ∈ l, Q (occ a))
    (hok : (draw f l s).2.ok = true) :
    ∃ Q' : ℕ × C → Prop, (∀ p, Q p → Q' p) ∧ Inv (draw f l s).2 Q' ∧
      (∀ b ∈ (draw f l s).1, Q' (occ b)) ∧ (draw f l s).1.map Prod.snd = letters Y := by
  induction f generalizing l s Q with
  | id X => exact ⟨Q, fun p hp => hp, h, hl, hT⟩
  | comp f g ihf ihg =>
    have hok1 : (draw f l s).2.ok = true := ok_of_draw_ok g _ _ hok
    obtain ⟨Q₁, hQ₁, h₁, hl₁, t₁⟩ := ihf l s Q hT h hl hok1
    obtain ⟨Q₂, hQ₂, h₂, hl₂, t₂⟩ := ihg _ _ Q₁ t₁ h₁ hl₁ hok
    exact ⟨Q₂, fun p hp => hQ₂ p (hQ₁ p hp), h₂, hl₂, t₂⟩
  | @tensor X₁ Y₁ X₂ Y₂ f g ihf ihg =>
    have hok1 : (draw f (l.take (width X₁)) s).2.ok = true := ok_of_draw_ok g _ _ hok
    obtain ⟨ht, hd⟩ := map_take_letters (X := X₁) (Y := X₂) hT
    obtain ⟨Q₁, hQ₁, h₁, hl₁, t₁⟩ :=
      ihf _ s Q ht h (fun a ha => hl a (List.mem_of_mem_take ha)) hok1
    obtain ⟨Q₂, hQ₂, h₂, hl₂, t₂⟩ :=
      ihg _ _ Q₁ hd h₁ (fun a ha => hQ₁ _ (hl a (List.mem_of_mem_drop ha))) hok
    refine ⟨Q₂, fun p hp => hQ₂ p (hQ₁ p hp), h₂, ?_, ?_⟩
    · intro b hb
      rcases List.mem_append.mp hb with hb | hb
      · exact hQ₂ _ (hl₁ b hb)
      · exact hl₂ b hb
    · exact (List.map_append).trans (congrArg₂ (· ++ ·) t₁ t₂)
  | struct f => exact ⟨Q, fun p hp => hp, h, hl, hT.trans (letters_eq_of_struct f)⟩
  | crossing X Y =>
    obtain ⟨ht, hd⟩ := map_take_letters (X := X) (Y := Y) hT
    obtain ⟨o, ho⟩ : ∃ o : Bool, draw (crossing X Y) l s =
        ((LinkState.crossRows o (l.take (width X)) (l.drop (width X)) s).1 ++
          (LinkState.crossRows o (l.take (width X)) (l.drop (width X)) s).2.1,
          (LinkState.crossRows o (l.take (width X)) (l.drop (width X)) s).2.2) := ⟨_, rfl⟩
    rw [ho]
    obtain ⟨Q₁, hQ₁, h₁, hm₁, hl₁, tm, tl⟩ :=
      crossRows_spec o (l.take (width X)) (l.drop (width X)) s Q h
        (fun a ha => hl a (List.mem_of_mem_take ha)) (fun a ha => hl a (List.mem_of_mem_drop ha))
    refine ⟨Q₁, hQ₁, h₁, ?_, ?_⟩
    · intro b hb
      rcases List.mem_append.mp hb with hb | hb
      · exact hm₁ b hb
      · exact hl₁ b hb
    · exact (List.map_append).trans (congrArg₂ (· ++ ·) (tm.trans hd) (tl.trans ht))
  | crossingInv X Y =>
    obtain ⟨ht, hd⟩ := map_take_letters (X := Y) (Y := X) hT
    obtain ⟨o, ho⟩ : ∃ o : Bool, draw (crossingInv X Y) l s =
        ((LinkState.crossRows o (l.take (width Y)) (l.drop (width Y)) s).1 ++
          (LinkState.crossRows o (l.take (width Y)) (l.drop (width Y)) s).2.1,
          (LinkState.crossRows o (l.take (width Y)) (l.drop (width Y)) s).2.2) := ⟨_, rfl⟩
    rw [ho]
    obtain ⟨Q₁, hQ₁, h₁, hm₁, hl₁, tm, tl⟩ :=
      crossRows_spec o (l.take (width Y)) (l.drop (width Y)) s Q h
        (fun a ha => hl a (List.mem_of_mem_take ha)) (fun a ha => hl a (List.mem_of_mem_drop ha))
    refine ⟨Q₁, hQ₁, h₁, ?_, ?_⟩
    · intro b hb
      rcases List.mem_append.mp hb with hb | hb
      · exact hm₁ b hb
      · exact hl₁ b hb
    · exact (List.map_append).trans (congrArg₂ (· ++ ·) (tm.trans hd) (tl.trans ht))
  | twist X =>
    obtain ⟨Q₁, hQ₁, h₁, hl₁, t⟩ := fullTwist_spec false l s Q h hl
    exact ⟨Q₁, hQ₁, h₁, hl₁, t.trans hT⟩
  | twistInv X =>
    obtain ⟨Q₁, hQ₁, h₁, hl₁, t⟩ := fullTwist_spec true l s Q h hl
    exact ⟨Q₁, hQ₁, h₁, hl₁, t.trans hT⟩
  | cup V =>
    refine ⟨fun p => Q p ∨ p = (s.fresh, V), fun p hp => Or.inl hp, ?_, ?_, rfl⟩
    · refine h.add 1 rfl rfl (fun _ => V) ?_ ?_
      · rintro p (hp | rfl)
        · exact Or.inl hp
        · exact Or.inr ⟨le_rfl, by simp, rfl⟩
      · intro k hk p hp
        exact Or.inl (h.2.2.2.2 k hk p hp)
    · intro b hb
      have hb' : b ∈ [(s.fresh, V, true), (s.fresh, V, false)] := hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb'
      rcases hb' with rfl | rfl <;> exact Or.inr rfl
  | cap V =>
    match l, hT, hl, hok with
    | [], hT, _, _ => exact absurd hT (by simp [letters])
    | [_], hT, _, _ => exact absurd hT (by simp [letters])
    | _ :: _ :: _ :: _, hT, _, _ => exact absurd hT (by simp [letters])
    | [a, b], hT, hl, hok =>
      have hab : a.2.1 = b.2.1 := by
        have h2 : [a.2, b.2] = [(V, false), (V, true)] := hT
        simp only [List.cons.injEq, and_true] at h2
        rw [h2.1, h2.2]
      by_cases hn : s.name a.1 = s.name b.1
      · have hd : draw (RibbonDiagramB.cap V) [a, b] s =
            ([], (s.fresh, s.crossings, s.name, s.circles ++ [(a.2.1, b.2.2)], s.ok)) := by
          simp [draw, hn]
        rw [hd]
        exact ⟨Q, fun p hp => hp, h, fun b hb => absurd hb (List.not_mem_nil), rfl⟩
      · have ha : Q (occ a) := hl a (by simp)
        have hb : Q (occ b) := hl b (by simp)
        obtain ⟨h1, h2, h3, h4, h5⟩ := h
        have hb1 : s.name b.1 < s.fresh := h2 _ (h3 _ hb)
        have ha1 : s.name a.1 < s.fresh := h2 _ (h3 _ ha)
        have hd : draw (RibbonDiagramB.cap V) [a, b] s =
            ([], (s.fresh, s.crossings,
              fun x => if s.name x = s.name b.1 then s.name a.1 else s.name x, s.circles,
              s.ok)) := by
          simp [draw, hn]
        rw [hd]
        refine ⟨Q, fun p hp => hp, ⟨fun x hx => ?_, fun x hx => ?_, h3,
          fun p q hp hq hpq => ?_, h5⟩, fun b hb => absurd hb (List.not_mem_nil), rfl⟩
        · show (if s.name x = s.name b.1 then s.name a.1 else s.name x) = x
          have hx' : s.fresh ≤ x := hx
          rw [h1 x hx', if_neg (by omega)]
        · show (if s.name x = s.name b.1 then s.name a.1 else s.name x) < s.fresh
          have hx' : x < s.fresh := hx
          split_ifs
          · exact ha1
          · exact h2 x hx'
        · have hpq' : (if s.name p.1 = s.name b.1 then s.name a.1 else s.name p.1) =
              (if s.name q.1 = s.name b.1 then s.name a.1 else s.name q.1) := hpq
          by_cases hp' : s.name p.1 = s.name b.1 <;> by_cases hq' : s.name q.1 = s.name b.1
          · exact h4 p q hp hq (hp'.trans hq'.symm)
          · rw [if_pos hp', if_neg hq'] at hpq'
            have e1 : p.2 = b.2.1 := h4 p (occ b) hp hb hp'
            have e2 : q.2 = a.2.1 := h4 q (occ a) hq ha hpq'.symm
            rw [e1, e2, hab]
          · rw [if_neg hp', if_pos hq'] at hpq'
            have e1 : q.2 = b.2.1 := h4 q (occ b) hq hb hq'
            have e2 : p.2 = a.2.1 := h4 p (occ a) hp ha hpq'
            rw [e1, e2, hab]
          · rw [if_neg hp', if_neg hq'] at hpq'
            exact h4 p q hp hq hpq'
  | coupon X Y f => exact absurd hok (by simp [draw, LinkState.ok])

end General

/-! ### Closed diagrams without coupons draw link diagrams -/

section Total

variable {C : Type u}

/-- The four ends of arcs at a crossing: the name of each arc, and whether the strand leaves the
crossing there. -/
def ends4 (nm : ℕ → ℕ) (k : LinkCrossing C) : List (ℕ × Bool) :=
  [(nm k.1.1, !k.1.2.2), (nm k.2.1.1, !k.2.1.2.2), (nm k.2.2.1, k.1.2.2),
    (nm k.2.2.2.1, k.2.1.2.2)]

/-- The end of an arc at a strand that is still open: the name of the arc, with the mark that
is false when the strand is directed upwards, towards what will be drawn. -/
def endOf (nm : ℕ → ℕ) (a : LinkStrand C) : ℕ × Bool := (nm a.1, !a.2.2)

/-- The ends of the arcs of an unfinished picture, at the crossings and at the open strands
`F`, each with the name of its arc and its mark. -/
def ends (s : LinkState C) (F : Multiset (LinkStrand C)) : Multiset (ℕ × Bool) :=
  (s.crossings.flatMap (ends4 s.name) : Multiset (ℕ × Bool)) + F.map (endOf s.name)

/-- Every arc has exactly two ends, with opposite marks, and the names are below `f`. -/
def Good (f : ℕ) (E : Multiset (ℕ × Bool)) : Prop :=
  (∀ e ∈ E, e.1 < f) ∧ E.Nodup ∧ ∀ n, (n, true) ∈ E ↔ (n, false) ∈ E

/-- The invariant of a drawing with open strands `F`: arcs that are not yet numbered are known
by their numbers, and every arc has exactly two ends, with opposite marks. -/
def Paired (s : LinkState C) (F : Multiset (LinkStrand C)) : Prop :=
  (∀ x, s.fresh ≤ x → s.name x = x) ∧ Good s.fresh (ends s F)

/-- A new arc with its two ends keeps the pairing. -/
theorem Good.add_pair {f : ℕ} {E : Multiset (ℕ × Bool)} (h : Good f E) (x : Bool) :
    Good (f + 1) ((f, x) ::ₘ (f, !x) ::ₘ E) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hf : ∀ y, (f, y) ∉ E := fun y hy => lt_irrefl f (h1 _ hy)
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    simp only [Multiset.mem_cons] at he
    rcases he with rfl | rfl | he
    · exact Nat.lt_succ_self f
    · exact Nat.lt_succ_self f
    · exact Nat.lt_succ_of_lt (h1 e he)
  · rw [Multiset.nodup_cons, Multiset.nodup_cons]
    refine ⟨?_, hf _, h2⟩
    simp only [Multiset.mem_cons, Prod.mk.injEq, true_and, not_or]
    exact ⟨by cases x <;> simp, hf _⟩
  · intro n
    simp only [Multiset.mem_cons, Prod.mk.injEq]
    by_cases hn : n = f
    · subst hn
      cases x <;> simp
    · simp [hn, h3 n]

/-- Removing both ends of an arc keeps the pairing. -/
theorem Good.remove_pair {f n : ℕ} {E : Multiset (ℕ × Bool)}
    (h : Good f ((n, true) ::ₘ (n, false) ::ₘ E)) : Good f E := by
  obtain ⟨h1, h2, h3⟩ := h
  rw [Multiset.nodup_cons, Multiset.nodup_cons] at h2
  obtain ⟨h2a, h2b, h2c⟩ := h2
  refine ⟨fun e he => h1 e (by simp [he]), h2c, fun m => ?_⟩
  have h3m := h3 m
  simp only [Multiset.mem_cons, Prod.mk.injEq] at h3m h2a
  by_cases hm : m = n
  · subst hm
    constructor
    · intro h
      exact absurd (Or.inr h) h2a
    · intro h
      exact absurd h h2b
  · simpa [hm] using h3m

/-- The ends of arcs after the arc `nb` is renamed `na`. -/
theorem mem_map_rename {E : Multiset (ℕ × Bool)} {na nb : ℕ} (n : ℕ) (y : Bool) :
    (n, y) ∈ E.map (fun e => (if e.1 = nb then na else e.1, e.2)) ↔
      (n ≠ nb ∧ (n, y) ∈ E) ∨ (n = na ∧ (nb, y) ∈ E) := by
  simp only [Multiset.mem_map, Prod.mk.injEq, Prod.exists]
  constructor
  · rintro ⟨m, z, hmz, hm, rfl⟩
    by_cases hmb : m = nb
    · subst hmb
      rw [if_pos rfl] at hm
      exact Or.inr ⟨hm.symm, hmz⟩
    · rw [if_neg hmb] at hm
      subst hm
      exact Or.inl ⟨hmb, hmz⟩
  · rintro (⟨hn, h⟩ | ⟨rfl, h⟩)
    · exact ⟨n, y, h, if_neg hn, rfl⟩
    · exact ⟨nb, y, h, if_pos rfl, rfl⟩

/-- Joining two arcs at one end of each, the ends having opposite marks, keeps the pairing:
the arc `nb` is known as `na` from now on. -/
theorem Good.merge {f na nb : ℕ} {E : Multiset (ℕ × Bool)} (hab : na ≠ nb)
    (h : Good f ((na, true) ::ₘ (nb, false) ::ₘ E)) :
    Good f (E.map fun e => (if e.1 = nb then na else e.1, e.2)) := by
  obtain ⟨h1, h2, h3⟩ := h
  rw [Multiset.nodup_cons, Multiset.nodup_cons] at h2
  obtain ⟨h2a, h2b, h2c⟩ := h2
  have ha_lt : na < f := h1 (na, true) (by simp)
  have hAt : (na, true) ∉ E := fun h => h2a (by simp [h])
  have hBf : (nb, false) ∉ E := h2b
  have hAf : (na, false) ∈ E := by
    have := (h3 na).mp (by simp)
    simpa [hab] using this
  have hBt : (nb, true) ∈ E := by
    have := (h3 nb).mpr (by simp)
    simpa [hab.symm] using this
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    obtain ⟨e', he', rfl⟩ := Multiset.mem_map.mp he
    dsimp only
    split_ifs
    · exact ha_lt
    · exact h1 e' (by simp [he'])
  · refine Multiset.Nodup.map_on ?_ h2c
    rintro ⟨n, x⟩ hx ⟨m, y⟩ hy hxy
    simp only [Prod.mk.injEq] at hxy ⊢
    obtain ⟨h1', rfl⟩ := hxy
    by_cases hn : n = nb <;> by_cases hm : m = nb
    · exact ⟨hn.trans hm.symm, rfl⟩
    · rw [if_pos hn, if_neg hm] at h1'
      subst hn h1'
      cases x
      · exact absurd hx hBf
      · exact absurd hy hAt
    · rw [if_neg hn, if_pos hm] at h1'
      subst hm h1'
      cases x
      · exact absurd hy hBf
      · exact absurd hx hAt
    · rw [if_neg hn, if_neg hm] at h1'
      exact ⟨h1', rfl⟩
  · intro n
    rw [mem_map_rename, mem_map_rename]
    by_cases hnb : n = nb
    · subst hnb
      simp [hab.symm]
    · by_cases hna : n = na
      · subst hna
        simp [hnb, hBt, hAf]
      · have h3n := h3 n
        simp only [Multiset.mem_cons, Prod.mk.injEq] at h3n
        simpa [hnb, hna] using h3n

/-- The ends of arcs after a crossing is drawn: two new arcs, each with its two ends. -/
theorem ends_cross (o : Bool) (a b : LinkStrand C) (s : LinkState C)
    (F : Multiset (LinkStrand C)) :
    ends (LinkState.cross o a b s).2.2
        ((LinkState.cross o a b s).1 ::ₘ (LinkState.cross o a b s).2.1 ::ₘ F) =
      (s.name (s.fresh + 1), !b.2.2) ::ₘ (s.name (s.fresh + 1), !!b.2.2) ::ₘ
        (s.name s.fresh, !a.2.2) ::ₘ (s.name s.fresh, !!a.2.2) ::ₘ ends s (a ::ₘ b ::ₘ F) := by
  simp only [ends, LinkState.cross, LinkState.crossings, LinkState.name, LinkState.fresh,
    List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, ends4, endOf,
    ← Multiset.coe_add, ← Multiset.cons_coe, Bool.not_not, ← Multiset.singleton_add,
    Multiset.coe_nil, Multiset.map_add, Multiset.map_singleton]
  abel

/-- Drawing a crossing keeps the invariant. -/
theorem Paired.cross (o : Bool) (a b : LinkStrand C) (s : LinkState C)
    (F : Multiset (LinkStrand C)) (h : Paired s (a ::ₘ b ::ₘ F)) :
    Paired (LinkState.cross o a b s).2.2
      ((LinkState.cross o a b s).1 ::ₘ (LinkState.cross o a b s).2.1 ::ₘ F) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun x hx => h1 x (le_trans (Nat.le_add_right _ 2) hx), ?_⟩
  rw [ends_cross, h1 _ le_rfl, h1 _ (Nat.le_succ _)]
  exact (h2.add_pair (!a.2.2)).add_pair (!b.2.2)

/-- The ends of arcs after a curl is drawn: two new arcs, each with its two ends. -/
theorem ends_curl (o : Bool) (a : LinkStrand C) (s : LinkState C)
    (F : Multiset (LinkStrand C)) :
    ends (LinkState.curl o a s).2 ((LinkState.curl o a s).1 ::ₘ F) =
      (s.name (s.fresh + 1), !a.2.2) ::ₘ (s.name (s.fresh + 1), !!a.2.2) ::ₘ
        (s.name s.fresh, !a.2.2) ::ₘ (s.name s.fresh, !!a.2.2) ::ₘ ends s (a ::ₘ F) := by
  simp only [ends, LinkState.curl, LinkState.crossings, LinkState.name, LinkState.fresh,
    List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, ends4, endOf,
    ← Multiset.coe_add, ← Multiset.cons_coe, Bool.not_not, ← Multiset.singleton_add,
    Multiset.coe_nil, Multiset.map_add, Multiset.map_singleton]
  abel

/-- Drawing a curl keeps the invariant. -/
theorem Paired.curl (o : Bool) (a : LinkStrand C) (s : LinkState C)
    (F : Multiset (LinkStrand C)) (h : Paired s (a ::ₘ F)) :
    Paired (LinkState.curl o a s).2 ((LinkState.curl o a s).1 ::ₘ F) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun x hx => h1 x (le_trans (Nat.le_add_right _ 2) hx), ?_⟩
  rw [ends_curl, h1 _ le_rfl, h1 _ (Nat.le_succ _)]
  exact (h2.add_pair (!a.2.2)).add_pair (!a.2.2)

/-- A strand that crosses a band keeps the invariant. -/
theorem Paired.crossOne (o : Bool) (a : LinkStrand C) (m : List (LinkStrand C))
    (s : LinkState C) (F : Multiset (LinkStrand C)) (h : Paired s (a ::ₘ ((m : Multiset _) + F))) :
    Paired (LinkState.crossOne o a m s).2.2
      ((LinkState.crossOne o a m s).2.1 ::ₘ
        (((LinkState.crossOne o a m s).1 : Multiset _) + F)) := by
  induction m generalizing a s F with
  | nil => exact h
  | cons b m ih =>
    have h' : Paired s (a ::ₘ b ::ₘ ((m : Multiset _) + F)) := by
      rwa [← Multiset.cons_coe, Multiset.cons_add] at h
    have h1 := Paired.cross o a b s _ h'
    have h2 : Paired (LinkState.cross o a b s).2.2 ((LinkState.cross o a b s).2.1 ::ₘ
        ((m : Multiset _) + (LinkState.cross o a b s).1 ::ₘ F)) := by
      rwa [Multiset.add_cons, Multiset.cons_swap]
    have h3 := ih _ _ _ h2
    have e : ((LinkState.crossOne o a (b :: m) s).1 : Multiset (LinkStrand C)) =
        (LinkState.cross o a b s).1 ::ₘ ((LinkState.crossOne o (LinkState.cross o a b s).2.1 m
          (LinkState.cross o a b s).2.2).1 : Multiset _) := rfl
    rw [e, Multiset.cons_add, ← Multiset.add_cons]
    exact h3

/-- Two bands that cross keep the invariant. -/
theorem Paired.crossRows (o : Bool) (l m : List (LinkStrand C)) (s : LinkState C)
    (F : Multiset (LinkStrand C)) (h : Paired s ((l : Multiset _) + (m : Multiset _) + F)) :
    Paired (LinkState.crossRows o l m s).2.2
      (((LinkState.crossRows o l m s).1 : Multiset _) +
        ((LinkState.crossRows o l m s).2.1 : Multiset _) + F) := by
  induction l generalizing s F with
  | nil =>
    have e : (([] : List (LinkStrand C)) : Multiset (LinkStrand C)) = 0 := rfl
    rw [e, zero_add] at h
    show Paired s ((m : Multiset _) + (([] : List (LinkStrand C)) : Multiset _) + F)
    rwa [e, add_zero]
  | cons a l ih =>
    have h' : Paired s ((l : Multiset _) + (m : Multiset _) + a ::ₘ F) := by
      rw [← Multiset.cons_coe] at h
      rwa [Multiset.add_cons, ← Multiset.cons_add, ← Multiset.cons_add]
    have h1 := ih s _ h'
    have h2 : Paired (LinkState.crossRows o l m s).2.2
        (a ::ₘ (((LinkState.crossRows o l m s).1 : Multiset _) +
          (((LinkState.crossRows o l m s).2.1 : Multiset _) + F))) := by
      rwa [Multiset.add_cons, add_assoc] at h1
    have h3 := Paired.crossOne o a _ _ _ h2
    have e : ((LinkState.crossRows o (a :: l) m s).2.1 : Multiset (LinkStrand C)) =
        (LinkState.crossOne o a (LinkState.crossRows o l m s).1
          (LinkState.crossRows o l m s).2.2).2.1 ::ₘ
            ((LinkState.crossRows o l m s).2.1 : Multiset _) := rfl
    rw [e, Multiset.add_cons, Multiset.cons_add, add_assoc]
    exact h3

/-- A full twist of a band keeps the invariant. -/
theorem Paired.fullTwist (o : Bool) (l : List (LinkStrand C)) (s : LinkState C)
    (F : Multiset (LinkStrand C)) (h : Paired s ((l : Multiset _) + F)) :
    Paired (LinkState.fullTwist o l s).2 (((LinkState.fullTwist o l s).1 : Multiset _) + F) := by
  induction l generalizing s F with
  | nil => exact h
  | cons a m ih =>
    have h' : Paired s (a ::ₘ ((m : Multiset _) + F)) := by
      rwa [← Multiset.cons_coe, Multiset.cons_add] at h
    have h1 := Paired.curl o a s _ h'
    have h2 : Paired (LinkState.curl o a s).2
        ((m : Multiset _) + (LinkState.curl o a s).1 ::ₘ F) := by
      rwa [Multiset.add_cons]
    have h3 := ih _ _ h2
    have h4 : Paired (LinkState.fullTwist o m (LinkState.curl o a s).2).2
        ((([(LinkState.curl o a s).1] : List (LinkStrand C)) : Multiset _) +
          ((LinkState.fullTwist o m (LinkState.curl o a s).2).1 : Multiset _) + F) := by
      have e : (([(LinkState.curl o a s).1] : List (LinkStrand C)) : Multiset (LinkStrand C)) =
          {(LinkState.curl o a s).1} := rfl
      rw [e, Multiset.singleton_add, Multiset.cons_add, ← Multiset.add_cons]
      exact h3
    have h5 := Paired.crossRows o _ _ _ _ h4
    have h6 := Paired.crossRows o _ _ _ _ h5
    have e : ((LinkState.fullTwist o (a :: m) s).1 : Multiset (LinkStrand C)) =
        ((LinkState.crossRows o
          (LinkState.crossRows o [(LinkState.curl o a s).1]
            (LinkState.fullTwist o m (LinkState.curl o a s).2).1
            (LinkState.fullTwist o m (LinkState.curl o a s).2).2).1
          (LinkState.crossRows o [(LinkState.curl o a s).1]
            (LinkState.fullTwist o m (LinkState.curl o a s).2).1
            (LinkState.fullTwist o m (LinkState.curl o a s).2).2).2.1
          (LinkState.crossRows o [(LinkState.curl o a s).1]
            (LinkState.fullTwist o m (LinkState.curl o a s).2).1
            (LinkState.fullTwist o m (LinkState.curl o a s).2).2).2.2).1 : Multiset _) +
        ((LinkState.crossRows o
          (LinkState.crossRows o [(LinkState.curl o a s).1]
            (LinkState.fullTwist o m (LinkState.curl o a s).2).1
            (LinkState.fullTwist o m (LinkState.curl o a s).2).2).1
          (LinkState.crossRows o [(LinkState.curl o a s).1]
            (LinkState.fullTwist o m (LinkState.curl o a s).2).1
            (LinkState.fullTwist o m (LinkState.curl o a s).2).2).2.1
          (LinkState.crossRows o [(LinkState.curl o a s).1]
            (LinkState.fullTwist o m (LinkState.curl o a s).2).1
            (LinkState.fullTwist o m (LinkState.curl o a s).2).2).2.2).2.1 : Multiset _) :=
      (Multiset.coe_add _ _).symm
    rw [e]
    exact h6

/-- A strand that crosses a band: all strands keep their colours and directions. -/
theorem crossOne_snd (o : Bool) (a : LinkStrand C) (m : List (LinkStrand C)) (s : LinkState C) :
    (LinkState.crossOne o a m s).1.map Prod.snd = m.map Prod.snd ∧
      (LinkState.crossOne o a m s).2.1.2 = a.2 := by
  induction m generalizing a s with
  | nil => exact ⟨rfl, rfl⟩
  | cons b m ih =>
    obtain ⟨h1, h2⟩ := ih (LinkState.cross o a b s).2.1 (LinkState.cross o a b s).2.2
    exact ⟨congrArg (List.cons b.2) h1, h2⟩

/-- Two bands that cross: all strands keep their colours and directions. -/
theorem crossRows_snd (o : Bool) (l m : List (LinkStrand C)) (s : LinkState C) :
    (LinkState.crossRows o l m s).1.map Prod.snd = m.map Prod.snd ∧
      (LinkState.crossRows o l m s).2.1.map Prod.snd = l.map Prod.snd := by
  induction l generalizing s with
  | nil => exact ⟨rfl, rfl⟩
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := ih s
    obtain ⟨h3, h4⟩ := crossOne_snd o a (LinkState.crossRows o l m s).1
      (LinkState.crossRows o l m s).2.2
    exact ⟨h3.trans h1, congrArg₂ List.cons h4 h2⟩

/-- A full twist of a band: the strands keep their colours and directions. -/
theorem fullTwist_snd (o : Bool) (l : List (LinkStrand C)) (s : LinkState C) :
    (LinkState.fullTwist o l s).1.map Prod.snd = l.map Prod.snd := by
  induction l generalizing s with
  | nil => rfl
  | cons a m ih =>
    have h1 := ih (LinkState.curl o a s).2
    obtain ⟨h2, h3⟩ := crossRows_snd o [(LinkState.curl o a s).1]
      (LinkState.fullTwist o m (LinkState.curl o a s).2).1
      (LinkState.fullTwist o m (LinkState.curl o a s).2).2
    obtain ⟨h4, h5⟩ := crossRows_snd o
      (LinkState.crossRows o [(LinkState.curl o a s).1]
        (LinkState.fullTwist o m (LinkState.curl o a s).2).1
        (LinkState.fullTwist o m (LinkState.curl o a s).2).2).1
      (LinkState.crossRows o [(LinkState.curl o a s).1]
        (LinkState.fullTwist o m (LinkState.curl o a s).2).1
        (LinkState.fullTwist o m (LinkState.curl o a s).2).2).2.1
      (LinkState.crossRows o [(LinkState.curl o a s).1]
        (LinkState.fullTwist o m (LinkState.curl o a s).2).1
        (LinkState.fullTwist o m (LinkState.curl o a s).2).2).2.2
    refine (List.map_append).trans ?_
    rw [h4, h5, h3, h2, h1]
    rfl

/-- The ends of arcs after the arcs known as `nb` are renamed `na`. -/
theorem ends_rename (s : LinkState C) (F : Multiset (LinkStrand C)) (na nb : ℕ) :
    ends (s.fresh, s.crossings, fun x => if s.name x = nb then na else s.name x, s.circles, s.ok)
        F =
      (ends s F).map fun e => (if e.1 = nb then na else e.1, e.2) := by
  simp only [ends, LinkState.crossings, LinkState.name, Multiset.map_add, Multiset.map_map,
    Multiset.map_coe, List.map_flatMap]
  rfl

/-- A row of strands, as a multiset, is its first strands together with the others. -/
theorem coe_take_add_drop (l : List (LinkStrand C)) (n : ℕ) :
    (l : Multiset (LinkStrand C)) =
      ((l.take n : List (LinkStrand C)) : Multiset _) +
        ((l.drop n : List (LinkStrand C)) : Multiset _) := by
  rw [Multiset.coe_add, List.take_append_drop]

/-- Running through the places of a list is running through its entries. -/
theorem flatMap_finRange_get {α β : Type*} (l : List α) (f : α → List β) :
    (List.finRange l.length).flatMap (fun c => f (l.get c)) = l.flatMap f :=
  (List.flatMap_map l.get f (List.finRange l.length)).symm.trans
    (congrArg (List.flatMap f) (List.map_get_finRange l))

/-- The ends of the arcs of a picture without open strands, dart by dart: the arc that ends at
the dart, and whether the strand leaves the crossing there. -/
theorem ends_zero (s : LinkState C) :
    ends s 0 = (((LinkState.darts s.crossings.length).map fun d => (s.arcAt d, s.out d) :
      List (ℕ × Bool)) : Multiset (ℕ × Bool)) := by
  have e : (LinkState.darts s.crossings.length).map (fun d => (s.arcAt d, s.out d)) =
      s.crossings.flatMap (ends4 s.name) := by
    unfold LinkState.darts
    rw [List.map_flatMap]
    exact flatMap_finRange_get s.crossings (ends4 s.name)
  rw [e]
  simp [ends]

/-- In a picture without open strands in which every arc has two ends with opposite marks, a
dart is determined by its arc and its direction. -/
theorem dart_eq_of_paired {s : LinkState C} (h : Paired s 0)
    {d e : Fin s.crossings.length × ZMod 4} (h1 : s.arcAt d = s.arcAt e)
    (h2 : s.out d = s.out e) : d = e := by
  have hnd := h.2.2.1
  rw [ends_zero, Multiset.coe_nodup] at hnd
  exact List.inj_on_of_nodup_map hnd (LinkState.mem_darts d) (LinkState.mem_darts e)
    (Prod.ext h1 h2)

/-- In a picture without open strands in which every arc has two ends with opposite marks, the
other end of the arc at a dart is another dart, on the same arc, with the opposite direction. -/
theorem edge_spec {s : LinkState C} (h : Paired s 0) (d : Fin s.crossings.length × ZMod 4) :
    s.edge d ≠ d ∧ s.arcAt (s.edge d) = s.arcAt d ∧ s.out (s.edge d) = !s.out d := by
  have hpair := h.2.2.2
  have hex : ∃ e, s.arcAt e = s.arcAt d ∧ s.out e = !s.out d := by
    have hd : (s.arcAt d, s.out d) ∈ ends s 0 := by
      rw [ends_zero, Multiset.mem_coe]
      exact List.mem_map.mpr ⟨d, LinkState.mem_darts d, rfl⟩
    have hd' : (s.arcAt d, !s.out d) ∈ ends s 0 := by
      cases hb : s.out d
      · rw [hb] at hd
        exact (hpair _).mpr hd
      · rw [hb] at hd
        exact (hpair _).mp hd
    rw [ends_zero, Multiset.mem_coe] at hd'
    obtain ⟨e, -, he⟩ := List.mem_map.mp hd'
    exact ⟨e, congrArg Prod.fst he, congrArg Prod.snd he⟩
  obtain ⟨e, he1, he2⟩ := hex
  have hsome : ((LinkState.darts s.crossings.length).find?
      fun e' => decide (e' ≠ d ∧ s.arcAt e' = s.arcAt d)).isSome := by
    refine List.find?_isSome.mpr ⟨e, LinkState.mem_darts e, decide_eq_true ⟨?_, he1⟩⟩
    rintro rfl
    cases hb : s.out e <;> simp [hb] at he2
  obtain ⟨e', he'⟩ := Option.isSome_iff_exists.mp hsome
  have hp0 := List.find?_some he'
  have hp := of_decide_eq_true hp0
  have hedge : s.edge d = e' := by
    unfold LinkState.edge
    rw [he']
    rfl
  rw [hedge]
  refine ⟨hp.1, hp.2, ?_⟩
  by_contra hne
  have hout : s.out e' = s.out d := by
    cases h1 : s.out e' <;> cases h2 : s.out d <;> simp_all
  exact hp.1 (dart_eq_of_paired h hp.2 hout)

/-- In a finished picture without open strands in which every arc has two ends with opposite
marks, the arcs join the ends of the crossings in pairs, compatibly with the directions. -/
theorem edge_pairs {s : LinkState C} (h : Paired s 0) :
    (∀ d, s.edge (s.edge d) = d) ∧ (∀ d, s.edge d ≠ d) ∧ ∀ d, s.out (s.edge d) = !s.out d := by
  refine ⟨fun d => ?_, fun d => (edge_spec h d).1, fun d => (edge_spec h d).2.2⟩
  obtain ⟨-, h2, h3⟩ := edge_spec h d
  obtain ⟨-, h5, h6⟩ := edge_spec h (s.edge d)
  exact dart_eq_of_paired h (h5.trans h2) (by rw [h6, h3, Bool.not_not])

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The diagram has no coupon. -/
def NoCoupon : {X Y : FreeMonoidalCategory (C × Bool)} → RibbonDiagramB C X Y → Prop
  | _, _, RibbonDiagramB.id _ => True
  | _, _, RibbonDiagramB.comp f g => NoCoupon f ∧ NoCoupon g
  | _, _, RibbonDiagramB.tensor f g => NoCoupon f ∧ NoCoupon g
  | _, _, RibbonDiagramB.struct _ => True
  | _, _, RibbonDiagramB.crossing _ _ => True
  | _, _, RibbonDiagramB.crossingInv _ _ => True
  | _, _, RibbonDiagramB.twist _ => True
  | _, _, RibbonDiagramB.twistInv _ => True
  | _, _, RibbonDiagramB.cup _ => True
  | _, _, RibbonDiagramB.cap _ => True
  | _, _, RibbonDiagramB.coupon _ _ _ => False

/-- Drawing a diagram without coupons keeps the invariant: every arc has exactly two ends, with
opposite marks; the strands that leave the diagram carry the signed colours of its target row;
and the mark `ok` is not touched. -/
theorem draw_paired {X Y : FreeMonoidalCategory (C × Bool)} (f : RibbonDiagramB C X Y)
    (hf : NoCoupon f) (l : List (LinkStrand C)) (s : LinkState C) (F : Multiset (LinkStrand C))
    (hT : l.map Prod.snd = letters X) (h : Paired s ((l : Multiset _) + F)) :
    Paired (draw f l s).2 (((draw f l s).1 : Multiset _) + F) ∧
      (draw f l s).1.map Prod.snd = letters Y ∧ (draw f l s).2.ok = s.ok := by
  induction f generalizing l s F with
  | id X => exact ⟨h, hT, rfl⟩
  | comp f g ihf ihg =>
    obtain ⟨p1, t1, o1⟩ := ihf hf.1 l s F hT h
    obtain ⟨p2, t2, o2⟩ := ihg hf.2 _ _ F t1 p1
    exact ⟨p2, t2, o2.trans o1⟩
  | @tensor X₁ Y₁ X₂ Y₂ f g ihf ihg =>
    obtain ⟨ht, hd⟩ := map_take_letters (X := X₁) (Y := X₂) hT
    have h' : Paired s (((l.take (width X₁) : List _) : Multiset _) +
        (((l.drop (width X₁) : List _) : Multiset _) + F)) := by
      rwa [coe_take_add_drop l (width X₁), add_assoc] at h
    obtain ⟨p1, t1, o1⟩ := ihf hf.1 _ s _ ht h'
    have h'' : Paired (draw f (l.take (width X₁)) s).2
        (((l.drop (width X₁) : List _) : Multiset _) +
          (((draw f (l.take (width X₁)) s).1 : Multiset _) + F)) := by
      rwa [add_left_comm] at p1
    obtain ⟨p2, t2, o2⟩ := ihg hf.2 _ _ _ hd h''
    refine ⟨?_, (List.map_append).trans (congrArg₂ (· ++ ·) t1 t2), o2.trans o1⟩
    show Paired _ ((((draw f (l.take (width X₁)) s).1 ++
      (draw g (l.drop (width X₁)) (draw f (l.take (width X₁)) s).2).1 : List _) : Multiset _) + F)
    rw [← Multiset.coe_add, add_assoc, add_left_comm]
    exact p2
  | struct f => exact ⟨h, hT.trans (letters_eq_of_struct f), rfl⟩
  | crossing X Y =>
    obtain ⟨ht, hd⟩ := map_take_letters (X := X) (Y := Y) hT
    rw [coe_take_add_drop l (width X)] at h
    obtain ⟨o, ho⟩ : ∃ o : Bool, draw (crossing X Y) l s =
        ((LinkState.crossRows o (l.take (width X)) (l.drop (width X)) s).1 ++
          (LinkState.crossRows o (l.take (width X)) (l.drop (width X)) s).2.1,
          (LinkState.crossRows o (l.take (width X)) (l.drop (width X)) s).2.2) := ⟨_, rfl⟩
    rw [ho]
    have p := Paired.crossRows o _ _ s F h
    obtain ⟨tm, tl⟩ := crossRows_snd o (l.take (width X)) (l.drop (width X)) s
    refine ⟨?_, (List.map_append).trans (congrArg₂ (· ++ ·) (tm.trans hd) (tl.trans ht)),
      crossRows_ok o _ _ s⟩
    show Paired _ ((((LinkState.crossRows o (l.take (width X)) (l.drop (width X)) s).1 ++
      (LinkState.crossRows o (l.take (width X)) (l.drop (width X)) s).2.1 : List _) :
        Multiset _) + F)
    rw [← Multiset.coe_add]
    exact p
  | crossingInv X Y =>
    obtain ⟨ht, hd⟩ := map_take_letters (X := Y) (Y := X) hT
    rw [coe_take_add_drop l (width Y)] at h
    obtain ⟨o, ho⟩ : ∃ o : Bool, draw (crossingInv X Y) l s =
        ((LinkState.crossRows o (l.take (width Y)) (l.drop (width Y)) s).1 ++
          (LinkState.crossRows o (l.take (width Y)) (l.drop (width Y)) s).2.1,
          (LinkState.crossRows o (l.take (width Y)) (l.drop (width Y)) s).2.2) := ⟨_, rfl⟩
    rw [ho]
    have p := Paired.crossRows o _ _ s F h
    obtain ⟨tm, tl⟩ := crossRows_snd o (l.take (width Y)) (l.drop (width Y)) s
    refine ⟨?_, (List.map_append).trans (congrArg₂ (· ++ ·) (tm.trans hd) (tl.trans ht)),
      crossRows_ok o _ _ s⟩
    show Paired _ ((((LinkState.crossRows o (l.take (width Y)) (l.drop (width Y)) s).1 ++
      (LinkState.crossRows o (l.take (width Y)) (l.drop (width Y)) s).2.1 : List _) :
        Multiset _) + F)
    rw [← Multiset.coe_add]
    exact p
  | twist X =>
    exact ⟨Paired.fullTwist false l s F h, (fullTwist_snd false l s).trans hT,
      fullTwist_ok false l s⟩
  | twistInv X =>
    exact ⟨Paired.fullTwist true l s F h, (fullTwist_snd true l s).trans hT,
      fullTwist_ok true l s⟩
  | cup V =>
    have hl : l = [] := List.map_eq_nil_iff.mp hT
    subst hl
    obtain ⟨h1, h2⟩ := h
    refine ⟨⟨fun x hx => h1 x (le_trans (Nat.le_succ _) hx), ?_⟩, rfl, rfl⟩
    have e : ends (s.fresh + 1, s.crossings, s.name, s.circles, s.ok)
        ((([(s.fresh, V, true), (s.fresh, V, false)] : List (LinkStrand C)) : Multiset _) + F) =
        (s.name s.fresh, false) ::ₘ (s.name s.fresh, !false) ::ₘ
          ends s ((([] : List (LinkStrand C)) : Multiset _) + F) := by
      simp only [ends, LinkState.crossings, LinkState.name, endOf, ← Multiset.cons_coe,
        Multiset.coe_nil, ← Multiset.singleton_add, Multiset.map_add, Multiset.map_singleton,
        Bool.not_true, Bool.not_false, zero_add, add_zero]
      abel
    show Good (s.fresh + 1) (ends (s.fresh + 1, s.crossings, s.name, s.circles, s.ok)
      ((([(s.fresh, V, true), (s.fresh, V, false)] : List (LinkStrand C)) : Multiset _) + F))
    rw [e, h1 _ le_rfl]
    exact h2.add_pair false
  | cap V =>
    match l, hT, h with
    | [], hT, _ => exact absurd hT (by simp [letters])
    | [_], hT, _ => exact absurd hT (by simp [letters])
    | _ :: _ :: _ :: _, hT, _ => exact absurd hT (by simp [letters])
    | [a, b], hT, h =>
      have h2 : [a.2, b.2] = [(V, false), (V, true)] := hT
      simp only [List.cons.injEq, and_true] at h2
      obtain ⟨ha, hb⟩ := h2
      obtain ⟨h1, hG⟩ := h
      have e : ends s ((([a, b] : List (LinkStrand C)) : Multiset _) + F) =
          (s.name a.1, true) ::ₘ (s.name b.1, false) ::ₘ ends s F := by
        simp only [ends, endOf, ha, hb, ← Multiset.cons_coe, Multiset.coe_nil,
          ← Multiset.singleton_add, Multiset.map_add, Multiset.map_singleton, Bool.not_true,
          Bool.not_false, add_zero]
        abel
      rw [e] at hG
      by_cases hn : s.name a.1 = s.name b.1
      · have hd : draw (RibbonDiagramB.cap V) [a, b] s =
            ([], (s.fresh, s.crossings, s.name, s.circles ++ [(a.2.1, b.2.2)], s.ok)) := by
          simp [draw, hn]
        rw [hd]
        rw [hn] at hG
        refine ⟨⟨h1, ?_⟩, rfl, rfl⟩
        show Good s.fresh (ends s ((([] : List (LinkStrand C)) : Multiset _) + F))
        rw [Multiset.coe_nil, zero_add]
        exact hG.remove_pair
      · have hd : draw (RibbonDiagramB.cap V) [a, b] s =
            ([], (s.fresh, s.crossings,
              fun x => if s.name x = s.name b.1 then s.name a.1 else s.name x, s.circles,
              s.ok)) := by
          simp [draw, hn]
        rw [hd]
        have hb_lt : s.name b.1 < s.fresh := hG.1 (s.name b.1, false) (by simp)
        refine ⟨⟨fun x hx => ?_, ?_⟩, rfl, rfl⟩
        · show (if s.name x = s.name b.1 then s.name a.1 else s.name x) = x
          have hx' : s.fresh ≤ x := hx
          rw [h1 x hx', if_neg (by omega)]
        · show Good s.fresh (ends (s.fresh, s.crossings,
            fun x => if s.name x = s.name b.1 then s.name a.1 else s.name x, s.circles, s.ok)
            ((([] : List (LinkStrand C)) : Multiset _) + F))
          rw [Multiset.coe_nil, zero_add, ends_rename]
          exact hG.merge hn
  | coupon X Y f => exact hf.elim

/-- A diagram with a coupon leaves the mark `ok` false. -/
theorem draw_ok_of_coupon {X Y : FreeMonoidalCategory (C × Bool)} (T : RibbonDiagramB C X Y)
    (hT : ¬ NoCoupon T) (l : List (LinkStrand C)) (s : LinkState C) :
    (draw T l s).2.ok = false := by
  induction T generalizing l s with
  | id X => exact absurd trivial hT
  | comp f g ihf ihg =>
    by_cases hf : NoCoupon f
    · exact ihg (fun hg => hT ⟨hf, hg⟩) _ _
    · have h1 := ihf hf l s
      cases hb : (draw (RibbonDiagramB.comp f g) l s).2.ok
      · rfl
      · rw [ok_of_draw_ok g _ _ hb] at h1
        exact absurd h1 (by simp)
  | @tensor X₁ Y₁ X₂ Y₂ f g ihf ihg =>
    by_cases hf : NoCoupon f
    · exact ihg (fun hg => hT ⟨hf, hg⟩) _ _
    · have h1 := ihf hf (l.take (width X₁)) s
      cases hb : (draw (RibbonDiagramB.tensor f g) l s).2.ok
      · rfl
      · rw [ok_of_draw_ok g _ _ hb] at h1
        exact absurd h1 (by simp)
  | struct f => exact absurd trivial hT
  | crossing X Y => exact absurd trivial hT
  | crossingInv X Y => exact absurd trivial hT
  | twist X => exact absurd trivial hT
  | twistInv X => exact absurd trivial hT
  | cup V => exact absurd trivial hT
  | cap V => exact absurd trivial hT
  | coupon X Y f => rfl

/-- The picture of a closed diagram without coupons is finished, has no open strand, its mark
`ok` is true, and each of its arcs has two ends with opposite marks. -/
theorem paired_draw_closed
    (L : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit) (hL : NoCoupon L) :
    Paired (draw L [] (0, [], fun x => x, [], true)).2 0 ∧
      (draw L [] (0, [], fun x => x, [], true)).2.ok = true := by
  have h0 : Paired ((0, [], fun x => x, [], true) : LinkState C)
      ((([] : List (LinkStrand C)) : Multiset _) + 0) :=
    ⟨fun x _ => rfl, fun e he => absurd he (by simp [ends, LinkState.crossings]),
      by simp [ends, LinkState.crossings], fun n => by simp [ends, LinkState.crossings]⟩
  obtain ⟨p, t, o⟩ := draw_paired L hL [] (0, [], fun x => x, [], true) 0 rfl h0
  have hnil : (draw L [] (0, [], fun x => x, [], true)).1 = [] := List.map_eq_nil_iff.mp t
  rw [hnil, Multiset.coe_nil, zero_add] at p
  exact ⟨p, o⟩

end Total

end LinkPicture

end RibbonDiagramB
