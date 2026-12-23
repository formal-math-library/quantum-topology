import Canon.Lemmas.RibbonDiagram.LinkPicture

/-!
# The picture of a diagram as a list of elementary events

`RibbonDiagramB.draw` draws a diagram of a ribbon graph without coupons by a sequence of
elementary events, each acting at a position of the row of open strands: a crossing of two
neighbouring strands, a curl on a strand, a cup and a cap.  This file lists these events
(`RibbonDiagramB.events`) and shows that drawing the diagram is the same as performing them one
after the other (`RibbonDiagramB.drawAll_events`).
-/

universe v u

open CategoryTheory

namespace RibbonDiagramB

/-- An elementary event of a picture, acting on the row of open strands at the position `p`
(the strands of the row are numbered from `0`, from left to right): the strands at `p` and
`p + 1` cross, with the over bit `o`; the strand at `p` makes a curl; a cup with colour `V`
puts two new strands at the positions `p` and `p + 1`; a cap joins the strands at `p` and
`p + 1`. -/
inductive SweepEvent (C : Type u) : Type u
  | cross (p : ℕ) (o : Bool)
  | curl (p : ℕ) (o : Bool)
  | cup (p : ℕ) (V : C)
  | cap (p : ℕ)

namespace SweepEvent

variable {C : Type u}

/-- Performs an event on the row of open strands `x.1` and the picture `x.2`. -/
def draw : SweepEvent C → List (LinkStrand C) × LinkState C →
    List (LinkStrand C) × LinkState C
  | cross p o, x =>
    match x.1.drop p with
    | a :: b :: rest =>
      (x.1.take p ++ (LinkState.cross o a b x.2).1 :: (LinkState.cross o a b x.2).2.1 :: rest,
        (LinkState.cross o a b x.2).2.2)
    | _ => x
  | curl p o, x =>
    match x.1.drop p with
    | a :: rest => (x.1.take p ++ (LinkState.curl o a x.2).1 :: rest, (LinkState.curl o a x.2).2)
    | _ => x
  | cup p V, x =>
    (x.1.take p ++ (x.2.fresh, V, true) :: (x.2.fresh, V, false) :: x.1.drop p,
      (x.2.fresh + 1, x.2.crossings, x.2.name, x.2.circles, x.2.ok))
  | cap p, x =>
    match x.1.drop p with
    | a :: b :: rest =>
      if x.2.name a.1 = x.2.name b.1 then
        (x.1.take p ++ rest,
          (x.2.fresh, x.2.crossings, x.2.name, x.2.circles ++ [(a.2.1, b.2.2)], x.2.ok))
      else (x.1.take p ++ rest, (x.2.fresh, x.2.crossings,
        fun y => if x.2.name y = x.2.name b.1 then x.2.name a.1 else x.2.name y, x.2.circles,
        x.2.ok))
    | _ => x

/-- Performs a list of events, one after the other. -/
def drawAll (es : List (SweepEvent C)) (x : List (LinkStrand C) × LinkState C) :
    List (LinkStrand C) × LinkState C :=
  es.foldl (fun y e => e.draw y) x

/-- No event changes nothing. -/
@[simp] theorem drawAll_nil (x : List (LinkStrand C) × LinkState C) : drawAll [] x = x := rfl

/-- The first event is performed first. -/
@[simp] theorem drawAll_cons (e : SweepEvent C) (es : List (SweepEvent C))
    (x : List (LinkStrand C) × LinkState C) : drawAll (e :: es) x = drawAll es (e.draw x) := rfl

/-- Performing two lists of events, one after the other. -/
theorem drawAll_append (es es' : List (SweepEvent C)) (x : List (LinkStrand C) × LinkState C) :
    drawAll (es ++ es') x = drawAll es' (drawAll es x) := List.foldl_append ..

/-- The events in which a strand at the position `p` crosses the `j` strands on its right. -/
def crossOne (o : Bool) : ℕ → ℕ → List (SweepEvent C)
  | _, 0 => []
  | p, j + 1 => cross p o :: crossOne o (p + 1) j

/-- The events in which the `k` strands from the position `p` on cross the `j` strands on their
right. -/
def crossRows (o : Bool) : ℕ → ℕ → ℕ → List (SweepEvent C)
  | _, 0, _ => []
  | p, k + 1, j => crossRows o (p + 1) k j ++ crossOne o p j

/-- The events of a full twist of the `k` strands from the position `p` on. -/
def fullTwist (o : Bool) : ℕ → ℕ → List (SweepEvent C)
  | _, 0 => []
  | p, k + 1 => curl p o :: (fullTwist o (p + 1) k ++ (crossRows o p 1 k ++ crossRows o p k 1))

/-- A crossing at the position `pre.length` crosses the two strands that follow `pre`. -/
theorem draw_cross_append (o : Bool) (pre : List (LinkStrand C)) (a b : LinkStrand C)
    (post : List (LinkStrand C)) (s : LinkState C) :
    (cross pre.length o).draw (pre ++ a :: b :: post, s) =
      (pre ++ (LinkState.cross o a b s).1 :: (LinkState.cross o a b s).2.1 :: post,
        (LinkState.cross o a b s).2.2) := by
  simp [draw]

/-- A curl at the position `pre.length` is drawn on the strand that follows `pre`. -/
theorem draw_curl_append (o : Bool) (pre : List (LinkStrand C)) (a : LinkStrand C)
    (post : List (LinkStrand C)) (s : LinkState C) :
    (curl pre.length o).draw (pre ++ a :: post, s) =
      (pre ++ (LinkState.curl o a s).1 :: post, (LinkState.curl o a s).2) := by
  simp [draw]

/-- A cup at the position `pre.length` puts two strands of a new arc after `pre`. -/
theorem draw_cup_append (V : C) (pre post : List (LinkStrand C)) (s : LinkState C) :
    (cup pre.length V).draw (pre ++ post, s) =
      (pre ++ (s.fresh, V, true) :: (s.fresh, V, false) :: post,
        (s.fresh + 1, s.crossings, s.name, s.circles, s.ok)) := by
  simp [draw]

/-- The events of `crossOne` draw the crossings of a strand with the strands on its right. -/
theorem drawAll_crossOne (o : Bool) (a : LinkStrand C) (m : List (LinkStrand C))
    (pre post : List (LinkStrand C)) (s : LinkState C) :
    drawAll (crossOne o pre.length m.length) (pre ++ a :: (m ++ post), s) =
      (pre ++ ((LinkState.crossOne o a m s).1 ++ (LinkState.crossOne o a m s).2.1 :: post),
        (LinkState.crossOne o a m s).2.2) := by
  induction m generalizing a pre s with
  | nil => simp [crossOne, LinkState.crossOne]
  | cons b m ih =>
    simp only [List.length_cons, crossOne, drawAll_cons, List.cons_append]
    rw [draw_cross_append]
    have h := ih (LinkState.cross o a b s).2.1 (pre ++ [(LinkState.cross o a b s).1])
      (LinkState.cross o a b s).2.2
    simp only [List.length_append, List.length_cons, List.length_nil, zero_add,
      List.append_assoc, List.cons_append, List.nil_append] at h
    rw [h]
    simp [LinkState.crossOne]

/-- A strand that crosses a row leaves as many strands on its left as the row has. -/
theorem length_crossOne_fst (o : Bool) (a : LinkStrand C) (m : List (LinkStrand C))
    (s : LinkState C) : (LinkState.crossOne o a m s).1.length = m.length := by
  induction m generalizing a s with
  | nil => rfl
  | cons b m ih => simp [LinkState.crossOne, ih]

/-- Two rows that cross each other keep their numbers of strands. -/
theorem length_crossRows (o : Bool) (l m : List (LinkStrand C)) (s : LinkState C) :
    (LinkState.crossRows o l m s).1.length = m.length ∧
      (LinkState.crossRows o l m s).2.1.length = l.length := by
  induction l generalizing m s with
  | nil => simp [LinkState.crossRows]
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := ih m s
    simp [LinkState.crossRows, length_crossOne_fst, h1, h2]

/-- The events of `crossRows` draw the crossings of two rows of strands. -/
theorem drawAll_crossRows (o : Bool) (l m : List (LinkStrand C))
    (pre post : List (LinkStrand C)) (s : LinkState C) :
    drawAll (crossRows o pre.length l.length m.length) (pre ++ (l ++ (m ++ post)), s) =
      (pre ++ ((LinkState.crossRows o l m s).1 ++ ((LinkState.crossRows o l m s).2.1 ++ post)),
        (LinkState.crossRows o l m s).2.2) := by
  induction l generalizing pre s with
  | nil => simp [crossRows, LinkState.crossRows]
  | cons a l ih =>
    simp only [List.length_cons, crossRows, drawAll_append, List.cons_append]
    have h := ih (pre ++ [a]) s
    simp only [List.length_append, List.length_cons, List.length_nil, zero_add,
      List.append_assoc, List.cons_append, List.nil_append] at h
    rw [h]
    have h' := drawAll_crossOne o a (LinkState.crossRows o l m s).1 pre
      ((LinkState.crossRows o l m s).2.1 ++ post) (LinkState.crossRows o l m s).2.2
    rw [(length_crossRows o l m s).1] at h'
    rw [h']
    simp [LinkState.crossRows]

/-- A full twist keeps the number of strands. -/
theorem length_fullTwist (o : Bool) (l : List (LinkStrand C)) (s : LinkState C) :
    (LinkState.fullTwist o l s).1.length = l.length := by
  induction l generalizing s with
  | nil => rfl
  | cons a m ih =>
    simp only [LinkState.fullTwist, List.length_append, (length_crossRows _ _ _ _).1,
      (length_crossRows _ _ _ _).2, ih, List.length_cons, List.length_nil]
    omega

/-- The events of `fullTwist` draw the full twist of a row of strands. -/
theorem drawAll_fullTwist (o : Bool) (l : List (LinkStrand C))
    (pre post : List (LinkStrand C)) (s : LinkState C) :
    drawAll (fullTwist o pre.length l.length) (pre ++ (l ++ post), s) =
      (pre ++ ((LinkState.fullTwist o l s).1 ++ post), (LinkState.fullTwist o l s).2) := by
  induction l generalizing pre s with
  | nil => simp [fullTwist, LinkState.fullTwist]
  | cons a m ih =>
    simp only [List.length_cons, fullTwist, drawAll_cons, drawAll_append, List.cons_append]
    rw [draw_curl_append]
    have h := ih (pre ++ [(LinkState.curl o a s).1]) (LinkState.curl o a s).2
    simp only [List.length_append, List.length_cons, List.length_nil, zero_add,
      List.append_assoc, List.cons_append, List.nil_append] at h
    rw [h]
    have h1 := drawAll_crossRows o [(LinkState.curl o a s).1]
      (LinkState.fullTwist o m (LinkState.curl o a s).2).1 pre post
      (LinkState.fullTwist o m (LinkState.curl o a s).2).2
    simp only [List.length_cons, List.length_nil, zero_add, List.cons_append,
      List.nil_append, length_fullTwist] at h1
    rw [h1]
    have h2 := drawAll_crossRows o
      (LinkState.crossRows o [(LinkState.curl o a s).1]
        (LinkState.fullTwist o m (LinkState.curl o a s).2).1
        (LinkState.fullTwist o m (LinkState.curl o a s).2).2).1
      (LinkState.crossRows o [(LinkState.curl o a s).1]
        (LinkState.fullTwist o m (LinkState.curl o a s).2).1
        (LinkState.fullTwist o m (LinkState.curl o a s).2).2).2.1 pre post
      (LinkState.crossRows o [(LinkState.curl o a s).1]
        (LinkState.fullTwist o m (LinkState.curl o a s).2).1
        (LinkState.fullTwist o m (LinkState.curl o a s).2).2).2.2
    rw [(length_crossRows ..).1, (length_crossRows ..).2, length_fullTwist] at h2
    simp only [List.length_cons, List.length_nil, zero_add] at h2
    rw [h2]
    simp [LinkState.fullTwist]

end SweepEvent

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The elementary events of the picture of a diagram, in the order in which `draw` performs
them, when the diagram is drawn above the strands of the row from the position `p` on. -/
def events : {X Y : FreeMonoidalCategory (C × Bool)} → RibbonDiagramB C X Y → ℕ →
    List (SweepEvent C)
  | _, _, RibbonDiagramB.id _, _ => []
  | _, _, RibbonDiagramB.comp f g, p => events f p ++ events g p
  | _, _, @RibbonDiagramB.tensor _ _ _ _ _ Y₁ _ _ f g, p => events f p ++ events g (p + width Y₁)
  | _, _, RibbonDiagramB.struct _, _ => []
  | _, _, RibbonDiagramB.crossing X Y, p => SweepEvent.crossRows false p (width X) (width Y)
  | _, _, RibbonDiagramB.crossingInv X Y, p => SweepEvent.crossRows true p (width Y) (width X)
  | _, _, RibbonDiagramB.twist X, p => SweepEvent.fullTwist false p (width X)
  | _, _, RibbonDiagramB.twistInv X, p => SweepEvent.fullTwist true p (width X)
  | _, _, RibbonDiagramB.cup V, p => [SweepEvent.cup p V]
  | _, _, RibbonDiagramB.cap _, p => [SweepEvent.cap p]
  | _, _, RibbonDiagramB.coupon _ _ _, _ => []

namespace SweepEvent

variable {C : Type u}

/-- A cap at the position `pre.length` joins the two strands that follow `pre`: it closes a
circle if they lie on the same arc, and otherwise gives their arcs the same name. -/
theorem draw_cap_append (pre : List (LinkStrand C)) (a b : LinkStrand C)
    (post : List (LinkStrand C)) (s : LinkState C) :
    (cap pre.length).draw (pre ++ a :: b :: post, s) =
      if s.name a.1 = s.name b.1 then
        (pre ++ post, (s.fresh, s.crossings, s.name, s.circles ++ [(a.2.1, b.2.2)], s.ok))
      else (pre ++ post, (s.fresh, s.crossings,
        fun y => if s.name y = s.name b.1 then s.name a.1 else s.name y, s.circles, s.ok)) := by
  simp [draw]

end SweepEvent

open LinkPicture

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- A list of strands that carries the signed colours of a row has as many strands as the row. -/
theorem length_eq_width_of_map_snd {l : List (LinkStrand C)}
    {X : FreeMonoidalCategory (C × Bool)} (h : l.map Prod.snd = letters X) :
    l.length = width X := by
  rw [← length_letters X, ← h, List.length_map]

/-- Drawing a diagram without coupons above some of the open strands of a row is the same as
performing its elementary events one after the other; and the strands that leave the diagram
carry the signed colours of its target row. -/
theorem drawAll_events {X Y : FreeMonoidalCategory (C × Bool)} (f : RibbonDiagramB C X Y)
    (hf : NoCoupon f) (l : List (LinkStrand C)) (hT : l.map Prod.snd = letters X)
    (pre post : List (LinkStrand C)) (s : LinkState C) :
    SweepEvent.drawAll (events f pre.length) (pre ++ (l ++ post), s) =
        (pre ++ ((draw f l s).1 ++ post), (draw f l s).2) ∧
      (draw f l s).1.map Prod.snd = letters Y := by
  induction f generalizing l pre post s with
  | id X => exact ⟨rfl, hT⟩
  | comp f g ihf ihg =>
    obtain ⟨e1, t1⟩ := ihf hf.1 l hT pre post s
    obtain ⟨e2, t2⟩ := ihg hf.2 _ t1 pre post (draw f l s).2
    refine ⟨?_, t2⟩
    simp only [events, SweepEvent.drawAll_append]
    rw [e1, e2]
    rfl
  | @tensor X₁ Y₁ X₂ Y₂ f g ihf ihg =>
    obtain ⟨tk, td⟩ := map_take_letters (X := X₁) (Y := X₂) hT
    obtain ⟨e1, t1⟩ := ihf hf.1 _ tk pre (l.drop (width X₁) ++ post) s
    have hlen : (draw f (l.take (width X₁)) s).1.length = width Y₁ :=
      length_eq_width_of_map_snd t1
    obtain ⟨e2, t2⟩ := ihg hf.2 _ td (pre ++ (draw f (l.take (width X₁)) s).1) post
      (draw f (l.take (width X₁)) s).2
    rw [List.length_append, hlen] at e2
    constructor
    · simp only [events, SweepEvent.drawAll_append]
      have hl : pre ++ (l ++ post) =
          pre ++ (l.take (width X₁) ++ (l.drop (width X₁) ++ post)) := by
        rw [← List.append_assoc (l.take _), List.take_append_drop]
      rw [hl, e1]
      have hl2 : pre ++ ((draw f (l.take (width X₁)) s).1 ++ (l.drop (width X₁) ++ post)) =
          (pre ++ (draw f (l.take (width X₁)) s).1) ++ (l.drop (width X₁) ++ post) := by
        rw [List.append_assoc]
      rw [hl2, e2]
      simp [draw]
    · show ((draw f (l.take (width X₁)) s).1 ++ _).map Prod.snd = letters Y₁ ++ letters Y₂
      rw [List.map_append, t1, t2]
  | struct g => exact ⟨rfl, hT.trans (letters_eq_of_struct g)⟩
  | crossing X Y =>
    obtain ⟨tk, td⟩ := map_take_letters (X := X) (Y := Y) hT
    have h1 : (l.take (width X)).length = width X := length_eq_width_of_map_snd tk
    have h2 : (l.drop (width X)).length = width Y := length_eq_width_of_map_snd td
    obtain ⟨s1, s2⟩ := crossRows_snd false (l.take (width X)) (l.drop (width X)) s
    constructor
    · have h := SweepEvent.drawAll_crossRows false (l.take (width X)) (l.drop (width X)) pre post s
      rw [h1, h2, ← List.append_assoc (l.take _), List.take_append_drop] at h
      simp only [events]
      rw [h]
      simp [draw]
    · show ((LinkState.crossRows false _ _ s).1 ++ (LinkState.crossRows false _ _ s).2.1).map
        Prod.snd = letters Y ++ letters X
      rw [List.map_append, s1, s2, tk, td]
  | crossingInv X Y =>
    obtain ⟨tk, td⟩ := map_take_letters (X := Y) (Y := X) hT
    have h1 : (l.take (width Y)).length = width Y := length_eq_width_of_map_snd tk
    have h2 : (l.drop (width Y)).length = width X := length_eq_width_of_map_snd td
    obtain ⟨s1, s2⟩ := crossRows_snd true (l.take (width Y)) (l.drop (width Y)) s
    constructor
    · have h := SweepEvent.drawAll_crossRows true (l.take (width Y)) (l.drop (width Y)) pre post s
      rw [h1, h2, ← List.append_assoc (l.take _), List.take_append_drop] at h
      simp only [events]
      rw [h]
      simp [draw]
    · show ((LinkState.crossRows true _ _ s).1 ++ (LinkState.crossRows true _ _ s).2.1).map
        Prod.snd = letters X ++ letters Y
      rw [List.map_append, s1, s2, tk, td]
  | twist X =>
    have h1 : l.length = width X := length_eq_width_of_map_snd hT
    refine ⟨?_, (fullTwist_snd false l s).trans hT⟩
    have h := SweepEvent.drawAll_fullTwist false l pre post s
    rw [h1] at h
    simp only [events]
    rw [h]
    rfl
  | twistInv X =>
    have h1 : l.length = width X := length_eq_width_of_map_snd hT
    refine ⟨?_, (fullTwist_snd true l s).trans hT⟩
    have h := SweepEvent.drawAll_fullTwist true l pre post s
    rw [h1] at h
    simp only [events]
    rw [h]
    rfl
  | cup V =>
    have hl : l = [] := List.map_eq_nil_iff.mp hT
    subst hl
    refine ⟨?_, rfl⟩
    simp only [events, SweepEvent.drawAll_cons, SweepEvent.drawAll_nil, List.nil_append]
    rw [SweepEvent.draw_cup_append]
    rfl
  | cap V =>
    match l, hT with
    | [a, b], _ =>
      refine ⟨?_, ?_⟩
      · simp only [events, SweepEvent.drawAll_cons, SweepEvent.drawAll_nil, List.cons_append,
          List.nil_append]
        rw [SweepEvent.draw_cap_append]
        by_cases hab : s.name a.1 = s.name b.1
        · simp [draw, hab]
        · simp [draw, hab]
      · by_cases hab : s.name a.1 = s.name b.1
        · simp [draw, hab, letters]
        · simp [draw, hab, letters]
    | [], h => exact absurd h (by simp [letters])
    | [_], h => exact absurd h (by simp [letters])
    | _ :: _ :: _ :: _, h => exact absurd h (by simp [letters])
  | coupon X Y g => exact hf.elim

end RibbonDiagramB
