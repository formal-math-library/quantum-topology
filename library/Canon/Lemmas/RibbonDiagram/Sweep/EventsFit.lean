import Canon.Lemmas.RibbonDiagram.Sweep.Basic

/-!
# The events of a diagram fit

The elementary events of the picture of a diagram without coupons fit the rows of strands on
which they are performed: the strands are there, and every cap finds a strand directed
downwards followed by a strand directed upwards.
-/

universe v u

open CategoryTheory

namespace RibbonDiagramB

open LinkPicture SweepEvent

namespace SweepEvent

variable {C : Type u}

/-- The events in which a strand crosses the strands on its right fit. -/
theorem allFit_crossOne (o : Bool) (a : LinkStrand C) (m : List (LinkStrand C))
    (pre post : List (LinkStrand C)) (s : LinkState C) :
    AllFit (crossOne o pre.length m.length) (pre ++ a :: (m ++ post), s) := by
  induction m generalizing a pre s with
  | nil => exact trivial
  | cons b m ih =>
    refine ⟨?_, ?_⟩
    · show pre.length + 1 < (pre ++ a :: (b :: m ++ post)).length
      simp only [List.length_append, List.length_cons]
      omega
    · show AllFit (crossOne o (pre.length + 1) m.length)
        ((cross pre.length o).draw (pre ++ a :: b :: (m ++ post), s))
      rw [draw_cross_append]
      have h := ih (LinkState.cross o a b s).2.1 (pre ++ [(LinkState.cross o a b s).1])
        (LinkState.cross o a b s).2.2
      simp only [List.length_append, List.length_cons, List.length_nil, zero_add,
        List.append_assoc, List.cons_append, List.nil_append] at h
      exact h

/-- The events in which a band of strands crosses the band on its right fit. -/
theorem allFit_crossRows (o : Bool) (l m : List (LinkStrand C))
    (pre post : List (LinkStrand C)) (s : LinkState C) :
    AllFit (crossRows o pre.length l.length m.length) (pre ++ (l ++ (m ++ post)), s) := by
  induction l generalizing pre s with
  | nil => exact trivial
  | cons a l ih =>
    simp only [List.length_cons, crossRows, List.cons_append]
    rw [allFit_append]
    have h := ih (pre ++ [a]) s
    have hd := drawAll_crossRows o l m (pre ++ [a]) post s
    simp only [List.length_append, List.length_cons, List.length_nil, zero_add,
      List.append_assoc, List.cons_append, List.nil_append] at h hd
    refine ⟨h, ?_⟩
    rw [hd]
    have h' := allFit_crossOne o a (LinkState.crossRows o l m s).1 pre
      ((LinkState.crossRows o l m s).2.1 ++ post) (LinkState.crossRows o l m s).2.2
    rw [(length_crossRows o l m s).1] at h'
    exact h'

/-- The events of a full twist of a band of strands fit. -/
theorem allFit_fullTwist (o : Bool) (l : List (LinkStrand C))
    (pre post : List (LinkStrand C)) (s : LinkState C) :
    AllFit (fullTwist o pre.length l.length) (pre ++ (l ++ post), s) := by
  induction l generalizing pre s with
  | nil => exact trivial
  | cons a m ih =>
    refine ⟨?_, ?_⟩
    · show pre.length < (pre ++ (a :: m ++ post)).length
      simp only [List.length_append, List.length_cons]
      omega
    · show AllFit (fullTwist o (pre.length + 1) m.length ++
          (crossRows o pre.length 1 m.length ++ crossRows o pre.length m.length 1))
        ((curl pre.length o).draw (pre ++ a :: (m ++ post), s))
      rw [draw_curl_append, allFit_append, allFit_append]
      have h := ih (pre ++ [(LinkState.curl o a s).1]) (LinkState.curl o a s).2
      have hd := drawAll_fullTwist o m (pre ++ [(LinkState.curl o a s).1]) post
        (LinkState.curl o a s).2
      simp only [List.length_append, List.length_cons, List.length_nil, zero_add,
        List.append_assoc, List.cons_append, List.nil_append] at h hd
      refine ⟨h, ?_⟩
      rw [hd]
      have h1 := allFit_crossRows o [(LinkState.curl o a s).1]
        (LinkState.fullTwist o m (LinkState.curl o a s).2).1 pre post
        (LinkState.fullTwist o m (LinkState.curl o a s).2).2
      have hd1 := drawAll_crossRows o [(LinkState.curl o a s).1]
        (LinkState.fullTwist o m (LinkState.curl o a s).2).1 pre post
        (LinkState.fullTwist o m (LinkState.curl o a s).2).2
      simp only [List.length_cons, List.length_nil, zero_add, List.cons_append,
        List.nil_append, length_fullTwist] at h1 hd1
      refine ⟨h1, ?_⟩
      rw [hd1]
      have h2 := allFit_crossRows o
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
      exact h2

end SweepEvent

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The events of a diagram without coupons fit, when the diagram is drawn above strands that
carry the signed colours of its source row. -/
theorem allFit_events {X Y : FreeMonoidalCategory (C × Bool)} (f : RibbonDiagramB C X Y)
    (hf : NoCoupon f) (l : List (LinkStrand C)) (hT : l.map Prod.snd = letters X)
    (pre post : List (LinkStrand C)) (s : LinkState C) :
    AllFit (events f pre.length) (pre ++ (l ++ post), s) := by
  induction f generalizing l pre post s with
  | id X => exact trivial
  | comp f g ihf ihg =>
    obtain ⟨e1, t1⟩ := drawAll_events f hf.1 l hT pre post s
    simp only [events]
    rw [allFit_append, e1]
    exact ⟨ihf hf.1 l hT pre post s, ihg hf.2 _ t1 pre post (draw f l s).2⟩
  | @tensor X₁ Y₁ X₂ Y₂ f g ihf ihg =>
    obtain ⟨tk, td⟩ := map_take_letters (X := X₁) (Y := X₂) hT
    obtain ⟨e1, t1⟩ := drawAll_events f hf.1 _ tk pre (l.drop (width X₁) ++ post) s
    have hlen : (draw f (l.take (width X₁)) s).1.length = width Y₁ :=
      length_eq_width_of_map_snd t1
    have h1 := ihf hf.1 _ tk pre (l.drop (width X₁) ++ post) s
    have h2 := ihg hf.2 _ td (pre ++ (draw f (l.take (width X₁)) s).1) post
      (draw f (l.take (width X₁)) s).2
    rw [List.length_append, hlen] at h2
    have hl : pre ++ (l ++ post) =
        pre ++ (l.take (width X₁) ++ (l.drop (width X₁) ++ post)) := by
      rw [← List.append_assoc (l.take _), List.take_append_drop]
    simp only [events]
    rw [allFit_append, hl, e1]
    refine ⟨h1, ?_⟩
    rw [← List.append_assoc]
    exact h2
  | struct g => exact trivial
  | crossing X Y =>
    obtain ⟨tk, td⟩ := map_take_letters (X := X) (Y := Y) hT
    have h1 : (l.take (width X)).length = width X := length_eq_width_of_map_snd tk
    have h2 : (l.drop (width X)).length = width Y := length_eq_width_of_map_snd td
    have h := SweepEvent.allFit_crossRows false (l.take (width X)) (l.drop (width X)) pre post s
    rw [h1, h2, ← List.append_assoc (l.take _), List.take_append_drop] at h
    exact h
  | crossingInv X Y =>
    obtain ⟨tk, td⟩ := map_take_letters (X := Y) (Y := X) hT
    have h1 : (l.take (width Y)).length = width Y := length_eq_width_of_map_snd tk
    have h2 : (l.drop (width Y)).length = width X := length_eq_width_of_map_snd td
    have h := SweepEvent.allFit_crossRows true (l.take (width Y)) (l.drop (width Y)) pre post s
    rw [h1, h2, ← List.append_assoc (l.take _), List.take_append_drop] at h
    exact h
  | twist X =>
    have h1 : l.length = width X := length_eq_width_of_map_snd hT
    have h := SweepEvent.allFit_fullTwist false l pre post s
    rw [h1] at h
    exact h
  | twistInv X =>
    have h1 : l.length = width X := length_eq_width_of_map_snd hT
    have h := SweepEvent.allFit_fullTwist true l pre post s
    rw [h1] at h
    exact h
  | cup V =>
    refine ⟨?_, trivial⟩
    show pre.length ≤ (pre ++ (l ++ post)).length
    simp only [List.length_append]
    omega
  | cap V =>
    match l, hT with
    | [a, b], h =>
      have ha : a.2 = (V, false) := by
        have := congrArg (fun t => t[0]?) h
        simpa [letters] using this
      have hb : b.2 = (V, true) := by
        have := congrArg (fun t => t[1]?) h
        simpa [letters] using this
      refine ⟨⟨a, b, ?_, ?_, ?_, ?_⟩, trivial⟩
      · simp
      · simp
      · rw [ha]
      · rw [hb]
    | [], h => exact absurd h (by simp [letters])
    | [_], h => exact absurd h (by simp [letters])
    | _ :: _ :: _ :: _, h => exact absurd h (by simp [letters])
  | coupon X Y g => exact hf.elim

/-- The events of a closed diagram without coupons fit and draw its picture. -/
theorem allFit_events_closed
    (L : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit) (hL : NoCoupon L) :
    AllFit (events L 0) emptyPicture ∧
      drawAll (events L 0) emptyPicture = ([], (draw L [] (0, [], fun x => x, [], true)).2) := by
  obtain ⟨e, t⟩ := drawAll_events L hL [] rfl [] [] (0, [], fun x => x, [], true)
  refine ⟨allFit_events L hL [] rfl [] [] (0, [], fun x => x, [], true), ?_⟩
  rw [List.map_eq_nil_iff.mp t] at e
  exact e

end RibbonDiagramB
