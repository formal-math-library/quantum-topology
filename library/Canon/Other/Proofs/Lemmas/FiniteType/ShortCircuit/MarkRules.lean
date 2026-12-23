import Canon.Other.Proofs.Lemmas.FiniteType.ShortCircuit.Marks
import Canon.Other.Proofs.Lemmas.Knot.CodeValue.Classes

/-!
# Sliding marks through elementary tangles

A mark slides along its strand past events that do not touch it, along an upper strand through a
crossing, and round a minimum or a maximum. Through a crossing as the lower strand it slides at
the cost of one more mark on the upper strand.

## Main results

* `Canon.SlicedTangle.Marked.refines_comm_left`, `Canon.SlicedTangle.Marked.refines_comm_right`
* `Canon.SlicedTangle.Marked.refines_over`, `Canon.SlicedTangle.Marked.refines_over_false`
* `Canon.SlicedTangle.Marked.refines_under`, `Canon.SlicedTangle.Marked.refines_under_false`
* `Canon.SlicedTangle.Marked.refines_cup`, `Canon.SlicedTangle.Marked.refines_cap`
-/

namespace Canon.SlicedTangle.Marked

open CodeValue (Word)

variable {s t : List (TangleEnd Unit)}

/-- A mark at the left passes a marked word that leaves its strand alone. -/
theorem refines_comm_left (a : TangleEnd Unit) {E : List Item} (hE : IsItemsPath s E t) :
    Refines (a :: s) (a :: t) (.mark ⟨[], a, s⟩ :: E.map (Item.whisker · [a] []))
        (E.map (Item.whisker · [a] []) ++ [.mark ⟨[], a, t⟩]) ∧
      Refines (a :: s) (a :: t) (E.map (Item.whisker · [a] []) ++ [.mark ⟨[], a, t⟩])
        (.mark ⟨[], a, s⟩ :: E.map (Item.whisker · [a] [])) := by
  have hw := isItemsPath_whisker [a] [] hE
  simp only [List.cons_append, List.nil_append, List.append_nil] at hw
  have p₁ : IsItemsPath (a :: s) (.mark ⟨[], a, s⟩ :: E.map (Item.whisker · [a] [])) (a :: t) :=
    ⟨rfl, hw⟩
  have p₂ : IsItemsPath (a :: s) (E.map (Item.whisker · [a] []) ++ [.mark ⟨[], a, t⟩]) (a :: t) :=
    hw.append ⟨rfl, rfl⟩
  suffices h : PlainIsotopic (a :: s) (a :: t ++ pairEnds (park E ++ [a]))
      (sweep (E.map (Item.whisker · [a] []) ++ [.mark ⟨[], a, t⟩]) ++
        (braidWord true [a.flip, a] (pairEnds (park E))).map (Slice.whisker · (a :: t) []))
      (sweep (.mark ⟨[], a, s⟩ :: E.map (Item.whisker · [a] []))) by
    refine Refines.symm_of_absorbed p₁ p₂ (braidWord true [a.flip, a] (pairEnds (park E))) ?_ ?_
    · simpa [park_append, park, park_whisker, pairEnds] using absorbed_braidWord true [a] (park E)
    · simpa [park_append, park, park_whisker] using h
  have e := plainIsotopic_sweep_whisker [a] [] hE
  simp only [braidWord_nil_right, List.map_nil, List.append_nil, List.cons_append,
    List.nil_append] at e
  have hp := hE.isPath_sweep
  have pA := isPath_braidWord (Coupon := NoCoupon Unit) true [a.flip, a] (pairEnds (park E))
  have pcup : IsPath (Coupon := NoCoupon Unit) [a] [⟨[], .cup a, [a]⟩] [a, a.flip, a] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have c := ((wordIsotopic_comm pcup hp []).symm.plain).cast
    (s' := a :: s) (t' := a :: a.flip :: a :: (t ++ pairEnds (park E))) (by simp) (by simp)
  have n := ((wordIsotopic_braidWord_natural_right true [a.flip, a] hp).plain.whisker [a] []).cast
    (s' := a :: a.flip :: a :: s) (t' := a :: (t ++ (pairEnds (park E) ++ [a.flip, a])))
    (by simp) (by simp)
  have bk := ((wordIsotopic_braidWord_append_right (Coupon := NoCoupon Unit) true [a.flip, a] t
    (pairEnds (park E))).plain.whisker [a] []).cast
    (s' := a :: a.flip :: a :: (t ++ pairEnds (park E)))
    (t' := a :: (t ++ (pairEnds (park E) ++ [a.flip, a]))) (by simp) (by simp)
  have pfin : IsPath (a :: (t ++ pairEnds (park E))) ((finger ⟨[], a, t⟩).map
      (Slice.whisker · [] (pairEnds (park E))))
      (a :: (t ++ ([a.flip, a] ++ pairEnds (park E)))) := by
    simpa using (isPath_finger ⟨[], a, t⟩).whisker [] (pairEnds (park E))
  have pA' : IsPath (a :: (t ++ ([a.flip, a] ++ pairEnds (park E))))
      ((braidWord (Coupon := NoCoupon Unit) true [a.flip, a] (pairEnds (park E))).map
        (Slice.whisker · (a :: t) []))
      (a :: (t ++ (pairEnds (park E) ++ [a.flip, a]))) := by
    simpa using pA.whisker (a :: t) []
  have pcup' : IsPath (Coupon := NoCoupon Unit) (a :: s) [⟨[], .cup a, a :: s⟩]
      (a :: a.flip :: a :: s) := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have pbr : IsPath (a :: a.flip :: a :: (t ++ pairEnds (park E)))
      ((braidWord (Coupon := NoCoupon Unit) true [a.flip, a] (t ++ pairEnds (park E))).map
        (Slice.whisker · [a] [])) (a :: (t ++ (pairEnds (park E) ++ [a.flip, a]))) := by
    simpa using (isPath_braidWord (Coupon := NoCoupon Unit) true [a.flip, a]
      (t ++ pairEnds (park E))).whisker [a] []
  have h₁ := (e.cast rfl (t' := a :: (t ++ pairEnds (park E))) (by simp)).append
    ((PlainIsotopic.refl pfin).append (.refl pA'))
  have h₂ := (PlainIsotopic.refl c.1).append bk.symm
  have h₃ := c.append (.refl pbr)
  have h₄ := (PlainIsotopic.refl pcup').append n
  have h₅ := (PlainIsotopic.refl (isPath_finger ⟨[], a, s⟩)).append
    ((e.symm.whisker [] [a.flip, a]).cast (s' := a :: s ++ [a.flip, a])
      (t' := a :: (t ++ (pairEnds (park E) ++ [a.flip, a]))) (by simp) (by simp))
  simp only [sweep_append, sweep, park_whisker, finger, pairEnds,
    pairEnds_append, List.map_cons, List.map_nil, List.map_append, List.map_map,
    Function.comp_def, Slice.whisker, List.nil_append, List.append_nil,
    List.cons_append, List.append_assoc] at h₁ h₂ h₃ h₄ h₅ ⊢
  exact h₁.trans ((h₂.trans (h₃.trans h₄)).trans h₅)

/-- A mark at the right passes a slice that leaves its strand alone. -/
theorem refines_comm_right (a : TangleEnd Unit) (x : Slice Unit (NoCoupon Unit)) :
    Refines (x.src ++ [a]) (x.tgt ++ [a]) [.mark ⟨x.src, a, []⟩, .slice (x.whisker [] [a])]
        [.slice (x.whisker [] [a]), .mark ⟨x.tgt, a, []⟩] ∧
      Refines (x.src ++ [a]) (x.tgt ++ [a]) [.slice (x.whisker [] [a]), .mark ⟨x.tgt, a, []⟩]
        [.mark ⟨x.src, a, []⟩, .slice (x.whisker [] [a])] := by
  have p₁ : IsItemsPath (x.src ++ [a]) [.mark ⟨x.src, a, []⟩, .slice (x.whisker [] [a])]
      (x.tgt ++ [a]) := by
    simp [IsItemsPath, Slice.src_whisker, Slice.tgt_whisker]
  have p₂ : IsItemsPath (x.src ++ [a]) [.slice (x.whisker [] [a]), .mark ⟨x.tgt, a, []⟩]
      (x.tgt ++ [a]) := by
    simp [IsItemsPath, Slice.src_whisker, Slice.tgt_whisker]
  refine Refines.symm_of_absorbed p₁ p₂ [] (Absorbed.refl _) ?_
  have pcup : IsPath (Coupon := NoCoupon Unit) [a] [⟨[], .cup a, [a]⟩] [a, a.flip, a] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have px : IsPath x.src [x] x.tgt := ⟨rfl, rfl⟩
  have c := (wordIsotopic_comm px pcup []).plain
  simp only [sweep, park, finger, pairEnds, braidWord_nil_right, List.map_cons, List.map_nil,
    Slice.whisker, List.nil_append, List.append_nil, List.cons_append,
    List.append_assoc] at c ⊢
  exact c

/-- A mark slides along the strand from the lower left of a crossing when that one is on top. -/
theorem refines_over (a b : TangleEnd Unit) :
    Refines [a, b] [b, a] [.mark ⟨[], a, [b]⟩, .slice ⟨[], .crossing a b true, []⟩]
        [.slice ⟨[], .crossing a b true, []⟩, .mark ⟨[b], a, []⟩] ∧
      Refines [a, b] [b, a] [.slice ⟨[], .crossing a b true, []⟩, .mark ⟨[b], a, []⟩]
        [.mark ⟨[], a, [b]⟩, .slice ⟨[], .crossing a b true, []⟩] := by
  refine Refines.symm_of_absorbed (by simp [IsItemsPath, Slice.src, Slice.tgt, Generator.src,
    Generator.tgt]) (by simp [IsItemsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]) []
    (Absorbed.refl _) ?_
  have pcup : IsPath (Coupon := NoCoupon Unit) [a] [⟨[], .cup a, [a]⟩] [a, a.flip, a] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have n := (wordIsotopic_braidWord_natural_left true [b] pcup).symm.plain
  simp only [sweep, park, finger, pairEnds, braidWord, passRight, List.map_cons, List.map_nil,
    Slice.whisker, List.nil_append, List.append_nil,
    List.cons_append] at n ⊢
  exact n

/-- A mark slides along the strand from the lower right of a crossing when that one is on top. -/
theorem refines_over_false (a b : TangleEnd Unit) :
    Refines [a, b] [b, a] [.mark ⟨[a], b, []⟩, .slice ⟨[], .crossing a b false, []⟩]
        [.slice ⟨[], .crossing a b false, []⟩, .mark ⟨[], b, [a]⟩] ∧
      Refines [a, b] [b, a] [.slice ⟨[], .crossing a b false, []⟩, .mark ⟨[], b, [a]⟩]
        [.mark ⟨[a], b, []⟩, .slice ⟨[], .crossing a b false, []⟩] := by
  refine Refines.symm_of_absorbed (by simp [IsItemsPath, Slice.src, Slice.tgt, Generator.src,
    Generator.tgt]) (by simp [IsItemsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]) []
    (Absorbed.refl _) ?_
  have pcup : IsPath (Coupon := NoCoupon Unit) [b] [⟨[], .cup b, [b]⟩] [b, b.flip, b] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have pback : IsPath (Coupon := NoCoupon Unit) [b, b.flip, b, a]
      ((braidWord true [b.flip, b] [a]).map (Slice.whisker · [b] [])) [b, a, b.flip, b] := by
    simpa using (isPath_braidWord (Coupon := NoCoupon Unit) true [b.flip, b] [a]).whisker [b] []
  have pre : IsPath (Coupon := NoCoupon Unit) [a, b]
      [⟨[a], .cup b, [b]⟩, ⟨[], .crossing a b false, [b.flip, b]⟩] [b, a, b.flip, b] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have n := (((wordIsotopic_braidWord_natural_right false [a] pcup).symm.cast (s' := [a, b])
    (t' := [b, b.flip, b, a]) rfl rfl).appendRight pback).plain
  have k := (((wordIsotopic_passRight_back (Coupon := NoCoupon Unit) a false [b.flip, b]).whisker
    [b] []).cast (s' := [b, a, b.flip, b]) (t' := [b, a, b.flip, b]) rfl rfl).appendLeft pre
      |>.plain
  simp only [sweep, park, finger, pairEnds, braidWord, passRight, Bool.not_false,
    List.map_cons, List.map_nil, Slice.whisker,
    List.nil_append, List.append_nil, List.cons_append] at n k ⊢
  exact n.trans k

/-- A band round a strand is absorbed by the maxima over the band. -/
theorem plainIsotopic_linked_pairCaps (a : TangleEnd Unit) (o o' : Bool)
    (as : List (TangleEnd Unit)) :
    PlainIsotopic (a :: pairEnds as) [a]
      (braidWord o [a] (pairEnds as) ++ (braidWord o' (pairEnds as) [a] ++
        (pairCaps as).map (Slice.whisker · [a] [])))
      ((pairCaps as).map (Slice.whisker · [a] [])) := by
  have n₁ := (wordIsotopic_braidWord_natural_left o' [a] (isPath_pairCaps as)).symm.plain
  have n₂ := (wordIsotopic_braidWord_natural_right o [a] (isPath_pairCaps as)).symm.plain
  have p := isPath_braidWord (Coupon := NoCoupon Unit) o [a] (pairEnds as)
  simp only [braidWord_nil_left, braidWord_nil_right, List.nil_append, List.append_nil,
    List.cons_append] at n₁ n₂ p
  exact ((PlainIsotopic.refl p).append n₁).trans n₂

/-- A finger whose leg carries a braiding with some pairs. -/
theorem plainIsotopic_leg (a : TangleEnd Unit) (P l : List (TangleEnd Unit)) {Z : Word}
    (hZ : IsPath (a :: P) Z (a :: P)) :
    PlainIsotopic (l ++ a :: P) (l ++ a :: P)
      (⟨l, .cup a, a :: P⟩ :: (Z.map (Slice.whisker · (l ++ [a, a.flip]) []) ++
        ((braidWord true [a.flip, a] P).map (Slice.whisker · (l ++ [a]) []) ++
          [⟨l ++ a :: P, .cap a.flip, []⟩])))
      (Z.map (Slice.whisker · l [])) := by
  have pc : IsPath (Coupon := NoCoupon Unit) [a.flip, a] [⟨[], .cap a.flip, []⟩] [] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have pcup : IsPath (Coupon := NoCoupon Unit) [] [⟨[], .cup a, []⟩] [a, a.flip] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have n := ((wordIsotopic_braidWord_natural_left true P pc).symm.plain).whisker [a] []
  have c := (wordIsotopic_comm pcup hZ []).plain
  have pz : IsPath (a :: P) (⟨[], .cup a, a :: P⟩ :: Z.map (Slice.whisker · [a, a.flip] []))
      (a :: a.flip :: a :: P) :=
    ⟨rfl, by simpa [Slice.tgt, Generator.tgt] using hZ.whisker [a, a.flip] []⟩
  have z := (wordIsotopic_cup_cap_right (Coupon := NoCoupon Unit) a [] P).plain
  have h₁ := ((PlainIsotopic.refl pz).append (n.cast (s' := a :: a.flip :: a :: P) (t' := a :: P)
    (by simp) (by simp))).whisker l []
  have h₂ := ((c.cast (s' := a :: P) (t' := a :: a.flip :: a :: P) (by simp) (by simp)).append
    (.refl (w := [⟨[a], .cap a.flip, P⟩]) (t := a :: P)
      (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]))).whisker l []
  have h₃ := ((PlainIsotopic.refl hZ).append z).whisker l []
  simp only [braidWord_nil_left, List.map_cons, List.map_nil, List.map_append, List.map_map,
    Function.comp_def, Slice.whisker, List.nil_append, List.append_nil, List.cons_append,
    List.append_assoc] at h₁ h₂ h₃ ⊢
  exact h₁.trans (h₂.trans h₃)

/-- A band linked with a leg of a pair is absorbed. -/
theorem absorbed_leg (a : TangleEnd Unit) (o o' : Bool) (as : List (TangleEnd Unit)) :
    Absorbed (a :: as) (as ++ [a])
      ((braidWord o [a] (pairEnds as) ++ braidWord o' (pairEnds as) [a]).map
          (Slice.whisker · [a.flip] []) ++
        braidWord true [a.flip, a] (pairEnds as)) := by
  have hb : IsBraiding (pairEnds (a :: as)) (pairEnds (a :: as))
      ((braidWord o [a] (pairEnds as) ++ braidWord o' (pairEnds as) [a]).map
        (Slice.whisker · [a.flip] [])) := by
    simpa [pairEnds] using
      ((isBraiding_braidWord o [a] (pairEnds as)).append
        (isBraiding_braidWord o' (pairEnds as) [a])).whisker [a.flip] []
  have h : Absorbed (a :: as) (a :: as)
      ((braidWord o [a] (pairEnds as) ++ braidWord o' (pairEnds as) [a]).map
        (Slice.whisker · [a.flip] [])) := by
    refine ⟨hb, ?_⟩
    have pc : IsPath (Coupon := NoCoupon Unit) [a.flip, a] [⟨[], .cap a.flip, []⟩] [] := by
      simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
    have := ((plainIsotopic_linked_pairCaps a o o' as).whisker [a.flip] []).cast
      (s' := a.flip :: a :: pairEnds as) (t' := [a.flip, a]) (by simp) (by simp) |>.append
        (.refl pc)
    simp only [pairEnds, pairCaps, List.map_append, List.map_map, Function.comp_def,
      Slice.whisker, List.nil_append, List.append_nil, List.cons_append,
      List.append_assoc] at this ⊢
    exact this
  simpa [pairEnds] using h.trans (absorbed_braidWord true [a] as)

/-- Two marks below a crossing do for a mark on the lower strand above it, the lower left strand
being on top. -/
theorem refines_under (a b : TangleEnd Unit) :
    Refines [a, b] [b, a] [.slice ⟨[], .crossing a b true, []⟩, .mark ⟨[], b, [a]⟩]
      [.mark ⟨[a], b, []⟩, .slice ⟨[], .crossing a b true, []⟩, .mark ⟨[b], a, []⟩] := by
  have hab := absorbed_leg a true true [b]
  refine ⟨by simp [IsItemsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt],
    by simp [IsItemsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt], [a], _,
    by simpa [park] using hab, ?_⟩
  have pcup : IsPath (Coupon := NoCoupon Unit) [b] [⟨[], .cup b, [b]⟩] [b, b.flip, b] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have pb := isPath_braidWord (Coupon := NoCoupon Unit) true [a] [b.flip, b]
  have pback : IsPath (Coupon := NoCoupon Unit) [b, b.flip, b, a]
      ((braidWord true [b.flip, b] [a]).map (Slice.whisker · [b] [])) [b, a, b.flip, b] := by
    simpa using (isPath_braidWord (Coupon := NoCoupon Unit) true [b.flip, b] [a]).whisker [b] []
  have n := (((wordIsotopic_braidWord_natural_right true [a] pcup).cast (s' := [a, b])
    (t' := [b, b.flip, b, a]) rfl rfl).appendRight pback).plain
  have pre : IsPath (Coupon := NoCoupon Unit) [a, b]
      [⟨[a], .cup b, [b]⟩, ⟨[], .crossing a b true, [b.flip, b]⟩] [b, a, b.flip, b] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have hZ : IsPath [a, b.flip, b] (braidWord (Coupon := NoCoupon Unit) true [a] [b.flip, b] ++
      braidWord true [b.flip, b] [a]) [a, b.flip, b] :=
    pb.append (isPath_braidWord true [b.flip, b] [a])
  have L := (PlainIsotopic.refl pre).append (plainIsotopic_leg a [b.flip, b] [b] hZ)
  simp only [sweep, park, finger, pairEnds, pairCaps, braidWord, passRight,
    List.map_cons, List.map_nil,
    Slice.whisker, List.nil_append, List.append_nil,
    List.cons_append] at n L ⊢
  exact L.trans n

/-- Two marks below a crossing do for a mark on the lower strand above it, the lower right strand
being on top. -/
theorem refines_under_false (a b : TangleEnd Unit) :
    Refines [a, b] [b, a] [.slice ⟨[], .crossing a b false, []⟩, .mark ⟨[b], a, []⟩]
      [.mark ⟨[], a, [b]⟩, .mark ⟨[a], b, []⟩, .slice ⟨[], .crossing a b false, []⟩] := by
  have hab := absorbed_leg b false false [a]
  refine ⟨by simp [IsItemsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt],
    by simp [IsItemsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt], [b], _,
    by simpa [park] using hab, ?_⟩
  have pcup : IsPath (Coupon := NoCoupon Unit) [a] [⟨[], .cup a, [a]⟩] [a, a.flip, a] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have hA : IsPath (Coupon := NoCoupon Unit) [a, b] (finger ⟨[], a, [b]⟩) [a, b, a.flip, a] :=
    isPath_finger ⟨[], a, [b]⟩
  have hZ : IsPath [b, a.flip, a] (braidWord (Coupon := NoCoupon Unit) false [b] [a.flip, a] ++
      braidWord false [a.flip, a] [b]) [b, a.flip, a] :=
    (isPath_braidWord false [b] [a.flip, a]).append (isPath_braidWord false [a.flip, a] [b])
  have px : IsPath (Coupon := NoCoupon Unit) [a, b] [⟨[], .crossing a b false, []⟩] [b, a] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have pB : IsPath (Coupon := NoCoupon Unit) [b, a.flip, a]
      [⟨[], .cup b, [b, a.flip, a]⟩] [b, b.flip, b, a.flip, a] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have ph : IsPath (Coupon := NoCoupon Unit) [b.flip, b, a.flip, a]
      ((braidWord false [b] [a.flip, a] ++ braidWord false [a.flip, a] [b]).map
          (Slice.whisker · [b.flip] []) ++
        (braidWord true [b.flip, b] [a.flip, a] ++ [⟨[a.flip, a], .cap b.flip, []⟩]))
      [a.flip, a] := by
    have h₁ := hZ.whisker [b.flip] []
    have h₂ := isPath_braidWord (Coupon := NoCoupon Unit) true [b.flip, b] [a.flip, a]
    simp only [List.cons_append, List.nil_append, List.append_nil] at h₁ h₂
    exact h₁.append (h₂.append (by simp [IsPath, Slice.src, Slice.tgt, Generator.src,
      Generator.tgt]))
  have pB' : IsPath (Coupon := NoCoupon Unit) [a, b, a.flip, a]
      [⟨[a], .cup b, [b, a.flip, a]⟩] [a, b, b.flip, b, a.flip, a] := by
    simpa [Slice.whisker] using pB.whisker [a] []
  have c := ((PlainIsotopic.refl (hA.append pB')).append
    ((wordIsotopic_comm px ph []).plain.cast (s' := [a, b, b.flip, b, a.flip, a]) rfl rfl))
  have L := ((PlainIsotopic.refl hA).append (plainIsotopic_leg b [a.flip, a] [a] hZ)).append
    (.refl (w := [⟨[], .crossing a b false, [a.flip, a]⟩]) (t := [b, a, a.flip, a])
      (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]))
  have k := (((wordIsotopic_braidWord_back (Coupon := NoCoupon Unit) true [a.flip, a] [b]).whisker
    [a] []).cast (s' := [a, a.flip, a, b]) (t' := [a, a.flip, a, b]) rfl rfl).appendLeft
      (v := [⟨[], .cup a, [a, b]⟩]) (u := [a, b])
      (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]) |>.appendRight
      (isPath_braidWord (Coupon := NoCoupon Unit) false [a, a.flip, a] [b]) |>.plain
  have n := (wordIsotopic_braidWord_natural_left false [b] pcup).plain
  simp only [sweep, park, finger, pairEnds, pairCaps, braidWord, passRight, Bool.not_true,
    List.map_cons, List.map_nil,
    Slice.whisker, List.nil_append, List.append_nil,
    List.cons_append] at c L k n ⊢
  exact c.trans (L.trans (k.trans n))

/-- A minimum followed by a crossing of its legs is the minimum turned over. -/
theorem plainIsotopic_cup_turn {κ : Type*} (a : TangleEnd κ) (o : Bool) :
    PlainIsotopic [] [a.flip, a]
      [⟨[], .cup a, []⟩, ⟨[], .crossing a a.flip o, []⟩] [⟨[], .cup a.flip, []⟩] := by
  have pcap : IsPath (Coupon := NoCoupon κ) [a.flip, a, a, a.flip] [⟨[a.flip, a], .cap a, []⟩]
      [a.flip, a] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have pcupa : IsPath (Coupon := NoCoupon κ) [] [⟨[], .cup a, []⟩] [a, a.flip] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have pcupb : IsPath (Coupon := NoCoupon κ) [] [⟨[], .cup a.flip, []⟩] [a.flip, a] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have pX : IsPath (Coupon := NoCoupon κ) [a, a.flip] [⟨[], .crossing a a.flip o, []⟩]
      [a.flip, a] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have pcap₀ : IsPath (Coupon := NoCoupon κ) [a, a.flip] [⟨[], .cap a, []⟩] [] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have u := (PlainIsotopic.refl pcupb).append
    (((PlainIsotopic.uncurl a !o).whisker [a.flip] []).cast (s' := [a.flip, a])
      (t' := [a.flip, a]) rfl rfl)
  have cc := (((wordIsotopic_comm pcupb pcupa []).plain).append
    (.refl (w := [⟨[a.flip], .crossing a a (!o), [a.flip]⟩]) (t := [a.flip, a, a, a.flip])
      (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]))).append (.refl pcap)
  have x := ((((wordIsotopic_cup_crossing (Coupon := NoCoupon κ) a a.flip o).whisker []
    [a.flip]).cast (s' := [a, a.flip]) (t' := [a.flip, a, a, a.flip]) rfl
      (by simp)).appendRight pcap).appendLeft pcupa |>.plain
  have pin : IsPath (Coupon := NoCoupon κ) [] [⟨[], .cup a, []⟩, ⟨[a], .cup a.flip, [a.flip]⟩]
      [a, a.flip, a, a.flip] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have cm := ((wordIsotopic_comm pX pcap₀ []).appendLeft pin).plain
  have z := (((wordIsotopic_cup_cap_right (Coupon := NoCoupon κ) a.flip [a] []).appendLeft
    pcupa).appendRight pX).plain
  simp only [List.map_cons, List.map_nil, Slice.whisker, List.nil_append, List.append_nil,
    List.cons_append, TangleEnd.flip_flip] at u cc x cm z
  exact z.symm.trans (cm.symm.trans (x.trans (cc.symm.trans u)))

/-- A mark on one leg of a minimum may be moved to the other leg. -/
theorem refines_cup (a : TangleEnd Unit) :
    Refines [] [a, a.flip] [.slice ⟨[], .cup a, []⟩, .mark ⟨[], a, [a.flip]⟩]
        [.slice ⟨[], .cup a, []⟩, .mark ⟨[a], a.flip, []⟩] ∧
      Refines [] [a, a.flip] [.slice ⟨[], .cup a, []⟩, .mark ⟨[a], a.flip, []⟩]
        [.slice ⟨[], .cup a, []⟩, .mark ⟨[], a, [a.flip]⟩] := by
  refine Refines.symm_of_absorbed (by simp [IsItemsPath, Slice.src, Slice.tgt, Generator.src,
    Generator.tgt]) (by simp [IsItemsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
    [⟨[], .crossing a a.flip false, []⟩]
    ⟨by simpa [park, pairEnds] using isBraiding_crossing a a.flip false,
      by simpa [park, pairEnds, pairCaps] using
        CodeValue.plainIsotopic_crossing_cap a.flip false⟩ ?_
  have pcupa : IsPath (Coupon := NoCoupon Unit) [] [⟨[], .cup a, []⟩] [a, a.flip] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have pcupb : IsPath (Coupon := NoCoupon Unit) [] [⟨[], .cup a.flip, []⟩] [a.flip, a] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have pX : IsPath (Coupon := NoCoupon Unit) [a, a.flip] [⟨[], .crossing a a.flip true, []⟩]
      [a.flip, a] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have pfin : IsPath (Coupon := NoCoupon Unit) [a, a.flip, a.flip, a]
      [⟨[a], .crossing a.flip a.flip true, [a]⟩] [a, a.flip, a.flip, a] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have s₁ := (((WordIsotopic.of_move (s := [a.flip]) (t := [a.flip, a, a.flip])
    (Or.inl (Move.slideCup (Coupon := NoCoupon Unit) a.flip a.flip true))
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])).whisker [a] []).cast
    (s' := [a, a.flip]) (t' := [a, a.flip, a, a.flip]) rfl rfl).symm.appendLeft pcupa |>.appendRight
      (v := [⟨[a, a.flip], .crossing a a.flip false, []⟩]) (u := [a, a.flip, a.flip, a])
      (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]) |>.plain
  have k := ((WordIsotopic.of_move (s := [a.flip, a]) (t := [a.flip, a])
    (Or.inl (Move.crossingPair (Coupon := NoCoupon Unit) a.flip a true))
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]) rfl).whisker
      [a, a.flip] []).cast (s' := [a, a.flip, a.flip, a]) (t' := [a, a.flip, a.flip, a]) rfl rfl
    |>.appendLeft (v := [⟨[], .cup a, []⟩, ⟨[a, a.flip], .cup a.flip, []⟩,
      ⟨[a], .crossing a.flip a.flip true, [a]⟩]) (u := [])
      (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]) |>.plain
  have c₁ := ((wordIsotopic_comm pcupa pcupb []).plain).append (.refl pfin)
  have t₁ := ((plainIsotopic_cup_turn a true).symm.append
    (.refl (w := [⟨[], .cup a, [a.flip, a]⟩]) (t := [a, a.flip, a.flip, a])
      (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]))).append (.refl pfin)
  have c₂ := ((wordIsotopic_comm pcupa pX []).symm.appendLeft pcupa).plain.append (.refl pfin)
  simp only [sweep, park, finger, pairEnds, braidWord, passRight,
    List.map_cons, List.map_nil, Slice.whisker,
    List.nil_append, List.append_nil, List.cons_append, TangleEnd.flip_flip,
    Bool.not_true] at s₁ k c₁ t₁ c₂ ⊢
  exact s₁.trans (k.trans (c₁.trans (t₁.trans c₂)))

/-- A mark on one leg of a maximum may be moved to the other leg. -/
theorem refines_cap (a : TangleEnd Unit) :
    Refines [a, a.flip] [] [.mark ⟨[a], a.flip, []⟩, .slice ⟨[], .cap a, []⟩]
        [.mark ⟨[], a, [a.flip]⟩, .slice ⟨[], .cap a, []⟩] ∧
      Refines [a, a.flip] [] [.mark ⟨[], a, [a.flip]⟩, .slice ⟨[], .cap a, []⟩]
        [.mark ⟨[a], a.flip, []⟩, .slice ⟨[], .cap a, []⟩] := by
  refine Refines.symm_of_absorbed (by simp [IsItemsPath, Slice.src, Slice.tgt, Generator.src,
    Generator.tgt]) (by simp [IsItemsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
    [⟨[], .crossing a.flip a false, []⟩]
    ⟨by simpa [park, pairEnds] using isBraiding_crossing a.flip a false,
      by simpa [park, pairEnds, pairCaps] using CodeValue.plainIsotopic_crossing_cap a false⟩ ?_
  have pcupa : IsPath (Coupon := NoCoupon Unit) [] [⟨[], .cup a, []⟩] [a, a.flip] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have pX : IsPath (Coupon := NoCoupon Unit) [a, a.flip] [⟨[], .crossing a a.flip true, []⟩]
      [a.flip, a] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have ptail : IsPath (Coupon := NoCoupon Unit) [a, a.flip, a.flip, a]
      [⟨[a], .crossing a.flip a.flip true, [a]⟩, ⟨[], .cap a, [a.flip, a]⟩,
        ⟨[], .crossing a.flip a false, []⟩] [a, a.flip] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have c := ((wordIsotopic_comm pcupa pX []).appendRight ptail).plain
  have L : PlainIsotopic [a.flip] [a.flip]
      [⟨[], .cup a, [a.flip]⟩, ⟨[a], .crossing a.flip a.flip true, []⟩, ⟨[], .cap a, [a.flip]⟩]
      [] := by
    have := (WordIsotopic.of_move (s := [a.flip]) (t := [a.flip])
      (Or.inl (Move.curl (Coupon := NoCoupon Unit) a.flip true))
      (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
      (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])).plain
    simp only [TangleEnd.flip_flip] at this
    exact this.symm.trans (by simpa [TangleEnd.flip_flip] using PlainIsotopic.uncurl a.flip true)
  have h₁ := ((PlainIsotopic.refl pX).append ((L.whisker [] [a]).cast (s' := [a.flip, a])
    (t' := [a.flip, a]) rfl rfl)).append
    (.refl (w := [⟨[], .crossing a.flip a false, []⟩]) (t := [a, a.flip])
      (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]))
  have h₂ := (WordIsotopic.of_move (s := [a, a.flip]) (t := [a, a.flip])
    (Or.inl (Move.crossingPair (Coupon := NoCoupon Unit) a a.flip true))
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]) rfl).plain
  have z := (wordIsotopic_cup_cap_left (Coupon := NoCoupon Unit) a [] [a.flip]).plain.symm
  simp only [sweep, park, finger, pairEnds, braidWord, passRight,
    List.map_cons, List.map_nil, Slice.whisker,
    List.nil_append, List.append_nil, List.cons_append, TangleEnd.flip_flip,
    Bool.not_true] at c h₁ h₂ z ⊢
  exact c.trans (h₁.trans (h₂.trans z))

end Canon.SlicedTangle.Marked
