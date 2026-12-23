import Canon.Other.Proofs.Lemmas.Knot.Tangle.Turnable

/-!
# Carrying an elementary tangle round nested minima

Above nested minima an elementary tangle on the right half of the line is isotopic to the same
tangle rotated by half a turn on the left half: a crossing stays a crossing with the same flag, a
minimum becomes a maximum and a maximum a minimum.

## Main results

* `Canon.SlicedTangle.wordIsotopic_cupsWord_crossing`
* `Canon.SlicedTangle.wordIsotopic_cupsWord_cup`
* `Canon.SlicedTangle.wordIsotopic_cupsWord_cap`
-/

namespace Canon

universe u v

namespace SlicedTangle

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- A slide of a generator round nested minima may be made between further strands. -/
theorem wordIsotopic_cupsWord_slide {g g' : Generator κ Coupon}
    (hs : g'.src = dualEnds g.tgt) (ht : g'.tgt = dualEnds g.src)
    (h : WordIsotopic [] (dualEnds g.src ++ g.tgt)
      (cupsWord (dualEnds g.tgt) ++ [⟨[], g', g.tgt⟩])
      (cupsWord (dualEnds g.src) ++ [⟨dualEnds g.src, g, []⟩]))
    (l r : List (TangleEnd κ)) :
    WordIsotopic [] (dualEnds (l ++ (g.src ++ r)) ++ (l ++ (g.tgt ++ r)))
      (cupsWord (dualEnds (l ++ (g.tgt ++ r))) ++
        [⟨dualEnds r, g', dualEnds l ++ (l ++ (g.tgt ++ r))⟩])
      (cupsWord (dualEnds (l ++ (g.src ++ r))) ++
        [⟨dualEnds (l ++ (g.src ++ r)) ++ l, g, r⟩]) := by
  have hg : IsPath (dualEnds g.tgt) [(⟨[], g', []⟩ : Slice κ Coupon)] (dualEnds g.src) := by
    simp [IsPath, Slice.src, Slice.tgt, hs, ht]
  have hg₀ : IsPath g.src [(⟨[], g, []⟩ : Slice κ Coupon)] g.tgt := by
    simp [IsPath, Slice.src, Slice.tgt]
  have hl : IsPath (Coupon := Coupon) [] (cupsWord (dualEnds l)) (dualEnds l ++ l) := by
    simpa using isPath_cupsWord (Coupon := Coupon) (dualEnds l)
  have hr : IsPath (Coupon := Coupon) [] (cupsWord (dualEnds r)) (dualEnds r ++ r) := by
    simpa using isPath_cupsWord (Coupon := Coupon) (dualEnds r)
  have hm : IsPath (Coupon := Coupon) (dualEnds r ++ r)
      ((cupsWord (dualEnds g.tgt)).map (Slice.whisker · (dualEnds r) r))
      (dualEnds r ++ (dualEnds g.tgt ++ (g.tgt ++ r))) := by
    simpa using (isPath_cupsWord (Coupon := Coupon) (dualEnds g.tgt)).whisker (dualEnds r) r
  have hm₀ : IsPath (Coupon := Coupon) (dualEnds r ++ r)
      ((cupsWord (dualEnds g.src)).map (Slice.whisker · (dualEnds r) r))
      (dualEnds r ++ (dualEnds g.src ++ (g.src ++ r))) := by
    simpa using (isPath_cupsWord (Coupon := Coupon) (dualEnds g.src)).whisker (dualEnds r) r
  have hlast : IsPath (Coupon := Coupon) (dualEnds r ++ (dualEnds g.src ++ (g.tgt ++ r)))
      ((cupsWord (dualEnds l)).map (Slice.whisker · (dualEnds r ++ dualEnds g.src) (g.tgt ++ r)))
      (dualEnds (l ++ (g.src ++ r)) ++ (l ++ (g.tgt ++ r))) := by
    simpa using hl.whisker (dualEnds r ++ dualEnds g.src) (g.tgt ++ r)
  -- the rotated generator passes below the inner minima
  have A := (((wordIsotopic_comm hg hl []).symm.whisker (dualEnds r) (g.tgt ++ r)).cast
    (s' := dualEnds r ++ (dualEnds g.tgt ++ (g.tgt ++ r)))
    (t' := dualEnds (l ++ (g.src ++ r)) ++ (l ++ (g.tgt ++ r))) (by simp) (by simp)).appendLeft
    (hr.append hm)
  have B := (((h.whisker (dualEnds r) r).cast (s' := dualEnds r ++ r)
    (t' := dualEnds r ++ (dualEnds g.src ++ (g.tgt ++ r))) (by simp)
    (by simp)).appendLeft hr).appendRight hlast
  -- and the generator itself rises above them again
  have C := (((wordIsotopic_comm hl hg₀ []).symm.whisker (dualEnds r ++ dualEnds g.src) r).cast
    (s' := dualEnds r ++ (dualEnds g.src ++ (g.src ++ r)))
    (t' := dualEnds (l ++ (g.src ++ r)) ++ (l ++ (g.tgt ++ r))) (by simp) (by simp)).appendLeft
    (hr.append hm₀)
  simp only [List.map_cons, List.map_nil, List.map_append, List.map_map, Function.comp_def,
    Slice.whisker, List.append_nil, List.nil_append, List.append_assoc] at A B C
  simp only [dualEnds_append, cupsWord_append, dualEnds_dualEnds, List.map_append, List.map_map,
    Function.comp_def, Slice.whisker, List.append_assoc]
  exact (A.trans (B.trans C)).cast rfl (by simp)

open Generator in
/-- A crossing carried round nested minima. -/
theorem wordIsotopic_cupsWord_crossing (a b : TangleEnd κ) (o : Bool) (l r : List (TangleEnd κ)) :
    WordIsotopic (Coupon := Coupon) []
      (dualEnds (l ++ ([a, b] ++ r)) ++ (l ++ ([b, a] ++ r)))
      (cupsWord (dualEnds (l ++ ([b, a] ++ r))) ++
        [⟨dualEnds r, crossing a.flip b.flip o, dualEnds l ++ (l ++ ([b, a] ++ r))⟩])
      (cupsWord (dualEnds (l ++ ([a, b] ++ r))) ++
        [⟨dualEnds (l ++ ([a, b] ++ r)) ++ l, crossing a b o, r⟩]) := by
  refine wordIsotopic_cupsWord_slide (g := crossing a b o) (g' := crossing a.flip b.flip o)
    (by simp [Generator.src, Generator.tgt]) (by simp [Generator.src, Generator.tgt]) ?_ l r
  -- on both sides one minimum is slid over to the other crossing
  have h₁ := ((wordIsotopic_cup_crossing (Coupon := Coupon) a.flip b.flip o).whisker []
    [a]).appendLeft (u := []) (v := [⟨[], cup a.flip, []⟩])
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
  have h₂ := ((wordIsotopic_cup_crossing (Coupon := Coupon) b a.flip !o).whisker [b.flip]
    []).appendLeft (u := []) (v := [⟨[], cup b.flip, []⟩])
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
  have h₃ := (wordIsotopic_comm (Coupon := Coupon) (s := []) (t := [b.flip, b])
    (w := [⟨[], cup b.flip, []⟩]) (s' := []) (t' := [a.flip, a]) (v := [⟨[], cup a.flip, []⟩])
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]) []).symm.appendRight
    (u := [b.flip, a.flip, b, a]) (v := [⟨[b.flip], crossing b a.flip !o, [a]⟩])
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
  simp only [List.map_cons, List.map_nil, Slice.whisker, List.append_nil, List.nil_append,
    List.cons_append, TangleEnd.flip_flip, Bool.not_not] at h₁ h₂ h₃
  simp only [Generator.src, Generator.tgt, cupsWord, dualEnds_cons, dualEnds_nil, List.map_cons,
    List.map_nil, Slice.whisker, List.nil_append, List.cons_append, TangleEnd.flip_flip]
  exact h₁.trans (h₃.trans h₂)

open Generator in
/-- A minimum carried round nested minima becomes a maximum. -/
theorem wordIsotopic_cupsWord_cup (a : TangleEnd κ) (l r : List (TangleEnd κ)) :
    WordIsotopic (Coupon := Coupon) []
      (dualEnds (l ++ ([] ++ r)) ++ (l ++ ([a, a.flip] ++ r)))
      (cupsWord (dualEnds (l ++ ([a, a.flip] ++ r))) ++
        [⟨dualEnds r, cap a, dualEnds l ++ (l ++ ([a, a.flip] ++ r))⟩])
      (cupsWord (dualEnds (l ++ ([] ++ r))) ++ [⟨dualEnds (l ++ ([] ++ r)) ++ l, cup a, r⟩]) := by
  refine wordIsotopic_cupsWord_slide (g := cup a) (g' := cap a)
    (by simp [Generator.src, Generator.tgt]) (by simp [Generator.src, Generator.tgt]) ?_ l r
  have h := (wordIsotopic_cup_cap_left (Coupon := Coupon) a [] [a.flip]).appendLeft (u := [])
    (v := [⟨[], cup a, []⟩])
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
  simp only [List.nil_append, List.cons_append] at h
  simp only [Generator.src, Generator.tgt, cupsWord, dualEnds_cons, dualEnds_nil, List.map_cons,
    List.map_nil, Slice.whisker, List.nil_append, List.cons_append, TangleEnd.flip_flip]
  exact h

open Generator in
/-- A maximum carried round nested minima becomes a minimum. -/
theorem wordIsotopic_cupsWord_cap (a : TangleEnd κ) (l r : List (TangleEnd κ)) :
    WordIsotopic (Coupon := Coupon) []
      (dualEnds (l ++ ([a, a.flip] ++ r)) ++ (l ++ ([] ++ r)))
      (cupsWord (dualEnds (l ++ ([] ++ r))) ++
        [⟨dualEnds r, cup a, dualEnds l ++ (l ++ ([] ++ r))⟩])
      (cupsWord (dualEnds (l ++ ([a, a.flip] ++ r))) ++
        [⟨dualEnds (l ++ ([a, a.flip] ++ r)) ++ l, cap a, r⟩]) := by
  refine wordIsotopic_cupsWord_slide (g := cap a) (g' := cup a)
    (by simp [Generator.src, Generator.tgt]) (by simp [Generator.src, Generator.tgt]) ?_ l r
  have h := (wordIsotopic_cup_cap_right (Coupon := Coupon) a.flip [a] []).appendLeft (u := [])
    (v := [⟨[], cup a, []⟩])
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
  simp only [List.nil_append, List.cons_append, TangleEnd.flip_flip] at h
  simp only [Generator.src, Generator.tgt, cupsWord, dualEnds_cons, dualEnds_nil, List.map_cons,
    List.map_nil, Slice.whisker, List.nil_append, List.cons_append, TangleEnd.flip_flip]
  exact h.symm

end SlicedTangle

end Canon
