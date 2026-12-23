/-
The listed sides of a rim on and off one circle.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.GraftWord

/-!
# One circle among the paths of a rim

The sides along the disc of one circle are its first side and the listed sides of its path; the
other listed sides and those they lead to are off it.

## Main results

* `IsSubdividedRim.nodup_circles`: each disc has one circle.
* `IsSubdividedRim.side_iff`, `IsSubdividedRim.next_mem_side`, `IsSubdividedRim.off_side`:
  **the three lists.**
-/

universe v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory StringNet

namespace IsSubdividedRim

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {Rm κ : Type t}
  {S : BandShape C Rm κ} {pair : Rm → Rm} {b₀ : Rm} {T : TreeShape}
  {arcs segs : List (List Rm)} {cs : List κ}
  (h : IsSubdividedRim S pair b₀ T arcs cs segs)

include h

/-- The paths occur once. -/
theorem nodup_paths : (rimPaths S arcs cs).Nodup :=
  ((List.nodup_append.1 (h.segWord.perm.nodup_iff.1 h.nodup_segs)).1 :)

/-- **Each disc has one circle.** -/
theorem nodup_circles : (cs.map fun c => (S.side c).reverse).Nodup :=
  (List.nodup_append.1 h.nodup_paths).2.1

/-- Each disc is listed once. -/
theorem nodup_discs : cs.Nodup := h.nodup_circles.of_map _

variable {PU PT : List (List Rm)} {i : κ} {a : Rm}

omit h in
/-- **The sides along the disc.** -/
theorem side_iff (ha : (S.side i).reverse.head? = some a) (b : Rm) :
    b ∈ S.side i ↔ b = a ∨ b ∈ (S.side i).reverse.tail.reverse := by
  obtain ⟨t, ht⟩ : ∃ t, (S.side i).reverse = a :: t := ⟨_, List.eq_cons_of_mem_head? ha⟩
  rw [← List.mem_reverse, ht, List.mem_cons, List.mem_reverse, List.tail_cons]

/-- The listed sides of the circle lead to sides of the circle. -/
theorem next_mem_side {b : Rm} (hb : b ∈ (S.side i).reverse.tail.reverse) :
    S.next b ∈ S.side i := by
  obtain ⟨u, x, v, e⟩ := exists_eq_append_of_mem_tail (List.mem_reverse.1 hb)
  have hA : (S.side i).reverse ∈ rimPaths S arcs cs :=
    List.mem_append_right _ (List.mem_map.2 ⟨i, h.covered i, rfl⟩)
  rw [h.next_eq (h.mem_segs.1 _ hA) e]
  exact List.mem_reverse.1 (e ▸ by simp)

/-- **The other listed sides are off the disc**, with the sides they lead to. -/
theorem off_side (hPs : (PU ++ (S.side i).reverse :: PT).Perm (rimPaths S arcs cs)) {b : Rm}
    (hb : b ∈ (PU.map fun A => A.tail.reverse).flatten ++
      (PT.map fun A => A.tail.reverse).flatten) :
    b ∉ S.side i ∧ S.next b ∉ S.side i := by
  rw [← List.flatten_append, ← List.map_append, List.mem_flatten] at hb
  obtain ⟨_, hB, hb⟩ := hb
  obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hB
  have hA' : A ∈ rimPaths S arcs cs := hPs.mem_iff.1 (by
    simp only [List.mem_append, List.mem_cons] at hA ⊢
    tauto)
  have hne : A ≠ (S.side i).reverse := fun e => by
    have hn := hPs.nodup_iff.2 h.nodup_paths
    rw [List.nodup_middle, List.nodup_cons] at hn
    exact hn.1 (e ▸ hA)
  have hc : (S.side i).reverse ∈ rimPaths S arcs cs := hPs.mem_iff.1 (by simp)
  obtain ⟨u, x, v, e⟩ := exists_eq_append_of_mem_tail (List.mem_reverse.1 hb)
  rw [h.next_eq (h.mem_segs.1 _ hA') e]
  exact ⟨fun hs => hne (h.eq_of_mem hA' hc (x := b) (by simp [e]) (List.mem_reverse.2 hs)),
    fun hs => hne (h.eq_of_mem hA' hc (x := x) (by simp [e]) (List.mem_reverse.2 hs))⟩

end IsSubdividedRim

end ShortProofs.TuraevViroExtended
