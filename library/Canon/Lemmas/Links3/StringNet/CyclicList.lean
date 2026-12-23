import Mathlib.Data.List.Rotate
import Mathlib.Data.List.Sort
import Mathlib.Data.List.Triplewise
import Mathlib.Order.Circular

/-!
# Lists in cyclic order

A list of places on a circle is in cyclic order if any three of them are.  The order may begin
anywhere, and apart from this it is determined by the places.
-/

namespace Published3.CyclicList

variable {α ι : Type*} [CircularOrder α] {f : ι → α} {l l' : List ι}

/-- The first place may be moved to the end. -/
theorem triplewise_rotate_one (h : (l.map f).Triplewise sbtw) :
    ((l.rotate 1).map f).Triplewise sbtw := by
  cases l with
  | nil => simp
  | cons a l =>
    rw [List.map_cons, List.triplewise_cons] at h
    simp only [List.rotate_cons_succ, List.rotate_zero, List.map_append, List.map_cons,
      List.map_nil, List.triplewise_append]
    exact ⟨h.2, List.triplewise_singleton _ _, by simp, by
      simpa using h.1.imp fun h1 => h1.cyclic_left⟩

/-- The order may begin anywhere. -/
theorem triplewise_of_isRotated (h : (l.map f).Triplewise sbtw) (hl : l ~r l') :
    (l'.map f).Triplewise sbtw := by
  obtain ⟨n, rfl⟩ := hl
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [← List.rotate_rotate]
    exact triplewise_rotate_one ih

/-- Two cyclic orders of the same places differ in the beginning only. -/
theorem isRotated_of_triplewise (hl : l.Nodup) (hl' : l'.Nodup) (hm : ∀ a, a ∈ l ↔ a ∈ l')
    (h : (l.map f).Triplewise sbtw) (h' : (l'.map f).Triplewise sbtw) : l ~r l' := by
  have hp : l.Perm l' := (List.perm_ext_iff_of_nodup hl hl').2 hm
  cases l with
  | nil =>
    rw [List.nil_perm.1 hp]
  | cons a m =>
    obtain ⟨s, t, rfl⟩ := List.append_of_mem ((hm a).1 List.mem_cons_self)
    have h1 : s ++ a :: t ~r a :: (t ++ s) := ⟨s.length, by simp⟩
    have h2 := triplewise_of_isRotated h' h1
    rw [List.map_cons, List.triplewise_cons] at h h2
    have h3 : m = t ++ s := by
      refine List.Perm.eq_of_pairwise (le := fun x y => sbtw (f a) (f x) (f y))
        (fun x y _ _ h4 h5 => absurd h5.cyclic_left h4.not_sbtw) (List.pairwise_map.1 h.1)
        (List.pairwise_map.1 h2.1) (hp.trans h1.perm).cons_inv
    rw [h3]
    exact h1.symm

end Published3.CyclicList
