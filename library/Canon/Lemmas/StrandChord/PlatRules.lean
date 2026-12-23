/-
The rules of the closing map of a plat.
-/
import Canon.Lemmas.StrandChord.PlatBase
import Canon.Lemmas.StrandChord.ClosuresCap
import Canon.Lemmas.StrandChord.ClosuresIsolated

/-!
# The rules of the closing map of a plat

The `2 * n` strands of a plat, named by their top places, are closed to the closed curves of
the plat: the strands that end at even places are turned upside down, and the strands of each
closed curve are joined in the order `Plat.order τ f i`.  On each closed curve a strand that
ends at the even place of a pair is followed by the strand that ends at the odd place, the two
being joined by a cap, and a strand that starts at the odd place of a pair is followed,
cyclically, by the strand that starts at the even place, the two being joined by a cup.  So the
rules for caps and cups of the closure to several circles apply: every linear map that factors
through the closure has a cap on the two strands at each top pair and a cup on the two strands
from each bottom pair, and in the space of unframed chord diagrams the chord of a cap on top and
the chord of a cup at the bottom are killed.

The turning `r` enters with the two facts used: it turns the strands that end at even places
and no others.

* `StrandChord.Plat.IsBase.isRotated_order_cap`, `StrandChord.Plat.IsBase.isRotated_order_cup`:
  the two strands of a cap, of a cup, follow each other on their closed curve.
* `StrandChord.Plat.IsBase.hasCap_comp_closures`, `StrandChord.Plat.IsBase.hasCup_comp_closures`.
* `StrandChord.Plat.IsBase.toReduced_closures_chord_mul`,
  `StrandChord.Plat.IsBase.toReduced_closures_mul_chord`: the chords of caps and cups.
-/

namespace List

variable {α : Type*}

/-- A list in which `u` is followed, cyclically, by a different element `y` reads `u, y, …`
from the place of `u`. -/
theorem exists_isRotated_of_getElem {l : List α} {q : ℕ} (hq : q < l.length) {u y : α}
    (huy : u ≠ y) (hu : l[q] = u)
    (hy : l[(q + 1) % l.length]'(Nat.mod_lt _ (by omega)) = y) : ∃ l', l ~r u :: y :: l' := by
  have hlen : 2 ≤ l.length := by
    by_contra h
    have h1 : l.length = 1 := by omega
    have hq0 : q = 0 := by omega
    subst hq0
    apply huy
    rw [← hu, ← hy]
    congr 1
    rw [h1]
  have hu' : l[q]? = some u := by rw [List.getElem?_eq_getElem hq, hu]
  have hy' : l[(q + 1) % l.length]? = some y := by
    rw [List.getElem?_eq_getElem (Nat.mod_lt _ (by omega)), hy]
  obtain ⟨a, b, t, hrot⟩ : ∃ a b t, l.rotate q = a :: b :: t := by
    have hl : 2 ≤ (l.rotate q).length := by rw [List.length_rotate]; exact hlen
    match l.rotate q, hl with
    | a :: b :: t, _ => exact ⟨a, b, t, rfl⟩
  have h0 : (l.rotate q)[0]? = some u := by
    rw [List.getElem?_rotate (by omega), Nat.zero_add, Nat.mod_eq_of_lt hq, hu']
  have h1 : (l.rotate q)[1]? = some y := by
    rw [List.getElem?_rotate (by omega), Nat.add_comm, hy']
  rw [hrot] at h0 h1
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at h0 h1
  exact ⟨t, q, by rw [hrot, h0, h1]⟩

end List

namespace StrandChord

namespace Plat

open ChordAlgebra Diagram ChordDiagram

variable {n k : ℕ} {τ : Equiv.Perm (Fin (2 * n))} {f : Fin k → Fin n}

namespace IsBase

variable (hf : IsBase τ f)

include hf

/-- The list of the closed curve through a cap reads, from the strand that ends at the even
place of the pair: this strand, then the strand that ends at the odd place. -/
theorem isRotated_order_cap (k₀ : Fin n) :
    ∃ l, order τ f (hf.comp (even k₀)) ~r even k₀ :: odd k₀ :: l := by
  obtain ⟨i, q, hq, h0, h1⟩ := hf.exists_cap k₀
  have hi : hf.comp (even k₀) = i := (hf.mem_order_iff _ i).mp (h0 ▸ List.getElem_mem _)
  rw [hi]
  refine List.exists_isRotated_of_getElem (q := q) (by omega) (even_ne_odd k₀ k₀) h0 ?_
  have e : (q + 1) % (order τ f i).length = q + 1 := Nat.mod_eq_of_lt hq
  simp only [e]
  exact h1

/-- The list of the closed curve through a cup reads, from the strand that starts at the odd
place of the pair: this strand, then the strand that starts at the even place. -/
theorem isRotated_order_cup (k₀ : Fin n) :
    ∃ l, order τ f (hf.comp (τ (odd k₀))) ~r τ (odd k₀) :: τ (even k₀) :: l := by
  obtain ⟨i, q, hq, h0, h1⟩ := hf.exists_cup k₀
  have hi : hf.comp (τ (odd k₀)) = i := (hf.mem_order_iff _ i).mp (h0 ▸ List.getElem_mem _)
  rw [hi]
  exact List.exists_isRotated_of_getElem hq
    (fun h => even_ne_odd k₀ k₀ (τ.injective h).symm) h0 h1

variable (R : Type*) [CommRing R] {V : Type*} [AddCommGroup V] [Module R V]
  (r : Fin (2 * n) → Bool) (hre : ∀ j, r (even j) = true) (hro : ∀ j, r (odd j) = false)

include hre hro

/-- Turn the strands that end at even places and close the strands along the closed curves of
the plat: every linear map that factors through this closure has a cap on the two strands that
end at the places of a pair. -/
theorem hasCap_comp_closures (L : Space R k →ₗ[R] V) (k₀ : Fin n) :
    HasCap R (L ∘ₗ closures R hf.comp (order τ f) ∘ₗ glue R (fun a => (a, 0)) r)
      (odd k₀) (even k₀) := by
  obtain ⟨l, hl⟩ := hf.isRotated_order_cap k₀
  exact hasCap_comp_closures_comp_glue R hf.mem_order_iff hf.nodup_order r (hre k₀) (hro k₀)
    hl L

/-- Turn the strands that end at even places and close the strands along the closed curves of
the plat: every linear map that factors through this closure has a cup on the two strands that
start at the places of a pair. -/
theorem hasCup_comp_closures (L : Space R k →ₗ[R] V) (k₀ : Fin n) :
    HasCup R (L ∘ₗ closures R hf.comp (order τ f) ∘ₗ glue R (fun a => (a, 0)) r)
      (τ (odd k₀)) (τ (even k₀)) := by
  obtain ⟨l, hl⟩ := hf.isRotated_order_cup k₀
  refine hasCup_comp_closures_comp_glue R hf.mem_order_iff hf.nodup_order r ?_ ?_ hl L
  · rw [← odd_slot_apply_odd hf.parity k₀]
    exact hro _
  · rw [← even_slot_apply_even hf.parity k₀]
    exact hre _

/-- The closure of a plat kills, in the space of unframed chord diagrams, the products whose
upper factor is the chord between the two strands of a cap. -/
theorem toReduced_closures_chord_mul (k₀ : Fin n) (X : ChordAlgebra R (Fin (2 * n))) :
    Space.toReduced R k (closures R hf.comp (order τ f) (glue R (fun a => (a, 0)) r
      (of R (Fin (2 * n)) (chord (even k₀) (odd k₀)) * X))) = 0 := by
  obtain ⟨l, hl⟩ := hf.isRotated_order_cap k₀
  exact toReduced_closures_glue_chord_mul R hf.mem_order_iff hf.nodup_order r
    (even_ne_odd k₀ k₀) (hre k₀) (hro k₀) hl X

/-- The closure of a plat kills, in the space of unframed chord diagrams, the products whose
lower factor is the chord between the two strands of a cup. -/
theorem toReduced_closures_mul_chord (k₀ : Fin n) (X : ChordAlgebra R (Fin (2 * n))) :
    Space.toReduced R k (closures R hf.comp (order τ f) (glue R (fun a => (a, 0)) r
      (X * of R (Fin (2 * n)) (chord (τ (even k₀)) (τ (odd k₀)))))) = 0 := by
  obtain ⟨l, hl⟩ := hf.isRotated_order_cup k₀
  have hne : τ (odd k₀) ≠ τ (even k₀) := fun h => even_ne_odd k₀ k₀ (τ.injective h).symm
  rw [← chord_comm hne]
  refine toReduced_closures_glue_mul_chord R hf.mem_order_iff hf.nodup_order r hne ?_ ?_ hl X
  · rw [← odd_slot_apply_odd hf.parity k₀]
    exact hro _
  · rw [← even_slot_apply_even hf.parity k₀]
    exact hre _

end IsBase

end Plat

end StrandChord
