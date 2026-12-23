/-
Small labelled surfaces that triangulate smooth surfaces.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.TabledComplex
import Canon.Lemmas.Supplements.RTDefect.Realisable

/-!
# Double cones given by tables

Whether a labelled surface with few vertices is a double cone on a circle is read off from finite
tables of its simplices and signs.

## Main results

* `Supplements.IsRealisable.mapLabel`: other labels.
* `Supplements.isRealisable_of_table`: double cones given by tables.
-/

open Finset DefectTQFT DefectTQFT.StratifiedComplex DefectTQFT.RTDefect FurtherNotions.RTDefect

universe u v

namespace Supplements

variable {L : Fin 4 → Type u} {L' : Fin 4 → Type v} {K : StratifiedComplex L 1}

/-- The labels do not matter. -/
theorem IsRealisable.mapLabel (h : IsRealisable K) (f : ∀ i, L i → L' i) :
    IsRealisable (K.mapLabel f) :=
  h.congr (faces_mapLabel f K) fun _ _ _ => rfl

/-- A double cone whose simplices and signs are given by tables. -/
theorem isRealisable_of_table {g : Finset ℕ → ℤˣ} (hg : HasSigns K g) {V : Finset ℕ}
    (hV : LiesIn K V) (a b : ℕ) (u : ℕ → ℕ) {m : ℕ} (hm : 2 ≤ m)
    (h : (a :: b :: (List.range (m + 1)).map u).Nodup ∧
      (∀ i ≤ m, ∀ x ∈ [a, b], [x, u i, u ((i + 1) % (m + 1))].Nodup ∧
        (K.label {x, u i, u ((i + 1) % (m + 1))}).isSome ∧
        g {x, u i, u ((i + 1) % (m + 1))} * shuffleSign {x} {u i} *
          shuffleSign {x, u i} {u ((i + 1) % (m + 1))} = if x = a then 1 else -1) ∧
      ∀ s ∈ V.powerset, (K.label s).isSome →
        ∃ i ≤ m, ∃ x ∈ [a, b], s ⊆ {x, u i, u ((i + 1) % (m + 1))}) : IsRealisable K := by
  obtain ⟨hn, ht, hs⟩ := h
  have key {i x : ℕ} (hi : i ≤ m) (hx : x ∈ [a, b]) :
      IsTri K (if x = a then 1 else -1) x (u i) (u ((i + 1) % (m + 1))) := by
    obtain ⟨h₁, h₂, h₃⟩ := ht i hi x hx
    have hT : IsTri K _ x (u i) (u ((i + 1) % (m + 1))) := ⟨h₁, h₂, rfl⟩
    rwa [hg _ hT.isTop, h₃] at hT
  refine isRealisable_of_doubleCone hm hn (fun i hi => ⟨?_, ?_⟩) fun s hs' =>
    hs s (mem_powerset.2 (hV s hs')) hs'
  · simpa using key hi (List.mem_cons_self)
  · have hab : b ≠ a := fun e => (List.nodup_cons.1 hn).1 (e ▸ List.mem_cons_self)
    simpa [hab] using key hi (List.mem_cons_of_mem _ List.mem_cons_self)

end Supplements
