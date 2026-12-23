/-
The boundary of a face of the cube in the lifted cells of the three-torus.
-/
import Canon.Lemmas.Triangulation.TorusKuhnCells
import Mathlib.Logic.Equiv.List
import Mathlib.Tactic.NormNum

/-!
# The boundary of a face of the cube

The statements are checked cell by cell.

## Main results

* `TorusKuhn.LiftedCell.coeff_boundary_coarseChain`: the boundary of a face of the cube.
-/

namespace TorusKuhn.LiftedCell

/-- The terms whose keys have a code congruent to `r` modulo `61`, by their codes. -/
def bucket (r : ℕ) (l : List ((List ℕ × ℕ) × ℤ)) : List (ℕ × ℤ) :=
  (l.map fun t => (Encodable.encode t.1, t.2)).filter fun t => t.1 % 61 = r

/-- A coefficient is that of the bucket of its key. -/
theorem coeff_bucket (l : List ((List ℕ × ℕ) × ℤ)) (k : List ℕ × ℕ) :
    coeff (bucket (Encodable.encode k % 61) l) (Encodable.encode k) = coeff l k := by
  unfold coeff bucket
  rw [List.filter_filter, List.filter_map, List.map_map]
  congr 2
  refine List.filter_congr fun t _ => ?_
  by_cases h : t.1 = k
  · simp [h]
  · simp [h, Encodable.encode_inj]

/-- A key lies in its bucket. -/
theorem mem_map_bucket {l : List ((List ℕ × ℕ) × ℤ)} {k : List ℕ × ℕ}
    (hk : k ∈ l.map Prod.fst) :
    Encodable.encode k ∈ (bucket (Encodable.encode k % 61) l).map Prod.fst := by
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hk
  exact List.mem_map.2 ⟨(Encodable.encode t.1, t.2),
    List.mem_filter.2 ⟨List.mem_map_of_mem ht, by simp⟩, rfl⟩

set_option maxRecDepth 100000 in
/-- The coefficients of the boundary of a face of the cube, bucket by bucket. -/
theorem coeff_bucket_boundary_coarseChain : ∀ n < 3, ∀ F ∈ faceSets (n + 1), ∀ r < 61,
    ∀ k ∈ (bucket r (boundary (coarseChain F)) ++ bucket r (coarseBoundary F)).map Prod.fst,
      coeff (bucket r (boundary (coarseChain F))) k = coeff (bucket r (coarseBoundary F)) k := by
  decide +kernel

/-- **The boundary of a face of the cube** is the alternating sum of the differences of its
opposite faces, the far one translated. -/
theorem coeff_boundary_coarseChain (n : ℕ) (hn : n < 3) (F : ℕ) (hF : F ∈ faceSets (n + 1))
    (k : List ℕ × ℕ) (hk : k ∈ (boundary (coarseChain F) ++ coarseBoundary F).map Prod.fst) :
    coeff (boundary (coarseChain F)) k = coeff (coarseBoundary F) k := by
  rw [List.map_append, List.mem_append] at hk
  have h := coeff_bucket_boundary_coarseChain n hn F hF (Encodable.encode k % 61)
    (Nat.mod_lt _ (by norm_num)) (Encodable.encode k) (by
      rw [List.map_append, List.mem_append]
      exact hk.imp mem_map_bucket mem_map_bucket)
  rwa [coeff_bucket, coeff_bucket] at h

end TorusKuhn.LiftedCell
