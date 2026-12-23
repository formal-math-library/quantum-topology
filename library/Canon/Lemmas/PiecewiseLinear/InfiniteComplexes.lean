import Canon.Lemmas.PiecewiseLinear.RealSegment
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Group.Constructions

/-!
# Two infinite simplicial complexes

* `Geometry.SimplicialComplex.intLine`: the real line with the integers as vertices.
* `Geometry.SimplicialComplex.fan`: infinitely many edges of the plane with the common end `0`.
-/

namespace Geometry.SimplicialComplex

open Set

/-- A point of an edge `[k, k + 1]` between integers and of another one `[l, l + 1]` is a common
end of the two. -/
theorem mem_pair_of_mem_Icc_int {k l : ℤ} {x : ℝ} (hk : x ∈ Icc (k : ℝ) (k + 1))
    (hl : x ∈ Icc (l : ℝ) (l + 1)) (hkl : k < l) : x = (k : ℝ) + 1 ∧ x = (l : ℝ) := by
  have h : (k : ℝ) + 1 ≤ l := by exact_mod_cast hkl
  constructor <;> linarith [hk.2, hl.1]

/-- The real line with the integers as its vertices and the edges `[k, k + 1]`. -/
noncomputable def intLine : SimplicialComplex ℝ ℝ where
  faces := {s | s.Nonempty ∧ ∃ k : ℤ, s ⊆ {(k : ℝ), (k : ℝ) + 1}}
  isRelLowerSet_faces := fun _ hs =>
    ⟨hs.1, fun _ hts ht => ⟨ht, hs.2.imp fun _ h => hts.trans h⟩⟩
  indep := fun ⟨_, k, hk⟩ => affineIndependent_of_subset_pair (by simp) hk
  inter_subset_convexHull := by
    rintro s t ⟨-, k, hs⟩ ⟨-, l, ht⟩ x hx
    have hxk := convexHull_subset_Icc_of_subset_pair (by simp) hs hx.1
    have hxl := convexHull_subset_Icc_of_subset_pair (by simp) ht hx.2
    rcases lt_trichotomy k l with h | rfl | h
    · obtain ⟨h1, h2⟩ := mem_pair_of_mem_Icc_int hxk hxl h
      refine subset_convexHull ℝ _ ⟨?_, ?_⟩
      · refine mem_of_mem_convexHull_of_subset_pair (q := (k : ℝ)) ?_ ?_ hx.1
        · rw [h1]; simp
        · rwa [h1, Finset.pair_comm]
      · refine mem_of_mem_convexHull_of_subset_pair (q := (l : ℝ) + 1) ?_ ?_ hx.2
        · rw [h2]; simp
        · rwa [h2]
    · exact (AffineIndependent.convexHull_inter (R := ℝ)
        (affineIndependent_of_subset_pair (by simp) (Finset.Subset.refl _)) hs ht).ge hx
    · obtain ⟨h1, h2⟩ := mem_pair_of_mem_Icc_int hxl hxk h
      refine subset_convexHull ℝ _ ⟨?_, ?_⟩
      · refine mem_of_mem_convexHull_of_subset_pair (q := (k : ℝ) + 1) ?_ ?_ hx.1
        · rw [h2]; simp
        · rwa [h2]
      · refine mem_of_mem_convexHull_of_subset_pair (q := (l : ℝ)) ?_ ?_ hx.2
        · rw [h1]; simp
        · rwa [h1, Finset.pair_comm]

/-- The edge `[k, k + 1]` of the integer line. -/
theorem pair_mem_faces_intLine (k : ℤ) :
    ({(k : ℝ), (k : ℝ) + 1} : Finset ℝ) ∈ intLine.faces :=
  ⟨Finset.insert_nonempty _ _, k, Finset.Subset.refl _⟩

/-- The edge of the integer line from `k` spans the interval `[k, k + 1]`. -/
theorem convexHull_pair_intLine (k : ℤ) :
    convexHull ℝ (({(k : ℝ), (k : ℝ) + 1} : Finset ℝ) : Set ℝ) = Icc (k : ℝ) (k + 1) :=
  convexHull_coe_pair (by simp)

/-- The underlying space of the integer line is the whole line. -/
theorem space_intLine : intLine.space = univ :=
  eq_univ_of_forall fun x => mem_space_iff.2 ⟨_, pair_mem_faces_intLine ⌊x⌋,
    (convexHull_pair_intLine _).ge ⟨Int.floor_le x, (Int.lt_floor_add_one x).le⟩⟩

/-- The end `(1, n)` of the edge with number `n` of the fan. -/
def fanEnd (n : ℕ) : ℝ × ℝ := (1, n)

/-- The end of an edge of the fan is not `0`. -/
theorem fanEnd_ne_zero (n : ℕ) : fanEnd n ≠ 0 := fun h => by
  simpa [fanEnd] using congrArg Prod.fst h

/-- The points of the edge from `0` to `(1, n)` are the multiples `t • (1, n)` with
`0 ≤ t ≤ 1`. -/
theorem mem_convexHull_fanEdge {n : ℕ} {x : ℝ × ℝ} :
    x ∈ convexHull ℝ (({0, fanEnd n} : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) ↔
      ∃ t ∈ Icc (0 : ℝ) 1, x = t • fanEnd n := by
  rw [Finset.coe_pair, convexHull_pair, segment_eq_image]
  simp [eq_comm]

/-- Two edges of the fan meet only at `0`. -/
theorem eq_zero_of_mem_fanEdges {n m : ℕ} (h : n ≠ m) {x : ℝ × ℝ}
    (hn : x ∈ convexHull ℝ (({0, fanEnd n} : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)))
    (hm : x ∈ convexHull ℝ (({0, fanEnd m} : Finset (ℝ × ℝ)) : Set (ℝ × ℝ))) : x = 0 := by
  obtain ⟨t, -, rfl⟩ := mem_convexHull_fanEdge.1 hn
  obtain ⟨u, -, hu⟩ := mem_convexHull_fanEdge.1 hm
  have h1 : t = u := by simpa [fanEnd] using congrArg Prod.fst hu
  have h2 : t * n = u * m := by simpa [fanEnd] using congrArg Prod.snd hu
  subst h1
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · exact absurd (Nat.cast_injective (R := ℝ) (mul_left_cancel₀ ht h2)) h

/-- A point of a sub-edge of the edge `{0, p}` that is `0` has `0` among the vertices. -/
theorem zero_mem_of_zero_mem_convexHull {V : Type*} [AddCommGroup V] [Module ℝ V] [DecidableEq V]
    {p : V} (hp : p ≠ 0) {s : Finset V} (hs : s ⊆ {0, p})
    (h : (0 : V) ∈ convexHull ℝ (s : Set V)) : (0 : V) ∈ s := by
  by_contra h0
  have hsub : (s : Set V) ⊆ {p} := fun x hx => by
    have hx' := hs (Finset.mem_coe.1 hx)
    rw [Finset.mem_insert, Finset.mem_singleton] at hx'
    rcases hx' with rfl | rfl
    · exact absurd (Finset.mem_coe.1 hx) h0
    · rfl
  exact hp (convexHull_min hsub (convex_singleton p) h).symm

/-- A subset of a pair of distinct points is affinely independent. -/
theorem affineIndependent_of_subset_ne {V : Type*} [AddCommGroup V] [Module ℝ V] [DecidableEq V]
    {p q : V} (hpq : p ≠ q) {s : Finset V} (hs : s ⊆ {p, q}) :
    AffineIndependent ℝ ((↑) : s → V) := by
  refine (affineIndependent_of_ne ℝ hpq).range.mono fun x hx => ?_
  have hx' := hs (Finset.mem_coe.1 hx)
  rw [Finset.mem_insert, Finset.mem_singleton] at hx'
  rcases hx' with rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩

/-- The fan: the edges of the plane from `0` to `(1, n)`, one for each natural number `n`. -/
noncomputable def fan : SimplicialComplex ℝ (ℝ × ℝ) where
  faces := {s | s.Nonempty ∧ ∃ n : ℕ, s ⊆ {0, fanEnd n}}
  isRelLowerSet_faces := fun _ hs =>
    ⟨hs.1, fun _ hts ht => ⟨ht, hs.2.imp fun _ h => hts.trans h⟩⟩
  indep := fun ⟨_, n, hn⟩ => affineIndependent_of_subset_ne (fanEnd_ne_zero n).symm hn
  inter_subset_convexHull := by
    rintro s t ⟨-, n, hs⟩ ⟨-, m, ht⟩ x hx
    by_cases h : n = m
    · subst h
      exact (AffineIndependent.convexHull_inter (R := ℝ)
        (affineIndependent_of_subset_ne (fanEnd_ne_zero n).symm (Finset.Subset.refl _)) hs ht).ge hx
    · obtain rfl := eq_zero_of_mem_fanEdges h (convexHull_mono (Finset.coe_subset.2 hs) hx.1)
        (convexHull_mono (Finset.coe_subset.2 ht) hx.2)
      exact subset_convexHull ℝ _
        ⟨zero_mem_of_zero_mem_convexHull (fanEnd_ne_zero n) hs hx.1,
          zero_mem_of_zero_mem_convexHull (fanEnd_ne_zero m) ht hx.2⟩

/-- The edge with number `n` of the fan. -/
theorem pair_mem_faces_fan (n : ℕ) : ({0, fanEnd n} : Finset (ℝ × ℝ)) ∈ fan.faces :=
  ⟨Finset.insert_nonempty _ _, n, Finset.Subset.refl _⟩

end Geometry.SimplicialComplex
