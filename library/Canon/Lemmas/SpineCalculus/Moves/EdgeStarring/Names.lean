/-
The names of the vertices while an edge is starred.
-/
import Canon.Lemmas.SpineCalculus.Moves.EdgeStar.Weights
import Canon.Lemmas.SpineCalculus.Moves.EdgeStarring.Cells

/-!
# Names for starring an edge

The ends of the edge of a flag are named `0` and `1`, the new vertex `2` and the vertices around
the edge `3`, `4` and so on. Starring sends a point with given weights after the moves to the
point whose weights have the weight at the new vertex shared out over the ends in the proportion
of the point at which the edge is starred.

## Main definitions

* `SpineCalculus.EdgeStarring.ringName`: the named vertices.
* `SpineCalculus.EdgeStarring.endFaces`: all names but one end.
* `SpineCalculus.EdgeStarring.starWeight`: weights after starring, read in the old triangulation.

## Main results

* `SpineCalculus.EdgeStarring.ringName_injective`: different names name different vertices.
* `SpineCalculus.EdgeStarring.eq_of_starWeight_eq`: starred weights tell the weights apart.
-/

open TuraevViro Equiv SpineCalculus.EdgeStar

noncomputable section

namespace SpineCalculus.EdgeStarring

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} (hT : T.IsQuasiRegular)
  (φ₀ : T.Tet × Perm (Fin 4)) (m : M)

/-- The vertices with the numbers `0`, `1` (the ends), `2` (the new vertex), `3`, `4`, and so on
(around the edge). -/
def numberedVertex : ℕ → M
  | 0 => cornerPoint hT φ₀.1 (φ₀.2 0)
  | 1 => cornerPoint hT φ₀.1 (φ₀.2 1)
  | 2 => m
  | k + 3 => ringVertex hT φ₀ k

/-- The named vertices. -/
def ringName (i : Fin (ringLength φ₀ + 3)) : M :=
  numberedVertex hT φ₀ m i

/-- All names but the first end, and all but the second. -/
def endFaces (n : ℕ) : Finset (Finset (Fin (n + 3))) :=
  {Finset.univ.erase (vert n 0), Finset.univ.erase (vert n 1)}

open Classical in
/-- The weights in the triangulation before of the point that starring at a point with the weights
`y 0` and `y 1` at the ends gives the weights `u`. -/
def starWeight (y : stdSimplex ℝ (Fin 4)) (u : M → ℝ) (c : M) : ℝ :=
  (if c = m then 0 else u c) + u m *
    ((if c = cornerPoint hT φ₀.1 (φ₀.2 0) then y.1 0 else 0) +
      if c = cornerPoint hT φ₀.1 (φ₀.2 1) then y.1 1 else 0)

/-- The name with a given number names the vertex with that number. -/
theorem ringName_vert {i : ℕ} (h : i ≤ ringLength φ₀ + 2) :
    ringName hT φ₀ m (vert (ringLength φ₀) i) = numberedVertex hT φ₀ m i := by
  rw [ringName, val_vert h]

/-- The vertices of a set of names are those with its numbers. -/
theorem image_ringName (c : Finset (Fin (ringLength φ₀ + 3))) :
    ringName hT φ₀ m '' ↑c = numberedVertex hT φ₀ m '' ↑(toNat c) := by
  rw [toNat, Finset.coe_map, Set.image_image]
  rfl

variable {hT φ₀ m}

/-- Different names name different vertices, if the new vertex is no old one and the vertices
around the edge are different. -/
theorem ringName_injective (hm : ∀ t a, cornerPoint hT t a ≠ m)
    (hinj : Set.InjOn (ringVertex hT φ₀) (Set.Iio (ringLength φ₀))) :
    Function.Injective (ringName hT φ₀ m) := by
  have key : ∀ i j : ℕ, i < ringLength φ₀ + 3 → j < ringLength φ₀ + 3 → i < j →
      numberedVertex hT φ₀ m i ≠ numberedVertex hT φ₀ m j := by
    intro i j _ hj hij
    rcases j with _ | _ | _ | j
    · omega
    · obtain rfl : i = 0 := by omega
      exact (cornerPoint_injective hT _).ne (φ₀.2.injective.ne (by decide))
    · rcases i with _ | _ | i
      exacts [hm _ _, hm _ _, absurd hij (by omega)]
    · rcases i with _ | _ | _ | i
      · exact (ringVertex_ne_end hT φ₀ j).1.symm
      · exact (ringVertex_ne_end hT φ₀ j).2.symm
      · exact (hm _ _).symm
      · refine hinj.ne ?_ ?_ (show i ≠ j by omega) <;> simp only [Set.mem_Iio] <;> omega
  intro i j h
  by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_injective.ne hne) with hlt | hlt
  exacts [key _ _ i.2 j.2 hlt h, key _ _ j.2 i.2 hlt h.symm]

/-- Non-negative weights that vanish at an end are told by their weights after starring. -/
theorem eq_of_starWeight_eq {y : stdSimplex ℝ (Fin 4)} (hy0 : 0 < y.1 0) (hy1 : 0 < y.1 1)
    (hm : ∀ t a, cornerPoint hT t a ≠ m) {u u' : M → ℝ} (hu : ∀ c, 0 ≤ u c) (hu' : ∀ c, 0 ≤ u' c)
    (h0 : u (cornerPoint hT φ₀.1 (φ₀.2 0)) = 0 ∨ u (cornerPoint hT φ₀.1 (φ₀.2 1)) = 0)
    (h0' : u' (cornerPoint hT φ₀.1 (φ₀.2 0)) = 0 ∨ u' (cornerPoint hT φ₀.1 (φ₀.2 1)) = 0)
    (h : starWeight hT φ₀ m y u = starWeight hT φ₀ m y u') : u = u' := by
  set a := cornerPoint hT φ₀.1 (φ₀.2 0) with ha
  set b := cornerPoint hT φ₀.1 (φ₀.2 1) with hb
  have hab : a ≠ b := (cornerPoint_injective hT _).ne (φ₀.2.injective.ne (by decide))
  have ea : u a + u m * y.1 0 = u' a + u' m * y.1 0 := by
    have := congrFun h a
    simpa [starWeight, ← ha, ← hb, hab, show a ≠ m from hm _ _] using this
  have eb : u b + u m * y.1 1 = u' b + u' m * y.1 1 := by
    have := congrFun h b
    simpa [starWeight, ← ha, ← hb, hab.symm, show b ≠ m from hm _ _] using this
  have em : u m = u' m := by
    rcases h0 with e | e <;> rcases h0' with e' | e' <;>
      nlinarith [hu a, hu b, hu' a, hu' b]
  funext c
  have hc := congrFun h c
  simp only [starWeight, ← ha, ← hb, em] at hc
  rcases eq_or_ne c m with rfl | hcm
  · exact em
  · simpa [hcm] using hc

end SpineCalculus.EdgeStarring

end
