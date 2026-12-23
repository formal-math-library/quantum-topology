/-
What the conjugacy algorithm uses about rational subdivisions and encodings.
-/
import Canon.Triangulation.PLEncoding
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.StdSimplex

/-!
# Rational subdivisions and encodings, as the conjugacy algorithm uses them

The few consequences of `PLEncoding.IsRationalSubdivision` and `PLEncoding.IsEncodingOf` that the
algorithm needs; its other files do not unfold these notions.

* `mem_tetrahedraSpace`: the points of the space of a list of simplices.
* `exists_combination_points`: every point of the space is a convex combination of
  the points of one simplex.
* `exists_support_face`: the points of one simplex have supports in one simplex
  of the complex.
* `eq_or_eq_of_mem_segment`: no vertex lies inside a segment of a simplex.
* `apply_segment`: the homeomorphism is linear on such segments.
-/

namespace NormalSurfaces.Conjugacy

open AbstractSimplicialComplex Manifold3 PLEncoding

variable {c : ℕ × List (List ℕ)} {P L : List (List ℕ)}

theorem mem_tetrahedraSpace {x : Fin (c.1 + 1) → ℝ} : x ∈ tetrahedraSpace c ↔
    ∃ m ∈ c.2, x ∈ stdSimplex ℝ (Fin (c.1 + 1)) ∧
      ∀ i : Fin (c.1 + 1), (i : ℕ) ∉ m → x i = 0 := by
  simp [tetrahedraSpace, closedFace, and_left_comm]

theorem point_apply (n : ℕ) (P : List (List ℕ)) (j : ℕ) (i : Fin (n + 1)) :
    point n P j i = ((P.getD j []).getD i 0 : ℝ) / (P.getD j []).sum := rfl

theorem length_of_subdivision (h : IsRationalSubdivision c P L) {j : ℕ}
    (hj : j < P.length) : (P.getD j []).length = c.1 + 1 ∧ (P.getD j []).sum ≠ 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  exact h.1 _ (List.getElem_mem hj)

theorem lt_length_of_mem (h : IsRationalSubdivision c P L) {l : List ℕ}
    (hl : l ∈ L) {j : ℕ} (hj : j ∈ l) : j < P.length :=
  h.2.1 l hl j hj

/-- Different numbers used by the simplices give different points. -/
theorem eq_of_point_eq (h : IsRationalSubdivision c P L) {i j : ℕ}
    (hi : ∃ l ∈ L, i ∈ l) (hj : ∃ l ∈ L, j ∈ l) (he : point c.1 P i = point c.1 P j) : i = j :=
  h.2.2.1 hi hj he

/-- The points of one simplex have their supports in one simplex of the complex. -/
theorem exists_support_face (h : IsRationalSubdivision c P L) {l : List ℕ}
    (hl : l ∈ L) {j : ℕ} (hj : j ∈ l) : ∃ m ∈ c.2, ∀ k ∈ l,
      point c.1 P k ∈ stdSimplex ℝ (Fin (c.1 + 1)) ∧
        ∀ i : Fin (c.1 + 1), (i : ℕ) ∉ m → point c.1 P k i = 0 := by
  classical
  obtain ⟨-, -, -, K, hK, -, hsub⟩ := h
  have hs : l.toFinset.image (point c.1 P) ∈ K.faces := (hK _).2
    ⟨⟨_, Finset.mem_image_of_mem _ (List.mem_toFinset.2 hj)⟩, l, hl, fun y hy => by
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hy
      exact ⟨k, List.mem_toFinset.1 hk, rfl⟩⟩
  obtain ⟨m, hm, hsubm⟩ := hsub _ hs
  refine ⟨m, hm, fun k hk => ?_⟩
  obtain ⟨h1, h2⟩ := hsubm (subset_convexHull ℝ _ (Finset.mem_coe.2
    (Finset.mem_image_of_mem _ (List.mem_toFinset.2 hk))))
  exact ⟨h1, fun i hi => h2 i (by simp [hi])⟩

/-- Every point of the space is a convex combination of the points of one simplex. -/
theorem exists_combination_points (h : IsRationalSubdivision c P L)
    {x : Fin (c.1 + 1) → ℝ} (hx : x ∈ tetrahedraSpace c) :
    ∃ l ∈ L, ∃ w : ℕ → ℝ, (∀ j, 0 ≤ w j) ∧ ∑ j ∈ l.toFinset, w j = 1 ∧
      ∑ j ∈ l.toFinset, w j • point c.1 P j = x := by
  classical
  obtain ⟨-, -, hinj, K, hK, hspace, -⟩ := h
  obtain ⟨s, hs, hxs⟩ :=
    Geometry.SimplicialComplex.mem_space_iff.1 ((Set.ext_iff.1 hspace x).2 hx)
  obtain ⟨-, l, hl, hsl⟩ := (hK s).1 hs
  obtain ⟨u, hu, hsum, hcomb⟩ := Finset.mem_convexHull'.1 hxs
  let W : ℕ → ℝ := fun j => if point c.1 P j ∈ s then u (point c.1 P j) else 0
  have him : (l.toFinset.filter fun j => point c.1 P j ∈ s).image (point c.1 P) = s := by
    ext y
    simp only [Finset.mem_image, Finset.mem_filter, List.mem_toFinset]
    refine ⟨fun ⟨j, hj, h⟩ => h ▸ hj.2, fun hy => ?_⟩
    obtain ⟨j, hj, rfl⟩ := hsl hy
    exact ⟨j, ⟨hj, hy⟩, rfl⟩
  have hinj' : Set.InjOn (point c.1 P) ↑(l.toFinset.filter fun j => point c.1 P j ∈ s) :=
    hinj.mono (fun j hj => ⟨l, hl, List.mem_toFinset.1 (Finset.mem_filter.1 hj).1⟩ :
      _ ⊆ {j | ∃ l ∈ L, j ∈ l})
  refine ⟨l, hl, W, fun j => ?_, ?_, ?_⟩
  · simp only [W]
    split_ifs with hj
    · exact hu _ hj
    · exact le_rfl
  · rw [← hsum, ← him, Finset.sum_image hinj', Finset.sum_filter]
  · rw [← hcomb, ← him, Finset.sum_image hinj', Finset.sum_filter]
    exact Finset.sum_congr rfl fun j _ => by
      simp only [W]
      split_ifs <;> simp

/-- A point of the subdivision lies on a segment of one simplex at an end only. -/
theorem eq_or_eq_of_mem_segment (h : IsRationalSubdivision c P L)
    {l : List ℕ} (hl : l ∈ L) {p q r : ℕ} (hp : p ∈ l) (hq : q ∈ l) (hr : ∃ l ∈ L, r ∈ l)
    (hmem : point c.1 P r ∈ segment ℝ (point c.1 P p) (point c.1 P q)) : r = p ∨ r = q := by
  classical
  obtain ⟨-, -, hinj, K, hK, -, -⟩ := h
  obtain ⟨l', hl', hr'⟩ := hr
  have hs : ({point c.1 P r} : Finset _) ∈ K.faces :=
    (hK _).2 ⟨Finset.singleton_nonempty _, l', hl', by simpa using ⟨r, hr', rfl⟩⟩
  have ht : ({point c.1 P p, point c.1 P q} : Finset _) ∈ K.faces :=
    (hK _).2 ⟨Finset.insert_nonempty _ _, l, hl, by
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.insert_subset_iff,
        Set.singleton_subset_iff]
      exact ⟨⟨p, hp, rfl⟩, q, hq, rfl⟩⟩
  have hmeet := K.inter_subset_convexHull hs ht
    ⟨subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_singleton_self _)), by
      simpa [convexHull_pair] using hmem⟩
  by_contra hne
  rw [not_or] at hne
  have hempty : (({point c.1 P r} : Finset (Fin (c.1 + 1) → ℝ)) : Set (Fin (c.1 + 1) → ℝ)) ∩
      (({point c.1 P p, point c.1 P q} : Finset (Fin (c.1 + 1) → ℝ)) :
        Set (Fin (c.1 + 1) → ℝ)) = ∅ := by
    ext y
    simp only [Finset.coe_singleton, Finset.coe_insert, Set.mem_inter_iff,
      Set.mem_singleton_iff, Set.mem_insert_iff, Set.mem_empty_iff_false, iff_false, not_and]
    rintro rfl (e | e)
    · exact hne.1 (hinj ⟨l', hl', hr'⟩ ⟨l, hl, hp⟩ e)
    · exact hne.2 (hinj ⟨l', hl', hr'⟩ ⟨l, hl, hq⟩ e)
  rw [hempty, convexHull_empty] at hmeet
  exact hmeet

variable {e : List (List ℕ) × List (List ℕ) × List (List ℕ)}
  {f : tetrahedraSpace c ≃ₜ tetrahedraSpace c}

theorem source_subdivision (h : IsEncodingOf c e f) : IsRationalSubdivision c e.1 e.2.2 := h.1

theorem target_subdivision (h : IsEncodingOf c e f) : IsRationalSubdivision c e.2.1 e.2.2 :=
  h.2.1

/-- An encoded homeomorphism is linear on a segment between two points of one simplex. -/
theorem apply_segment (h : IsEncodingOf c e f) {l : List ℕ} (hl : l ∈ e.2.2)
    {p q : ℕ} (hp : p ∈ l) (hq : q ∈ l) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (x : tetrahedraSpace c)
    (hx : (x : Fin (c.1 + 1) → ℝ) = (1 - t) • point c.1 e.1 p + t • point c.1 e.1 q) :
    (f x : Fin (c.1 + 1) → ℝ) = (1 - t) • point c.1 e.2.1 p + t • point c.1 e.2.1 q := by
  classical
  let w : ℕ → ℝ := fun j => (if j = p then 1 - t else 0) + if j = q then t else 0
  have hw : ∀ j, 0 ≤ w j := fun j => by
    simp only [w]
    split_ifs <;> linarith
  have key : ∀ y : ℕ → Fin (c.1 + 1) → ℝ,
      ∑ j ∈ l.toFinset, w j • y j = (1 - t) • y p + t • y q := fun y => by
    simp [w, add_smul, Finset.sum_add_distrib, ite_smul, hp, hq]
  have hsum : ∑ j ∈ l.toFinset, w j = 1 := by
    simp [w, Finset.sum_add_distrib, hp, hq]
  rw [← key]
  exact h.2.2 l hl w hw hsum x (hx.trans (key _).symm)

end NormalSurfaces.Conjugacy
