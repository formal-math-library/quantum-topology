/-
What the search finds can be crushed.
-/
import Canon.Lemmas.NormalSurfaces.Crushing.Basic
import Canon.Lemmas.NormalSurfaces.Decide.NonLinkSearch

/-!
# What the search finds can be crushed

A connected solution of the matching equations that is made of triangles only has one number of
triangles on all corners at a vertex, so it is the link of that vertex.  Hence the coordinates
found by `NormalSurfaces.findNonLinkSphere` have a square and are those of a crushing sphere.

## Main results

* `NormalSurfaces.exists_crushingSphere_of_find`.

This file contains lemmas and auxiliary definitions only.
-/

open NormalSurface TetrahedralGluing

namespace NormalSurfaces

variable {n : ℕ} {g : TetrahedralGluing (Fin n)} {x : Fin n × Fin 10 → ℕ}

/-- Connected solutions of triangles alone are vertex links. -/
theorem exists_eq_linkCoordinates_of_triangles (hx : SolvesAll g.matchingEquations x)
    (h4 : ∀ t (k : Fin 10), 4 ≤ k.val → x (t, k) = 0) (hcon : g.IsConnectedCoordinates x) :
    ∃ v, x = g.linkCoordinates v := by
  classical
  obtain ⟨⟨⟨t₀, k₀⟩, h₀⟩, -⟩ := id hcon
  have hk₀ : k₀.val < 4 := by
    by_contra h
    have := h4 t₀ k₀ (not_lt.1 h)
    omega
  have harc : ∀ (t : Fin n) (a b : Fin 4), a ≠ b →
      arcSum x (t, a) b = x (t, b.castLE (by norm_num)) := by
    intro t a b hab
    rw [arcSum, Finset.sum_eq_single (b.castLE (by norm_num))]
    · simp [arcNumber, hab]
    · intro k _ hk
      by_cases hk4 : k.val < 4
      · have : k.val ≠ b.val := fun e => hk (Fin.ext e)
        simp [arcNumber, hk4, this.symm]
      · simp [h4 t k (not_lt.1 hk4)]
    · simp
  have hx' := (g.solvesAll_matchingEquations_iff x).1 hx
  let f : g.EndPair → ℕ := Quot.lift (fun p => x (p.1, p.2.1.castLE (by norm_num))) (by
    rintro ⟨t, i, j⟩ _ ⟨a, hi, -, rfl⟩
    have h := hx' (t, a) i
    have hne : (g.partner (t, a)).2 ≠ g.vertexMap (t, a) i :=
      g.vertexMap_self (t, a) ▸ (g.vertexMap (t, a)).injective.ne hi
    rw [harc t a i hi, harc _ _ _ hne] at h
    exact h)
  refine ⟨g.vertex t₀ ⟨k₀.val, hk₀⟩,
    (g.linkCoordinates_eq_of_le hcon (fun e => ?_) fun p => ?_).symm⟩
  · simpa [linkCoordinates, hk₀] using congrFun e (t₀, k₀)
  · obtain ⟨t, k⟩ := p
    simp only [linkCoordinates]
    split_ifs with hk hv
    · have := congrArg f ((g.vertex_eq_vertex_iff (t, ⟨k.val, hk⟩) (t₀, ⟨k₀.val, hk₀⟩)).1 hv)
      change x (t, k) = x (t₀, k₀) at this
      omega
    all_goals exact Nat.zero_le _

/-- Connected solutions without octagon that are no vertex links have a square. -/
theorem exists_square_of_ne_link (hx : SolvesAll g.matchingEquations x)
    (ho : octagonCount x = 0) (hcon : g.IsConnectedCoordinates x)
    (hv : ∀ v, x ≠ g.linkCoordinates v) : ∃ t, squareTypes x t ≠ none := by
  by_contra! h
  obtain ⟨v, hv'⟩ := exists_eq_linkCoordinates_of_triangles hx (fun t k hk => by
    by_cases h7 : 7 ≤ k.val
    · exact apply_eq_zero_of_octagonCount ho t k h7
    · have := squareTypes_eq_none_iff.1 (h t) ⟨k.val - 4, by omega⟩
      simpa [Nat.sub_add_cancel hk] using this) hcon
  exact hv v hv'

/-- **What the search finds lists the coordinates of a crushing sphere.** -/
theorem exists_crushingSphere_of_find (hrev : g.HasNoReversedEdge) (hs : HasSigns g) {l : List ℕ}
    (h : findNonLinkSphere g.numberList = some l) :
    ∃ y, coordinateList y = l ∧ IsCrushingSphere g y := by
  obtain ⟨y, hy, h1, h2, h3, h4, h5, h6, -⟩ := exists_sphere_of_find hrev hs h
  exact ⟨y, hy, h1, h2, h3, h4, h5, exists_square_of_ne_link h1 h3 h4 h6⟩

end NormalSurfaces
