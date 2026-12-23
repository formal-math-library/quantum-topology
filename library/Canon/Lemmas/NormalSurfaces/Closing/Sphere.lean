/-
A support without vertex links carries a sphere to crush.
-/
import Canon.Lemmas.NormalSurfaces.Closing.TwoSided
import Canon.Lemmas.NormalSurfaces.Decide.CrushingSearch
import Canon.Lemmas.NormalSurfaces.ExtremeRay.Coordinates

/-!
# The sphere below a support without vertex links

Below a support without octagons that avoids a corner of every vertex, as that of the
neighbourhood coordinates of a stuck closure does, an extreme solution of positive Euler
characteristic is no vertex link.  So it, or its double if it is one-sided, is the coordinate
vector of a crushing sphere.

## Main results

* `NormalSurfaces.exists_crushingSphere_of_support`: from coordinates that contain no link.
* `NormalSurfaces.exists_extreme_crushingSphere`: with exact cocycles of order two, the extreme
  solution is itself a crushing sphere.

This file contains lemmas and auxiliary definitions only.
-/

open TetrahedralGluing NormalSurface

namespace NormalSurfaces

variable {n : ℕ} {g : TetrahedralGluing (Fin n)}

/-- **Octagon-free coordinates of positive Euler characteristic that miss a corner of each vertex
have an extreme solution in their support that is, or has as its double, a crushing sphere.** -/
theorem exists_crushingSphere_of_support (hrev : g.HasNoReversedEdge) (hs : HasSigns g)
    {x : Fin n × Fin 10 → ℕ} (hx : SolvesAll g.matchingEquations x) (hc : IsCompatible x)
    (ho : octagonCount x = 0) {χ : ℤ} (hχ : g.HasEulerCharacteristic x χ) (hpos : 0 < χ)
    (hlink : ∀ c : Fin n × Fin 4, ∃ d : Fin n × Fin 4,
      g.endPair (d.1, d.2, d.2) = g.endPair (c.1, c.2, c.2) ∧
        x (d.1, d.2.castLE (by norm_num)) = 0) :
    ∃ y, IsExtremeSolution g.matchingEquations y ∧ (∀ i, y i ≠ 0 → x i ≠ 0) ∧
      (g.HasEulerCharacteristic y 2 ∧ IsCrushingSphere g y ∨
        g.HasEulerCharacteristic y 1 ∧ IsCrushingSphere g (2 • y)) := by
  obtain ⟨y, χ', hy, hsupp, hχ', hpos'⟩ :=
    exists_isExtremeSolution_eulerCharacteristic_pos hrev hx hχ hpos
  have hyc := isCompatible_of_support_subset hc hsupp
  have hyo : octagonCount y = 0 := by
    refine Finset.sum_eq_zero fun t _ => ?_
    have h : ∀ k : Fin 10, 7 ≤ k.val → y (t, k) = 0 := fun k hk => by_contra fun e =>
      hsupp _ e (apply_eq_zero_of_octagonCount ho t k hk)
    simp [h 7 (by decide), h 8 (by decide), h 9 (by decide)]
  have hcon := hy.isConnectedCoordinates hyc
  have hy' := (g.solvesAll_matchingEquations_iff y).1 hy.2.1
  have hle := HasEulerCharacteristic.le_two g hy' hyc
    (fun t k hk => by rw [apply_eq_zero_of_octagonCount hyo t k hk]; omega) hrev hcon hχ'
  have hne : ∀ v, y ≠ g.linkCoordinates v := by
    intro v e
    subst e
    obtain ⟨⟨⟨t, k⟩, hk⟩, -⟩ := id hcon
    simp only [linkCoordinates] at hk
    split_ifs at hk with h4 hv
    · obtain ⟨d, hd, hd0⟩ := hlink (t, ⟨k.val, h4⟩)
      refine hsupp (d.1, d.2.castLE (by norm_num)) ?_ hd0
      have hdv : g.vertex d.1 d.2 = v := by
        rw [← hv]
        exact (g.vertex_eq_vertex_iff d (t, ⟨k.val, h4⟩)).2 hd
      simp [linkCoordinates, hdv]
    all_goals omega
  obtain ⟨t, ht⟩ := exists_square_of_ne_link hy.2.1 hyo hcon hne
  refine ⟨y, hy, hsupp, ?_⟩
  rcases (show χ' = 2 ∨ χ' = 1 by omega) with rfl | rfl
  · exact Or.inl ⟨hχ', hy.2.1, hyc, hyo, hcon, hχ', t, ht⟩
  · refine Or.inr ⟨hχ', (solvesAll_nsmul_iff two_ne_zero).2 hy.2.1,
      fun t k l hk hl hne => (hyc t k l hk hl hne).imp (fun e => by simp [e]) fun e => by simp [e],
      by rw [two_nsmul, octagonCount_add, hyo],
      isConnectedCoordinates_two_nsmul hrev hs hy.2.1 hyc hyo hcon hχ',
      by rw [two_nsmul]; exact HasEulerCharacteristic.add g hrev hy' hχ' hχ', t, ?_⟩
    rw [ne_eq, squareTypes_eq_none_iff] at ht ⊢
    exact fun h => ht fun j => by simpa using h j

/-- With exact cocycles of order two the extreme solution is itself a crushing sphere. -/
theorem exists_extreme_crushingSphere (hrev : g.HasNoReversedEdge) (hs : HasSigns g)
    (hex : ∀ c : Fin n → Fin 4 → Fin 4 → ZMod 2, IsEdgeCocycle g c → IsExactCocycle g c)
    {x : Fin n × Fin 10 → ℕ} (hx : SolvesAll g.matchingEquations x) (hc : IsCompatible x)
    (ho : octagonCount x = 0) {χ : ℤ} (hχ : g.HasEulerCharacteristic x χ) (hpos : 0 < χ)
    (hlink : ∀ c : Fin n × Fin 4, ∃ d : Fin n × Fin 4,
      g.endPair (d.1, d.2, d.2) = g.endPair (c.1, c.2, c.2) ∧
        x (d.1, d.2.castLE (by norm_num)) = 0) :
    ∃ y, IsExtremeSolution g.matchingEquations y ∧ (∀ i, y i ≠ 0 → x i ≠ 0) ∧
      IsCrushingSphere g y := by
  obtain ⟨y, hy, hsupp, ⟨-, h⟩ | ⟨h1, h⟩⟩ :=
    exists_crushingSphere_of_support hrev hs hx hc ho hχ hpos hlink
  · exact ⟨y, hy, hsupp, h⟩
  · have hyc : IsCompatible y := fun t k l hk hl hne =>
      (h.compatible t k l hk hl hne).imp (fun e => by simpa using e) fun e => by simpa using e
    have hyo : octagonCount y = 0 := by
      have := h.octagon
      rw [two_nsmul, octagonCount_add] at this
      omega
    exact absurd h1 (not_hasEulerCharacteristic_one_of_exact hrev hs hex hy.2.1 hyc hyo
      (hy.isConnectedCoordinates hyc))

end NormalSurfaces
