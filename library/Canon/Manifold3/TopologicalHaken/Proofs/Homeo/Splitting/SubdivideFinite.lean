/-
Finiteness and stabilisers for a subdivided splitting.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Splitting.Subdivide
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice

/-!
# Orbits and stabilisers after subdividing

When the subgroup has finitely many orbits on the vertices and on the darts of a tree, the group
has finitely many on those of the subdivided tree.

## Main results

* `LowDimensionalTopology.Splitting.exists_finite_reps_subdivided`.
* `LowDimensionalTopology.Splitting.exists_finite_reps_subdivided_darts`.
-/

open SimpleGraph MulAction Canon.TreeSplitting

namespace LowDimensionalTopology.Splitting

universe u

variable {O : Type u} [Group O] {V : Type} [MulAction O V] {T : SimpleGraph V}

variable {P : Subgroup O} [MulAction ↥P V]

/-- Finitely many orbits of vertices and of darts under the subgroup give finitely many orbits
of vertices of the subdivided tree under the group. -/
theorem exists_finite_reps_subdivided (hc : ∀ (p : ↥P) (v : V), (p : O) • v = p • v)
    (hV : ∃ s : Set V, s.Finite ∧ ∀ v, ∃ p : ↥P, p • v ∈ s)
    (hD : ∃ s : Set (V × V), s.Finite ∧ ∀ v w, T.Adj v w → ∃ p : ↥P, (p • v, p • w) ∈ s) :
    ∃ s : Set (Subdivided O T), s.Finite ∧ ∀ x, ∃ g : O, g • x ∈ s := by
  obtain ⟨sV, hsV, hV⟩ := hV
  obtain ⟨sD, hsD, hD⟩ := hD
  let mids : V × V → Set (Subdivided O T) := fun p =>
    {x | ∃ h : IsInverted O T s(p.1, p.2), x = .mid ⟨_, h⟩}
  refine ⟨Subdivided.old '' sV ∪ ⋃ p ∈ sD, mids p,
    (hsV.image _).union (hsD.biUnion fun p _ => ?_), fun x => ?_⟩
  · exact Set.Subsingleton.finite fun x ⟨h, hx⟩ y ⟨h', hy⟩ => hx.trans hy.symm
  cases x with
  | old v =>
    obtain ⟨p, hp⟩ := hV v
    exact ⟨p, Or.inl ⟨p • v, hp, by simp [hc]⟩⟩
  | mid e =>
    obtain ⟨⟨a, b⟩, he⟩ := Sym2.mk_surjective e.1
    obtain ⟨p, hp⟩ := hD a b (by simpa [← he] using e.2.mem_edgeSet)
    refine ⟨p, Or.inr (Set.mem_biUnion hp ⟨?_, ?_⟩)⟩
    · simpa [← he, hc] using e.2.map (p : O)
    · rw [smul_mid]
      exact congrArg Subdivided.mid (Subtype.ext (by simp [← he, hc]))

/-- Finitely many orbits of darts under the subgroup give finitely many orbits of darts of the
subdivided tree under the group. -/
theorem exists_finite_reps_subdivided_darts (hc : ∀ (p : ↥P) (v : V), (p : O) • v = p • v)
    (hD : ∃ s : Set (V × V), s.Finite ∧ ∀ v w, T.Adj v w → ∃ p : ↥P, (p • v, p • w) ∈ s) :
    ∃ s : Set (Subdivided O T × Subdivided O T), s.Finite ∧
      ∀ x y, (subdivide O T).Adj x y → ∃ g : O, (g • x, g • y) ∈ s := by
  obtain ⟨sD, hsD, hD⟩ := hD
  let pts : V × V → Set (Subdivided O T) := fun p =>
    {.old p.1, .old p.2} ∪ {x | ∃ h : IsInverted O T s(p.1, p.2), x = .mid ⟨_, h⟩}
  have hpts : ∀ p, (pts p).Finite := fun p => ((Set.finite_singleton _).insert _).union
    (Set.Subsingleton.finite fun x ⟨h, hx⟩ y ⟨h', hy⟩ => hx.trans hy.symm)
  refine ⟨⋃ p ∈ sD, pts p ×ˢ pts p, hsD.biUnion fun p _ => (hpts p).prod (hpts p),
    fun x y hxy => ?_⟩
  -- the two points lie over one old edge
  obtain ⟨a, b, hab, hx, hy⟩ : ∃ a b, T.Adj a b ∧ x ∈ pts (a, b) ∧ y ∈ pts (a, b) := by
    cases x with
    | old v =>
      cases y with
      | old w => exact ⟨v, w, hxy.1, by simp [pts], by simp [pts]⟩
      | mid e =>
        obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.1 (show v ∈ e.1 from hxy)
        exact ⟨v, w, by simpa [hw] using e.2.mem_edgeSet, by simp [pts],
          Or.inr ⟨hw ▸ e.2, congrArg Subdivided.mid (Subtype.ext hw)⟩⟩
    | mid e =>
      cases y with
      | old v =>
        obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.1 (show v ∈ e.1 from hxy)
        exact ⟨v, w, by simpa [hw] using e.2.mem_edgeSet,
          Or.inr ⟨hw ▸ e.2, congrArg Subdivided.mid (Subtype.ext hw)⟩, by simp [pts]⟩
      | mid e' => exact absurd hxy not_subdivide_mid_mid
  obtain ⟨p, hp⟩ := hD a b hab
  have hmove : ∀ z ∈ pts (a, b), (p : O) • z ∈ pts (p • a, p • b) := by
    rintro z ((rfl | rfl) | ⟨h, rfl⟩)
    · simp [pts, hc]
    · simp [pts, hc]
    · refine Or.inr ⟨by simpa [hc] using h.map (p : O), ?_⟩
      rw [smul_mid]
      exact congrArg Subdivided.mid (Subtype.ext (by simp [hc]))
  exact ⟨p, Set.mem_biUnion hp ⟨hmove x hx, hmove y hy⟩⟩

end LowDimensionalTopology.Splitting
