import Canon.Lemmas.FurtherNotions.SimplicialCocycle
import Canon.Manifold3.TopologicalHaken.Proofs.BoundaryTest.EdgeExact

/-!
# Complexes whose edge cocycles modulo two are coboundaries

The proofs ask of a simplicial complex in a vector space that its edge cocycles modulo two are
differences of functions on the vertices. This is the condition that the official 1-cocycles with
values in the group of order two are coboundaries. An official complex has all vectors as vertices,
which adds isolated points and no edges.

## Main results

* `Published3.Links.FirstCohomology.hasExactCocycles_iff`
-/

open NormalSurfaces.Haken Published2

namespace Published3.Links.FirstCohomology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]

/-- **The edge cocycles modulo two are exact if and only if the official cocycles with values in the
group of order two are coboundaries.** -/
theorem hasExactCocycles_iff (K : Geometry.SimplicialComplex ℝ E) :
    HasExactCocycles K ↔ ∀ c : SimplicialCocycle K.toPreAbstractSimplicialComplex.addSingletons
      (Multiplicative (ZMod 2)), c.IsCoboundary := by
  constructor
  · intro h c
    obtain ⟨φ, hφ⟩ := h (fun x y => (c x y).toAdd) fun s hs x hx y hy z hz =>
      congrArg Multiplicative.toAdd (c.mul_apply (Or.inl hs) hx hy hz)
    refine ⟨fun x => .ofAdd (φ x), fun a b hs => Multiplicative.toAdd.injective ?_⟩
    rw [toAdd_mul, toAdd_inv, toAdd_ofAdd, toAdd_ofAdd, CharTwo.neg_eq]
    rcases hs with hs | ⟨v, hv⟩
    · exact hφ _ hs a (by simp) b (by simp)
    · obtain rfl : a = b := (Finset.mem_singleton.1 (hv ▸ Finset.mem_insert_self a {b})).trans
        (Finset.mem_singleton.1 (hv ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))).symm
      rw [CharTwo.add_self_eq_zero]
      exact congrArg Multiplicative.toAdd (c.map_self a)
  · intro h c hc
    have hself : ∀ s ∈ K.faces, ∀ x ∈ s, c x x = 0 := fun s hs x hx => by
      simpa using hc s hs x hx x hx x hx
    obtain ⟨g, hg, -⟩ := (SimplicialCocycle.existsUnique_iff
      (K := K.toPreAbstractSimplicialComplex.addSingletons)
      (z := fun a b => Multiplicative.ofAdd (if a = b then 0 else c a b))).2 (by
      have key : ∀ s ∈ K.faces, ∀ x ∈ s, ∀ y, (if x = y then 0 else c x y) = c x y :=
        fun s hs x hx y => by
          split_ifs with hxy
          · rw [← hxy, hself s hs x hx]
          · rfl
      rintro s (hs | ⟨v, rfl⟩) x hx y hy z hz
      · refine congrArg Multiplicative.ofAdd (?_ : (if x = y then 0 else c x y) +
          (if y = z then 0 else c y z) = if x = z then 0 else c x z)
        rw [key s hs x hx, key s hs y hy, key s hs x hx, hc s hs x hx y hy z hz]
      · obtain rfl := Finset.mem_singleton.1 hx
        obtain rfl := Finset.mem_singleton.1 hy
        obtain rfl := Finset.mem_singleton.1 hz
        simp)
    obtain ⟨φ, hφ⟩ := h g
    refine ⟨fun x => (φ x).toAdd, fun s hs x hx y hy => ?_⟩
    rcases eq_or_ne x y with rfl | hxy
    · rw [hself s hs x hx, CharTwo.add_self_eq_zero]
    · have hs' : {x, y} ∈ K.faces :=
        K.down_closed hs (by simp [Finset.insert_subset_iff, hx, hy]) (by simp)
      have h1 := congrArg Multiplicative.toAdd ((hg x y (Or.inl hs')).symm.trans
        (hφ x y (Or.inl hs')))
      rwa [toAdd_ofAdd, if_neg hxy, toAdd_mul, toAdd_inv, CharTwo.neg_eq] at h1

end Published3.Links.FirstCohomology
