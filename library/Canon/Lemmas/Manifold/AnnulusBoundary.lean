/-
The boundary of the annulus and its connected pieces.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The boundary of the annulus

The annulus is the product `Circle × [0, 1]` of the circle and the unit interval, a compact
surface with boundary for the model `(𝓡 1).prod (𝓡∂ 1)`.

* `AnnulusBoundary.boundary_eq`: its boundary consists of the two circles `Circle × {0}` and
  `Circle × {1}`.
* `AnnulusBoundary.connectedComponentIn_sdiff_pair`: when the point `1` is removed from each of
  the two boundary circles, the connected component of a remaining point `(z, e)` of the
  boundary is the punctured circle `{z | z ≠ 1} × {e}`.
* `connectedComponentIn_prod_singleton_union`: the topological fact behind it, for a union of
  two slices `A × {e}` and `B × {e'}` of a product.
-/

open scoped Manifold

/-- In a product `X × Y` with `Y` a `T₁` space, the connected component of a point `(x, e)` in
the union of two slices `A × {e}` and `B × {e'}` at different levels `e ≠ e'`, with `A`
preconnected, is the slice `A × {e}`. -/
theorem connectedComponentIn_prod_singleton_union {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T1Space Y] {A B : Set X} (hA : IsPreconnected A) {e e' : Y}
    (he : e ≠ e') {x : X} (hx : x ∈ A) :
    connectedComponentIn (A ×ˢ {e} ∪ B ×ˢ {e'}) (x, e) = A ×ˢ {e} := by
  have hmem : (x, e) ∈ A ×ˢ ({e} : Set Y) := ⟨hx, rfl⟩
  refine Set.Subset.antisymm ?_ ((hA.prod isPreconnected_singleton).subset_connectedComponentIn
    hmem Set.subset_union_left)
  have hsub := connectedComponentIn_subset (A ×ˢ {e} ∪ B ×ˢ {e'}) (x, e)
  have hpre : IsPreconnected (connectedComponentIn (A ×ˢ {e} ∪ B ×ˢ {e'}) (x, e)) :=
    isPreconnected_connectedComponentIn
  have hcl (y : Y) : IsClosed {p : X × Y | p.2 = y} :=
    isClosed_singleton.preimage continuous_snd
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hpre _ _ (hcl e) (hcl e')
      (fun p hp => (hsub hp).imp (fun h => h.2) (fun h => h.2))
      (Set.eq_empty_of_forall_notMem fun p hp => he (hp.2.1.symm.trans hp.2.2)) with h | h
  · intro p hp
    rcases hsub hp with hp' | hp'
    · exact hp'
    · exact absurd ((h hp).symm.trans hp'.2) he
  · exact absurd (h (mem_connectedComponentIn (Set.mem_union_left _ hmem))) he

namespace AnnulusBoundary

/-- The boundary of the annulus `Circle × [0, 1]` consists of the two circles at the levels `0`
and `1`. -/
theorem boundary_eq :
    ((𝓡 1).prod (𝓡∂ 1)).boundary (Circle × Set.Icc (0 : ℝ) 1) = Set.univ ×ˢ {⊥, ⊤} :=
  boundary_product (𝓡 1)

/-- The two levels of the boundary of the annulus are different. -/
theorem bot_ne_top : (⊥ : Set.Icc (0 : ℝ) 1) ≠ ⊤ := by
  intro h
  have h1 : ((⊥ : Set.Icc (0 : ℝ) 1) : ℝ) = ((⊤ : Set.Icc (0 : ℝ) 1) : ℝ) := congrArg _ h
  exact zero_ne_one h1

/-- The boundary of the annulus without the point `1` of each of its two circles is the union
of the two punctured circles. -/
theorem boundary_sdiff_pair :
    ((𝓡 1).prod (𝓡∂ 1)).boundary (Circle × Set.Icc (0 : ℝ) 1) \ {((1 : Circle), ⊥), (1, ⊤)} =
      ({1}ᶜ : Set Circle) ×ˢ {⊥} ∪ ({1}ᶜ : Set Circle) ×ˢ {⊤} := by
  rw [boundary_eq]
  ext ⟨z, t⟩
  simp only [Set.mem_sdiff, Set.mem_prod, Set.mem_univ, true_and, Set.mem_insert_iff,
    Set.mem_singleton_iff, Prod.mk.injEq, Set.mem_union, Set.mem_compl_iff]
  constructor
  · rintro ⟨rfl | rfl, h⟩
    · exact Or.inl ⟨fun hz => h (Or.inl ⟨hz, rfl⟩), rfl⟩
    · exact Or.inr ⟨fun hz => h (Or.inr ⟨hz, rfl⟩), rfl⟩
  · rintro (⟨hz, rfl⟩ | ⟨hz, rfl⟩)
    · exact ⟨Or.inl rfl, fun h => h.elim (fun h => hz h.1) fun h => hz h.1⟩
    · exact ⟨Or.inr rfl, fun h => h.elim (fun h => hz h.1) fun h => hz h.1⟩

/-- In the boundary of the annulus without the point `1` of each of its two circles, the
connected component of a point `(z, e)` is the punctured circle at the level `e`. -/
theorem connectedComponentIn_sdiff_pair {z : Circle} (hz : z ≠ 1) {e : Set.Icc (0 : ℝ) 1}
    (he : e = ⊥ ∨ e = ⊤) :
    connectedComponentIn (((𝓡 1).prod (𝓡∂ 1)).boundary (Circle × Set.Icc (0 : ℝ) 1) \
      {((1 : Circle), ⊥), (1, ⊤)}) (z, e) = ({1}ᶜ : Set Circle) ×ˢ {e} := by
  have hpre : IsPreconnected ({1}ᶜ : Set Circle) :=
    (Circle.isPathConnected_compl_singleton 1).isConnected.isPreconnected
  rw [boundary_sdiff_pair]
  rcases he with rfl | rfl
  · exact connectedComponentIn_prod_singleton_union hpre bot_ne_top hz
  · rw [Set.union_comm]
    exact connectedComponentIn_prod_singleton_union hpre bot_ne_top.symm hz

end AnnulusBoundary
