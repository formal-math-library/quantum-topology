/-
Sets of named tetrahedra with connected edge links.
-/
import Canon.Lemmas.Topology.TetrahedralGluing.Region

/-!
# Connected edge links

The link of every edge of a set of named tetrahedra is connected: a property that passes between
two tetrahedra with a common triangle around the edge holds of all tetrahedra around it.
-/

open Finset

namespace TetrahedralGluing

variable {U : Type}

/-- Two tetrahedra around an edge have a further common vertex. -/
def SharesAround (x y : U) (s s' : Finset U) : Prop :=
  ∃ u, u ≠ x ∧ u ≠ y ∧ u ∈ s ∧ u ∈ s'

/-- Every edge of the named tetrahedra has a connected link. -/
def EdgesConnected (F : Finset (Finset U)) : Prop :=
  ∀ x y, x ≠ y → ∀ p : Finset U → Prop,
    (∀ s ∈ F, ∀ s' ∈ F, x ∈ s → y ∈ s → x ∈ s' → y ∈ s' → SharesAround x y s s' → p s → p s') →
    ∀ s ∈ F, ∀ s' ∈ F, x ∈ s → y ∈ s → x ∈ s' → y ∈ s' → p s → p s'

/-- With connected links, tetrahedra around an edge closed under common triangles are all. -/
theorem EdgesConnected.eq_filter [DecidableEq U] {F A : Finset (Finset U)} (h : EdgesConnected F)
    {x y : U} (hxy : x ≠ y) (hA : A ⊆ F.filter (({x, y} : Finset U) ⊆ ·)) (hne : A.Nonempty)
    (hclosed : ∀ f ∈ A, ∀ g ∈ F.filter (({x, y} : Finset U) ⊆ ·), ∀ u,
      u ∉ ({x, y} : Finset U) → u ∈ f → u ∈ g → g ∈ A) :
    A = F.filter (({x, y} : Finset U) ⊆ ·) := by
  obtain ⟨f, hf⟩ := hne
  have mem : ∀ g, g ∈ F.filter (({x, y} : Finset U) ⊆ ·) ↔ g ∈ F ∧ x ∈ g ∧ y ∈ g := fun g => by
    simp [insert_subset_iff]
  obtain ⟨hfF, hfx, hfy⟩ := (mem f).1 (hA hf)
  refine hA.antisymm fun g hg => ?_
  obtain ⟨hgF, hgx, hgy⟩ := (mem g).1 hg
  refine h x y hxy (· ∈ A) ?_ f hfF g hgF hfx hfy hgx hgy hf
  rintro s - s' hs' - - hx' hy' ⟨u, hux, huy, hu, hu'⟩ hsA
  exact hclosed s hsA s' ((mem s').2 ⟨hs', hx', hy'⟩) u (by simp [hux, huy]) hu hu'

end TetrahedralGluing
