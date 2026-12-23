/-
Nodal curves with common coordinates in one space.
-/
import Canon.Lemmas.StableMappingClass.Moduli.CommonCharts.Branches
import Canon.Lemmas.StableMappingClass.Moduli.CommonCharts.Embedding
import Canon.Lemmas.StableMappingClass.Moduli.Rigidity.Pieces

/-!
# Systems of common coordinates

Nodal curves `C` and `D a` are mapped to one space `E`.  At each node of `C` there are two functions
on `E` that are node coordinates `u v = t` on all the curves, with `t a` tending to zero, and at
each mark there is a common coordinate.

## Main definitions

* `StableMappingClass.Moduli.IsCommonNode`: common node coordinates.
* `StableMappingClass.Moduli.IsCommonSystem`: common coordinates at all nodes and marks.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

variable {g n : ℕ} {C : StableNodalCurve g n} {α : Type*} {l : Filter α}
  {D : α → StableNodalCurve g n} {E : Type*} [TopologicalSpace E] {i : C.carrier → E}
  {j : ∀ a, (D a).carrier → E}

/-- The functions `u false`, `u true` on the open set `O` are **common node coordinates** of the
curves `C` and `D a`: on `C` their product is zero and on `D a` it is `t a`, which tends to zero,
and the points of the `D a` with given coordinates tend to that of `C`. -/
structure IsCommonNode (l : Filter α) (i : C.carrier → E) (j : ∀ a, (D a).carrier → E) (O : Set E)
    (u : Bool → E → ℂ) (t : α → ℂ) : Prop where
  continuousOn : ∀ β, ContinuousOn (u β) O
  isNodeCoordinate : IsNodeCoordinate i O u 0
  eventually_isNodeCoordinate : ∀ᶠ a in l, IsNodeCoordinate (j a) O u (t a)
  tendsto_zero : Tendsto t l (𝓝 0)
  eventually_mem : ∀ x, i x ∈ O → ∀ N ∈ 𝓝 (i x), ∀ᶠ p in l ×ˢ 𝓝 (fun β => u β (i x)),
    ∀ y, j p.1 y ∈ O → (∀ β, u β (j p.1 y) = p.2 β) → j p.1 y ∈ N

/-- **Common coordinates at all special points** of the curve `C`: node coordinates `u k` on `O k`
at the node `k` and a coordinate `v m` on `P m` at the mark `m`.  The charts `z` are those of `C`
that they give. -/
structure IsCommonSystem (l : Filter α) (i : C.carrier → E) (j : ∀ a, (D a).carrier → E)
    (z : (Fin C.nodes × Bool) ⊕ Fin n → OpenPartialHomeomorph C.carrier ℂ)
    (O : Fin C.nodes → Set E) (u : Fin C.nodes → Bool → E → ℂ) (t : Fin C.nodes → α → ℂ)
    (P : Fin n → Set E) (v : Fin n → E → ℂ)
    (φ : Fin n → ∀ a, OpenPartialHomeomorph (D a).carrier ℂ) : Prop where
  isCoordinateSystem : IsCoordinateSystem (specialPoint C) z
  isCommonNode : ∀ k, IsCommonNode l i j (O k) (u k) (t k)
  isBranchChart : ∀ k, IsBranchChart i (O k) (u k) 0 fun β => z (.inl (k, β))
  isCommonChart : ∀ m, IsCommonChart l i j (P m) (v m) (z (.inr m)) (φ m)
  disjoint : Pairwise (Disjoint on Sum.elim O P)

end StableMappingClass.Moduli
