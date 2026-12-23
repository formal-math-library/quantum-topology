import Canon.Lemmas.Port.Notions.CharacterVariety.AssociatedSurface

/-!
# Labellings of the points over a subset

A labelling of a subset gives each path class from the base point to a point of the subset a
label, equivariantly in the loops at the base point and constantly along paths in the subset.
These are the lifts, without a universal cover, of locally constant maps to a set on which the
fundamental group acts.
-/

noncomputable section

open scoped MatrixGroups

namespace Port

variable {M : Type*} [TopologicalSpace M] {x₀ : M}

/-- A labelling of `W` by `V`, the fundamental group acting on `V` through `act`: a loop in front
of a path moves the label by the inverse of its class, as composition of loops reverses the order,
and a path inside `W` keeps the label. -/
structure Labelling {V : Type*} (act : FundamentalGroup M x₀ → V → V) (W : Set M) where
  /-- The label of a path class that ends in `W`. -/
  toFun : ∀ x ∈ W, Path.Homotopic.Quotient x₀ x → V
  /-- A loop in front moves the label. -/
  map_loop : ∀ (x : M) (hx : x ∈ W) (g : FundamentalGroup M x₀)
    (p : Path.Homotopic.Quotient x₀ x),
    toFun x hx (g.toPath.trans p) = act g⁻¹ (toFun x hx p)
  /-- A path inside the subset keeps the label. -/
  map_path : ∀ (x y : M) (hx : x ∈ W) (hy : y ∈ W) (p : Path.Homotopic.Quotient x₀ x)
    (η : Path x y), (∀ t, η t ∈ W) →
    toFun y hy (p.trans (.mk η)) = toFun x hx p

end Port
