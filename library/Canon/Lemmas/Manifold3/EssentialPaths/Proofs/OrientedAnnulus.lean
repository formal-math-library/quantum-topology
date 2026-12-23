/-
Boundary circles of a surface in an oriented 3-manifold.
-/
import Canon.Lemmas.Manifold3.EssentialPaths.BoundaryAnnulus
import Canon.Lemmas.FurtherTheorems.AlexanderNorm.Proofs.FibreSurface

/-!
# Boundary circles of a surface in an oriented 3-manifold

A compact connected surface whose product with the line maps injectively into an oriented
3-manifold, such as a component of a two-sided surface, is orientable.  So it is an annulus as soon
as two disjoint boundary circles of it are freely homotopic in it, and a loop that commutes with a
boundary circle is a power of the circle.

## Main results

* `Manifold3.exists_homeomorph_annulus`
* `Manifold3.mem_zpowers_circleClass`
-/

open Set Function
open scoped unitInterval

namespace Manifold3

variable {F : Type} [TopologicalSpace F] [CompactSpace F] [ConnectedSpace F]
  (hF : TopManifold.IsTopologicalManifold 2 F) {M : Type} [TopologicalSpace M]
  (hM : TopManifold.IsTopologicalManifold 3 M) (o : TopManifold.Orientation 3 M) {q : F × ℝ → M}
  (hq : Continuous q) (hqi : Injective q)

include hF hM o hq hqi

/-- **Homotopic boundary circles.**  A compact connected surface, two-sided in an oriented
3-manifold, with two disjoint boundary circles that are freely homotopic is an annulus between
them. -/
theorem exists_homeomorph_annulus {c d : C(Circle, F)} (hc : Injective c) (hd : Injective d)
    (hcb : range c ⊆ TopManifold.boundary 2 F) (hdb : range d ⊆ TopManifold.boundary 2 F)
    (hcd : Disjoint (range c) (range d)) (h : c.Homotopic d) :
    ∃ e : Circle × I ≃ₜ F,
      (range fun z => e (z, 0)) = range c ∧ (range fun z => e (z, 1)) = range d := by
  obtain ⟨g, n, hT⟩ :=
    FurtherTheorems.AlexanderNorm.exists_isOfType_of_injective_prod_real hF hM o hq hqi
  exact hT.exists_homeomorph_annulus hc hd
    (fun z => (hF.mem_boundary_iff _).1 (hcb (mem_range_self z)))
    (fun z => (hF.mem_boundary_iff _).1 (hdb (mem_range_self z))) hcd h

/-- **Loops that commute with a boundary circle.**  In the group of a compact connected surface,
two-sided in an oriented 3-manifold, a loop that commutes with a boundary circle is a power of the
circle. -/
theorem mem_zpowers_circleClass {c : C(Circle, F)} (hc : Injective c)
    (hcb : range c ⊆ TopManifold.boundary 2 F) {l : FundamentalGroup F (c 1)}
    (h : Commute l (FundamentalGroup.circleClass c)) :
    l ∈ Subgroup.zpowers (FundamentalGroup.circleClass c) := by
  obtain ⟨g, n, hT⟩ :=
    FurtherTheorems.AlexanderNorm.exists_isOfType_of_injective_prod_real hF hM o hq hqi
  exact hT.mem_zpowers_circleClass hc (fun z => (hF.mem_boundary_iff _).1 (hcb (mem_range_self z)))
    h

end Manifold3
