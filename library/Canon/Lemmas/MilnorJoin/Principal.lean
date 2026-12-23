import Canon.Topology.MilnorJoin
import Canon.Lemmas.Topology.PrincipalBundleOfSlice

/-!
# Milnor's universal bundle is a principal bundle

The projection `E G → B G` of Milnor's infinite join of a topological group onto its orbit space
is a principal `G`-bundle: over the open set `tᵢ ≠ 0` the coordinate `gᵢ` is a continuous
equivariant map to `G`. Together with the contractibility of the join this makes it a universal
principal `G`-bundle.
-/

open Set Topology

namespace MilnorJoin

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The projection of Milnor's infinite join of a topological group `G` onto its orbit space is
a principal `G`-bundle. -/
theorem isPrincipalBundle_proj : IsPrincipalBundle G (proj G) := by
  refine IsPrincipalBundle.of_equivariant_charts fun x => ?_
  obtain ⟨i, hi⟩ := exists_weight_ne_zero x
  refine ⟨{y | y.weight i ≠ 0}, isOpen_weight_ne_zero i, hi, fun g y hy => hy,
    fun y => y.coord i, continuousOn_coord i, fun g y hy => smul_coord_of_ne hy g⟩

omit [IsTopologicalGroup G] in
/-- The projection of Milnor's universal bundle is surjective. -/
theorem surjective_proj : Function.Surjective (proj G) := Quotient.mk_surjective

omit [IsTopologicalGroup G] in
/-- Two points of the infinite join have the same image in the base exactly when they lie in
one orbit of `G`. -/
theorem proj_eq_proj_iff {x y : Point G} : proj G x = proj G y ↔ ∃ g : G, g • y = x := by
  constructor
  · intro h
    exact MulAction.orbitRel_apply.1 (Quotient.exact h)
  · rintro ⟨g, rfl⟩
    exact Quotient.sound (MulAction.orbitRel_apply.2 ⟨g, rfl⟩)

omit [IsTopologicalGroup G] in
/-- The projection of Milnor's universal bundle is continuous. -/
theorem continuous_proj : Continuous (proj G) := continuous_quotient_mk'

/-- The projection of Milnor's universal bundle is an open map. -/
theorem isOpenMap_proj : IsOpenMap (proj G) := isOpenMap_quotient_mk'_mul

end MilnorJoin
