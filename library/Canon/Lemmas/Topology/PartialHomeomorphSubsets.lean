import Mathlib.Topology.OpenPartialHomeomorph.Defs

/-!
# Partial homeomorphisms between subsets

A partial homeomorphism `e : X → Y` restricts to subsets `S` and `T` with `x ∈ S` if and only if
`e x ∈ T`; neither needs to be open.

## Main definitions

* `OpenPartialHomeomorph.restrictSets`: the restriction.
-/

open Set Topology

noncomputable section

namespace OpenPartialHomeomorph

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (e : OpenPartialHomeomorph X Y)
  {S : Set X} {T : Set Y}

open Classical in
/-- The restriction of a partial homeomorphism to subsets that correspond to each other. -/
def restrictSets [Nonempty S] [Nonempty T] (h : ∀ x ∈ e.source, x ∈ S ↔ e x ∈ T) :
    OpenPartialHomeomorph S T where
  toFun x := if hx : e x ∈ T then ⟨e x, hx⟩ else Classical.arbitrary T
  invFun y := if hy : e.symm y ∈ S then ⟨e.symm y, hy⟩ else Classical.arbitrary S
  source := Subtype.val ⁻¹' e.source
  target := Subtype.val ⁻¹' e.target
  map_source' x hx := by
    have := (h x hx).1 x.2
    simpa [this] using e.map_source hx
  map_target' y hy := by
    have : e.symm y ∈ S := (h _ (e.map_target hy)).2 (by rw [e.right_inv hy]; exact y.2)
    simpa [this] using e.map_target hy
  left_inv' x hx := by
    have := (h x hx).1 x.2
    simp [this, e.left_inv hx]
  right_inv' y hy := by
    have : e.symm y ∈ S := (h _ (e.map_target hy)).2 (by rw [e.right_inv hy]; exact y.2)
    simp [this, e.right_inv hy]
  open_source := e.open_source.preimage continuous_subtype_val
  open_target := e.open_target.preimage continuous_subtype_val
  continuousOn_toFun := by
    rw [continuousOn_iff_continuous_domRestrict, continuous_induced_rng]
    refine (e.continuousOn.comp_continuous
      (continuous_subtype_val.comp continuous_subtype_val) fun x => x.2).congr fun x => ?_
    have := (h _ x.2).1 x.1.2
    simp [this]
  continuousOn_invFun := by
    rw [continuousOn_iff_continuous_domRestrict, continuous_induced_rng]
    refine (e.continuousOn_symm.comp_continuous
      (continuous_subtype_val.comp continuous_subtype_val) fun y => y.2).congr fun y => ?_
    have : e.symm y.1 ∈ S := (h _ (e.map_target y.2)).2 (by rw [e.right_inv y.2]; exact y.1.2)
    simp [this]

theorem coe_restrictSets [Nonempty S] [Nonempty T] (h : ∀ x ∈ e.source, x ∈ S ↔ e x ∈ T) {x : S}
    (hx : x.1 ∈ e.source) : (e.restrictSets h x : Y) = e x :=
  congrArg Subtype.val (dif_pos ((h x hx).1 x.2))

end OpenPartialHomeomorph
