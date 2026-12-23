import Canon.Topology.GUniverse

/-!
# The action of a universe on an invariant subspace

The group of a `G`-universe `U` acts by linear isometries on every `G`-invariant subspace of
`U`; this is the action restricted from `U`.
-/

namespace Topology.GUniverse

variable {G : Type*} [Group G] [TopologicalSpace G]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- The action of the group on an invariant subspace of a universe, restricted from the
universe. -/
def restrict (𝒰 : GUniverse G U) (W : Submodule ℝ U) (hW : ∀ g, ∀ w ∈ W, 𝒰.act g w ∈ W) :
    G →* (W ≃ₗᵢ[ℝ] W) where
  toFun g :=
    { toFun := fun w => ⟨𝒰.act g w, hW g w w.2⟩
      invFun := fun w => ⟨𝒰.act g⁻¹ w, hW g⁻¹ w w.2⟩
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _)
      left_inv := fun w => Subtype.ext (by
        change (𝒰.act g⁻¹ * 𝒰.act g) w = w
        rw [← map_mul, inv_mul_cancel, map_one]
        rfl)
      right_inv := fun w => Subtype.ext (by
        change (𝒰.act g * 𝒰.act g⁻¹) w = w
        rw [← map_mul, mul_inv_cancel, map_one]
        rfl)
      norm_map' := fun w => (𝒰.act g).norm_map w }
  map_one' := LinearIsometryEquiv.ext fun w => Subtype.ext (by
    change 𝒰.act 1 w = w
    rw [map_one]
    rfl)
  map_mul' g h := LinearIsometryEquiv.ext fun w => Subtype.ext (by
    change 𝒰.act (g * h) w = 𝒰.act g (𝒰.act h w)
    rw [map_mul]
    rfl)

theorem coe_restrict_apply (𝒰 : GUniverse G U) (W : Submodule ℝ U)
    (hW : ∀ g, ∀ w ∈ W, 𝒰.act g w ∈ W) (g : G) (w : W) :
    (𝒰.restrict W hW g w : U) = 𝒰.act g w :=
  rfl

end Topology.GUniverse
