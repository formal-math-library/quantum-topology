import Canon.Topology.Knot.ColoredJones.KauffmanBracket

noncomputable section

open Set unitInterval

namespace SolidTorusRadial

/-- The radial scaling `(θ, v) ↦ (θ, r v)` of `S¹ × ℝ²`, `r ≠ 0`, a homeomorphism.
See more: frohman-gelca-torus, §2, unnumbered.

Catalogue: none; auxiliary to qt-con-gluing-induced-module-structure-on-the-skein-module-of-a-man.
-/
def radialScale (r : ℝ) (hr : r ≠ 0) : SolidTorus ≃ₜ SolidTorus where
  toFun x := (x.1, r * x.2.1, r * x.2.2)
  invFun x := (x.1, r⁻¹ * x.2.1, r⁻¹ * x.2.2)
  left_inv x := by simp only [← mul_assoc, inv_mul_cancel₀ hr, one_mul]
  right_inv x := by simp only [← mul_assoc, mul_inv_cancel₀ hr, one_mul]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The framed link `L` of `S¹ × ℝ²` scaled radially by `r ≠ 0`.
See more: frohman-gelca-torus, §2, unnumbered.

Catalogue: none; auxiliary to qt-con-gluing-induced-module-structure-on-the-skein-module-of-a-man.
-/
def radialScaleLink (L : FramedLink SolidTorus) (r : ℝ) (hr : r ≠ 0) : FramedLink SolidTorus where
  ι := L.ι
  toFun k := (radialScale r hr : C(SolidTorus, SolidTorus)).comp (L.toFun k)
  injective _ _ h := L.injective ((radialScale r hr).injective h)

/-- Shrinking radially by `0 < r ≤ 1` is an isotopy of `S¹ × ℝ²`: through the homeomorphisms
`(θ, v) ↦ (θ, (1 - s + s r) v)`, `s ∈ [0,1]`.
See more: frohman-gelca-torus, §2, unnumbered.

Catalogue: none; auxiliary to qt-con-gluing-induced-module-structure-on-the-skein-module-of-a-man.
-/
theorem isotopic_radialScaleLink (L : FramedLink SolidTorus) (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) :
    L.Isotopic (radialScaleLink L r hr.ne') := by
  have hpos (t : I) : 0 < 1 - (t : ℝ) + t * r := by
    nlinarith [mul_le_mul_of_nonneg_left hr1 (sub_nonneg.2 t.2.2), t.2.1]
  refine ⟨radialScale r hr.ne', ⟨{
    toFun := fun p => (p.2.1, (1 - (p.1 : ℝ) + p.1 * r) * p.2.2.1,
      (1 - (p.1 : ℝ) + p.1 * r) * p.2.2.2)
    continuous_toFun := by fun_prop
    map_zero_left := fun x => by simp
    map_one_left := fun x => by simp [radialScale]
    prop' := fun t => ⟨radialScale _ (hpos t).ne', rfl⟩ }⟩, ?_⟩
  ext y
  constructor
  · rintro ⟨_, ⟨k, θ, s, rfl⟩, rfl⟩
    exact ⟨k, θ, s, rfl⟩
  · rintro ⟨k, θ, s, rfl⟩
    exact ⟨_, ⟨k, θ, s, rfl⟩, rfl⟩

end SolidTorusRadial
