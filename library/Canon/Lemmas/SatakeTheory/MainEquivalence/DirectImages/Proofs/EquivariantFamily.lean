import Canon.Lemmas.SatakeTheory.MainEquivalence.DirectImages.Proofs.EquivariantImages

/-!
# Equivariant families

An affine scheme over a product of prestacks on which a group acts, as an equivariant object in the
sheaves on the product: its direct image.

## Main definition

* `SatakeTheory.MainEquivalence.EquivariantFamily`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry InfinityCat SatakeTheory.CoarseFunctor DerivedGeometry.Prestack
  TensorProduct

namespace SatakeTheory.MainEquivalence

variable {k H B : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H] [CommRing B]
  [Algebra k B]

/-- An *equivariant family* in `Y` with parameters in `S`: the group with functions `H` acts on the
affine scheme of `B` over the product of `S` and `Y`, and so on its direct image. -/
structure EquivariantFamily (S Y : Prestack k) (ρ : B →ₐ[k] B ⊗[k] H) extends
    EquivariantObject ρ (StableHomotopy (isStableCategory_qcoh (prod S Y))) where
  /-- The affine scheme of `B` over `Y`. -/
  family : AffineFamily Y B
  /-- Its map to the product. -/
  toProd : family.base ⟶ prod S Y
  toProd_snd : toProd ≫ prod.snd S Y = family.map
  /-- The object is the direct image of the structure sheaf. -/
  counit : (hoPull toProd).obj obj ⟶ unitObject family.base
  bijective_counit (M) : Function.Bijective fun f : M ⟶ obj => (hoPull toProd).map f ≫ counit
  map_scalar (b : B) :
    (hoPull toProd).map (scalar b).asHom ≫ counit = counit ≫ (family.functions b).asHom

namespace EquivariantFamily

variable {S Y : Prestack k} {ρ : B →ₐ[k] B ⊗[k] H} (Z : EquivariantFamily S Y ρ)

/-- The direct image of the structure sheaf. -/
def image : DirectImage Z.toProd :=
  ⟨Z.obj, Z.counit, Z.bijective_counit⟩

/-- The action of `B` on the direct image. -/
theorem scalar_image (b : B) : Z.image.scalar (Z.family.functions b) = Z.scalar b :=
  Z.image.hom_ext ((Z.image.map_scalar _).trans (Z.map_scalar b).symm)

end EquivariantFamily

end SatakeTheory.MainEquivalence
