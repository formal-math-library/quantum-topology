import Canon.Lemmas.Pivotal.Ribbon
import Canon.Lemmas.TensorCat.EndScalar
import Canon.Lemmas.TensorCat.InvertibleSimple
import Canon.Lemmas.TensorCat.RibbonSpherical
import Canon.Lemmas.TensorCat.SimpleUnit
import Canon.TensorCat.Invertible
import Canon.TensorCat.Modular

/-!
# The self-braiding of an invertible object with trivial twist

In a braided fusion category with a ribbon structure `θ`, the braiding of an invertible object
`X` with itself is a scalar `c`, because `X ⊗ X` is simple.  Closing the inverse braiding
removes a kink at the cost of an inverse twist, so `c⁻¹ (dim X)² = θ_X⁻¹ dim X`.  When the
dimension and the twist of `X` are both `1`, this gives `c = 1`: the object braids trivially
with itself.

* `TensorCat.IsRibbon.braiding_self_eq_id_of_twistScalar_eq_one`: the statement.
-/

open CategoryTheory MonoidalCategory

universe w v u

namespace TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [IsFusion k C]

variable [RightRigidCategory C]

/-- In a braided fusion category with a ribbon structure, an invertible object of dimension
`1` and twist `1` braids trivially with itself. -/
theorem IsRibbon.braiding_self_eq_id_of_twistScalar_eq_one {θ : 𝟭 C ≅ 𝟭 C} (hR : IsRibbon θ)
    (X : C) (hX : IsInvertible X) (hd : ribbonScalarDim k θ X = 1)
    (ht : twistScalar k θ X = 1) : (β_ X X).hom = 𝟙 (X ⊗ X) := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have hunit : Simple (𝟙_ C) := IsFusion.simple_unit k C
  -- `X` and `X ⊗ X` are simple, so their endomorphisms are scalars
  have hsX' : Simple (𝟙_ C ⊗ X) := hX.simple_tensor_right k (𝟙_ C)
  have hsX : Simple X := Simple.of_iso (λ_ X).symm
  have hsXX : Simple (X ⊗ X) := hX.simple_tensor_left k X
  have hbX := IsLocallyFinite.bijective_algebraMap_end k X
  have hbXX := IsLocallyFinite.bijective_algebraMap_end k (X ⊗ X)
  have hb1 : Function.Bijective (algebraMap k (End (𝟙_ C))) := IsFusion.unit_end
  -- the dimension of `X` is the identity of the unit object
  have hdim : ribbonDim θ X = 𝟙 (𝟙_ C) := by
    have h := endScalar_smul_id_eq hb1 (ribbonDim θ X)
    rw [show endScalar k (ribbonDim θ X) = 1 from hd, one_smul] at h
    exact h.symm
  -- the twist of `X` is the identity
  have htw : θ.hom.app X = 𝟙 X := by
    have h := endScalar_smul_id_eq hbX (θ.hom.app X)
    rw [show endScalar k (θ.hom.app X) = 1 from ht, one_smul] at h
    exact h.symm
  have htw' : θ.inv.app X = 𝟙 X := by
    have h := θ.hom_inv_id_app X
    rw [htw] at h
    simpa using h
  -- the inverse braiding is a scalar, and its trace is the trace of the inverse twist
  have hc := endScalar_smul_id_eq hbXX (β_ X X).inv
  have htr := hR.ribbonTrace_braiding_inv_self X
  rw [← hc, ribbonTrace_smul, htw'] at htr
  change endScalar k (β_ X X).inv • ribbonDim θ (X ⊗ X) = ribbonDim θ X at htr
  rw [ribbonDim_tensor hR.1, hdim, Category.comp_id] at htr
  have hone : endScalar k (β_ X X).inv = 1 :=
    smul_id_injective k (id_ne_zero_of_bijective_algebraMap hb1)
      (htr.trans (one_smul k (𝟙 (𝟙_ C))).symm)
  rw [hone, one_smul] at hc
  have h := (β_ X X).hom_inv_id
  rw [← hc, Category.comp_id] at h
  exact h

end TensorCat
