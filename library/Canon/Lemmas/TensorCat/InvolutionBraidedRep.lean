import Mathlib.RepresentationTheory.Rep.Basic
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.Tactic.Module

/-!
# A braiding of the representations of an abelian group given by two involutions

Let `G` be a finite abelian group, `k` a field in which `2` and the order of `G` are invertible,
`χ : G →* G →* kˣ` a bicharacter whose sums over each variable vanish off the unit, and
`z`, `x` involutions of `G`.  With `e₀ = (1 + z)/2` and `e₁ = (1 - z)/2`, the exchange of factors
after `e₀ ⊗ 1 + e₁ ⊗ x` is a braiding of the category of all representations of `G` over `k`.

* `TensorCat.InvolutionDatum k G`: the data.
* `TensorCat.InvolutionDatum.braidedCategory S`: the braiding on `Rep k G`.
* `TensorCat.InvolutionDatum.preservesColimits_tensorLeft`, `preservesColimits_tensorRight`:
  the tensor product of representations preserves colimits in each variable.
-/

open CategoryTheory MonoidalCategory Limits
open scoped TensorProduct

namespace TensorCat

/-- A bicharacter with vanishing sums and two involutions, for a finite abelian group. -/
structure InvolutionDatum (k : Type) [Field k] (G : Type) [CommGroup G] [Fintype G] where
  /-- The bicharacter: the element `a` of `G` acts on the degree `g` by `χ g a`. -/
  χ : G →* G →* kˣ
  /-- The element whose eigenspaces split the first factor. -/
  z : G
  /-- The element that acts on the second factor. -/
  x : G
  /-- `z` is an involution. -/
  z_mul_self : z * z = 1
  /-- `x` is an involution. -/
  x_mul_self : x * x = 1
  /-- The sum over the second variable vanishes off the unit. -/
  sum_eq_zero : ∀ g, g ≠ 1 → ∑ a, (χ g a : k) = 0
  /-- The sum over the first variable vanishes off the unit. -/
  sum_eq_zero' : ∀ a, a ≠ 1 → ∑ g, (χ g a : k) = 0
  /-- The field has characteristic other than two. -/
  two_ne_zero : (2 : k) ≠ 0
  /-- The order of the group is invertible. -/
  card_ne_zero : (Fintype.card G : k) ≠ 0

namespace InvolutionDatum

variable {k : Type} [Field k] {G : Type} [CommGroup G] [Fintype G] (S : InvolutionDatum k G)

omit [Fintype G] in
/-- Two elements of the group act one after the other as their product. -/
theorem ρ_apply_ρ_apply (M : Rep.{0} k G) (a b : G) (v : M) :
    M.ρ a (M.ρ b v) = M.ρ (a * b) v := by
  rw [map_mul]
  rfl

theorem ρ_z_z (M : Rep.{0} k G) (v : M) : M.ρ S.z (M.ρ S.z v) = v := by
  rw [ρ_apply_ρ_apply, S.z_mul_self, map_one]
  rfl

theorem ρ_x_x (M : Rep.{0} k G) (v : M) : M.ρ S.x (M.ρ S.x v) = v := by
  rw [ρ_apply_ρ_apply, S.x_mul_self, map_one]
  rfl

/-- The linear map `e₀ ⊗ 1 + e₁ ⊗ x`. -/
noncomputable def signMap (M N : Rep.{0} k G) : M ⊗[k] N →ₗ[k] M ⊗[k] N :=
  TensorProduct.map ((2 : k)⁻¹ • (LinearMap.id + M.ρ S.z)) LinearMap.id +
    TensorProduct.map ((2 : k)⁻¹ • (LinearMap.id - M.ρ S.z)) (N.ρ S.x)

theorem signMap_tmul (M N : Rep.{0} k G) (v : M) (w : N) :
    S.signMap M N (v ⊗ₜ[k] w) = (2 : k)⁻¹ • ((v + M.ρ S.z v) ⊗ₜ[k] w) +
      (2 : k)⁻¹ • ((v - M.ρ S.z v) ⊗ₜ[k] N.ρ S.x w) := by
  simp [signMap, TensorProduct.smul_tmul']

/-- `e₀ ⊗ 1 + e₁ ⊗ x` is an involution. -/
theorem signMap_signMap (M N : Rep.{0} k G) : S.signMap M N ∘ₗ S.signMap M N = LinearMap.id := by
  have h2 := S.two_ne_zero
  refine TensorProduct.ext' fun v w => ?_
  simp only [LinearMap.comp_apply, signMap_tmul, map_add, map_smul, map_sub, ρ_z_z, ρ_x_x,
    TensorProduct.add_tmul, TensorProduct.sub_tmul, smul_add, smul_sub, LinearMap.id_apply]
  match_scalars <;> field_simp <;> ring

/-- `e₀ ⊗ 1 + e₁ ⊗ x` as a morphism of representations. -/
noncomputable def signHom (M N : Rep.{0} k G) : M ⊗ N ⟶ M ⊗ N :=
  Rep.ofHom ⟨S.signMap M N, fun a => TensorProduct.ext' fun v w => by
    simp only [LinearMap.comp_apply, Representation.tprod_apply, TensorProduct.map_tmul,
      signMap_tmul, map_add, map_sub, map_smul, ρ_apply_ρ_apply, mul_comm a]⟩

theorem signHom_signHom (M N : Rep.{0} k G) : S.signHom M N ≫ S.signHom M N = 𝟙 (M ⊗ N) :=
  Rep.hom_ext (Representation.IntertwiningMap.ext (S.signMap_signMap M N))

/-- The braiding: the exchange after `e₀ ⊗ 1 + e₁ ⊗ x`. -/
noncomputable def braiding (M N : Rep.{0} k G) : M ⊗ N ≅ N ⊗ M :=
  { hom := S.signHom M N
    inv := S.signHom M N
    hom_inv_id := S.signHom_signHom M N
    inv_hom_id := S.signHom_signHom M N } ≪≫ β_ M N

theorem braiding_hom_tmul (M N : Rep.{0} k G) (v : M) (w : N) :
    (S.braiding M N).hom.hom (v ⊗ₜ[k] w) = (2 : k)⁻¹ • (w ⊗ₜ[k] (v + M.ρ S.z v)) +
      (2 : k)⁻¹ • (N.ρ S.x w ⊗ₜ[k] (v - M.ρ S.z v)) := by
  change TensorProduct.comm k M N (S.signMap M N (v ⊗ₜ[k] w)) = _
  simp [signMap_tmul]

theorem toLinearMap_braiding_hom_tmul (M N : Rep.{0} k G) (v : M) (w : N) :
    (S.braiding M N).hom.hom.toLinearMap (v ⊗ₜ[k] w) = (2 : k)⁻¹ • (w ⊗ₜ[k] (v + M.ρ S.z v)) +
      (2 : k)⁻¹ • (N.ρ S.x w ⊗ₜ[k] (v - M.ρ S.z v)) :=
  S.braiding_hom_tmul M N v w

/-- The representations of `G` with the braiding of the two involutions. -/
@[reducible]
noncomputable def braidedCategory : BraidedCategory (Rep.{0} k G) where
  braiding := S.braiding
  braiding_naturality_right M {N P} f := Rep.hom_ext (Representation.IntertwiningMap.ext
    (TensorProduct.ext' fun v w => by
      change (S.braiding M P).hom.hom (v ⊗ₜ[k] f.hom w) =
        (f ▷ M).hom ((S.braiding M N).hom.hom (v ⊗ₜ[k] w))
      rw [braiding_hom_tmul, braiding_hom_tmul]
      simp only [← Rep.hom_comm_apply, map_add, map_smul]
      rfl))
  braiding_naturality_left {M N} f P := Rep.hom_ext (Representation.IntertwiningMap.ext
    (TensorProduct.ext' fun v w => by
      change (S.braiding N P).hom.hom (f.hom v ⊗ₜ[k] w) =
        (P ◁ f).hom ((S.braiding M P).hom.hom (v ⊗ₜ[k] w))
      rw [braiding_hom_tmul, braiding_hom_tmul]
      simp only [← Rep.hom_comm_apply, map_add, map_sub, map_smul, TensorProduct.tmul_add,
        TensorProduct.tmul_sub]
      rfl))
  hexagon_forward M N P := Rep.hom_ext (Representation.IntertwiningMap.ext
    (TensorProduct.ext_threefold fun u v w => by
      have h2 := S.two_ne_zero
      change TensorProduct.assoc k N P M ((S.braiding M (N ⊗ P)).hom.hom (u ⊗ₜ[k] (v ⊗ₜ[k] w))) =
        ((S.braiding M P).hom.hom.toLinearMap).lTensor N
          (TensorProduct.assoc k N M P ((S.braiding M N).hom.hom (u ⊗ₜ[k] v) ⊗ₜ[k] w))
      rw [braiding_hom_tmul, braiding_hom_tmul]
      change TensorProduct.assoc k N P M
          ((2 : k)⁻¹ • ((v ⊗ₜ[k] w) ⊗ₜ[k] (u + M.ρ S.z u)) +
            (2 : k)⁻¹ • ((N.ρ S.x v ⊗ₜ[k] P.ρ S.x w) ⊗ₜ[k] (u - M.ρ S.z u))) = _
      simp only [map_add, map_smul, map_sub, TensorProduct.add_tmul, TensorProduct.sub_tmul, TensorProduct.tmul_add,
        TensorProduct.tmul_sub, TensorProduct.assoc_tmul, LinearMap.lTensor_tmul,
        ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_add, smul_sub,
        toLinearMap_braiding_hom_tmul, ρ_z_z]
      match_scalars <;> field_simp <;> ring))
  hexagon_reverse M N P := Rep.hom_ext (Representation.IntertwiningMap.ext
    (TensorProduct.ext (LinearMap.ext fun u => TensorProduct.ext' fun v w => by
      have h2 := S.two_ne_zero
      change (TensorProduct.assoc k P M N).symm
          ((S.braiding (M ⊗ N) P).hom.hom ((u ⊗ₜ[k] v) ⊗ₜ[k] w)) =
        ((S.braiding M P).hom.hom.toLinearMap).rTensor N
          ((TensorProduct.assoc k M P N).symm (u ⊗ₜ[k] (S.braiding N P).hom.hom (v ⊗ₜ[k] w)))
      rw [braiding_hom_tmul, braiding_hom_tmul]
      change (TensorProduct.assoc k P M N).symm
          ((2 : k)⁻¹ • (w ⊗ₜ[k] (u ⊗ₜ[k] v + M.ρ S.z u ⊗ₜ[k] N.ρ S.z v)) +
            (2 : k)⁻¹ • (P.ρ S.x w ⊗ₜ[k] (u ⊗ₜ[k] v - M.ρ S.z u ⊗ₜ[k] N.ρ S.z v))) = _
      simp only [map_add, map_smul, map_sub, TensorProduct.add_tmul, TensorProduct.sub_tmul, TensorProduct.tmul_add,
        TensorProduct.tmul_sub, TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul,
        ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_add, smul_sub,
        toLinearMap_braiding_hom_tmul, ρ_x_x]
      match_scalars <;> field_simp <;> ring)))

omit [Fintype G] in
/-- The tensor product of representations preserves colimits in its second variable. -/
theorem preservesColimits_tensorLeft (M : Rep.{0} k G) :
    PreservesColimitsOfSize.{0, 0} (tensorLeft M) :=
  inferInstance

omit [Fintype G] in
/-- The tensor product of representations preserves colimits in its first variable. -/
theorem preservesColimits_tensorRight (M : Rep.{0} k G) :
    PreservesColimitsOfSize.{0, 0} (tensorRight M) :=
  preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight M)

end InvolutionDatum

end TensorCat
