import Canon.Models.QuantumSl2.SmallHexagon
import Mathlib.RingTheory.HopfAlgebra.Convolution
import Mathlib.RingTheory.Artinian.Module

noncomputable section

open TensorProduct

namespace UqSl2

universe u

variable {k : Type u} [Field k] {q : kˣ} {ℓ : ℕ}

namespace SmallDrinfeld

section General

variable {H : Type*} [Semiring H] [HopfAlgebra k H]

variable (k H) in
/-- `∑ aᵢ ⊗ bᵢ ↦ ∑ S(bᵢ) aᵢ`, the map defining the library's `drinfeldElement`. -/
def drinfeldMap : H ⊗[k] H →ₗ[k] H :=
  LinearMap.mul' k H ∘ₗ map (HopfAlgebra.antipode k) LinearMap.id ∘ₗ
    (TensorProduct.comm k H H).toLinearMap

/-- `Γ(a ⊗ b) = S(b) a`. -/
theorem drinfeldMap_tmul (a b : H) :
    drinfeldMap k H (a ⊗ₜ b) = HopfAlgebra.antipode k b * a := by
  simp [drinfeldMap]

/-- `Γ(t (y ⊗ z)) = S(z) Γ(t) y`. -/
theorem drinfeldMap_mul_tmul (t : H ⊗[k] H) (y z : H) :
    drinfeldMap k H (t * (y ⊗ₜ z)) =
      HopfAlgebra.antipode k z * drinfeldMap k H t * y := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, drinfeldMap_tmul, drinfeldMap_tmul,
      HopfAlgebra.antipode_mul_antidistrib]
    simp only [mul_assoc]
  | add x y hx hy => rw [add_mul, map_add, map_add, hx, hy, mul_add, add_mul]

/-- `Γ(τ(w) (a ⊗ b)) = S(b) μ((S ⊗ id) w) a`. -/
theorem drinfeldMap_comm_mul_tmul (w : H ⊗[k] H) (a b : H) :
    drinfeldMap k H (TensorProduct.comm k H H w * (a ⊗ₜ b)) =
      HopfAlgebra.antipode k b *
        LinearMap.mul' k H ((HopfAlgebra.antipode k).rTensor H w) * a := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul y z =>
    rw [comm_tmul, Algebra.TensorProduct.tmul_mul_tmul, drinfeldMap_tmul,
      HopfAlgebra.antipode_mul_antidistrib, LinearMap.rTensor_tmul, LinearMap.mul'_apply]
    simp only [mul_assoc]
  | add x y hx hy => rw [map_add, add_mul, map_add, hx, hy, map_add, map_add, mul_add, add_mul]

/-- `Γ(Δᵒᵖ(x) t) = ε(x) Γ(t)`. -/
theorem drinfeldMap_comm_comul_mul (x : H) (t : H ⊗[k] H) :
    drinfeldMap k H (TensorProduct.comm k H H (Coalgebra.comul x) * t) =
      Coalgebra.counit (R := k) x • drinfeldMap k H t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [drinfeldMap_comm_mul_tmul, HopfAlgebra.mul_antipode_rTensor_comul_apply,
      drinfeldMap_tmul, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mul_assoc]
  | add x y hx hy => rw [mul_add, map_add, map_add, hx, hy, smul_add]

end General

/-- `E` in `u_q(sl₂)`. -/
local notation "𝐞" => toSmall q ℓ (gen Gen.E)
/-- `F` in `u_q(sl₂)`. -/
local notation "𝐟" => toSmall q ℓ (gen Gen.F)
/-- `K` in `u_q(sl₂)`. -/
local notation "𝐤" => toSmall q ℓ (gen Gen.K)
/-- `K⁻¹` in `u_q(sl₂)`. -/
local notation "𝐤ᵢ" => toSmall q ℓ (gen Gen.Kinv)

/-- An element of `u_q(sl₂)` commuting with the generators is central. -/
theorem commute_small_of_gen {z : SmallU q ℓ} (h : ∀ g, Commute z (toSmall q ℓ (gen g)))
    (x : SmallU q ℓ) : Commute z x := by
  obtain ⟨y, rfl⟩ := Small.toSmall_surjective (q := q) (ℓ := ℓ) x
  obtain ⟨w, rfl⟩ := RingQuot.mkAlgHom_surjective k (Rel q) y
  induction w using FreeAlgebra.induction with
  | grade0 r => simp only [AlgHom.commutes]; exact Algebra.commute_algebraMap_right r z
  | grade1 g => exact h g
  | mul a b ha hb => rw [map_mul, map_mul]; exact ha.mul_right hb
  | add a b ha hb => rw [map_add, map_add]; exact ha.add_right hb

section
variable [IsSmallRoot q ℓ]

omit [IsSmallRoot q ℓ] in
/-- `(-a) b = -(a b)` in `u_q(sl₂)`, with the ring instance supplied by hand. -/
theorem neg_mul_small (a b : SmallU q ℓ) : -a * b = -(a * b) :=
  @neg_mul (SmallU q ℓ) _ (@NonUnitalNonAssocRing.toHasDistribNeg _
    (RingQuot.instRing _).toNonUnitalRing.toNonUnitalNonAssocRing) a b

/-- `S(E) = -E K⁻¹` in `u_q(sl₂)`. -/
theorem antipode_E : HopfAlgebra.antipode k 𝐞 = -(𝐞 * 𝐤ᵢ) := by
  rw [Small.antipode_toSmall_gen]; simp [antipodeGen]

/-- `S(F) = -K F` in `u_q(sl₂)`. -/
theorem antipode_F : HopfAlgebra.antipode k 𝐟 = -(𝐤 * 𝐟) := by
  rw [Small.antipode_toSmall_gen]; simp [antipodeGen]

/-- `S(K) = K⁻¹` in `u_q(sl₂)`. -/
theorem antipode_K : HopfAlgebra.antipode k 𝐤 = 𝐤ᵢ := by
  rw [Small.antipode_toSmall_gen]; simp [antipodeGen]

/-- `S²(x) = K x K⁻¹` in `u_q(sl₂)`. -/
theorem antipode_antipode_small (x : SmallU q ℓ) :
    HopfAlgebra.antipode k (HopfAlgebra.antipode k x) = 𝐤 * x * 𝐤ᵢ := by
  obtain ⟨y, rfl⟩ := Small.toSmall_surjective (q := q) (ℓ := ℓ) x
  rw [Small.antipode_toSmall, Small.antipode_toSmall, antipode_antipode, map_mul, map_mul]

end

end SmallDrinfeld

variable (q ℓ) in
/-- The Drinfeld element `u = ∑ S(bᵢ) aᵢ` of `R = rMatrix q ℓ = ∑ aᵢ ⊗ bᵢ`; it is the library's
`drinfeldElement (rMatrix q ℓ)`. -/
def drinfeldU [IsSmallRoot q ℓ] : SmallU q ℓ :=
  LinearMap.mul' k (SmallU q ℓ)
    (map (HopfAlgebra.antipode k) LinearMap.id (TensorProduct.comm k _ _ (rMatrix q ℓ)))

variable (q ℓ) in
/-- The candidate ribbon element `v = K⁻¹ u` of `u_q(sl₂)`, defined under `IsSmallRoot` alone.
This module proves only that `v` is central and a unit, not `S(v) = v` or the other ribbon
axioms. -/
def ribbonV [IsSmallRoot q ℓ] : SmallU q ℓ := toSmall q ℓ (gen .Kinv) * drinfeldU q ℓ

namespace SmallDrinfeld

/-- `E` in `u_q(sl₂)`. -/
local notation "𝐞" => toSmall q ℓ (gen Gen.E)
/-- `F` in `u_q(sl₂)`. -/
local notation "𝐟" => toSmall q ℓ (gen Gen.F)
/-- `K` in `u_q(sl₂)`. -/
local notation "𝐤" => toSmall q ℓ (gen Gen.K)
/-- `K⁻¹` in `u_q(sl₂)`. -/
local notation "𝐤ᵢ" => toSmall q ℓ (gen Gen.Kinv)

variable [IsSmallRoot q ℓ]

/-- `u = Γ(R)`. -/
theorem drinfeldU_eq : drinfeldU q ℓ = drinfeldMap k (SmallU q ℓ) (rMatrix q ℓ) := rfl

/-- `ε(h) u = Γ(R Δ(h))`. -/
theorem counit_smul_drinfeldU (h : SmallU q ℓ) :
    Coalgebra.counit (R := k) h • drinfeldU q ℓ =
      drinfeldMap k (SmallU q ℓ) (rMatrix q ℓ * Coalgebra.comul (R := k) h) := by
  rw [drinfeldU_eq, ← drinfeldMap_comm_comul_mul, rMatrix_comul_op]

/-- `K⁻¹ u K = u`. -/
theorem Kinv_drinfeldU_K : 𝐤ᵢ * drinfeldU q ℓ * 𝐤 = drinfeldU q ℓ := by
  have h := counit_smul_drinfeldU (q := q) (ℓ := ℓ) 𝐤
  rw [SmallR.comul_K, drinfeldMap_mul_tmul, antipode_K, Small.counit_toSmall_gen,
    ← drinfeldU_eq] at h
  simpa [counitGen] using h.symm

/-- `K⁻¹ u E = E K⁻¹ u`. -/
theorem Kinv_drinfeldU_E : 𝐤ᵢ * drinfeldU q ℓ * 𝐞 = 𝐞 * 𝐤ᵢ * drinfeldU q ℓ := by
  have h := counit_smul_drinfeldU (q := q) (ℓ := ℓ) 𝐞
  rw [SmallR.comul_E, mul_add, map_add, drinfeldMap_mul_tmul, drinfeldMap_mul_tmul, antipode_K,
    antipode_E, Small.counit_toSmall_gen, ← drinfeldU_eq] at h
  simp only [counitGen, zero_smul, mul_one, neg_mul_small] at h
  exact add_neg_eq_zero.mp h.symm

/-- `u F = K F u K⁻¹`. -/
theorem drinfeldU_F : drinfeldU q ℓ * 𝐟 = 𝐤 * 𝐟 * drinfeldU q ℓ * 𝐤ᵢ := by
  have h := counit_smul_drinfeldU (q := q) (ℓ := ℓ) 𝐟
  rw [SmallR.comul_F, mul_add, map_add, drinfeldMap_mul_tmul, drinfeldMap_mul_tmul,
    HopfAlgebra.antipode_one, antipode_F, Small.counit_toSmall_gen, ← drinfeldU_eq] at h
  simp only [counitGen, zero_smul, one_mul, neg_mul_small] at h
  exact add_neg_eq_zero.mp h.symm

/-- `K⁻¹` commutes with `u`. -/
theorem commute_Kinv_drinfeldU : Commute 𝐤ᵢ (drinfeldU q ℓ) := by
  show _ = _
  calc 𝐤ᵢ * drinfeldU q ℓ = 𝐤ᵢ * drinfeldU q ℓ * 𝐤 * 𝐤ᵢ := by
        rw [mul_assoc _ 𝐤, SmallR.K_mul_Kinv', mul_one]
    _ = drinfeldU q ℓ * 𝐤ᵢ := by rw [Kinv_drinfeldU_K]

omit [IsSmallRoot q ℓ] in
/-- An element commuting with `K` commutes with `K⁻¹`. -/
theorem commute_K_of_Kinv {a : SmallU q ℓ} (h : Commute a 𝐤) : Commute a 𝐤ᵢ := by
  show _ = _
  calc a * 𝐤ᵢ = 𝐤ᵢ * (𝐤 * a) * 𝐤ᵢ := by rw [← mul_assoc, SmallR.Kinv_mul_K', one_mul]
    _ = 𝐤ᵢ * a := by rw [← h.eq, mul_assoc, mul_assoc, SmallR.K_mul_Kinv', mul_one]

/-- `v = K⁻¹ u` commutes with each generator. -/
theorem ribbonV_commute_gen (g : Gen) : Commute (ribbonV q ℓ) (toSmall q ℓ (gen g)) := by
  have hK : Commute (ribbonV q ℓ) 𝐤 := by
    show _ = _
    rw [ribbonV, Kinv_drinfeldU_K, ← mul_assoc, SmallR.K_mul_Kinv', one_mul]
  cases g with
  | K => exact hK
  | Kinv => exact commute_K_of_Kinv hK
  | E => show _ = _; rw [ribbonV, Kinv_drinfeldU_E, mul_assoc]
  | F =>
    show _ = _
    rw [ribbonV, mul_assoc, drinfeldU_F]
    simp only [← mul_assoc, SmallR.Kinv_mul_K', one_mul]
    rw [mul_assoc, ← commute_Kinv_drinfeldU.eq, mul_assoc]

end SmallDrinfeld

open SmallDrinfeld in
/-- The candidate ribbon element `v = K⁻¹ u` is central. -/
theorem ribbonV_commute [IsSmallRoot q ℓ] (x : SmallU q ℓ) : Commute (ribbonV q ℓ) x :=
  commute_small_of_gen ribbonV_commute_gen x

namespace SmallDrinfeld

/-- `K⁻¹` in `u_q(sl₂)`. -/
local notation "𝐤ᵢ" => toSmall q ℓ (gen Gen.Kinv)
/-- `K` in `u_q(sl₂)`. -/
local notation "𝐤" => toSmall q ℓ (gen Gen.K)

variable [IsSmallRoot q ℓ]

/-- `u y = K y K⁻¹ u`. -/
theorem drinfeldU_mul (y : SmallU q ℓ) : drinfeldU q ℓ * y = 𝐤 * y * 𝐤ᵢ * drinfeldU q ℓ := by
  have hu : drinfeldU q ℓ = 𝐤 * ribbonV q ℓ := by
    rw [ribbonV, ← mul_assoc, SmallR.K_mul_Kinv', one_mul]
  conv_lhs => rw [hu]
  rw [mul_assoc, (ribbonV_commute y).eq, ribbonV]
  simp only [mul_assoc]

/-- `Λ(s ⊗ t) = K⁻¹ S(t) K s`. -/
def lambdaMap : SmallU q ℓ ⊗[k] SmallU q ℓ →ₗ[k] SmallU q ℓ :=
  LinearMap.mul' k (SmallU q ℓ) ∘ₗ map (LinearMap.mulLeft k 𝐤ᵢ ∘ₗ LinearMap.mulRight k 𝐤 ∘ₗ
    HopfAlgebra.antipode k) LinearMap.id ∘ₗ (TensorProduct.comm k _ _).toLinearMap

/-- `u Λ(w) = Γ(R w)`. -/
theorem drinfeldU_mul_lambdaMap (w : SmallU q ℓ ⊗[k] SmallU q ℓ) :
    drinfeldU q ℓ * lambdaMap (q := q) (ℓ := ℓ) w =
      drinfeldMap k (SmallU q ℓ) (rMatrix q ℓ * w) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul s t =>
    rw [drinfeldMap_mul_tmul, ← drinfeldU_eq]
    simp only [lambdaMap, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
      comm_tmul, map_tmul, LinearMap.id_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, LinearMap.mul'_apply]
    rw [← mul_assoc, drinfeldU_mul]
    simp only [← mul_assoc, SmallR.K_mul_Kinv', one_mul]
    simp only [mul_assoc, SmallR.K_mul_Kinv', one_mul]
  | add x y hx hy => rw [map_add, mul_add, hx, hy, mul_add, map_add]

/-- `u` has a right inverse. -/
theorem drinfeldU_mul_eq_one : ∃ w : SmallU q ℓ, drinfeldU q ℓ * w = 1 := by
  obtain ⟨U, hU⟩ := rMatrix_isUnit (q := q) (ℓ := ℓ)
  refine ⟨lambdaMap (q := q) (ℓ := ℓ) (↑U⁻¹ : SmallU q ℓ ⊗[k] SmallU q ℓ), ?_⟩
  rw [drinfeldU_mul_lambdaMap, ← hU, Units.mul_inv, Algebra.TensorProduct.one_def,
    drinfeldMap_tmul, HopfAlgebra.antipode_one, one_mul]

end SmallDrinfeld

open SmallDrinfeld in
/-- The Drinfeld element of `u_q(sl₂)` is a unit. -/
theorem drinfeldU_isUnit [IsSmallRoot q ℓ] : IsUnit (drinfeldU q ℓ) := by
  have := IsArtinianRing.of_finite k (SmallU q ℓ)
  obtain ⟨w, hw⟩ := drinfeldU_mul_eq_one (q := q) (ℓ := ℓ)
  exact ⟨Units.mkOfMulEqOne _ _ hw, rfl⟩

open SmallDrinfeld in
/-- Drinfeld's theorem for `u_q(sl₂)` (EGNO Proposition 8.9.5): `S²(x) u = u x`, i.e.
`S²(x) = u x u⁻¹`. -/
theorem antipode_antipode_mul_drinfeldU [IsSmallRoot q ℓ] (x : SmallU q ℓ) :
    HopfAlgebra.antipode k (HopfAlgebra.antipode k x) * drinfeldU q ℓ = drinfeldU q ℓ * x := by
  rw [antipode_antipode_small, drinfeldU_mul]

/-- The candidate ribbon element `v = K⁻¹ u` of `u_q(sl₂)` is a unit. -/
theorem ribbonV_isUnit [IsSmallRoot q ℓ] : IsUnit (ribbonV q ℓ) := by
  refine IsUnit.mul ⟨⟨toSmall q ℓ (gen .Kinv), toSmall q ℓ (gen .K), SmallR.Kinv_mul_K',
    SmallR.K_mul_Kinv'⟩, rfl⟩ drinfeldU_isUnit

end UqSl2
