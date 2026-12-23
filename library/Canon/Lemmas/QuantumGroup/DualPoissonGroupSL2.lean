/-
The dual Poisson group of the adjoint group of `𝔰𝔩₂` and the standard r-matrix of `𝔰𝔩₂`.
-/
import Canon.Lemmas.Gauge.SerreA1Coordinates
import Canon.QuantumGroup.DualPoissonGroup

/-!
# The dual Poisson group of `𝔰𝔩₂`

For `𝔰𝔩₂` the two unipotent groups are lines and a torus element is fixed by its value at the
simple root, so the pairs of the dual group are closed under products and have inverses in it.

## Main results

* `CartanMatrix.isClassicalYangBaxter_standard_A1`: `E ⊗ F + H ⊗ H / 4` solves the classical
  Yang–Baxter equation.
* `CartanMatrix.mul_mem_dualGroup_A1`: the dual group of `𝔰𝔩₂` is closed under products.
* `CartanMatrix.exists_inverse_mem_dualGroup_A1`: it contains the inverse of each of its elements.
-/

open TensorProduct

noncomputable section

namespace CartanMatrix

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The standard r-matrix of `𝔰𝔩₂` solves the classical Yang–Baxter equation. -/
theorem isClassicalYangBaxter_standard_A1 :
    LieAlgebra.IsClassicalYangBaxter ℂ
      (serreE (A 1) 0 ⊗ₜ[ℂ] serreF (A 1) 0 +
        (4⁻¹ : ℂ) • (serreH (A 1) 0 ⊗ₜ[ℂ] serreH (A 1) 0)) := by
  obtain ⟨h1, h2, h3⟩ := Gauge.serreA1_relations
  have h4 : ⁅serreE (A 1) 0, serreH (A 1) 0⁆ = (-2 : ℂ) • serreE (A 1) 0 := by
    rw [← lie_skew, h1, neg_smul]
  have h5 : ⁅serreF (A 1) 0, serreH (A 1) 0⁆ = (2 : ℂ) • serreF (A 1) 0 := by
    rw [← lie_skew, h2, neg_smul, neg_neg]
  have h6 : ⁅serreF (A 1) 0, serreE (A 1) 0⁆ = -(serreH (A 1) 0) := by rw [← lie_skew, h3]
  simp only [LieAlgebra.IsClassicalYangBaxter, LieAlgebra.classicalYangBaxter,
    TensorProduct.add_tmul, TensorProduct.tmul_add, ← TensorProduct.smul_tmul',
    TensorProduct.tmul_smul, map_add, map_smul, LinearMap.add_apply, LinearMap.coe_comp,
    Function.comp_apply, LinearEquiv.coe_coe, tensorTensorTensorComm_tmul,
    LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, assoc_tmul, assoc_symm_tmul,
    LieModuleHom.coe_toLinearMap, LieModule.toModuleHom_apply, h1, h2, h4, h5, h6, lie_self,
    map_zero, smul_zero, smul_add, smul_smul, TensorProduct.zero_tmul, TensorProduct.tmul_zero,
    TensorProduct.neg_tmul, TensorProduct.tmul_neg]
  module

/-- For a vector `x` with `(ad x)³ = 0` the exponential of `a ad x`. -/
def adExpLine (x : Matrix.ToLieAlgebra ℂ (A 1)) (a : ℂ) :
    Module.End ℂ (Matrix.ToLieAlgebra ℂ (A 1)) :=
  1 + a • LieAlgebra.ad ℂ _ x + (a ^ 2 / 2) • LieAlgebra.ad ℂ _ x ^ 2

/-- The exponentials along a line compose additively. -/
theorem adExpLine_mul {x : Matrix.ToLieAlgebra ℂ (A 1)}
    (hx : LieAlgebra.ad ℂ _ x ^ 3 = 0) (a b : ℂ) :
    adExpLine x a * adExpLine x b = adExpLine x (a + b) := by
  set X := LieAlgebra.ad ℂ (Matrix.ToLieAlgebra ℂ (A 1)) x with hX
  have h11 : X * X = X ^ 2 := (sq X).symm
  have h12 : X * X ^ 2 = 0 := by rw [← pow_succ', hx]
  have h21 : X ^ 2 * X = 0 := by rw [← pow_succ, hx]
  have h22 : X ^ 2 * X ^ 2 = 0 := by rw [← h11, mul_assoc X X, h11, h12, mul_zero]
  simp only [adExpLine, ← hX, mul_add, add_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
    h11, h12, h21, h22, smul_zero, add_zero]
  module

/-- An element of a nilradical line with nilpotent `ad` exponentiates to the line exponential. -/
theorem isUnipotentElement_line_iff {n : LieSubalgebra ℂ (Matrix.ToLieAlgebra ℂ (A 1))}
    {x : Matrix.ToLieAlgebra ℂ (A 1)} (hx : x ∈ n)
    (hn : ∀ y ∈ n, ∃ a : ℂ, y = a • x) (h3 : LieAlgebra.ad ℂ _ x ^ 3 = 0)
    {u : Module.End ℂ (Matrix.ToLieAlgebra ℂ (A 1))} :
    IsUnipotentElement (A 1) n u ↔ ∃ a : ℂ, u = adExpLine x a := by
  let : Module ℚ (Module.End ℂ (Matrix.ToLieAlgebra ℂ (A 1))) :=
    Module.compHom _ (algebraMap ℚ ℂ)
  have h3' : ∀ a : ℂ, LieAlgebra.ad ℂ (Matrix.ToLieAlgebra ℂ (A 1)) (a • x) ^ 3 = 0 :=
    fun a => by rw [map_smul, smul_pow, h3, smul_zero]
  have hq : ∀ (q : ℚ) (Y : Module.End ℂ (Matrix.ToLieAlgebra ℂ (A 1))),
      q • Y = (q : ℂ) • Y := fun _ _ => rfl
  have key : ∀ a : ℂ, IsNilpotent.exp (LieAlgebra.ad ℂ _ (a • x)) = adExpLine x a :=
    fun a => by
    rw [IsNilpotent.exp_eq_sum (h3' a)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hq, map_smul, adExpLine]
    norm_num [smul_pow, smul_smul]
    module
  constructor
  · rintro ⟨y, hy, -, rfl⟩
    obtain ⟨a, rfl⟩ := hn y hy
    exact ⟨a, key a⟩
  · rintro ⟨a, rfl⟩
    exact ⟨a • x, n.smul_mem a hx, ⟨3, h3' a⟩, (key a).symm⟩

/-- For `𝔰𝔩₂` the elements of `𝔫₊` are the multiples of `E`, those of `𝔫₋` those of `F`. -/
theorem exists_smul_of_mem_nilradical_A1 :
    (∀ y ∈ posNilradical (A 1), ∃ a : ℂ, y = a • (serreE (A 1) 0)) ∧
      ∀ y ∈ negNilradical (A 1), ∃ a : ℂ, y = a • (serreF (A 1) 0) := by
  constructor <;> intro x hx <;> induction hx using LieSubalgebra.lieSpan_induction with
  | mem y hy => obtain ⟨i, rfl⟩ := hy; exact ⟨1, by rw [Subsingleton.elim i 0, one_smul]⟩
  | zero => exact ⟨0, by rw [zero_smul]⟩
  | add y z _ _ hy hz =>
    obtain ⟨a, rfl⟩ := hy
    obtain ⟨b, rfl⟩ := hz
    exact ⟨a + b, (add_smul a b _).symm⟩
  | smul c y _ hy => obtain ⟨a, rfl⟩ := hy; exact ⟨c * a, smul_smul c a _⟩
  | lie y z _ _ hy hz =>
    obtain ⟨a, rfl⟩ := hy
    obtain ⟨b, rfl⟩ := hz
    exact ⟨0, by rw [smul_lie, lie_smul, lie_self, smul_zero, smul_zero, zero_smul]⟩

/-- The unipotent elements of `U₊` for `𝔰𝔩₂`. -/
theorem isUnipotentElement_pos_A1 {u : Module.End ℂ (Matrix.ToLieAlgebra ℂ (A 1))} :
    IsUnipotentElement (A 1) (posNilradical (A 1)) u ↔
      ∃ a : ℂ, u = adExpLine (serreE (A 1) 0) a :=
  isUnipotentElement_line_iff (LieSubalgebra.subset_lieSpan (Set.mem_range_self 0))
    exists_smul_of_mem_nilradical_A1.1 Gauge.serreA1_ad_E_pow_three

/-- The unipotent elements of `U₋` for `𝔰𝔩₂`. -/
theorem isUnipotentElement_neg_A1 {u : Module.End ℂ (Matrix.ToLieAlgebra ℂ (A 1))} :
    IsUnipotentElement (A 1) (negNilradical (A 1)) u ↔
      ∃ a : ℂ, u = adExpLine (serreF (A 1) 0) a :=
  isUnipotentElement_line_iff (LieSubalgebra.subset_lieSpan (Set.mem_range_self 0))
    exists_smul_of_mem_nilradical_A1.2 Gauge.serreA1_ad_F_pow_three

/-- A torus element of `𝔰𝔩₂` with value `1` is the identity. -/
theorem IsTorusElement.eq_one_A1 {c : Fin 1 → ℂˣ}
    {t : Module.End ℂ (Matrix.ToLieAlgebra ℂ (A 1))}
    (ht : IsTorusElement (A 1) c t) (hc : c 0 = 1) : t = 1 := by
  obtain ⟨-, -, h3⟩ := Gauge.serreA1_relations
  obtain ⟨a, b, d, -, -, -, hx⟩ := Gauge.exists_serreA1_coordinates
  have hE : t (serreE (A 1) 0) = (serreE (A 1) 0) := by rw [(ht.2 0).1, hc, Units.val_one, one_smul]
  have hF : t (serreF (A 1) 0) = (serreF (A 1) 0) := by
    rw [(ht.2 0).2, hc, inv_one, Units.val_one, one_smul]
  have hH : t (serreH (A 1) 0) = (serreH (A 1) 0) := by rw [← h3, ht.1, hE, hF]
  refine LinearMap.ext fun y => ?_
  rw [hx y, map_add, map_add, map_smul, map_smul, map_smul, hE, hF, hH]
  rfl

/-- Products of torus elements have the product values. -/
theorem IsTorusElement.mul {I : Type*} [DecidableEq I] {A : Matrix I I ℤ} {c d : I → ℂˣ}
    {t t' : Module.End ℂ (Matrix.ToLieAlgebra ℂ A)} (ht : IsTorusElement A c t)
    (ht' : IsTorusElement A d t') : IsTorusElement A (c * d) (t * t') := by
  refine ⟨fun x y => ?_, fun i => ⟨?_, ?_⟩⟩
  · rw [Module.End.mul_apply, ht'.1, ht.1]
    rfl
  · rw [Module.End.mul_apply, (ht'.2 i).1, map_smul, (ht.2 i).1, smul_smul, mul_comm]
    rfl
  · rw [Module.End.mul_apply, (ht'.2 i).2, map_smul, (ht.2 i).2, smul_smul, Pi.mul_apply,
      mul_inv, mul_comm (c i)⁻¹, Units.val_mul]

/-- A torus element moves a line exponential to the exponential at the scaled parameter. -/
theorem IsTorusElement.mul_adExpLine {c : Fin 1 → ℂˣ}
    {t : Module.End ℂ (Matrix.ToLieAlgebra ℂ (A 1))}
    (ht : IsTorusElement (A 1) c t)
    {x : Matrix.ToLieAlgebra ℂ (A 1)} {r : ℂ} (hx : t x = r • x) (a : ℂ) :
    t * adExpLine x a = adExpLine x (r * a) * t := by
  set X := LieAlgebra.ad ℂ (Matrix.ToLieAlgebra ℂ (A 1)) x with hX
  have h1 : t * X = r • X * t := LinearMap.ext fun y => by
    show t ⁅x, y⁆ = r • ⁅x, t y⁆
    rw [ht.1, hx, smul_lie]
  have h2 : t * X ^ 2 = r ^ 2 • X ^ 2 * t := by
    rw [sq X, ← mul_assoc, h1, mul_assoc, h1]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc, sq]
  simp only [adExpLine, ← hX, mul_add, add_mul, mul_smul_comm, h1, h2, smul_mul_assoc, smul_smul,
    mul_one, one_mul]
  module

/-- The dual group of `𝔰𝔩₂` is closed under products of pairs. -/
theorem mul_mem_dualGroup_A1 {p q : Module.End ℂ (Matrix.ToLieAlgebra ℂ (A 1)) ×
    Module.End ℂ (Matrix.ToLieAlgebra ℂ (A 1))}
    (hp : p ∈ dualGroup (A 1)) (hq : q ∈ dualGroup (A 1)) :
    p * q ∈ dualGroup (A 1) := by
  obtain ⟨c, u, t, v, t', hu, ht, hv, ht', rfl⟩ := hp
  obtain ⟨d, u₂, s, v₂, s', hu₂, hs, hv₂, hs', rfl⟩ := hq
  obtain ⟨a, rfl⟩ := isUnipotentElement_pos_A1.1 hu
  obtain ⟨b, rfl⟩ := isUnipotentElement_neg_A1.1 hv
  obtain ⟨a₂, rfl⟩ := isUnipotentElement_pos_A1.1 hu₂
  obtain ⟨b₂, rfl⟩ := isUnipotentElement_neg_A1.1 hv₂
  refine ⟨c * d, adExpLine (serreE (A 1) 0) (a + c 0 * a₂), t * s,
    adExpLine (serreF (A 1) 0) (b + c 0 * b₂), t' * s',
    isUnipotentElement_pos_A1.2 ⟨_, rfl⟩, ht.mul hs, isUnipotentElement_neg_A1.2 ⟨_, rfl⟩,
    ?_, ?_⟩
  · have h : (fun i => ((c * d) i)⁻¹) = (fun i => (c i)⁻¹) * fun i => (d i)⁻¹ :=
      funext fun i => mul_inv (c i) (d i)
    rw [h]
    exact ht'.mul hs'
  · rw [Prod.mk_mul_mk, ← adExpLine_mul Gauge.serreA1_ad_E_pow_three,
      ← adExpLine_mul Gauge.serreA1_ad_F_pow_three, mul_assoc, ← mul_assoc t,
      ht.mul_adExpLine (ht.2 0).1, mul_assoc, mul_assoc, ← mul_assoc t',
      ht'.mul_adExpLine (r := (c 0 : ℂ)) (by rw [(ht'.2 0).2, inv_inv]), mul_assoc]
    simp only [mul_assoc]

/-- The dual group of `𝔰𝔩₂` contains an inverse of each of its elements. -/
theorem exists_inverse_mem_dualGroup_A1
    {p : Module.End ℂ (Matrix.ToLieAlgebra ℂ (A 1)) ×
      Module.End ℂ (Matrix.ToLieAlgebra ℂ (A 1))}
    (hp : p ∈ dualGroup (A 1)) :
    ∃ q ∈ dualGroup (A 1), p * q = 1 ∧ q * p = 1 := by
  obtain ⟨c, u, t, v, t', hu, ht, hv, ht', rfl⟩ := hp
  obtain ⟨a, rfl⟩ := isUnipotentElement_pos_A1.1 hu
  obtain ⟨b, rfl⟩ := isUnipotentElement_neg_A1.1 hv
  have htt' : t * t' = 1 := (ht.mul ht').eq_one_A1 (mul_inv_cancel (c 0))
  have ht't : t' * t = 1 := (ht'.mul ht).eq_one_A1 (inv_mul_cancel (c 0))
  have hE' : t' (serreE (A 1) 0) = ((c 0)⁻¹ : ℂˣ).val • (serreE (A 1) 0) := (ht'.2 0).1
  have hF : t (serreF (A 1) 0) = ((c 0)⁻¹ : ℂˣ).val • (serreF (A 1) 0) := (ht.2 0).2
  have hF' : t' (serreF (A 1) 0) = (c 0 : ℂ) • (serreF (A 1) 0) := by rw [(ht'.2 0).2, inv_inv]
  refine ⟨(adExpLine (serreE (A 1) 0) (((c 0)⁻¹ : ℂˣ).val * -a) * t',
    adExpLine (serreF (A 1) 0) (((c 0)⁻¹ : ℂˣ).val * -b) * t),
    ⟨fun i => (c i)⁻¹, _, t', _, t,
      isUnipotentElement_pos_A1.2 ⟨_, rfl⟩, ht', isUnipotentElement_neg_A1.2 ⟨_, rfl⟩, ?_,
      rfl⟩, ?_, ?_⟩
  · simpa only [inv_inv] using ht
  · refine Prod.ext ?_ ?_
    · show adExpLine (serreE (A 1) 0) a * t * (adExpLine (serreE (A 1) 0) _ * t') = 1
      rw [mul_assoc, ← mul_assoc t, ht.mul_adExpLine (ht.2 0).1,
        mul_assoc (adExpLine (serreE (A 1) 0) _) t, htt',
        mul_one, adExpLine_mul Gauge.serreA1_ad_E_pow_three, ← mul_assoc, Units.mul_inv, one_mul,
        add_neg_cancel]
      simp [adExpLine]
    · show adExpLine (serreF (A 1) 0) b * t' * (adExpLine (serreF (A 1) 0) _ * t) = 1
      rw [mul_assoc, ← mul_assoc t', ht'.mul_adExpLine hF',
        mul_assoc (adExpLine (serreF (A 1) 0) _) t', ht't,
        mul_one, adExpLine_mul Gauge.serreA1_ad_F_pow_three, ← mul_assoc, Units.mul_inv, one_mul,
        add_neg_cancel]
      simp [adExpLine]
  · refine Prod.ext ?_ ?_
    · show adExpLine (serreE (A 1) 0) _ * t' * (adExpLine (serreE (A 1) 0) a * t) = 1
      rw [mul_assoc, ← mul_assoc t', ht'.mul_adExpLine hE',
        mul_assoc (adExpLine (serreE (A 1) 0) _) t', ht't,
        mul_one, adExpLine_mul Gauge.serreA1_ad_E_pow_three, mul_neg, neg_add_cancel]
      simp [adExpLine]
    · show adExpLine (serreF (A 1) 0) _ * t * (adExpLine (serreF (A 1) 0) b * t') = 1
      rw [mul_assoc, ← mul_assoc t, ht.mul_adExpLine hF,
        mul_assoc (adExpLine (serreF (A 1) 0) _) t, htt',
        mul_one, adExpLine_mul Gauge.serreA1_ad_F_pow_three, mul_neg, neg_add_cancel]
      simp [adExpLine]

end CartanMatrix

end
