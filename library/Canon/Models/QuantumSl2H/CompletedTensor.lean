import Canon.Models.QuantumSl2H.CompletedApprox

noncomputable section

open TensorProduct PowerSeries

namespace UhSl2

local notation "𝔥" => Ideal.span {(PowerSeries.X : PowerSeries ℚ)}

namespace Completed

attribute [local instance] psAlgebra

variable {B : Type*} [Ring B] [Algebra ℚ B] {C' : Type*} [Ring C'] [Algebra ℚ C']

theorem map_algebraMap_commute (c : ℚ⟦X⟧) (z : B⟦X⟧) :
    Commute (PowerSeries.map (algebraMap ℚ B) c) z := by
  change _ = _
  ext n
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul, ← Finset.Nat.sum_antidiagonal_swap]
  simp only [Prod.fst_swap, PowerSeries.coeff_map, Prod.snd_swap, Algebra.commutes]

variable (B C') in
/-- `x ↦ x ⊗ 1`, coefficientwise, `B⟦h⟧ → (B ⊗ C)⟦h⟧`. -/
abbrev mapL : B⟦X⟧ →+* (B ⊗[ℚ] C')⟦X⟧ :=
  PowerSeries.map Algebra.TensorProduct.includeLeftRingHom

variable (B C') in
/-- `y ↦ 1 ⊗ y`, coefficientwise, `C⟦h⟧ → (B ⊗ C)⟦h⟧`. -/
abbrev mapR : C'⟦X⟧ →+* (B ⊗[ℚ] C')⟦X⟧ :=
  PowerSeries.map (Algebra.TensorProduct.includeRight : C' →ₐ[ℚ] B ⊗[ℚ] C').toRingHom

theorem mapL_algebraMap (c : ℚ⟦X⟧) :
    mapL B C' (PowerSeries.map (algebraMap ℚ B) c) =
      PowerSeries.map (algebraMap ℚ (B ⊗[ℚ] C')) c := by
  ext n
  simp [Algebra.TensorProduct.algebraMap_apply]

theorem mapR_algebraMap (c : ℚ⟦X⟧) :
    mapR B C' (PowerSeries.map (algebraMap ℚ C') c) =
      PowerSeries.map (algebraMap ℚ (B ⊗[ℚ] C')) c := by
  ext n
  simp

theorem mapL_commute (x : B⟦X⟧) (y : C'⟦X⟧) : Commute (mapL B C' x) (mapR B C' y) := by
  change _ = _
  ext n
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul, ← Finset.Nat.sum_antidiagonal_swap]
  simp [Algebra.TensorProduct.tmul_mul_tmul]

variable (B C') in
/-- `conv x y = (x ⊗ 1)(1 ⊗ y) = Σ hⁱ⁺ʲ xᵢ ⊗ yⱼ`, bilinear over `ℚ⟦h⟧`. -/
def conv : B⟦X⟧ →ₗ[ℚ⟦X⟧] C'⟦X⟧ →ₗ[ℚ⟦X⟧] (B ⊗[ℚ] C')⟦X⟧ :=
  LinearMap.mk₂ ℚ⟦X⟧ (fun x y => mapL B C' x * mapR B C' y)
    (fun _ _ _ => by rw [map_add, add_mul])
    (fun c x y => by rw [smul_def', smul_def', map_mul, mapL_algebraMap, mul_assoc])
    (fun _ _ _ => by rw [map_add, mul_add])
    (fun c x y => by
      rw [smul_def', smul_def', map_mul, mapR_algebraMap, ← mul_assoc,
        ← (map_algebraMap_commute c _).eq, mul_assoc])

theorem conv_apply (x : B⟦X⟧) (y : C'⟦X⟧) : conv B C' x y = mapL B C' x * mapR B C' y := rfl

theorem coeff_conv (x : B⟦X⟧) (y : C'⟦X⟧) (k : ℕ) :
    coeff k (conv B C' x y) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, coeff p.1 x ⊗ₜ[ℚ] coeff p.2 y := by
  rw [conv_apply, PowerSeries.coeff_mul]
  simp [Algebra.TensorProduct.tmul_mul_tmul]

theorem conv_C (b : B) (c : C') : conv B C' (C b) (C c) = C (b ⊗ₜ c) := by
  rw [conv_apply, map_C, map_C, ← map_mul]
  simp [Algebra.TensorProduct.tmul_mul_tmul]

theorem conv_mul (x x' : B⟦X⟧) (y y' : C'⟦X⟧) :
    conv B C' (x * x') (y * y') = conv B C' x y * conv B C' x' y' := by
  simp only [conv_apply, map_mul, mul_assoc]
  congr 1
  rw [← mul_assoc, (mapL_commute x' y).eq, mul_assoc]

theorem tmul_mem_left {M N : Type*} [AddCommGroup M] [Module ℚ⟦X⟧ M] [AddCommGroup N]
    [Module ℚ⟦X⟧ N] {n : ℕ} {m : M} (hm : m ∈ (𝔥 ^ n • ⊤ : Submodule ℚ⟦X⟧ M)) (m' : N) :
    m ⊗ₜ[ℚ⟦X⟧] m' ∈ (𝔥 ^ n • ⊤ : Submodule ℚ⟦X⟧ (M ⊗[ℚ⟦X⟧] N)) := by
  obtain ⟨m₀, rfl⟩ := mem_pow_smul_top.1 hm
  rw [← smul_tmul']
  exact pow_smul_mem le_rfl _

theorem tmul_mem_right {M N : Type*} [AddCommGroup M] [Module ℚ⟦X⟧ M] [AddCommGroup N]
    [Module ℚ⟦X⟧ N] {n : ℕ} (m : M) {m' : N} (hm : m' ∈ (𝔥 ^ n • ⊤ : Submodule ℚ⟦X⟧ N)) :
    m ⊗ₜ[ℚ⟦X⟧] m' ∈ (𝔥 ^ n • ⊤ : Submodule ℚ⟦X⟧ (M ⊗[ℚ⟦X⟧] N)) := by
  obtain ⟨m₀, rfl⟩ := mem_pow_smul_top.1 hm
  rw [tmul_smul]
  exact pow_smul_mem le_rfl _

namespace Approx

variable {M N : Type*} [AddCommGroup M] [Module ℚ⟦X⟧ M] [AddCommGroup N] [Module ℚ⟦X⟧ N]

/-- `j ⊗ j : B ⊗ C → M ⊗ N`. -/
def inclTensor (D₁ : Approx B M) (D₂ : Approx C' N) : B ⊗[ℚ] C' →+ M ⊗[ℚ⟦X⟧] N :=
  TensorProduct.liftAddHom
    (AddMonoidHom.mk' (fun b => AddMonoidHom.mk' (fun c => D₁.incl b ⊗ₜ D₂.incl c)
      fun _ _ => by rw [map_add, tmul_add])
      fun _ _ => by ext; simp [add_tmul])
    fun q b c => by simp [D₁.incl_smul, D₂.incl_smul, smul_tmul]

theorem inclTensor_tmul (D₁ : Approx B M) (D₂ : Approx C' N) (b : B) (c : C') :
    inclTensor D₁ D₂ (b ⊗ₜ c) = D₁.incl b ⊗ₜ D₂.incl c :=
  rfl

theorem part_sub_mem (D₁ : Approx B M) (D₂ : Approx C' N) (n : ℕ) (x : B⟦X⟧) (y : C'⟦X⟧) :
    part D₁.incl n x ⊗ₜ part D₂.incl n y - part (inclTensor D₁ D₂) n (conv B C' x y) ∈
      (𝔥 ^ n • ⊤ : Submodule ℚ⟦X⟧ (M ⊗[ℚ⟦X⟧] N)) := by
  have h1 : part D₁.incl n x ⊗ₜ[ℚ⟦X⟧] part D₂.incl n y = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
      (X ^ (i + j) : ℚ⟦X⟧) • (D₁.incl (coeff i x) ⊗ₜ[ℚ⟦X⟧] D₂.incl (coeff j y)) := by
    rw [part, part, sum_tmul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [tmul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [tmul_smul, ← smul_tmul', smul_smul, ← pow_add, add_comm]
  have h2 : part (inclTensor D₁ D₂) n (conv B C' x y) = ∑ k ∈ Finset.range n,
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
        (X ^ (p.1 + p.2) : ℚ⟦X⟧) • (D₁.incl (coeff p.1 x) ⊗ₜ[ℚ⟦X⟧] D₂.incl (coeff p.2 y)) := by
    simp only [part, coeff_conv, map_sum, Finset.smul_sum, inclTensor_tmul]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal.1 hp]
  rw [h1, h2]
  exact sum_sq_sub_sum_antidiagonal_mem (𝔥 ^ n • ⊤ : Submodule ℚ⟦X⟧ (M ⊗[ℚ⟦X⟧] N)).toAddSubgroup _ n
    fun i j h => pow_smul_mem h _

/-- `M ⊗ N ≈ (B ⊗ C)⟦h⟧`, `m ⊗ n ↦ conv (φ m) (φ n)`, `j (b ⊗ c) = j b ⊗ j c`. -/
def tensor (D₁ : Approx B M) (D₂ : Approx C' N) : Approx (B ⊗[ℚ] C') (M ⊗[ℚ⟦X⟧] N) where
  toFun := TensorProduct.lift ((conv B C').compl₁₂ D₁.toFun D₂.toFun)
  incl := inclTensor D₁ D₂
  incl_smul q t := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul b c => rw [smul_tmul', inclTensor_tmul, inclTensor_tmul, D₁.incl_smul, smul_tmul']
    | add s t hs ht => rw [smul_add, map_add, hs, ht, map_add, smul_add]
  toFun_incl t := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul b c => simp [inclTensor_tmul, D₁.toFun_incl, D₂.toFun_incl, conv_C]
    | add s t hs ht => rw [map_add, map_add, hs, ht, map_add]
  sub_part_mem n t := by
    induction t using TensorProduct.induction_on with
    | zero => simp [part]
    | tmul m m' =>
      rw [lift.tmul, LinearMap.compl₁₂_apply]
      have e : m ⊗ₜ[ℚ⟦X⟧] m' - part (inclTensor D₁ D₂) n (conv B C' (D₁.toFun m) (D₂.toFun m')) =
          (m - part D₁.incl n (D₁.toFun m)) ⊗ₜ m' +
            part D₁.incl n (D₁.toFun m) ⊗ₜ (m' - part D₂.incl n (D₂.toFun m')) +
            (part D₁.incl n (D₁.toFun m) ⊗ₜ part D₂.incl n (D₂.toFun m') -
              part (inclTensor D₁ D₂) n (conv B C' (D₁.toFun m) (D₂.toFun m'))) := by
        rw [sub_tmul, tmul_sub]; abel
      rw [e]
      exact add_mem (add_mem (tmul_mem_left (D₁.sub_part_mem n m) _)
        (tmul_mem_right _ (D₂.sub_part_mem n m'))) (part_sub_mem D₁ D₂ n _ _)
    | add s t hs ht =>
      rw [map_add, part_add]
      convert add_mem hs ht using 1
      abel

theorem tensor_toFun_tmul (D₁ : Approx B M) (D₂ : Approx C' N) (m : M) (m' : N) :
    (tensor D₁ D₂).toFun (m ⊗ₜ m') = conv B C' (D₁.toFun m) (D₂.toFun m') :=
  rfl

end Approx

end Completed

end UhSl2
