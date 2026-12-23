import Canon.Models.QuantumSl2H.CompletedBase
import Canon.RingTheory.HopfAlgebra.Topological.Quasitriangular

noncomputable section

open TensorProduct PowerSeries

namespace UhSl2

local notation "𝔥" => Ideal.span {(PowerSeries.X : PowerSeries ℚ)}

namespace Completed

attribute [local instance] psAlgebra

variable {B : Type*} [Ring B] [Algebra ℚ B] {M : Type*} [AddCommGroup M] [Module ℚ⟦X⟧ M]

theorem coeff_sum_X_pow_smul_C (y : B⟦X⟧) {n k : ℕ} (hk : k < n) :
    coeff k (∑ i ∈ Finset.range n, (X ^ i : ℚ⟦X⟧) • C (coeff i y)) = coeff k y := by
  simp only [map_sum, X_pow_smul, coeff_X_pow_mul', coeff_C]
  rw [Finset.sum_eq_single k]
  · simp
  · intro i _ hik
    split_ifs with h1 h2 <;> first | rfl | omega
  · simp [hk]

theorem map_mem_pow_smul_top {N : Type*} [AddCommGroup N] [Module ℚ⟦X⟧ N] (f : M →ₗ[ℚ⟦X⟧] N)
    {n : ℕ} {m : M} (hm : m ∈ (𝔥 ^ n • ⊤ : Submodule ℚ⟦X⟧ M)) :
    f m ∈ (𝔥 ^ n • ⊤ : Submodule ℚ⟦X⟧ N) := by
  obtain ⟨m', rfl⟩ := mem_pow_smul_top.1 hm
  rw [map_smul]
  exact pow_smul_mem le_rfl _

namespace Approx

variable (D : Approx B M)

/-- The limit `lim_n Σ_{k<n} hᵏ j(yₖ) ∈ M̂`. -/
def lim (y : B⟦X⟧) : AdicCompletion 𝔥 M :=
  AdicCompletion.mk 𝔥 M (AdicCompletion.AdicCauchySequence.mk 𝔥 M (fun n => part D.incl n y)
    fun n => by rw [SModEq.sub_mem]; exact part_succ_sub _ _ _)

theorem lim_val (y : B⟦X⟧) (n : ℕ) :
    (D.lim y).val n = Submodule.Quotient.mk (part D.incl n y) :=
  rfl

theorem toFun_part_sub_mem (n : ℕ) (y : B⟦X⟧) :
    D.toFun (part D.incl n y) - y ∈ (𝔥 ^ n • ⊤ : Submodule ℚ⟦X⟧ B⟦X⟧) := by
  rw [mem_pow_smul_top_iff]
  intro k hk
  simp only [part, map_sum, map_smul, D.toFun_incl, map_sub, coeff_sum_X_pow_smul_C y hk,
    sub_self]

/-- The linear map `M̂ → B⟦h⟧` induced by `φ`. -/
def toCompletion : AdicCompletion 𝔥 M →ₗ[ℚ⟦X⟧] B⟦X⟧ :=
  haveI := isAdicComplete (B := B)
  (AdicCompletion.ofLinearEquiv 𝔥 B⟦X⟧).symm.toLinearMap ∘ₗ
    CompletedTensorProduct.map (k := ℚ) D.toFun

theorem toCompletion_of (m : M) : D.toCompletion (AdicCompletion.of 𝔥 M m) = D.toFun m := by
  have := isAdicComplete (B := B)
  simp [toCompletion, CompletedTensorProduct.map, AdicCompletion.map_of,
    AdicCompletion.ofLinearEquiv_symm_of]

theorem toCompletion_sub_mem {x : AdicCompletion 𝔥 M} {n : ℕ} {m : M}
    (hx : x.val n = Submodule.Quotient.mk m) :
    D.toCompletion x - D.toFun m ∈ (𝔥 ^ n • ⊤ : Submodule ℚ⟦X⟧ B⟦X⟧) := by
  have := isAdicComplete (B := B)
  have h := congrArg (fun z : AdicCompletion 𝔥 B⟦X⟧ => z.val n)
    (AdicCompletion.of_ofLinearEquiv_symm 𝔥 (CompletedTensorProduct.map (k := ℚ) D.toFun x))
  simp only [AdicCompletion.of_apply, CompletedTensorProduct.map,
    LinearMap.coe_restrictScalars, AdicCompletion.map_val_apply, hx] at h
  rw [← Submodule.Quotient.eq]
  exact h

theorem lim_toCompletion (x : AdicCompletion 𝔥 M) : D.lim (D.toCompletion x) = x := by
  ext n
  obtain ⟨m, hm⟩ := Submodule.Quotient.mk_surjective _ (x.val n)
  rw [lim_val, part_congr D.incl (D.toCompletion_sub_mem hm.symm), ← hm,
    Submodule.Quotient.eq, ← neg_mem_iff, neg_sub]
  exact D.sub_part_mem n m

theorem toCompletion_lim (y : B⟦X⟧) : D.toCompletion (D.lim y) = y := by
  ext k
  have h1 := D.toCompletion_sub_mem (D.lim_val y (k + 1))
  rw [coeff_eq_of_sub_mem h1 (Nat.lt_succ_self k),
    coeff_eq_of_sub_mem (D.toFun_part_sub_mem (k + 1) y) (Nat.lt_succ_self k)]

/-- `M̂ ≃ B⟦h⟧`, induced by an approximation `φ : M → B⟦h⟧`. -/
def equiv : AdicCompletion 𝔥 M ≃ₗ[ℚ⟦X⟧] B⟦X⟧ :=
  { D.toCompletion with
    invFun := D.lim
    left_inv := D.lim_toCompletion
    right_inv := D.toCompletion_lim }

theorem equiv_of (m : M) : D.equiv (AdicCompletion.of 𝔥 M m) = D.toFun m :=
  D.toCompletion_of m

theorem equiv_sub_mem {x : AdicCompletion 𝔥 M} {n : ℕ} {m : M}
    (hx : x.val n = Submodule.Quotient.mk m) :
    D.equiv x - D.toFun m ∈ (𝔥 ^ n • ⊤ : Submodule ℚ⟦X⟧ B⟦X⟧) :=
  D.toCompletion_sub_mem hx

end Approx

variable (B) in
/-- `B⟦h⟧` approximates itself (`φ = id`, `j = C`). -/
def Approx.self : Approx B B⟦X⟧ where
  toFun := LinearMap.id
  incl := (C : B →+* B⟦X⟧).toAddMonoidHom
  incl_smul q b := by
    change C (q • b) = PowerSeries.map (algebraMap ℚ B) (C q) * C b
    rw [map_C, ← map_mul, Algebra.smul_def]
  toFun_incl _ := rfl
  sub_part_mem n y := by
    rw [mem_pow_smul_top_iff]
    intro k hk
    rw [map_sub, LinearMap.id_apply]
    exact sub_eq_zero.2 (coeff_sum_X_pow_smul_C y hk).symm

end Completed

end UhSl2
