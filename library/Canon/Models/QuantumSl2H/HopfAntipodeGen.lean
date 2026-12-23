import Canon.Models.QuantumSl2H.HopfAntipodeCas

noncomputable section

open PowerSeries

namespace UhSl2

local notation "𝔥" => Ideal.span {(PowerSeries.X : PowerSeries ℚ)}

namespace HopfAux

open Deform

variable (Λ : UU →ₗ[ℚ⟦X⟧] UU)
  (hmul : ∀ (N : ℕ) (a b : UU), Λ a ∈ (𝔥 ^ N • ⊤ : Submodule ℚ⟦X⟧ UU) →
    Λ b ∈ (𝔥 ^ N • ⊤ : Submodule ℚ⟦X⟧ UU) → Λ (a * b) ∈ (𝔥 ^ N • ⊤ : Submodule ℚ⟦X⟧ UU))
  (h1 : Λ 1 = 0)

include hmul h1 in
theorem lin_mem_of_gen (N : ℕ)
    (hE : Λ E ∈ (𝔥 ^ N • ⊤ : Submodule ℚ⟦X⟧ UU))
    (hH : Λ H ∈ (𝔥 ^ N • ⊤ : Submodule ℚ⟦X⟧ UU))
    (hF : Λ Fc ∈ (𝔥 ^ N • ⊤ : Submodule ℚ⟦X⟧ UU)) (y : UU) :
    Λ y ∈ (𝔥 ^ N • ⊤ : Submodule ℚ⟦X⟧ UU) := by
  set I := (𝔥 ^ N • ⊤ : Submodule ℚ⟦X⟧ UU)
  have halg : ∀ r : ℚ, Λ (C (algebraMap ℚ U r)) ∈ I := by
    intro r
    rw [← map_C (algebraMap ℚ U) r]
    change Λ (algebraMap ℚ⟦X⟧ UU (C r)) ∈ I
    rw [Algebra.algebraMap_eq_smul_one, map_smul, h1, smul_zero]
    exact zero_mem _
  have hι : ∀ x : L, Λ (C (UniversalEnvelopingAlgebra.ι ℚ x)) ∈ I := by
    intro x
    have hx : C (UniversalEnvelopingAlgebra.ι ℚ x) = C (algebraMap ℚ U (x.1 0 0)) * H +
        C (algebraMap ℚ U (x.1 0 1)) * E + C (algebraMap ℚ U (x.1 1 0)) * Fc := by
      conv_lhs => rw [sl2_decomp x]
      simp only [map_add, map_smul, Algebra.smul_def, map_mul]
      rfl
    rw [hx, map_add, map_add]
    refine add_mem (add_mem ?_ ?_) ?_
    · exact hmul N _ _ (halg _) hH
    · exact hmul N _ _ (halg _) hE
    · exact hmul N _ _ (halg _) hF
  have hC : ∀ u : U, Λ (C u) ∈ I := by
    intro u
    have hs : Function.Surjective (UniversalEnvelopingAlgebra.mkAlgHom ℚ L) :=
      RingCon.mkₐ_surjective _
    obtain ⟨t, rfl⟩ := hs u
    induction t using TensorAlgebra.induction with
    | algebraMap r => rw [AlgHom.commutes]; exact halg r
    | ι x => exact hι x
    | mul a b ha hb => rw [map_mul, map_mul]; exact hmul N _ _ ha hb
    | add a b ha hb => rw [map_add, map_add, map_add]; exact add_mem ha hb
  rw [UU_decomp N y, map_add]
  refine add_mem ?_ ?_
  · rw [map_sum]
    refine Submodule.sum_mem _ fun n _ => ?_
    have : monomial n (coeff n y) = (X : ℚ⟦X⟧) ^ n • C (coeff n y) := by
      rw [Algebra.smul_def, map_pow, show algebraMap ℚ⟦X⟧ UU X = X from map_X _, X_pow_eq,
        ← monomial_zero_eq_C_apply, monomial_mul_monomial, add_zero, one_mul]
    rw [this, map_smul]
    exact Submodule.smul_mem _ _ (hC _)
  · rw [show (X : UU) ^ N = algebraMap ℚ⟦X⟧ UU ((X : ℚ⟦X⟧) ^ N) by
      rw [map_pow, show algebraMap ℚ⟦X⟧ UU X = X from map_X _], ← Algebra.smul_def, map_smul]
    exact Deform.mem_pow_smul_top.mpr ⟨_, rfl⟩

include hmul h1 in
theorem lin_mem_all (hE : Λ E = 0) (hF : Λ Fq = 0) (hH : Λ H = 0) (N : ℕ) (y : UU) :
    Λ y ∈ (𝔥 ^ N • ⊤ : Submodule ℚ⟦X⟧ UU) := by
  induction N generalizing y with
  | zero => simp
  | succ N ih =>
    refine lin_mem_of_gen Λ hmul h1 (N + 1) (by rw [hE]; exact zero_mem _)
      (by rw [hH]; exact zero_mem _) ?_ y
    obtain ⟨w, hw⟩ := (Deform.mem_pow_smul_top (N := 1)).mp (by simpa using Fq_sub_mem)
    obtain ⟨z, hz⟩ := Deform.mem_pow_smul_top.mp (ih w)
    have hFc : Fc = Fq - (X : ℚ⟦X⟧) ^ 1 • w := by rw [hw]; abel
    refine Deform.mem_pow_smul_top.mpr ⟨-z, ?_⟩
    rw [hFc, map_sub, map_smul, hF, zero_sub, ← hz, smul_smul, ← pow_add, smul_neg, add_comm]

include hmul h1 in
/-- A linear law closed under products and holding on `1, E, F, H` holds on `𝕌`. -/
theorem lin_eq_zero (hE : Λ E = 0) (hF : Λ Fq = 0) (hH : Λ H = 0) : Λ = 0 := by
  ext1 y
  exact IsHausdorff.haus' (I := 𝔥) _ fun n =>
    SModEq.zero.mpr (lin_mem_all Λ hmul h1 hE hF hH n y)

end HopfAux

end UhSl2
