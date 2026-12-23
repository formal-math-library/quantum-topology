import Canon.Lemmas.QuantumGroup.HalfTwist.Operator
import Canon.Lemmas.QuantumGroup.HalfTwist.UniversalRMatrix
import Canon.Lemmas.QuantumGroup.KMatrix.LongestBraid
import Canon.Lemmas.QuantumGroup.QuantumWeyl.Coproduct.Operator
import Canon.Lemmas.QuantumInvariant.WeightFormRing

/-!
# Conjugation by the half twist of a quantum group

Let `T_(w₀)` be the product of Lusztig's operators `T''_{i,1}` along a reduced word of the longest
element of the Weyl group, and let `J` be the operator `q ^ ((μ, μ) / 2 + (μ, ρ))` on the vectors of
weight `μ`. The half twist `X = J T_(w₀)` reverses the generators: `X E_i = -F_(τ i) X` and
`X F_i = -E_(τ i) X` for the opposition involution `τ`.

## Main results

* `QuantumGroup.Uq.zpow_exponent_sub_simpleRoot`: the values of `J` at neighbouring weights.
* `QuantumGroup.HalfTwist.reversesGenerators_operator`: the half twist reverses the generators.
-/

namespace QuantumGroup.Uq

open Finsupp

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type*} [Field k] {q : kˣ}
  {M : Type*} [AddCommGroup M] [Module k M] [Module (Uq k q (RootDatum.rootLattice C)) M]
  [IsScalarTower k (Uq k q (RootDatum.rootLattice C)) M] [FiniteDimensional k M]

/-- With `q = t ^ (2 D)` the number `q ^ ((x, x) / 2 + (x, ρ))` is multiplied by `q_m ^ (-x_m)` when
the simple root `α_m` is subtracted from `x`. -/
theorem zpow_exponent_sub_simpleRoot {t : kˣ} (x : I → ℤ) (m : I) :
    t ^ HalfTwist.exponent C (x - C.simpleRoot m) =
      (((t ^ 2) ^ C.index) ^ C.d m) ^ (-x m) * t ^ HalfTwist.exponent C x := by
  simp only [← zpow_natCast, ← zpow_mul, ← zpow_add, HalfTwist.exponent]
  congr 1
  simp only [sub_eq_add_neg, C.scaledWeightForm_add_left, C.scaledWeightForm_add_right,
    C.scaledWeightForm_neg_left, C.scaledWeightForm_neg_right, C.scaledWeightForm_simpleRoot_left,
    C.scaledWeightForm_simpleRoot_right]
  simp only [CartanDatum.simpleRoot, CartanDatum.rho, C.cartan_diag]
  push_cast
  ring

omit [Fintype I] [DecidableEq I] [FiniteDimensional k M] in
/-- Let `J` act on the vectors of weight `x` as `c x`, where `c (x - α_m) = q_m ^ (-x_m) c x`, as
for `c x = q ^ ((x, x) / 2 + (x, ρ))`. Then `J F_m K_m = F_m J` and `J K_m⁻¹ E_m = E_m J`. -/
theorem diagonal_apply_F_mul_K_smul
    (hM : ⨆ x : I → ℤ, weightSpace q (RootDatum.rootLattice C) M (C.weight x) = ⊤)
    {J : Module.End k M} {c : (I → ℤ) → kˣ}
    (hJ : ∀ x, ∀ v ∈ weightSpace q (RootDatum.rootLattice C) M (C.weight x), J v = (c x : k) • v)
    (hc : ∀ x m, c (x - C.simpleRoot m) = (q ^ C.d m) ^ (-x m) * c x) (m : I) (v : M) :
    J ((F k q (RootDatum.rootLattice C) m * K k q (RootDatum.rootLattice C) (single m 1)) • v) =
        F k q (RootDatum.rootLattice C) m • J v ∧
      J ((K k q (RootDatum.rootLattice C) (single m (-1)) *
          E k q (RootDatum.rootLattice C) m) • v) = E k q (RootDatum.rootLattice C) m • J v := by
  refine Submodule.iSup_induction _ (motive := fun v =>
      J ((F k q (RootDatum.rootLattice C) m * K k q (RootDatum.rootLattice C) (single m 1)) • v) =
          F k q (RootDatum.rootLattice C) m • J v ∧
        J ((K k q (RootDatum.rootLattice C) (single m (-1)) *
            E k q (RootDatum.rootLattice C) m) • v) = E k q (RootDatum.rootLattice C) m • J v)
    (hM ▸ Submodule.mem_top : v ∈ _) (fun x v hv => ⟨?_, ?_⟩)
    (by simp only [smul_zero, map_zero, and_self]) fun v v' hv hv' => by
      simp only [smul_add, map_add, hv, hv', and_self]
  · have h := F_smul_mem_weightSpace hv m
    rw [LatticeDatum.rootLattice_pairing, ← CartanDatum.weight_sub] at h
    rw [mul_smul, hv, smul_comm, map_smul, hJ _ _ h, hJ _ _ hv, smul_smul, smul_comm, hc,
      CartanDatum.weight_single, one_mul, zpow_mul, zpow_natCast, zpow_neg, ← Units.val_mul,
      mul_inv_cancel_left]
  · have h := E_smul_mem_weightSpace hv m
    rw [LatticeDatum.rootLattice_pairing, ← CartanDatum.weight_add] at h
    have hx := hc (x + C.simpleRoot m) m
    rw [add_sub_cancel_right] at hx
    rw [mul_smul, h, map_smul, hJ _ _ h, hJ _ _ hv, smul_smul, smul_comm, hx,
      CartanDatum.weight_single, neg_one_mul, zpow_neg, zpow_mul, zpow_natCast, zpow_neg,
      ← Units.val_mul]

/-- **The half twist reverses the generators.** Let `J` act on the vectors of weight `x` as `c x`,
where `c (x - α_m) = q_m ^ (-x_m) c x`, and let `w` be a reduced word of the longest element. Then
`J T_(w₀)`, for Lusztig's operators `T''_{i,1}`, carries `E_i`, `F_i` to `-F_(τ₀ i)`,
`-E_(τ₀ i)`. -/
theorem reversesGenerators_mul_prod_lusztigT [Algebra ℚ k] (hC : C.IsFiniteType)
    (hq : Transcendental ℚ (q : k))
    (hM : ⨆ x : I → ℤ, weightSpace q (RootDatum.rootLattice C) M (C.weight x) = ⊤)
    {τ₀ : Equiv.Perm I} (hτ₀ : C.IsOppositionInvolution τ₀) {w : List I} (hw : C.IsLongestWord w)
    {J : Module.End k M} {c : (I → ℤ) → kˣ}
    (hJ : ∀ x, ∀ v ∈ weightSpace q (RootDatum.rootLattice C) M (C.weight x), J v = (c x : k) • v)
    (hc : ∀ x m, c (x - C.simpleRoot m) = (q ^ C.d m) ^ (-x m) * c x) :
    HalfTwist.ReversesGenerators (q := q) (C := C) (Algebra.lsmul k k M) τ₀ (C.wordProd w)
      (J * (w.map (lusztigT q (RootDatum.rootLattice C) M)).prod) := by
  obtain ⟨σ, hσ⟩ := exists_ringHom_map_X hq
  have hq' := pow_ne_one_of_map_X hσ
  have hsup : ⨆ wt, weightSpace q (RootDatum.rootLattice C) M wt = ⊤ :=
    eq_top_iff.2 (hM ▸ iSup_le fun x => le_iSup (weightSpace q (RootDatum.rootLattice C) M) _)
  have hT := prod_lusztigT_smul hC hq' hsup w
  have hJ' := diagonal_apply_F_mul_K_smul hM hJ hc
  refine ⟨fun i => LinearMap.ext fun v => ?_, fun i => LinearMap.ext fun v => ?_,
    fun μ => LinearMap.ext fun v => ?_⟩
  · have h := hT (E k q _ i) v
    rw [braidWord_longest_E hσ hC hq' hτ₀ hw, neg_smul] at h
    simp only [Module.End.mul_apply, LinearMap.neg_apply, Algebra.lsmul_coe, h, map_neg, hJ']
  · have h := hT (F k q _ i) v
    rw [braidWord_longest_F hσ hC hq' hτ₀ hw, neg_smul] at h
    simp only [Module.End.mul_apply, LinearMap.neg_apply, Algebra.lsmul_coe, h, map_neg, hJ']
  · have h := hT (K k q _ μ) v
    rw [braidWord_K] at h
    simp only [Module.End.mul_apply, Algebra.lsmul_coe, h]
    refine Submodule.iSup_induction _ (motive := fun u => J (K k q _ (C.wordProd w μ) • u) =
      K k q _ (C.wordProd w μ) • J u) (hM ▸ Submodule.mem_top :
        (w.map (lusztigT q (RootDatum.rootLattice C) M)).prod v ∈ _) (fun x u hu => ?_)
      (by simp only [smul_zero, map_zero]) fun u u' hu hu' => by
        simp only [smul_add, map_add, hu, hu']
    rw [hu, map_smul, hJ _ _ hu, smul_comm (K k q _ _), hu, smul_comm]

omit [Fintype I] [DecidableEq I] in
/-- A finite-dimensional module that is the sum of its weight spaces is that of the weight spaces of
integral weights. -/
theorem iSup_weightSpace_weight_eq_top (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (hM : ⨆ μ, weightSpace q (RootDatum.rootLattice C) M μ = ⊤) :
    ⨆ x : I → ℤ, weightSpace q (RootDatum.rootLattice C) M (C.weight x) = ⊤ := by
  refine top_le_iff.mp (hM ▸ iSup_le fun μ v hv => ?_)
  rcases eq_or_ne v 0 with rfl | hv0
  · exact Submodule.zero_mem _
  refine Submodule.mem_iSup_of_mem (fun j => μ ((RootDatum.rootLattice C).root j) / (C.d j : ℤ)) ?_
  rwa [← eq_weight_div_of_dvd fun j => dvd_weight_root (zpow_ne_one_of_pow_ne_one hq) j
    (exists_E_pow_smul_eq_zero_of_finiteDimensional hq j)
    (exists_F_pow_smul_eq_zero_of_finiteDimensional hq j) hv hv0]

end QuantumGroup.Uq

namespace QuantumGroup.HalfTwist

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type*} [Field k]
  [Algebra ℚ k] {t : kˣ} {M : Type*} [AddCommGroup M] [Module k M]
  [Module (Uq k ((t ^ 2) ^ C.index) (RootDatum.rootLattice C)) M]
  [IsScalarTower k (Uq k ((t ^ 2) ^ C.index) (RootDatum.rootLattice C)) M] [FiniteDimensional k M]

/-- **The half-twist of a module reverses the generators.** -/
theorem reversesGenerators_operator (hC : C.IsFiniteType)
    (ht : Transcendental ℚ (((t ^ 2) ^ C.index : kˣ) : k))
    (hM : ⨆ μ, weightSpace ((t ^ 2) ^ C.index) (RootDatum.rootLattice C) M μ = ⊤)
    {τ₀ : Equiv.Perm I} (hτ₀ : C.IsOppositionInvolution τ₀) {w : List I} (hw : C.IsLongestWord w) :
    ReversesGenerators (q := (t ^ 2) ^ C.index) (C := C) (Algebra.lsmul k k M) τ₀ (C.wordProd w)
      (operator C t M w) := by
  obtain ⟨σ, hσ⟩ := exists_ringHom_map_X ht
  have hq := Uq.pow_ne_one_of_map_X hσ
  exact Uq.reversesGenerators_mul_prod_lusztigT hC ht (Uq.iSup_weightSpace_weight_eq_top hq hM) hτ₀
    hw (fun x v hv => diagonal_apply hq hM hv) Uq.zpow_exponent_sub_simpleRoot

end QuantumGroup.HalfTwist
