import Canon.Lemmas.QuantumAffine.Borel.Universal
import Canon.Lemmas.QuantumAffine.CategoryO.Existence
import Canon.Lemmas.QuantumGroup.Hopf
import Mathlib.RingTheory.Flat.Basic

/-!
# The coproduct, the twists and the characters of the Borel algebra

For `C` indecomposable of finite type and `q` generic the coproduct
`Δ k = k ⊗ k`, `Δ e_o = e_o ⊗ 1 + k_o ⊗ e_o` exists on the Borel algebra, as do the twists
`k_i ↦ t_i k_i` and the characters `k_i ↦ t_i`, `e_o ↦ 0`.

## Main statements

* `QuantumGroup.QuantumAffine.Loop.exists_isBorelCoproduct`: the coproduct.
* `QuantumGroup.QuantumAffine.Loop.exists_isTwist`: the twists.
* `QuantumGroup.QuantumAffine.Loop.exists_borelCharacter`: the characters.
-/

open Module TensorProduct

namespace QuantumGroup.QuantumAffine.Loop

open _root_.QuantumAffine

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}
  (hC : C.IsFiniteType) (hind : C.IsIndecomposable) (hq : ¬ IsOfFinOrder q)

/-- The monomials past the elements `e ⊗ 1 + k ⊗ e`. -/
theorem commutation_comul {e₀ : borel C q} {f₀ : QuantumLoop C q}
    (hpair : IsNodeZeroPair C q e₀ f₀) (μ : I → ℤ) (o : Option I) :
    (kBorel C q μ ⊗ₜ[ℂ] kBorel C q μ) * (nodeE C q e₀ o ⊗ₜ 1 +
        kBorel C q (nodeRoot C o) ⊗ₜ nodeE C q e₀ o) =
      ((q ^ C.form μ (C.toWeight (nodeRoot C o)) : ℂˣ) : ℂ) • ((nodeE C q e₀ o ⊗ₜ 1 +
        kBorel C q (nodeRoot C o) ⊗ₜ nodeE C q e₀ o) * (kBorel C q μ ⊗ₜ kBorel C q μ)) := by
  simp only [mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, smul_add,
    kBorel_mul_nodeE hpair]
  simp only [← kBorel_add, add_comm (nodeRoot C o) μ, smul_tmul', tmul_smul]

include hC hind hq

/-- **The coproduct of the Borel algebra exists.** -/
theorem exists_isBorelCoproduct {e₀ : borel C q} {f₀ : QuantumLoop C q}
    (hpair : IsNodeZeroPair C q e₀ f₀) :
    ∃ Δ : borel C q →ₐ[ℂ] borel C q ⊗[ℂ] borel C q, IsBorelCoproduct e₀ Δ := by
  classical
  obtain ⟨l, j, d, hpath, -, he⟩ := exists_path_nodeE hpair
  obtain ⟨Ψ, hΨ⟩ := exists_isAffineHom hC hind hq hpath
  let R := RootDatum.rootLattice (C.affineExtension hC hind)
  let F : Uq ℂ q R →ₐ[ℂ] QuantumLoop C q ⊗[ℂ] QuantumLoop C q :=
    ((Algebra.TensorProduct.comm ℂ _ _).toAlgHom.comp (Algebra.TensorProduct.map Ψ Ψ)).comp
      (Uq.comul ℂ q R)
  let ι : borel C q ⊗[ℂ] borel C q →ₐ[ℂ] QuantumLoop C q ⊗[ℂ] QuantumLoop C q :=
    Algebra.TensorProduct.map (borel C q).val (borel C q).val
  have hι : Function.Injective ι :=
    TensorProduct.map_injective_of_flat_flat (borel C q).val.toLinearMap
      (borel C q).val.toLinearMap Subtype.val_injective Subtype.val_injective
  have hroot : ∀ o, C.finiteWeight (R.root o) = nodeRoot C o := by
    rintro (_ | i)
    exacts [CartanDatum.finiteWeight_single_none, CartanDatum.finiteWeight_single_some i]
  have hFE : ∀ o, ι (nodeE C q e₀ o ⊗ₜ 1 + kBorel C q (nodeRoot C o) ⊗ₜ nodeE C q e₀ o) =
      d o • F (Uq.E ℂ q R o) := by
    intro o
    have hE : Ψ (Uq.E ℂ q R o) = toLoop C q (affineE C q l j o) := by
      cases o with
      | none => simpa only [affineE] using hΨ.map_E_none
      | some i => simpa only [affineE] using hΨ.map_E i
    have hK : Ψ (Uq.K ℂ q R (R.root o)) = (kBorel C q (nodeRoot C o) : QuantumLoop C q) := by
      rw [hΨ.map_K, hroot]
      rfl
    simp only [F, ι, map_add, AlgHom.comp_apply, Uq.comul_E, Algebra.TensorProduct.map_tmul,
      AlgEquiv.coe_toAlgHom, Algebra.TensorProduct.comm_tmul, hE, hK,
      map_one, Subalgebra.coe_val, he, smul_add, smul_tmul', tmul_smul, add_comm]
  have hrad : ∀ x ∈ Words.radical q (C.affineExtension hC hind), Words.eval (fun o =>
      nodeE C q e₀ o ⊗ₜ[ℂ] (1 : borel C q) +
        kBorel C q (nodeRoot C o) ⊗ₜ nodeE C q e₀ o) x = 0 := by
    intro x hx
    refine hι ?_
    rw [map_zero ι, Words.map_eval, show (fun o => ι (nodeE C q e₀ o ⊗ₜ 1 +
      kBorel C q (nodeRoot C o) ⊗ₜ nodeE C q e₀ o)) = fun o => d o • F (Uq.E ℂ q R o) from
        funext hFE, eval_smul_family, ← Words.map_eval]
    rw [(Words.eval_E_eq_zero_iff q R _).2 ?_, map_zero]
    rw [← Words.radical_eq_serreSub_of_fintype R
      (fun n hn h => hq (isOfFinOrder_iff_pow_eq_one.2 ⟨n, Nat.pos_of_ne_zero hn, h⟩))
      (LatticeDatum.exists_weight_root_ne_zero _)]
    exact Words.scale_mem_radical q _ _ hx
  obtain ⟨Δ, hΔk, hΔe⟩ := exists_borelHom hC hind hpair hq
    (fun o => nodeE C q e₀ o ⊗ₜ[ℂ] (1 : borel C q) +
      kBorel C q (nodeRoot C o) ⊗ₜ nodeE C q e₀ o)
    (fun μ => kBorel C q μ ⊗ₜ kBorel C q μ)
    (by rw [kBorel_zero]; rfl)
    (fun μ ν => by rw [kBorel_add, Algebra.TensorProduct.tmul_mul_tmul])
    (commutation_comul hpair) hrad
  exact ⟨Δ, hΔk, hΔe⟩

/-- There is a pair of generators of the node `0`. -/
theorem exists_nodeZeroPair :
    ∃ (e₀ : borel C q) (f₀ : QuantumLoop C q), IsNodeZeroPair C q e₀ f₀ := by
  obtain ⟨l, j, -, -, hpath, -⟩ :=
    exists_path_commutator.{0} hC hind (not_isOfFinOrder_qPow (C := C) hq)
  obtain ⟨e₀, f₀, h, -⟩ := exists_isNodeZeroPair_of_path hC hind hq hpath
  exact ⟨e₀, f₀, h⟩

omit hind in
/-- The generators `e_0` of all paths follow the generator of one pair. -/
theorem exists_eq_smul_of_path {e₀ : borel C q} {f₀ : QuantumLoop C q}
    (hpair : IsNodeZeroPair C q e₀ f₀) {l : List I} {j : I} (hlj : IsHighestRootPath C l j) :
    ∃ c : ℂ, (⟨_, Algebra.subset_adjoin (Or.inr (Or.inr ⟨l, j, hlj, rfl⟩))⟩ : borel C q) =
      c • e₀ := by
  obtain ⟨l', j', hpath', ⟨d, hd⟩, -, -⟩ := hpair
  obtain ⟨c, hc⟩ := eZero_proportional hC hq hpath' hlj
  exact ⟨c * ((d⁻¹ : ℂˣ) : ℂ), Subtype.ext (by
    simp only [SetLike.val_smul, hd, smul_smul, mul_assoc, Units.inv_mul, mul_one, hc])⟩

/-- **The twists `k_i ↦ t_i k_i` of the Borel algebra exist.** -/
theorem exists_isTwist (t : I → ℂˣ) :
    ∃ τ : borel C q →ₐ[ℂ] borel C q, CategoryO.IsTwist C q t τ := by
  obtain ⟨e₀, f₀, hpair⟩ := exists_nodeZeroPair hC hind hq
  let χ : (I → ℤ) → ℂˣ := fun μ => ∏ i, t i ^ μ i
  obtain ⟨τ, hk, he⟩ := exists_borelHom hC hind hpair hq (nodeE C q e₀)
    (fun μ => (χ μ : ℂ) • kBorel C q μ) (by simp [χ])
    (fun μ ν => by
      simp [χ, zpow_add, Finset.prod_mul_distrib, kBorel_add, smul_smul, mul_comm])
    (fun μ o => by rw [smul_mul_assoc, kBorel_mul_nodeE hpair, mul_smul_comm, smul_comm])
    (fun x hx => eval_nodeE_eq_zero hC hind hpair hq hx)
  refine ⟨τ, fun s i => ?_, fun i => he (some i), fun l j hlj => ?_⟩
  · rw [← kBorel_single, hk]
    congr 2
    simp only [χ, ← Pi.single_smul, smul_eq_mul, mul_one]
    rw [Finset.prod_eq_single i (fun b _ hb => by simp [Pi.single_eq_of_ne hb]) (by simp),
      Pi.single_eq_same]
  · obtain ⟨c, hc⟩ := exists_eq_smul_of_path hC hq hpair hlj
    rw [hc, map_smul]
    exact congrArg (c • ·) (he none)

/-- **The characters `k_i ↦ t_i`, `e_o ↦ 0` of the Borel algebra exist.** -/
theorem exists_borelCharacter (t : I → ℂˣ) :
    ∃ χ : borel C q →ₐ[ℂ] ℂ, (∀ μ, χ (kBorel C q μ) = ((∏ i, t i ^ μ i : ℂˣ) : ℂ)) ∧
      (∀ i, χ (Borel.e C q i) = 0) ∧
      ∀ (l : List I) (j : I) (hlj : IsHighestRootPath C l j),
        χ ⟨_, Algebra.subset_adjoin (Or.inr (Or.inr ⟨l, j, hlj, rfl⟩))⟩ = 0 := by
  obtain ⟨e₀, f₀, hpair⟩ := exists_nodeZeroPair hC hind hq
  obtain ⟨χ, hk, he⟩ := exists_borelHom hC hind hpair hq (fun _ => (0 : ℂ))
    (fun μ => ((∏ i, t i ^ μ i : ℂˣ) : ℂ)) (by simp)
    (fun μ ν => by simp [zpow_add₀, Finset.prod_mul_distrib]) (fun μ o => by simp)
    (fun x hx => by
      have h : ∀ y : List (Option I) →₀ ℂ, Words.eval (fun _ => (0 : ℂ)) y = y [] := by
        intro y
        induction y using Finsupp.induction_linear with
        | zero => simp
        | add a b ha hb => simp [map_add, ha, hb]
        | single w c =>
          cases w with
          | nil => simp
          | cons o w => simp
      rw [h, Words.apply_nil_of_mem_radical q _ hx])
  refine ⟨χ, hk, fun i => he (some i), fun l j hlj => ?_⟩
  obtain ⟨c, hc⟩ := exists_eq_smul_of_path hC hq hpair hlj
  rw [hc, map_smul]
  exact (congrArg (c • ·) (he none)).trans (smul_zero c)

end QuantumGroup.QuantumAffine.Loop
