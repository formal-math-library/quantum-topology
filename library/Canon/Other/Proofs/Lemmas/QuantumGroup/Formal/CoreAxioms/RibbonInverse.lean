import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CartanExpansion
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CoreAxioms.RibbonAnchors
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.PBWSimple
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RibbonSum

/-!
# The expansion of the inverse ribbon element

The sandwich by the R-matrix takes `1` to `r g⁻¹` with `r` central, so the inverse of `r` is the
sandwich of `g⁻¹` by the inverse R-matrix. As the latter is the quasi-R-matrix times the Cartan
factor, `r⁻¹` is the sum of the `F_n K_n C_n (K_n S (E_n))`, with `C_n` Gaussian series in the
Cartan part and `F_n ⊗ E_n` the terms of the quasi-R-matrix.

See more: Habiro and Lê, unified invariants of homology spheres for simple Lie algebras,
Sections 4.4 and 4.5.

## Main statements

* `Canon.FormalQuantumGroup.IsStandardData.ribbonUnit_inv_eq_sandwichLeg`: the sandwich.
* `Canon.FormalQuantumGroup.IsStandardData.hasAdicSum_ribbonUnit_inv`: the expansion.
-/

open scoped TensorProduct
open PowerSeries

noncomputable section

namespace Canon.FormalQuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] {D : CartanDatum I} {w : List I}

section

variable {k : Type*} [CommRing k] [Algebra ℚ k] {d : I → kˣ}

omit [DecidableEq I] in
/-- The classes of the polynomials in the `H i` commute. -/
theorem commute_constClass_quadratic (γ : I →₀ ℤ) (c : k) (G : Matrix I I k) :
    Commute (constClass D.a d (cartanSymbol d γ))
      (constClass D.a d (c • ∑ i, ∑ j, G i j • (freeH i * freeH j))) := by
  have hH : ∀ i j, Commute (constClass D.a d (freeH i)) (constClass D.a d (freeH j)) :=
    commute_H D.a d
  simp only [cartanSymbol, map_sum, map_smul, map_mul]
  exact Commute.sum_left _ _ _ fun l _ ↦ Commute.smul_left (Commute.smul_right (Commute.sum_right
    _ _ _ fun i _ ↦ Commute.sum_right _ _ _ fun j _ ↦
      ((hH l i).mul_right (hH l j)).smul_right _) _) _

omit [DecidableEq I] in
/-- The `K γ` commute with the exponentials of quadratic forms in the `H i`. -/
theorem commute_K_expSeries_quadratic (γ : I →₀ ℤ) (c : k) (G : Matrix I I k) :
    Commute (K D.a d γ) (FormalQuantumGroup.mk D.a d (expSeries (k := k)
      (c • ∑ i, ∑ j, G i j • (freeH i * freeH j)))) := by
  have hc := commute_constClass_quadratic (D := D) (d := d) γ c G
  rw [K_eq_mk, Commute, SemiconjBy, ← map_mul, ← map_mul]
  refine mk_congr ?_
  rw [map_mul, map_mul, mapAlgHom_expSeries_apply, mapAlgHom_expSeries_apply,
    ← expSeries_add_of_commute hc, ← expSeries_add_of_commute hc.symm, add_comm]

end

variable {k : Type*} [Field k] [CharZero k] [Algebra ℚ k] {d : I → kˣ}
  (h : IsStandardData D d w)

omit [CharZero k] in
/-- The inverse Cartan factor sandwiches `K γ` to the Gaussian series of `K γ`. -/
theorem sandwichLeg_cartanFactor (γ : I →₀ ℤ) :
    sandwichLeg h (0 : Fin 1)
        (rootMk D.a d 2 (HAdic.squareParameter (k := k) (cartanFactor (-(gramMatrix D.a d)⁻¹))))
        (rootLeg D.a d 0 (K D.a d γ)) =
      rootLeg D.a d 0 (gaussCartan d D γ (algebraMap ℚ k (1 / 2))) := by
  set G := (gramMatrix D.a d)⁻¹
  set Y : ⨂[k] _ : Fin 2, Free I k := algebraMap ℚ k (1 / 2) • ∑ i, ∑ j, (-G) i j • cartanPair i j
  set Q : Free I k := algebraMap ℚ k (1 / 2) • ∑ i, ∑ j, G i j • (freeH i * freeH j)
  set Q₁ := rootConst D.a d 1
    (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 1 ↦ Free I k) 0 Q)
  set Hr := fun j ↦ rootLeg D.a d (0 : Fin 1) (H D.a d j)
  set k₀ := rootLeg D.a d (0 : Fin 1) (K D.a d γ)
  have hk : ∀ (c : k) (W : RootPower D.a d 2) z,
      sandwichLeg h (0 : Fin 1) (c • W) z = c • sandwichLeg h (0 : Fin 1) W z := fun c W z ↦ by
    rw [← algebraMap_smul (PowerSeries k) c W, map_smul, LinearMap.smul_apply, algebraMap_smul]
  have hH : ∀ i j z, sandwichLeg h (0 : Fin 1)
      (rootConst D.a d 2 (cartanPair i j)) z = -(Hr i * (z * Hr j)) := fun i j z ↦ by
    rw [cartanPair, map_mul, rootConst_inLeg, rootConst_inLeg, sandwichLeg_legs, antipodeSeries_H,
      map_neg, map_neg, mul_neg, mul_neg]
    rfl
  have hQ : Q₁ = algebraMap ℚ k (1 / 2) • ∑ i, ∑ j, G i j • (Hr i * Hr j) := by
    simp only [Q₁, Q, map_smul, map_sum, map_mul]
    simp only [rootConst_inLeg]
    rfl
  have hY : ∀ z, (∀ j, Commute z (Hr j)) →
      sandwichLeg h (0 : Fin 1) (rootConst D.a d 2 Y) z = Q₁ * z := fun z hz ↦ by
    simp only [Y, map_smul, map_sum, hk, LinearMap.sum_apply, hH, Matrix.neg_apply, neg_smul,
      smul_neg, neg_neg, map_neg, LinearMap.neg_apply, hQ, smul_mul_assoc, Finset.sum_mul,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [(hz j).eq, mul_assoc]
  have hkH : ∀ j, Commute k₀ (Hr j) := fun j ↦ (commute_H_K γ j).symm.map _
  have hQH : ∀ j, Commute Q₁ (Hr j) := fun j ↦ by
    rw [hQ]
    exact (Commute.sum_left _ _ _ fun i _ ↦ Commute.sum_left _ _ _ fun l _ ↦
      (((commute_H D.a d i j).map _).mul_left ((commute_H D.a d l j).map _)).smul_left
        _).smul_left _
  have hQk : Commute Q₁ k₀ := by
    rw [hQ]
    exact (Commute.sum_left _ _ _ fun i _ ↦ Commute.sum_left _ _ _ fun l _ ↦
      ((hkH i).symm.mul_left (hkH l).symm).smul_left _).smul_left _
  have hpow : ∀ m : ℕ, sandwichLeg h (0 : Fin 1) (rootConst D.a d 2 Y ^ m) k₀ = Q₁ ^ m * k₀ := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', map_mul, Module.End.mul_apply, ih, pow_succ' Q₁, mul_assoc]
      exact hY _ fun j ↦ ((hQH j).pow_left m).mul_left (hkH j)
  rw [cartanFactor, gaussCartan, map_mul (rootLeg D.a d (0 : Fin 1)), rootLeg_mk_expSeries]
  refine hasAdicSum_rootPower_unique ((hasAdicSum_expSeries Y).map
    ((sandwichLeg h (0 : Fin 1)).toLinearMap.flip k₀)) ?_
  convert (hasAdicSum_expSeries (a := D.a) (d := d)
    (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 1 ↦ Free I k) 0 Q)).map
    (LinearMap.mulLeft (PowerSeries k) k₀) using 2 with m
  · rw [LinearMap.flip_apply, AlgHom.toLinearMap_apply, hk, map_smul, LinearMap.smul_apply, hpow,
    LinearMap.mulLeft_apply, mul_smul_comm, mul_smul_comm, (hQk.pow_left (m / 2)).eq]
  · rfl

namespace IsStandardData

include h

/-- The inverse ribbon element is the sandwich of the inverse balanced element by the inverse
R-matrix. -/
theorem ribbonUnit_inv_eq_sandwichLeg :
    (↑(ribbonUnit h)⁻¹ : RootPower D.a d 1) =
      sandwichLeg h (0 : Fin 1) (↑(rootRMatrix h)⁻¹ : RootPower D.a d 2)
        (rootBalanced D d w (-1)) := by
  refine Units.inv_eq_of_mul_eq_one_right ?_
  rw [← sandwichLeg_central_mul h h.ribbonUnit_commute, ← h.sandwichLeg_rMatrix_one,
    ← Module.End.mul_apply, ← map_mul, Units.inv_mul, map_one (sandwichLeg h (0 : Fin 1)),
    Module.End.one_apply]

/-- The inverse ribbon element is the sum of the `F_n K_n C_n (K_n S (E_n))`, with `C_n` the
Gaussian series of `K (2 ρ - 2 β)` for the weight `β` of `E_n`. -/
theorem hasAdicSum_ribbonUnit_inv :
    HasAdicSum (X : PowerSeries k)
      (fun n : Fin w.length → ℕ ↦
        (HAdic.squareParameter (k := k) (claspFactor d w n) * X ^ (2 * ∑ r, n r)) •
          rootLeg D.a d (0 : Fin 1) (pbwMonomial D d w n 0 0 *
            gaussCartan d D (∑ r, D.wordRoot w r - 2 • ∑ r, n r • D.wordRoot w r)
              (algebraMap ℚ k (1 / 2)) *
            (K D.a d (∑ r, n r • D.wordRoot w r) *
              (h.antipode (pbwMonomial D d w 0 0 n)).unop)))
      (↑(ribbonUnit h)⁻¹ : RootPower D.a d 1) := by
  rw [h.ribbonUnit_inv_eq_sandwichLeg, coe_rootRMatrix_inv, rMatrixInvSeries,
    map_mul (HAdic.squareParameter (k := k)), map_mul (rootMk D.a d 2), map_mul,
    Module.End.mul_apply]
  have hg : FormalQuantumGroup.mk D.a d (balancedSeries D d w (-1)) =
      K D.a d (∑ r, D.wordRoot w r) := by
    rw [K_eq_mk, cartanSymbol]
    refine congrArg _ (congrArg (expSeries (k := k)) ?_)
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp
  rw [rootBalanced, hg, sandwichLeg_cartanFactor]
  set ρ := ∑ r, D.wordRoot w r
  have hΘ : HasAdicSum (X : PowerSeries k)
      (fun n ↦ rootMk D.a d 2 (HAdic.squareParameter (k := k) (quasiRTerm D.a d w n)))
      (rootMk D.a d 2 (HAdic.squareParameter (k := k) (quasiRMatrix D.a d w))) := fun N ↦ by
    obtain ⟨s, hs⟩ := exists_X_pow_dvd_quasiRMatrix_sub (D := D) (d := d) (w := w) N
    refine ⟨s, fun s' hs' ↦ ?_⟩
    obtain ⟨v, hv⟩ := hs s' hs'
    refine ⟨(X : PowerSeries k) ^ N • rootMk D.a d 2 (HAdic.squareParameter (k := k) v), ?_⟩
    rw [← map_sum, ← map_sum, ← map_sub, ← map_sub, hv, map_mul, HAdic.squareParameter_X_pow,
      ← X_pow_smul_rootMk, smul_smul, ← pow_add, two_mul]
  convert hΘ.map ((sandwichLeg h (0 : Fin 1)).toLinearMap.flip
    (rootLeg D.a d 0 (gaussCartan d D ρ (algebraMap ℚ k (1 / 2))))) using 2 with n
  swap
  · rfl
  simp only [LinearMap.flip_apply, AlgHom.toLinearMap_apply]
  rw [rootMk_quasiRTerm, map_smul, LinearMap.smul_apply]
  congr 1
  set A := (List.ofFn fun r ↦ algebraMap (PowerSeries k) (FormalQuantumGroup D.a d)
    (invFactorial d (w.get r) (n r)) * rootVectorF D.a d w r ^ n r).reverse.prod
  set B := (List.ofFn fun r ↦ algebraMap (PowerSeries k) (FormalQuantumGroup D.a d)
    (invFactorial d (w.get r) (n r)) * rootVectorE D.a d w r ^ n r).reverse.prod with hB
  set ν := ∑ r, n r • D.wordRoot w r
  have hE : pbwMonomial D d w 0 0 n = B := by simp [pbwMonomial, B, K_zero_eq_one]
  have hF : pbwMonomial D d w n 0 0 = A * K D.a d ν := by
    simp [pbwMonomial, A, ν]
  obtain ⟨u, hu⟩ := mk_surjective B
  rw [hE, hF, ← hu, sandwichLeg_legs, ← map_mul, ← map_mul]
  congr 1
  rw [IsStandardData.antipode, unop_antipodeHom_mk, gaussCartan, gaussCartan]
  set e := FormalQuantumGroup.mk D.a d (expSeries (k := k) (algebraMap ℚ k (1 / 2) •
    ∑ i, ∑ j, (gramMatrix D.a d)⁻¹ i j • (freeH i * freeH j)))
  have hc : Commute (K D.a d ν) e := commute_K_expSeries_quadratic _ _ _
  simp only [mul_assoc]
  rw [← mul_assoc e, ← hc.eq]
  simp only [← mul_assoc]
  rw [mul_assoc A, K_mul_K, mul_assoc A (K D.a d _), K_mul_K,
    show ν + (ρ - 2 • ν) + ν = ρ by rw [two_nsmul]; abel]

end IsStandardData

end Canon.FormalQuantumGroup

end
