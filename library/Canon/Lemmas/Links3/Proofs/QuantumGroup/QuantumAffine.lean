import Canon.Lemmas.QuantumAffine.CategoryO.RestrictCharacter
import Canon.Lemmas.QuantumAffine.CategoryO.Series

/-!
# Tensor actions and Cartan series of the quantum affine algebra

An action on `V ⊗ W` with the coproduct on the generators is a tensor product of type one modules.
The series read off the commutators of the currents is the Cartan–Drinfeld series, and the series
of a monomial has the official ℓ-weight eigenvalues as coefficients.
-/

open Module TensorProduct QuantumGroup QuantumGroup.QuantumAffine

namespace Published3.Links.QuantumAffine

variable {I : Type} {C : CartanDatum I} {q : ℂˣ}

section Tensor

variable [Fintype I] [DecidableEq I]

/-- The action of the quantum affine algebra on a module, carried to `V ⊗ W`. -/
noncomputable def transport {V W T : TypeOneModule C q} (φ : V ⊗[ℂ] W ≃ₗ[ℂ] T) :
    QuantumGroup.QuantumAffine C q →ₐ[ℂ] End ℂ (V ⊗[ℂ] W) :=
  (φ.symm.conjAlgEquiv ℂ : End ℂ T →ₐ[ℂ] End ℂ (V ⊗[ℂ] W)).comp (Algebra.lsmul ℂ ℂ T)

/-- A type one module is the tensor product of two others exactly when its action, carried to the
tensor product of the vector spaces by some isomorphism, is a tensor action along some path to the
highest root. -/
theorem isTensorProduct_iff (V W T : TypeOneModule C q) :
    IsTensorProduct C q V W T ↔ ∃ (l : List I) (j : I) (φ : V ⊗[ℂ] W ≃ₗ[ℂ] T),
      IsTensorAction C q (transport φ) l j := by
  have key : ∀ (φ : V ⊗[ℂ] W ≃ₗ[ℂ] T) u t, transport φ u t = φ.symm (u • φ t) := fun _ _ _ => rfl
  refine exists_congr fun l => exists_congr fun j => ⟨fun ⟨hp, φ, h⟩ => ⟨φ, ?_⟩,
    fun ⟨φ, h⟩ => ⟨h.path, φ, fun v w => ?_⟩⟩
  · refine ⟨V.typeOne.1, W.typeOne.1, LinearMap.ext fun t => ?_, hp, fun i => ?_, fun i => ?_,
      fun s i => ?_, ?_, ?_⟩
    · rw [key, T.typeOne.1, φ.symm_apply_apply]
      rfl
    · exact TensorProduct.ext' fun v w => by
        rw [key, (h v w).1 i, φ.symm_apply_apply]
        rfl
    · exact TensorProduct.ext' fun v w => by
        rw [key, (h v w).2.1 i, φ.symm_apply_apply]
        rfl
    · exact TensorProduct.ext' fun v w => by
        rw [key, (h v w).2.2.1 s i, φ.symm_apply_apply]
        rfl
    · exact TensorProduct.ext' fun v w => by
        rw [key, (h v w).2.2.2.1, φ.symm_apply_apply]
        rfl
    · exact TensorProduct.ext' fun v w => by
        rw [key, (h v w).2.2.2.2, φ.symm_apply_apply]
        rfl
  · have e : ∀ u t, transport φ u (v ⊗ₜ w) = t → u • φ (v ⊗ₜ w) = φ t := fun u t ht => by
      rw [← ht, key, φ.apply_symm_apply]
    exact ⟨fun i => e _ _ (LinearMap.congr_fun (h.xPlus i) _),
      fun i => e _ _ (LinearMap.congr_fun (h.xMinus i) _),
      fun s i => e _ _ (LinearMap.congr_fun (h.kk s i) _),
      e _ _ (LinearMap.congr_fun h.eZero _), e _ _ (LinearMap.congr_fun h.fZero _)⟩

end Tensor

attribute [local instance 100] LieRing.ofAssociativeRing

/-- At `q_i = q_i⁻¹` the Cartan–Drinfeld elements of nonzero degree vanish. -/
theorem phi_eq_zero_of_sub_eq_zero {i : I} (h : (qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ) = 0)
    (s : ℤˣ) {n : ℤ} (hn : n ≠ 0) : phi C q s i n = 0 := by
  rw [phi, freePhi]
  split_ifs with hs
  · have h0 : ((s : ℤ) * n).toNat ≠ 0 := by
      have := mul_ne_zero s.ne_zero hn
      omega
    have hz : (fun m : ℕ => if hm : m = 0 then (0 : FreeAlgebra ℂ (Gen I)) else
        (((s : ℤ) : ℂ) * ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ))) •
          freeH i ⟨(s : ℤ) * m, mul_ne_zero s.ne_zero (Nat.cast_ne_zero.2 hm)⟩) = fun _ => 0 := by
      funext m
      rw [h, mul_zero]
      split_ifs
      · rfl
      · exact zero_smul _ _
    rw [hz, expCoeff, Finset.sum_eq_zero fun l _ => ?_, mul_zero, map_zero]
    have hmk : (PowerSeries.mk fun m : ℕ => if m = 0 then (0 : FreeAlgebra ℂ (Gen I)) else 0) = 0 :=
      PowerSeries.ext fun m => by simp
    rw [hmk]
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · rw [pow_zero, PowerSeries.coeff_one, if_neg h0, smul_zero]
    · rw [zero_pow hl.ne', map_zero, smul_zero]
  · exact map_zero _

/-- In an algebra where `c^{1/2}` is one, the series read off the commutators of the currents is the
series of the official Cartan–Drinfeld elements: the positive one for `s = 1`, and the negative one,
with the currents exchanged, for `s = -1`. -/
theorem plusSeries_eq_phi {A : Type*} [Ring A] [Algebra ℂ A]
    {π : QuantumGroup.QuantumAffine C q →ₐ[ℂ] A} (hπ : π (cHalf C q 1) = 1) (s : ℤˣ) (i : I)
    (n : ℕ) :
    plusSeries C q (fun i => kImage π i ^ (s : ℤ)) (fun t i r => π (x C q (s * t) i (s * r))) i n =
      π (phi C q s i (s * n)) := by
  rw [plusSeries]
  split_ifs with hn
  · subst hn
    rw [Nat.cast_zero, mul_zero, phi_zero]
    rcases Int.units_eq_one_or s with rfl | rfl
    · rw [Units.val_one, zpow_one, kImage_val]
    · rw [Units.val_neg, Units.val_one, zpow_neg_one, kImage_inv_val]
  · have hn' : 0 < (n : ℤ) := by omega
    by_cases h : (qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ) = 0
    · rw [phi_eq_zero_of_sub_eq_zero h s (mul_ne_zero s.ne_zero hn'.ne'), h, zero_smul, map_zero]
    rcases Int.units_eq_one_or s with rfl | rfl
    · simp only [one_mul, Units.val_one, Ring.lie_def]
      rw [map_x_commutator hπ, add_zero, phi_eq_zero i (s := -1) (by simpa using hn'), map_zero,
        sub_zero, smul_smul, mul_inv_cancel₀ h, one_smul]
    · simp only [mul_one, Units.val_neg, Units.val_one, Ring.lie_def, neg_mul, one_mul, neg_neg,
        neg_zero]
      rw [← neg_sub (π (x C q 1 i 0) * _), map_x_commutator hπ, zero_add,
        phi_eq_zero i (s := 1) (by simpa using hn'), map_zero, zero_sub, smul_neg, smul_neg,
        smul_neg, neg_neg, smul_smul, mul_inv_cancel₀ h, one_smul]

/-- The eigenvalues of a monomial are the coefficients of its series: of the series itself at
`φ⁺`, and of the series for `q⁻¹` with every point inverted at `φ⁻`. -/
theorem lWeightEigenvalue_eq (m : I × ℂˣ →₀ ℤ) (i : I) (n : ℕ) :
    lWeightEigenvalue C q m 1 i n =
        PowerSeries.coeff n (CategoryO.monomialLWeight C q m i : PowerSeries ℂ) ∧
      lWeightEigenvalue C q m (-1) i n = PowerSeries.coeff n (CategoryO.monomialLWeight C q⁻¹
        (_root_.QuantumAffine.invertPoints m) i : PowerSeries ℂ) := by
  refine ⟨by rw [lWeightEigenvalue, if_pos rfl]; rfl, ?_⟩
  rw [lWeightEigenvalue, if_neg (by decide), CategoryO.monomialLWeight,
    _root_.QuantumAffine.monomialSeriesInfty, AddMonoidHom.comp_apply,
    show (fun i => (qPow C q i)⁻¹) = qPow C q⁻¹ from funext fun i => (inv_pow q (C.d i)).symm]

/-- The multiplicity of a simple module in a Borel module of any universe is the official one, on
the modules the official one is defined for. -/
theorem seriesMultiplicity_eq [Fintype I] [DecidableEq I] (V : Type) [AddCommGroup V] [Module ℂ V]
    [Module (borel C q) V] [IsScalarTower ℂ (borel C q) V] (Ψ : I → PowerSeries ℂ) :
    CategoryO.seriesMultiplicity C q V Ψ =
      Borel.compositionMultiplicity C q (ModuleCat.of (borel C q) V) Ψ := by
  have h : ‹Module ℂ V› = ModuleCat.moduleOfAlgebraModule (ModuleCat.of (borel C q) V) :=
    Module.ext' _ _ fun c v => (algebraMap_smul (borel C q) c v).symm
  subst h
  exact (CategoryO.compositionMultiplicity_eq (ModuleCat.of (borel C q) V) Ψ).symm

end Published3.Links.QuantumAffine
