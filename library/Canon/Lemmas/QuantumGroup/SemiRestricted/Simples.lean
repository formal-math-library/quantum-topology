/-
The modules `V_α` as modules over `U_q sl(2)`: parameters modulo `2 r`, maps between them, and
duals.
-/
import Canon.Lemmas.QuantumGroup.UnrolledRepresentatives
import Canon.Lemmas.QuantumGroup.UnrolledSemisimple
import Canon.Lemmas.QuantumGroup.UnrolledTwist
import Canon.Lemmas.CGP.ModifiedDim
import Canon.CGP.ModifiedDim

/-!
# The generic simple modules of `U_q sl(2)` at `q = exp (π i / r)`

Over `U_q sl(2)`, without the operator `H`, the module `V_α` depends on `α` modulo `2 r` only.
For `α` not an integer the linear maps between two such modules that commute with `E`, `F` and `K`
are the scalars when the parameters are congruent and zero otherwise, so that a class of `α`
modulo `2` carries exactly `r` of them.  The dual of `V_α` is `V_(-α)`.

## Main results

* `QuantumGroup.SemiRestricted.qPow_eq_qPow_iff`: `q ^ x = q ^ y` exactly when `y - x ∈ 2 r ℤ`.
* `QuantumGroup.SemiRestricted.typicalModule_rho_add`: invariance under `α ↦ α + 2 r m`.
* `QuantumGroup.SemiRestricted.typicalModule_linearMap_eq`,
  `QuantumGroup.SemiRestricted.exists_eq_add_of_linearMap_ne_zero`: the maps between the modules.
* `QuantumGroup.SemiRestricted.existsUnique_shift`: `r` parameters in each class modulo `2`.
* `QuantumGroup.SemiRestricted.modifiedDim_add_two_mul`, `modifiedDim_neg`: the modified dimension
  is a function of the class of `α` modulo `2 r`, and is even.
* `QuantumGroup.SemiRestricted.nonempty_rightDual_typicalModule_iso`: `V_α^* ≅ V_(-α)`.
-/

open CategoryTheory MonoidalCategory

namespace QuantumGroup

namespace SemiRestricted

open UnrolledSl2 UnrolledSl2.WeightModuleB

variable {r : ℕ}

/-- `q ^ x = q ^ y` exactly when `y = x + 2 r m` for an integer `m`. -/
theorem qPow_eq_qPow_iff (hr : r ≠ 0) (x y : ℂ) :
    CGP.qPow r x = CGP.qPow r y ↔ ∃ m : ℤ, y = x + 2 * r * m := by
  have h : CGP.qPow r y = CGP.qPow r x * CGP.qPow r (y - x) := by
    rw [← CGP.QPow.add]
    exact CGP.QPow.congr r (by ring)
  rw [h, eq_comm, mul_eq_left₀ (CGP.QPow.ne_zero r x), qPow_eq_one_iff hr]
  exact exists_congr fun m => ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩

/-- `E`, `F`, `K` and `K⁻¹` act on `V_(γ + 2 r m)` by the matrices by which they act on `V_γ`. -/
theorem typicalModule_rho_add (hr : r ≠ 0) (γ : ℂ) (m : ℤ) :
    hwE r r (γ + 2 * r * m + r - 1) = hwE r r (γ + r - 1) ∧
      hwK r r (γ + 2 * r * m + r - 1) = hwK r r (γ + r - 1) ∧
        hwKinv r r (γ + 2 * r * m + r - 1) = hwKinv r r (γ + r - 1) := by
  have he : γ + 2 * r * m + r - 1 = γ + r - 1 + ((2 * m : ℤ) : ℂ) * r := by
    push_cast
    ring
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    simp only [hwE, Matrix.of_apply, he, hwCoeff_add_intCast_mul hr, zpow_mul,
      zpow_ofNat, neg_one_sq, one_zpow, one_mul]
  · unfold hwK
    congr 1
    funext j
    rw [qPow_eq_qPow_iff hr]
    exact ⟨-m, by push_cast; ring⟩
  · unfold hwKinv
    congr 1
    funext j
    rw [qPow_eq_qPow_iff hr]
    exact ⟨m, by ring⟩

variable {α β : ℂ} {f : (Fin r → ℂ) →ₗ[ℂ] (Fin r → ℂ)}

/-- A linear map `V_α → V_β` that commutes with `E` and `F` is the multiple `(f v_0)_0` of the
identity of coordinates, for `β` not an integer. -/
theorem typicalModule_linearMap_eq (hr : 0 < r) (hβ : ∀ a : ℤ, β ≠ a)
    (hE : f ∘ₗ (typicalModule r α).obj.ρ E = (typicalModule r β).obj.ρ E ∘ₗ f)
    (hF : f ∘ₗ (typicalModule r α).obj.ρ F = (typicalModule r β).obj.ρ F ∘ₗ f) :
    f = f (Pi.single ⟨0, hr⟩ 1) ⟨0, hr⟩ • LinearMap.id := by
  have h0 : (typicalModule r β).obj.ρ E (f (Pi.single ⟨0, hr⟩ 1)) = 0 := by
    rw [← LinearMap.comp_apply ((typicalModule r β).obj.ρ E) f, ← hE, LinearMap.comp_apply,
      highestWeightRep_E_single_zero _ hr, map_zero]
  have h1 : f (Pi.single ⟨0, hr⟩ 1) =
      f (Pi.single ⟨0, hr⟩ 1) ⟨0, hr⟩ • (Pi.single ⟨0, hr⟩ 1 : Fin r → ℂ) :=
    highestWeightRep_eq_smul_single_of_E_apply _
      (fun j hj hjr => hwCoeff_typical_ne_zero (Or.inl hβ) hj hjr) hr h0
  refine (Pi.basisFun ℂ (Fin r)).ext fun j => ?_
  obtain ⟨j, hj⟩ := j
  rw [Pi.basisFun_apply, LinearMap.smul_apply, LinearMap.id_apply]
  induction j with
  | zero => exact h1
  | succ j ih =>
    rw [← highestWeightRep_F_single (hwCoeff_cast_self r (α + r - 1)) hj, ← LinearMap.comp_apply f,
      hF, LinearMap.comp_apply, ih (Nat.lt_of_succ_lt hj), map_smul,
      highestWeightRep_F_single _ hj, highestWeightRep_F_single _ hj]

/-- A non-zero linear map `V_α → V_β` that commutes with `E`, `F` and `K`, for `β` not an integer,
forces `β ∈ α + 2 r ℤ`. -/
theorem exists_eq_add_of_linearMap_ne_zero (hr : 0 < r) (hβ : ∀ a : ℤ, β ≠ a)
    (hE : f ∘ₗ (typicalModule r α).obj.ρ E = (typicalModule r β).obj.ρ E ∘ₗ f)
    (hF : f ∘ₗ (typicalModule r α).obj.ρ F = (typicalModule r β).obj.ρ F ∘ₗ f)
    (hK : f ∘ₗ (typicalModule r α).obj.ρ K = (typicalModule r β).obj.ρ K ∘ₗ f) (hf : f ≠ 0) :
    ∃ m : ℤ, β = α + 2 * r * m := by
  have hfc := typicalModule_linearMap_eq hr hβ hE hF
  have hc : f (Pi.single ⟨0, hr⟩ 1) ⟨0, hr⟩ ≠ 0 := fun h => hf (by rw [hfc, h, zero_smul])
  have h := congrFun (LinearMap.congr_fun hK (Pi.single ⟨0, hr⟩ 1 : Fin r → ℂ)) ⟨0, hr⟩
  rw [LinearMap.comp_apply, LinearMap.comp_apply, highestWeightRep_K_single, map_smul,
    Pi.smul_apply, smul_eq_mul, highestWeightRep_K_apply] at h
  obtain ⟨m, hm⟩ := (qPow_eq_qPow_iff hr.ne' _ _).mp (mul_right_cancel₀ hc h)
  exact ⟨m, by push_cast at hm; linear_combination hm⟩

/-- A class of parameters modulo `2` meets exactly `r` classes modulo `2 r`: every
`γ₀ + 2 a` is `γ₀ + 2 i + 2 r m` for exactly one `i < r`. -/
theorem existsUnique_shift (hr : 0 < r) (γ₀ : ℂ) (a : ℤ) :
    ∃! i : Fin r, ∃ m : ℤ, γ₀ + 2 * a = γ₀ + 2 * (i : ℕ) + 2 * r * m := by
  have hr' : (0 : ℤ) < r := by exact_mod_cast hr
  have hnn := Int.emod_nonneg a hr'.ne'
  have hlt := Int.emod_lt_of_pos a hr'
  refine ⟨⟨(a % r).toNat, by omega⟩, ⟨a / r, ?_⟩, ?_⟩
  · have h : ((a % r).toNat : ℤ) + r * (a / r) = a := by
      rw [Int.toNat_of_nonneg hnn]
      exact Int.emod_add_mul_ediv a r
    have hC : (((a % r).toNat : ℕ) : ℂ) + r * ((a / r : ℤ) : ℂ) = (a : ℂ) := by exact_mod_cast h
    dsimp only
    linear_combination -2 * hC
  · rintro ⟨i, hi⟩ ⟨m, hm⟩
    have hZ : a = (i : ℤ) + r * m := by
      have hC : ((a : ℤ) : ℂ) = (((i : ℤ) + r * m : ℤ) : ℂ) := by
        push_cast
        linear_combination hm / 2
      exact_mod_cast hC
    apply Fin.ext
    have h : a % r = i := by
      rw [hZ, Int.add_mul_emod_self_left]
      exact Int.emod_eq_of_lt (by omega) (by exact_mod_cast hi)
    simp [h]

/-- The modified dimension is even. -/
theorem modifiedDim_neg (hr : r ≠ 0) {α : ℂ} (hα : ∀ a : ℤ, α ≠ a) :
    CGP.modifiedDim r (-α) = CGP.modifiedDim r α := by
  have hα' : ∀ a : ℤ, -α ≠ a := fun a h => hα (-a) (by push_cast; linear_combination -h)
  unfold CGP.modifiedDim
  rw [CGP.ModifiedDim.eq_of_not_int hr hα', CGP.ModifiedDim.eq_of_not_int hr hα, mul_neg,
    qBrace_neg_eq, qBrace_neg_eq, mul_neg, neg_div_neg_eq]

/-- The modified dimension of a non-integral `α` has period `2 r`. -/
theorem modifiedDim_add_two_mul (hr : r ≠ 0) {α : ℂ} (hα : ∀ a : ℤ, α ≠ a) (m : ℤ) :
    CGP.modifiedDim r (α + 2 * r * m) = CGP.modifiedDim r α := by
  have hα' : ∀ a : ℤ, α + 2 * r * m ≠ a := fun a h =>
    hα (a - 2 * r * m) (by push_cast; linear_combination h)
  unfold CGP.modifiedDim
  rw [CGP.ModifiedDim.eq_of_not_int hr hα', CGP.ModifiedDim.eq_of_not_int hr hα,
    show α + 2 * r * m = α + ((2 * m : ℤ) : ℂ) * r by push_cast; ring,
    qBrace_add_intCast_mul hr, zpow_mul, zpow_ofNat, neg_one_sq, one_zpow, one_mul,
    show (r : ℂ) * (α + ((2 * m : ℤ) : ℂ) * r) = r * α + ((2 * m * r : ℤ) : ℂ) * r by
      push_cast; ring,
    qBrace_add_intCast_mul hr, zpow_mul, zpow_mul, zpow_ofNat, neg_one_sq, one_zpow, one_zpow,
    one_mul]

/-- The dual of `V_α`, `α` not an integer, is `V_(-α)`. -/
theorem nonempty_rightDual_typicalModule_iso [NeZero r] {α : ℂ} (hα : ∀ a : ℤ, α ≠ a) :
    Nonempty (typicalModule r (-α) ≅ ((typicalModule r α)ᘁ : WeightModuleB r)) := by
  have hr : 0 < r := NeZero.pos r
  have hα' : ∀ a : ℤ, -α ≠ a := fun a h => hα (-a) (by push_cast; linear_combination -h)
  have hlast : (r - 1) + 1 = r := Nat.sub_add_cancel hr
  let j : Fin r := ⟨r - 1, Nat.sub_lt hr one_pos⟩
  have hH : ((typicalModule r α)ᘁ : WeightModuleB r).obj.ρ H
      (LinearMap.proj j : Module.Dual ℂ (Fin r → ℂ)) =
      (-α + r - 1) • (LinearMap.proj j : Module.Dual ℂ (Fin r → ℂ)) := by
    rw [rightDual_typicalModule_H_proj]
    congr 1
    simp only [j]
    rw [Nat.cast_sub (show 1 ≤ r from hr)]
    push_cast
    ring
  obtain ⟨f, hf⟩ := exists_hom_typicalModule (-α) ((typicalModule r α)ᘁ : WeightModuleB r)
    (rightDual_typicalModule_E_proj_last α j hlast) hH
  have hf0 : f.hom.1 (Pi.single ⟨0, hr⟩ 1) ≠ 0 := by
    rw [hf]
    intro h
    have h' := LinearMap.congr_fun (show (LinearMap.proj j : Module.Dual ℂ (Fin r → ℂ)) = 0 from h)
      (Pi.single j 1)
    simp at h'
  have hker : LinearMap.ker f.hom.1 = ⊥ := by
    have hst : ∀ (a : UnrolledSl2 ℂ (rootQ r)), ∀ w ∈ LinearMap.ker f.hom.1,
        (typicalModule r (-α)).obj.ρ a w ∈ LinearMap.ker f.hom.1 := by
      intro a w hw
      rw [LinearMap.mem_ker] at hw ⊢
      rw [← LinearMap.comp_apply f.hom.1, f.hom.2 a, LinearMap.comp_apply, hw, map_zero]
    by_contra hne
    have htop := highestWeightRep_eq_top_of_stable _
      (fun i hi hir => hwCoeff_typical_ne_zero (Or.inl hα') hi hir) (LinearMap.ker f.hom.1)
      (fun w hw => hst E w hw) (fun w hw => hst F w hw) hne
    exact hf0 (LinearMap.mem_ker.mp (htop ▸ Submodule.mem_top))
  have hbij : Function.Bijective f.hom.1 := by
    refine ⟨LinearMap.ker_eq_bot.mp hker, ?_⟩
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp
      (LinearMap.ker_eq_bot.mp hker)
    exact (Subspace.dual_finrank_eq (K := ℂ) (V := Fin r → ℂ)).symm
  exact ⟨(ObjectProperty.fullyFaithfulι (isWeightModule r)).preimageIso
    (Hopf.FDRep.isoOfLinearEquiv (LinearEquiv.ofBijective f.hom.1 hbij) f.hom.2)⟩

end SemiRestricted

end QuantumGroup
