/-
For coprime rank and degree every point of the moduli space is irreducible.
-/
import Canon.QuantumRep.SUn.Moduli

/-!
# The moduli space for coprime rank and degree

On a subspace that a representation keeps, the relator has determinant one, being a product of
commutators, and the central holonomy is multiplication by a root of unity.  So the order of that
root divides the dimension of the subspace.

## Main result

* `QuantumRep.SUn.irreducibleModuli_eq_univ`: for coprime rank and degree every class is
  irreducible.
-/

open Complex FlatConnection Matrix
open scoped Real

namespace QuantumRep.SUn

/-- **For coprime rank and degree every class is irreducible.** -/
theorem irreducibleModuli_eq_univ {g n : ℕ} [NeZero n] {d : ZMod n} (hd : Nat.Coprime d.val n) :
    irreducibleModuli g n d = Set.univ := by
  refine Set.eq_univ_of_forall fun m => ?_
  induction m using Quotient.inductionOn' with
  | h ρ =>
  refine ⟨ρ, ⟨Nat.pos_of_ne_zero (NeZero.ne n), fun W hW => ?_⟩, rfl⟩
  have hT : ∀ x, ∃ t : (Module.End ℂ W)ˣ, ∀ v, (t.1 v : Fin n → ℂ) = (ρ.1 x).1 *ᵥ v := fun x => by
    let f : Module.End ℂ W := (toLin' (ρ.1 x).1).restrict (hW x)
    have hf : Function.Injective f := fun v w h => Subtype.ext (by
      have : ((ρ.1 x)⁻¹).1 *ᵥ (ρ.1 x).1 *ᵥ v.1 = ((ρ.1 x)⁻¹).1 *ᵥ (ρ.1 x).1 *ᵥ w.1 :=
        congrArg (fun u : W => ((ρ.1 x)⁻¹).1 *ᵥ u.1) h
      rwa [mulVec_mulVec, mulVec_mulVec, ← Submonoid.coe_mul, inv_mul_cancel, Submonoid.coe_one,
        one_mulVec, one_mulVec] at this)
    exact ⟨LinearMap.GeneralLinearGroup.ofLinearEquiv (LinearEquiv.ofInjectiveEndo f hf),
      fun v => rfl⟩
  choose t ht using hT
  have hlift : ∀ (w : FreeGroup (Option (Fin g × Fin 2))) (v : W),
      ((FreeGroup.lift t w).1 v : Fin n → ℂ) = (FreeGroup.lift ρ.1 w).1 *ᵥ v := by
    intro w
    induction w using FreeGroup.induction_on with
    | C1 => simp
    | of x => simpa using ht x
    | inv_of x _ =>
      intro v
      have h : (t x).1 ((t x)⁻¹.1 v) = v := by
        rw [← Module.End.mul_apply, ← Units.val_mul, mul_inv_cancel, Units.val_one,
          Module.End.one_apply]
      conv_rhs => rw [← h, ht]
      rw [map_inv, map_inv, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of, mulVec_mulVec,
        ← Submonoid.coe_mul, inv_mul_cancel, Submonoid.coe_one, one_mulVec]
    | mul v w hv hw =>
      intro u
      rw [map_mul, map_mul, Units.val_mul, Module.End.mul_apply, hv, hw, mulVec_mulVec,
        ← Submonoid.coe_mul]
  have hrel : FreeGroup.lift t
      (FreeGroup.map some (FreeGroup.mk (surfaceWord g)) * (FreeGroup.of none)⁻¹) = 1 :=
    Units.ext (LinearMap.ext fun v => Subtype.ext (by
      rw [hlift, ρ.2.1 _ (Set.mem_insert _ _), Submonoid.coe_one, one_mulVec]
      rfl))
  have hdet : LinearMap.det (t none).1 = 1 := by
    let D : (Module.End ℂ W)ˣ →* ℂˣ := Units.map LinearMap.det
    have hw (f : Fin g × Fin 2 → ℂˣ) : FreeGroup.lift f (FreeGroup.mk (surfaceWord g)) = 1 := by
      rw [FreeGroup.lift_mk, surfaceWord]
      induction List.finRange g with
      | nil => rfl
      | cons i L ih =>
        rw [List.flatMap_cons, List.map_append, List.prod_append, ih, mul_one]
        simp [mul_comm]
    have h : D (FreeGroup.lift t (FreeGroup.map some (FreeGroup.mk (surfaceWord g)))) = 1 :=
      (DFunLike.congr_fun (f := (D.comp (FreeGroup.lift t)).comp (FreeGroup.map some))
        (g := FreeGroup.lift fun x => D (t (some x))) (FreeGroup.ext_hom _ _ fun x => by simp)
          _).trans (hw _)
    rw [map_mul, map_inv, mul_inv_eq_one, FreeGroup.lift_apply_of] at hrel
    rw [hrel] at h
    exact congrArg Units.val h
  have hscalar : (t none).1 = exp ((2 * π * d.val / n : ℝ) * I) • LinearMap.id :=
    LinearMap.ext fun v => Subtype.ext (by
      rw [ht, ρ.2.2]
      simp [specialUnitaryCentre, smul_mulVec])
  rw [hscalar, LinearMap.det_smul, LinearMap.det_id, mul_one, ← Complex.exp_nat_mul,
    Complex.exp_eq_one_iff] at hdet
  obtain ⟨q, hq⟩ := hdet
  have hdvd : n ∣ Module.finrank ℂ W := by
    refine hd.symm.dvd_of_dvd_mul_right (Int.natCast_dvd_natCast.1 ⟨q, ?_⟩)
    have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
    have hπ : (2 : ℂ) * π * I ≠ 0 := Complex.two_pi_I_ne_zero
    have : ((Module.finrank ℂ W * d.val : ℕ) : ℂ) = ((n * q : ℤ) : ℂ) := by
      push_cast at hq ⊢
      field_simp at hq
      linear_combination hq
    exact_mod_cast this
  rcases Nat.eq_zero_or_pos (Module.finrank ℂ W) with h0 | h0
  · exact Or.inl (Submodule.finrank_eq_zero.1 h0)
  · refine Or.inr (Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le W) ?_))
    rw [Module.finrank_fin_fun]
    exact Nat.le_of_dvd h0 hdvd

end QuantumRep.SUn
