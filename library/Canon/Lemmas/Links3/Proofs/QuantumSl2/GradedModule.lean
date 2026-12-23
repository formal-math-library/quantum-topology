import Canon.Lemmas.QuantumGroup.QNumber
import Canon.Other.Proofs.Lemmas.QuantumGroup.QuantumSl2
import Canon.Published3.QuantumSl2.GradedModule
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Operators with the relations of quantum `sl₂`

The proofs use two operators `e` and `f` that shift subspaces `W m` by two, with the commutator
`t (p ^ m - p ^ (-m))` on `W m`, where `t` is any scalar and the `W m` need not span the space.
This says exactly that the sum of the `W m` is an official weight module of quantum `sl₂` at `p`,
once `e` is divided by `t (p - p⁻¹)`.

## Main results

* `isWeightModule_iff`: the official weight modules, in terms of the relations of the proofs.
* `isQuantumSl2Action_iff`: the relations of the proofs, in terms of the official weight modules.
* `iSupIndep_of_isQuantumSl2Action`: the subspaces are independent.
-/

namespace Published3.Links.QuantumSl2

open Published3.QuantumSl2 Canon

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] {p : kˣ} {t : k}
  {W : ℤ → Submodule k V} {e f : Module.End k V}

/-- The denominator of the quantum integers vanishes only for `p = ±1`. -/
theorem sub_inv_ne_zero (hp : p ^ 2 ≠ 1) : (p : k) - ((p⁻¹ : kˣ) : k) ≠ 0 := by
  rw [sub_ne_zero, Ne, Units.val_inj, eq_inv_iff_mul_eq_one, ← sq]
  exact hp

/-- **Official weight modules.** For `p ≠ ±1` a graded space with two operators is a weight module
of quantum `sl₂` exactly when the operators satisfy the relations of the proofs with the scalar
`(p - p⁻¹)⁻¹`. -/
theorem isWeightModule_iff (hp : p ^ 2 ≠ 1) : IsWeightModule p W e f ↔
    DirectSum.IsInternal W ∧ IsQuantumSl2Action p ((p : k) - ((p⁻¹ : kˣ) : k))⁻¹ W e f := by
  have hs (m : ℤ) : ((p : k) - ((p⁻¹ : kˣ) : k))⁻¹ * (((p ^ m : kˣ) : k) - ((p ^ (-m) : kˣ) : k)) =
      QuantumGroup.qInt p m := by
    rw [← QuantumGroup.sub_inv_mul_qInt, inv_mul_cancel_left₀ (sub_inv_ne_zero hp)]
  refine ⟨fun h => ⟨h.isInternal, h.E_mem _, h.F_mem _, fun {m v} hv => ?_⟩,
    fun ⟨hW, h⟩ => ⟨hW, fun _ _ hv => h.e_mem hv, fun _ _ hv => h.f_mem hv, fun m v hv => ?_⟩⟩
  · rw [hs, ← h.comm m hv, add_sub_cancel]
  · rw [h.commutator hv, hs, add_sub_cancel_left]

/-- Independent subspaces form a direct sum inside their sum. -/
theorem isInternal_submoduleOf (hW : iSupIndep W) :
    DirectSum.IsInternal fun m => (W m).submoduleOf (⨆ m, W m) := by
  have hle (m : ℤ) : W m ≤ ⨆ m, W m := le_iSup W m
  have hmap (m : ℤ) : ((W m).submoduleOf (⨆ m, W m)).map (⨆ m, W m).subtype = W m := by
    rw [Submodule.submoduleOf, Submodule.map_comap_subtype, inf_of_le_right (hle m)]
  refine (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2 ⟨?_, ?_⟩
  · rw [← iSupIndep_map_orderIso_iff (⨆ m, W m).mapIic]
    refine .of_coe_Iic_comp ?_
    rwa [show ((↑) ∘ ((⨆ m, W m).mapIic ∘ fun m => (W m).submoduleOf (⨆ m, W m)) :
      ℤ → Submodule k V) = W from funext hmap]
  · refine Submodule.map_injective_of_injective (⨆ m, W m).subtype_injective ?_
    rw [Submodule.map_iSup, Submodule.map_top, Submodule.range_subtype]
    exact iSup_congr hmap

/-- **The relations of the proofs.** Operators satisfy them for independent subspaces `W m` exactly
when they restrict to the sum of the `W m` and make it, once `e` is divided by `t (p - p⁻¹)`, an
official weight module of quantum `sl₂`. -/
theorem isQuantumSl2Action_iff (hp : p ^ 2 ≠ 1) (ht : t ≠ 0) (hW : iSupIndep W) :
    IsQuantumSl2Action p t W e f ↔
      ∃ (he : ∀ v ∈ ⨆ m, W m, e v ∈ ⨆ m, W m) (hf : ∀ v ∈ ⨆ m, W m, f v ∈ ⨆ m, W m),
        IsWeightModule p (fun m => (W m).submoduleOf (⨆ m, W m))
          ((t * ((p : k) - ((p⁻¹ : kˣ) : k)))⁻¹ • e.restrict he) (f.restrict hf) := by
  have hd := sub_inv_ne_zero hp
  have hc : (t * ((p : k) - ((p⁻¹ : kˣ) : k)))⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero ht hd)
  have hs (x : k) : (t * ((p : k) - ((p⁻¹ : kˣ) : k)))⁻¹ * (t * x) =
      ((p : k) - ((p⁻¹ : kˣ) : k))⁻¹ * x := by
    field_simp
  have hle (m : ℤ) : W m ≤ ⨆ m, W m := le_iSup W m
  constructor
  · intro h
    refine ⟨fun v hv => ?_, fun v hv => ?_,
      (isWeightModule_iff hp).2 ⟨isInternal_submoduleOf hW, fun hv => ?_, fun hv => ?_,
        fun {m v} hv => Subtype.ext ?_⟩⟩
    · induction hv using Submodule.iSup_induction' with
      | mem m v hv => exact hle _ (h.e_mem hv)
      | zero => simp
      | add v w _ _ hv hw => simpa using add_mem hv hw
    · induction hv using Submodule.iSup_induction' with
      | mem m v hv => exact hle _ (h.f_mem hv)
      | zero => simp
      | add v w _ _ hv hw => simpa using add_mem hv hw
    · exact Submodule.smul_mem _ _ (h.e_mem hv)
    · exact h.f_mem hv
    · have hc := congrArg ((t * ((p : k) - ((p⁻¹ : kˣ) : k)))⁻¹ • ·) (h.commutator hv)
      simp only [smul_add, smul_smul, ← map_smul f, hs] at hc
      exact hc
  · rintro ⟨he, hf, h⟩
    have h' := ((isWeightModule_iff hp).1 h).2
    refine ⟨fun {m v} hv => ?_, fun {m v} hv => ?_, fun {m v} hv => ?_⟩
    · exact (Submodule.smul_mem_iff _ hc).1 (h'.e_mem (v := ⟨v, hle m hv⟩) hv)
    · exact h'.f_mem (v := ⟨v, hle m hv⟩) hv
    · have hv' := congrArg Subtype.val (h'.commutator (v := ⟨v, hle m hv⟩) hv)
      refine (smul_right_injective V hc).eq_iff.1 ?_
      simp only [smul_add, smul_smul, ← map_smul f, hs]
      exact hv'

/-- The subspaces `W m` are independent when `p` has infinite order and the characteristic is not
two: the commutator of `e` and `f` acts on them by different scalars. -/
theorem iSupIndep_of_isQuantumSl2Action (h : IsQuantumSl2Action p t W e f) (ht : t ≠ 0)
    (hp : ¬ IsOfFinOrder p) (h2 : (2 : k) ≠ 0) : iSupIndep W := by
  have hinj : Function.Injective fun m : ℤ => t * (((p ^ m : kˣ) : k) - ((p ^ (-m) : kˣ) : k)) := by
    intro m n hmn
    have hp' := injective_zpow_iff_not_isOfFinOrder.2 hp
    have hz : (((p ^ m : kˣ) : k) - ((p ^ n : kˣ) : k)) * (1 + ((p ^ (-m - n) : kˣ) : k)) = 0 := by
      have hm : ((p ^ m : kˣ) : k) * ((p ^ (-m - n) : kˣ) : k) = ((p ^ (-n) : kˣ) : k) := by
        rw [← Units.val_mul, ← zpow_add]
        congr 2
        ring
      have hn : ((p ^ n : kˣ) : k) * ((p ^ (-m - n) : kˣ) : k) = ((p ^ (-m) : kˣ) : k) := by
        rw [← Units.val_mul, ← zpow_add]
        congr 2
        ring
      linear_combination mul_left_cancel₀ ht hmn + hm - hn
    refine (mul_eq_zero.1 hz).elim (fun h => hp' (Units.ext (sub_eq_zero.1 h))) fun h => ?_
    have h1 : p ^ (2 * (-m - n)) = p ^ (0 : ℤ) := Units.ext <| by
      rw [two_mul, zpow_add, Units.val_mul, eq_neg_of_add_eq_zero_right h, zpow_zero]
      simp
    have h0 : -m - n = 0 := by simpa using hp' h1
    rw [h0, zpow_zero, Units.val_one, one_add_one_eq_two] at h
    exact absurd h h2
  refine ((Module.End.eigenspaces_iSupIndep (e * f - f * e)).comp hinj).mono fun m v hv => ?_
  rw [Function.comp_apply, Module.End.mem_eigenspace_iff]
  exact sub_eq_of_eq_add' (h.commutator hv)

end Published3.Links.QuantumSl2
