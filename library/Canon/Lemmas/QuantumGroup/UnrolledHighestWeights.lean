/-
The simple weight modules of the unrolled quantum group of `sl(2)` by their highest weights.
-/
import Canon.Lemmas.Checks.UnrolledSl2.SimpleModules

/-!
# Simple weight modules and their highest weights

The literature introduces the modules `V_α` and `S_i` of `U_q^H sl(2)` as the simple weight modules
with highest weights `α + r - 1` and `i`; here they are given by matrices. The two agree.

## Main results

* `QuantumGroup.UnrolledSl2.nonempty_iso_typicalModule_iff`
* `QuantumGroup.UnrolledSl2.nonempty_iso_standardModule_iff`
-/

open CategoryTheory

namespace QuantumGroup.UnrolledSl2

variable {r : ℕ}

/-- A module isomorphic to a simple highest weight module is a simple module with this highest
weight, and conversely. -/
theorem nonempty_iso_highestWeightRep_iff {n : ℕ} {lam : ℂ} (hn : 0 < n)
    (h : hwCoeff r lam n = 0) (hc : ∀ j, 0 < j → j < n → hwCoeff r lam j ≠ 0)
    (V : WeightModuleB r) :
    Nonempty (V.obj ≅ highestWeightRep r n lam h) ↔
      Simple V.obj ∧ ∃ x, x ≠ 0 ∧ V.obj.ρ E x = 0 ∧ V.obj.ρ H x = lam • x := by
  have hs := Checks.UnrolledSl2.simple_highestWeightRep hn h hc
  constructor
  · rintro ⟨e⟩
    have hnat a y : V.obj.ρ a (e.inv.1 y) = e.inv.1 ((highestWeightRep r n lam h).ρ a y) :=
      (LinearMap.congr_fun (e.inv.2 a) y).symm
    refine ⟨Simple.of_iso e, e.inv.1 (Pi.single ⟨0, hn⟩ 1), fun h0 => ?_, ?_, ?_⟩
    · have h1 := (LinearMap.congr_fun (congrArg Subtype.val e.inv_hom_id) _).symm.trans
        ((congrArg e.hom.1 h0).trans (map_zero _))
      exact one_ne_zero (Pi.single_eq_zero_iff.1 h1)
    · rw [hnat, highestWeightRep_E_single_zero, map_zero]
    · rw [hnat, highestWeightRep_H_single, map_smul]
      simp
  · rintro ⟨hV, x, hx, hE, hH⟩
    obtain ⟨hV₀, hV'⟩ := (Hopf.FDRep.simple_iff _).1 hV
    obtain ⟨m, μ, h', hm, -, hc', ⟨e⟩⟩ := Checks.UnrolledSl2.exists_highestWeight_iso V hV'
    have hnat a : (highestWeightRep r m μ h').ρ a (e.hom.1 x) = e.hom.1 (V.obj.ρ a x) :=
      (LinearMap.congr_fun (e.hom.2 a) x).symm
    have hy := highestWeightRep_eq_smul_single_of_E_apply h' hc' hm
      ((hnat E).trans ((congrArg e.hom.1 hE).trans (map_zero _)))
    have hy0 : e.hom.1 x ≠ 0 := fun h0 => hx
      ((LinearMap.congr_fun (congrArg Subtype.val e.hom_inv_id) x).symm.trans
        ((congrArg e.inv.1 h0).trans (map_zero _)))
    obtain rfl : μ = lam := smul_left_injective ℂ hy0 <| by
      have h1 := (hnat H).trans ((congrArg e.hom.1 hH).trans (map_smul _ _ _))
      rw [hy, map_smul, highestWeightRep_H_single, smul_comm, ← hy] at h1
      simpa using h1
    obtain rfl : m = n := by
      refine (not_lt.1 fun hlt => ?_).antisymm (not_lt.1 fun hlt => ?_)
      · exact hc' n hn hlt h
      · exact hc m hm hlt h'
    exact ⟨e⟩

/-- **The modules `V_α`.** For `α` not an integer, or a multiple of `r`, `V_α` is the simple weight
module with highest weight `α + r - 1`. -/
theorem nonempty_iso_typicalModule_iff (hr : 0 < r) {α : ℂ}
    (hα : (∀ n : ℤ, α ≠ n) ∨ ∃ n : ℤ, α = n * r) (V : WeightModuleB r) :
    Nonempty (V ≅ typicalModule r α) ↔
      Simple V.obj ∧ ∃ x, x ≠ 0 ∧ V.obj.ρ E x = 0 ∧ V.obj.ρ H x = (α + r - 1) • x :=
  Iff.trans ⟨fun ⟨e⟩ => ⟨(ObjectProperty.ι _).mapIso e⟩, fun ⟨e⟩ => ⟨ObjectProperty.isoMk _ e⟩⟩
    (nonempty_iso_highestWeightRep_iff hr _ (fun _ hj hjr => hwCoeff_typical_ne_zero hα hj hjr) V)

/-- **The modules `S_i`.** For `i < r` the module `S_i` is the simple weight module with highest
weight `i`. -/
theorem nonempty_iso_standardModule_iff (i : Fin r) (V : WeightModuleB r) :
    Nonempty (V ≅ standardModule r i) ↔
      Simple V.obj ∧ ∃ x, x ≠ 0 ∧ V.obj.ρ E x = 0 ∧ V.obj.ρ H x = (i : ℂ) • x :=
  Iff.trans ⟨fun ⟨e⟩ => ⟨(ObjectProperty.ι _).mapIso e⟩, fun ⟨e⟩ => ⟨ObjectProperty.isoMk _ e⟩⟩
    (nonempty_iso_highestWeightRep_iff i.1.succ_pos _
      (fun _ hj hji => hwCoeff_standard_ne_zero hj (Nat.lt_succ_iff.1 hji) i.2) V)

end QuantumGroup.UnrolledSl2
