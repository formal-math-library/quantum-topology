import Canon.Bridge.Proofs.CGP.Colours
import Canon.Lemmas.Checks.UnrolledSl2.SimpleModules
import Canon.Other.Proofs.QuantumInvariant.UnrolledLinkInvariant
import Canon.Published3.QuantumGroup.TypicalModule

/-!
# Typical modules of the unrolled quantum group

A proof in the library calls a weight module typical if it is isomorphic to a module `V_α`, for a
parameter `α` that is not an integer or is a multiple of `r`. Officially a weight module is typical
if it is simple with a highest weight of this kind. The bijection `CGP.Bridge.moduleEquiv r` between
the weight modules of the proof and the official ones carries the typical modules to each other.
-/

open CategoryTheory QuantumGroup UnrolledSl2 CGP.Bridge

namespace Published3.Links.UnrolledModules

variable {r : ℕ}

/-- The module `V_α` is typical for every typical parameter `α`, and so are the modules isomorphic
to it. -/
theorem isTypical_of_iso_typicalModule (hr : 0 < r) {α : ℂ}
    (hα : (∀ n : ℤ, α ≠ n) ∨ ∃ n : ℤ, α = n * r) {V : WeightModuleB r} (e : typicalModule r α ≅ V) :
    UnrolledSl2.isTypical r V := by
  have hs : Simple ((isWeightModule r).ι.obj (typicalModule r α)) :=
    Checks.UnrolledSl2.simple_highestWeightRep hr _ fun _ hj hjr =>
      hwCoeff_typical_ne_zero hα hj hjr
  let x : (typicalModule r α).obj.V := (Pi.single ⟨0, hr⟩ 1 : Fin r → ℂ)
  have hcomm : ∀ a, V.obj.ρ a (e.hom.hom.1 x) = e.hom.hom.1 ((typicalModule r α).obj.ρ a x) :=
    fun a => (LinearMap.congr_fun (e.hom.hom.2 a) x).symm
  refine ⟨Simple.of_iso ((isWeightModule r).ι.mapIso e).symm, e.hom.hom.1 x, α, fun h => ?_, ?_, ?_,
    hα⟩
  · have h₁ : x = 0 := (congrArg (fun f : typicalModule r α ⟶ typicalModule r α => f.hom.1 x)
      e.hom_inv_id).symm.trans ((congrArg e.inv.hom.1 h).trans (map_zero _))
    exact one_ne_zero (Pi.single_eq_zero_iff.1 h₁)
  · exact (hcomm E).trans ((congrArg _ (highestWeightRep_E_single_zero _ hr)).trans (map_zero _))
  · have h : (typicalModule r α).obj.ρ H x = (α + (r - 1)) • x :=
      (highestWeightRep_H_single (hwCoeff_cast_self r (α + r - 1)) (⟨0, hr⟩ : Fin r)).trans
        (congrArg (· • x) (by simp [add_sub_assoc]))
    exact (hcomm H).trans ((congrArg _ h).trans (map_smul _ _ _))

/-- **Typical modules.** For `r ≥ 2` an official weight module is typical exactly when the weight
module over the quotient algebra that corresponds to it is isomorphic to a module `V_α` with a
typical parameter `α`. -/
theorem isTypical_moduleEquiv_iff [r.AtLeastTwo] (V : WeightModuleB r) :
    Canon.UnrolledWeightModule.isTypical r (moduleEquiv r V) ↔ UnrolledSl2.isTypical r V := by
  classical
  have hr : 0 < r := Nat.pos_of_neZero r
  have hiso : ∀ α, Nonempty (toOtherObj V ≅ Canon.UnrolledWeightModule.highestWeightModule r α) ↔
      Nonempty (V ≅ typicalModule r α) := fun α => by
    rw [← toOtherObj_typicalModule]
    exact ⟨fun ⟨e⟩ => ⟨(toOtherModule r).preimageIso e⟩, fun ⟨e⟩ => ⟨(toOtherModule r).mapIso e⟩⟩
  constructor
  · rintro ⟨α, hα, h⟩
    obtain ⟨e⟩ := (hiso α).1 h
    exact isTypical_of_iso_typicalModule hr hα e.symm
  · rintro ⟨hs, x, α, hx, hE, hH, hα⟩
    refine ⟨α, hα, (hiso α).2 ?_⟩
    have hF : (V.obj.ρ F ^ r) x = 0 := by
      rw [V.F_pow]
      rfl
    have hex : ∃ m, (V.obj.ρ F ^ m) x = 0 := ⟨r, hF⟩
    obtain ⟨h, ⟨e⟩⟩ := Checks.UnrolledSl2.exists_iso_of_highest_weight_vector V
      ((Hopf.FDRep.simple_iff _).1 hs).2 hx hE (lam := α + r - 1) (by rw [hH, add_sub_assoc])
      (Nat.find_spec hex) fun m => Nat.find_min hex
    have hn : Nat.find hex = r := by
      refine (Nat.find_min' hex hF).antisymm (not_lt.1 fun hlt => ?_)
      refine hwCoeff_typical_ne_zero hα (Nat.pos_of_ne_zero fun h0 => hx ?_) hlt h
      exact (Nat.find_eq_zero hex).1 h0
    generalize Nat.find hex = n at h e hn
    subst hn
    exact ⟨ObjectProperty.isoMk _ e⟩

end Published3.Links.UnrolledModules
