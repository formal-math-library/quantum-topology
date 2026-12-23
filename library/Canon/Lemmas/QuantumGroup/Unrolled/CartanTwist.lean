/-
The Cartan involution of the unrolled quantum group keeps the twist and exchanges the modules of
opposite parameters.
-/
import Canon.Lemmas.Checks.UnrolledSl2.TwistUnique
import Canon.Lemmas.QuantumGroup.Unrolled.CartanFunctor
import Canon.Lemmas.QuantumGroup.UnrolledRepresentatives
import Canon.Lemmas.TensorCat.RankFiniteness.Transport

/-!
# The Cartan involution, the twist and the modules `V_α`

The twist of weight modules by the Cartan involution is an equivalence. It carries the twist of the
category to itself, because this is the only ribbon structure, and the module `V_α` to `V_(-α)`.

## Main results

* `QuantumGroup.UnrolledSl2.WeightModuleB.cartan_map_twist`: the functor carries the twist to the
  twist.
* `QuantumGroup.UnrolledSl2.WeightModuleB.nonempty_cartan_typicalModule_iso`: the image of `V_α`.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace QuantumGroup.UnrolledSl2.WeightModuleB

variable {r : ℕ} [NeZero r]

instance : (cartan r).IsEquivalence :=
  (cartanEquivalence (isWeightModule r) cartanTwist_weight_conditions).isEquivalence_functor

/-- The twist by the Cartan involution carries the twist of the category to itself. -/
theorem cartan_map_twist (X : WeightModuleB r) :
    (cartan r).map ((twist r).hom.app X) = (twist r).hom.app ((cartan r).obj X) := by
  have h0 : TensorCat.IsRibbon (twist r) :=
    isRibbon_of_ribbonSum _ fun V v => (ribbonOperatorEquiv V).apply_symm_apply v
  have h := TensorCat.IsRibbon.of_preservesTwist (cartan r)
    (TensorCat.map_pullbackTwist_app (cartan r) (twist r)) h0
  have e := TensorCat.map_pullbackTwist_app (cartan r) (twist r) X
  rwa [(Checks.UnrolledSl2.isRibbon_iff_eq_twist _).1 h] at e

/-- A weight module of dimension `r` with a highest weight vector of weight `β + r - 1` is `V_β`,
for `β` not an integer or a multiple of `r`. -/
theorem nonempty_typicalModule_iso {β : ℂ} (hβ : (∀ a : ℤ, β ≠ a) ∨ ∃ a : ℤ, β = a * r)
    (N : WeightModuleB r) (hN : Module.finrank ℂ N.obj.V = r) {x : N.obj.V} (hx : x ≠ 0)
    (hE : N.obj.ρ E x = 0) (hH : N.obj.ρ H x = (β + r - 1) • x) :
    Nonempty (typicalModule r β ≅ N) := by
  have hr : 0 < r := NeZero.pos r
  obtain ⟨f, hf, -⟩ := existsUnique_hom_typicalModule hr β N hE hH
  have hker : LinearMap.ker f.hom.1 = ⊥ := by
    have hst : ∀ (a : UnrolledSl2 ℂ (rootQ r)), ∀ w ∈ LinearMap.ker f.hom.1,
        (typicalModule r β).obj.ρ a w ∈ LinearMap.ker f.hom.1 := by
      intro a w hw
      rw [LinearMap.mem_ker] at hw ⊢
      rw [← LinearMap.comp_apply f.hom.1, f.hom.2 a, LinearMap.comp_apply, hw, map_zero]
    by_contra hne
    have htop := highestWeightRep_eq_top_of_stable _
      (fun i hi hir => hwCoeff_typical_ne_zero hβ hi hir) (LinearMap.ker f.hom.1)
      (fun w hw => hst E w hw) (fun w hw => hst F w hw) hne
    exact hx (hf.symm.trans (LinearMap.mem_ker.mp (htop ▸ Submodule.mem_top)))
  have hbij : Function.Bijective f.hom.1 := by
    refine ⟨LinearMap.ker_eq_bot.mp hker, ?_⟩
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp
      (LinearMap.ker_eq_bot.mp hker)
    rw [hN]
    exact Module.finrank_fin_fun ℂ
  exact ⟨ObjectProperty.isoMk _ (Hopf.FDRep.isoOfLinearEquiv (LinearEquiv.ofBijective f.hom.1 hbij)
    f.hom.2)⟩

/-- The twist of the simple module `V_α` by the Cartan involution is `V_(-α)`. -/
theorem nonempty_cartan_typicalModule_iso {α : ℂ}
    (hα : (∀ a : ℤ, α ≠ a) ∨ ∃ a : ℤ, α = a * r) :
    Nonempty ((cartan r).obj (typicalModule r α) ≅ typicalModule r (-α)) := by
  have hr : 0 < r := NeZero.pos r
  have hlast : r - 1 < r := by omega
  have hα' : (∀ a : ℤ, -α ≠ a) ∨ ∃ a : ℤ, -α = a * r := by
    obtain h | ⟨a, rfl⟩ := hα
    · exact Or.inl fun a ha => h (-a) (by rw [Int.cast_neg, ← ha, neg_neg])
    · exact Or.inr ⟨-a, by rw [Int.cast_neg, neg_mul]⟩
  let N : WeightModuleB r :=
    ⟨cartanTwist r (typicalModule r α).obj, cartanTwist_weight_conditions _ (typicalModule r α).2⟩
  obtain ⟨e⟩ := nonempty_typicalModule_iso hα' N (Module.finrank_fin_fun ℂ)
    (x := (Pi.single ⟨r - 1, hlast⟩ 1 : Fin r → ℂ)) (Pi.single_ne_zero_iff.2 one_ne_zero)
    ((LinearMap.congr_fun (cartanTwist_E r _) _).trans
      (highestWeightRep_F_single_last _ (Nat.sub_add_cancel hr))) (by
    refine (LinearMap.congr_fun (cartanTwist_H r _) _).trans ?_
    rw [LinearMap.neg_apply]
    refine (congrArg Neg.neg (highestWeightRep_H_single _ ⟨r - 1, hlast⟩)).trans ?_
    rw [← neg_smul]
    congr 1
    push_cast [Nat.cast_sub hr]
    ring)
  exact ⟨e.symm⟩

end QuantumGroup.UnrolledSl2.WeightModuleB
