/-
The irreducible weight modules of the unrolled quantum group of `sl(2)` are self-dual colours.
-/
import Canon.Lemmas.CGP.ReversedRibbons.Value
import Canon.Lemmas.Checks.UnrolledSl2.SimpleModules

/-!
# Irreducible weight modules are self-dual colours

The twist of an irreducible weight module by the Cartan involution is isomorphic to its dual.  The
twist is a highest weight module.  The functional that reads the coordinate of the highest weight
vector has the same weight in the dual, and `E` kills it; so there is a non-zero homomorphism from
the twist to the dual.

## Main results

* `RefinedNotions.ColourDegeneration.isSelfDual_of_irreducible`: the isomorphism.
-/

open CategoryTheory MonoidalCategory QuantumGroup UnrolledSl2 WeightModuleB

namespace RefinedNotions.ColourDegeneration

variable {r : ℕ} [NeZero r]

omit [NeZero r] in
/-- The twist of an irreducible weight module by the Cartan involution is irreducible. -/
theorem eq_bot_or_eq_top_cartan {S : WeightModuleB r}
    (hS : ∀ p : Submodule ℂ S.obj.V, (∀ a, ∀ x ∈ p, S.obj.ρ a x ∈ p) → p = ⊥ ∨ p = ⊤)
    (p : Submodule ℂ ((cartan r).obj S).obj.V) (hp : ((cartan r).obj S).obj.IsStable p) :
    p = ⊥ ∨ p = ⊤ := by
  refine hS p fun a x hx => ?_
  have h := hp (cartanInvolution r a) x hx
  change S.obj.ρ (((cartanInvolution r).comp (cartanInvolution r)) a) x ∈ p at h
  rwa [cartanInvolution_comp_self] at h

/-- **An irreducible weight module is a self-dual colour**: its twist by the Cartan involution is
isomorphic to its dual. -/
theorem isSelfDual_of_irreducible {S : WeightModuleB r} [Nontrivial S.obj.V]
    (hS : ∀ p : Submodule ℂ S.obj.V, (∀ a, ∀ x ∈ p, S.obj.ρ a x ∈ p) → p = ⊥ ∨ p = ⊤) :
    CGP.ReversedRibbons.IsSelfDual S := by
  have hC := eq_bot_or_eq_top_cartan hS
  have : Nontrivial ((cartan r).obj S).obj.V := inferInstanceAs (Nontrivial S.obj.V)
  obtain ⟨n, lam, h, hn, -, -, ⟨e⟩⟩ := Checks.UnrolledSl2.exists_highestWeight_iso _ hC
  obtain ⟨φ, hφ⟩ : ∃ φ : S.obj.V →ₗ[ℂ] (Fin n → ℂ), φ = e.hom.1 := ⟨_, rfl⟩
  have he (a) (s : S.obj.V) : φ (S.obj.ρ (cartanInvolution r a) s) =
      (highestWeightRep r n lam h).ρ a (φ s) := hφ ▸ e.hom.2.apply a s
  -- the functional that reads the coordinate of the highest weight vector
  let ψ : Module.Dual ℂ S.obj.V := LinearMap.proj (⟨0, hn⟩ : Fin n) ∘ₗ φ
  have hE : (Sᘁ : WeightModuleB r).obj.ρ E ψ = 0 := by
    refine (dualRep_E S.obj.ρ ψ).trans (neg_eq_zero.2 (LinearMap.ext fun s => ?_))
    have h1 := he F (S.obj.ρ Kinv s)
    rw [cartanInvolution_F] at h1
    exact (congrFun h1 _).trans ((highestWeightRep_F_apply h _ _).trans (if_neg (lt_irrefl 0)))
  have hH : (Sᘁ : WeightModuleB r).obj.ρ H ψ = lam • ψ := by
    refine (dualRep_H S.obj.ρ ψ).trans (LinearMap.ext fun s => ?_)
    have h1 := he H s
    rw [cartanInvolution_H, map_neg, LinearMap.neg_apply, map_neg] at h1
    refine (congrFun h1 _).trans ((highestWeightRep_H_apply h _ _).trans ?_)
    simp [ψ]
  have hd : Module.finrank ℂ (Module.Dual ℂ S.obj.V) = n := by
    rw [Subspace.dual_finrank_eq]
    exact (finrank_eq_of_fdRep_iso e).trans (Module.finrank_fin_fun ℂ)
  have hF : ((Sᘁ : WeightModuleB r).obj.ρ F ^ n) ψ = 0 := by
    have h1 := LinearMap.aeval_self_charpoly ((Sᘁ : WeightModuleB r).obj.ρ F)
    rw [(LinearMap.isNilpotent_iff_charpoly _).1 ⟨r, (Sᘁ : WeightModuleB r).F_pow⟩, map_pow,
      Polynomial.aeval_X] at h1
    exact hd ▸ LinearMap.congr_fun h1 ψ
  let m : highestWeightRep r n lam h ⟶ (Sᘁ : WeightModuleB r).obj :=
    ⟨highestWeightMap Sᘁ n ψ, isRepHom_highestWeightMap h _ hE hH hF⟩
  have hm : m ≠ 0 := fun h0 => by
    have h1 : ψ = 0 := (highestWeightMap_single (Sᘁ : WeightModuleB r) n ψ ⟨0, hn⟩).symm.trans
      (LinearMap.congr_fun (congrArg Subtype.val h0) _)
    have h2 : φ (e.inv.1 (Pi.single ⟨0, hn⟩ 1)) = Pi.single ⟨0, hn⟩ 1 :=
      hφ ▸ LinearMap.congr_fun (congrArg Subtype.val e.inv_hom_id) _
    have h3 : φ (e.inv.1 (Pi.single ⟨0, hn⟩ 1)) ⟨0, hn⟩ = 0 := LinearMap.congr_fun h1 _
    rw [h2, Pi.single_eq_same] at h3
    exact one_ne_zero h3
  have hi : Function.Injective (e.hom ≫ m).1 := by
    refine LinearMap.ker_eq_bot.1 ((hC _ (Hopf.FDRep.isStable_ker _)).resolve_right fun h0 => hm ?_)
    rw [← cancel_epi e.hom, Limits.comp_zero]
    exact Hopf.FDRep.hom_ext (LinearMap.ker_eq_top.1 h0)
  have := Hopf.FDRep.isIso_of_bijective (e.hom ≫ m) ⟨hi,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm).1 hi⟩
  exact ⟨ObjectProperty.isoMk _ (asIso (e.hom ≫ m))⟩

end RefinedNotions.ColourDegeneration
