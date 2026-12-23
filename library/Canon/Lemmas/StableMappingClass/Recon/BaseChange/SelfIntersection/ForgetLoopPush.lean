/-
Forgetting points after a push-forward along a non-separating gluing.
-/
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.GluingIntegrals
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.SelfIntersection.Lifted
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Transversal.Pairs
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Transversal.Product
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.Discharge.ForgetLifts
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.KappaGluing
import Canon.Lemmas.StableMappingClass.Recon.GraphSum.Transport

/-!
# Pull-back by forgetting of a push-forward along a non-separating gluing

Push-forward by forgetting commutes with gluing, so by duality pull-back by forgetting carries
push-forwards along a gluing to those along the gluing with a point more.

## Main results

* `StableMappingClass.Recon.isPushforward_pullback_forgetNew`: forgetting the two points before
  the branches.
-/

open DirectSum AlgebraicTopology ModuliIntersectionData StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

/-- The exchange of the pairs from the two cycles of gluing with a new point. -/
theorem pairExchange_eq_extendPerm_mul (n : ℕ) :
    (pairExchange n : Equiv.Perm (Fin (n + 4))) =
      extendPerm (Fin.cycleIcc (Fin.last n).castSucc.castSucc (Fin.last (n + 2)))⁻¹ *
        (Fin.cycleIcc (Fin.last (n + 1)).castSucc.castSucc (Fin.last (n + 3)))⁻¹ := by
  have hinv : (pairExchange n)⁻¹ = pairExchange n :=
    inv_eq_of_mul_eq_one_right (pairExchange_mul_self n)
  rw [← hinv, pairExchange_eq_mul_extendPerm, mul_inv_rev]
  refine congrArg (· * _) (inv_eq_of_mul_eq_one_right ?_)
  rw [← extendPerm_mul, mul_inv_cancel, extendPerm_one]

variable {M : ModuliIntersectionData.{1}} {g g' n : ℕ} (hM : M.IsDeligneMumford)
  (hG : GluingBaseChange M)
include hM hG

/-- **Forgetting after a push-forward along a gluing.** -/
theorem isPushforward_pullback_forget_glueNonsep (h : g' + 1 = g) (hs : 2 < 2 * g + n)
    (hs' : 2 < 2 * g' + (n + 2)) {y : ComplexCohomology (M.space g' (n + 2))}
    {β : ComplexCohomology (M.space g n)}
    (hβ : IsPushforward (M.glueNonsep (n := n) h).hom (M.integral g' (n + 2)) (M.integral g n)
      y β) :
    IsPushforward (glueNonsepNew M h) (M.integral g' (n + 3)) (M.integral g (n + 1))
      (ComplexCohomology.pullback (M.forget hs') y) (ComplexCohomology.pullback (M.forget hs) β) :=
  fun c => by
  obtain ⟨d, hd⟩ := exists_isPushforward_space hM hs (M.forget hs) (M.integral g (n + 1)) c
  have hd' := hG.glueNonsep g g' n h hs hs' c d hd
  rw [← IsPushforward.apply_mul_left (integral_eq_zero_of_odd hM (by omega))
    (integral_eq_zero_of_odd hM hs) hd β, hβ, ← IsPushforward.apply_mul_left
      (integral_eq_zero_of_odd hM (by omega)) (integral_eq_zero_of_odd hM hs') hd' y]

/-- **Forgetting the two points before the branches.** -/
theorem isPushforward_pullback_forgetNew (h : g' + 1 = g) (hs : 2 < 2 * g + n)
    (hs' : 2 < 2 * g' + (n + 2)) {y : ComplexCohomology (M.space g' (n + 2))}
    {β : ComplexCohomology (M.space g n)}
    (hβ : IsPushforward (M.glueNonsep (n := n) h).hom (M.integral g' (n + 2)) (M.integral g n)
      y β) :
    IsPushforward (M.glueNonsep (n := n + 2) h).hom (M.integral g' (n + 2 + 2))
      (M.integral g (n + 2)) (ComplexCohomology.pullback (forgetNew M hs') y)
      (ComplexCohomology.pullback (M.forget (show 2 < 2 * g + (n + 1) by omega))
        (ComplexCohomology.pullback (M.forget hs) β)) := by
  set c := Fin.cycleIcc (Fin.last n).castSucc.castSucc (Fin.last (n + 2))
  set c₂ := Fin.cycleIcc (Fin.last (n + 1)).castSucc.castSucc (Fin.last (n + 3))
  have hunit : ∀ (m : ℕ) (σ : Equiv.Perm (Fin (m + 2 + 1))),
      (M.relabel (g := g') σ).hom.comp (M.relabel (g := g') σ⁻¹).hom = ContinuousMap.id _ := by
    intro m σ
    rw [relabel_hom_comp, mul_inv_cancel, M.relabel_one]
    rfl
  have back : ∀ m (h₀ : 2 < 2 * g' + (m + 2 + 1)) (σ : Equiv.Perm (Fin (m + 2 + 1)))
      {a : ComplexCohomology (M.space g' (m + 2 + 1))} {b : ComplexCohomology (M.space g (m + 1))}
      (f : C(M.space g' (m + 2 + 1), M.space g (m + 1))),
      IsPushforward (f.comp (M.relabel (g := g') σ).hom) (M.integral g' (m + 2 + 1))
        (M.integral g (m + 1)) a b →
      IsPushforward f (M.integral g' (m + 2 + 1)) (M.integral g (m + 1))
        (ComplexCohomology.pullback (M.relabel (g := g') σ⁻¹).hom a) b := by
    intro m h₀ σ a b f hab
    have := IsPushforward.comp_of_integral_eq (hβ := hab) (h := (M.relabel (g := g') σ⁻¹).hom)
      (fun x => integral_pullback_relabel hM h₀ σ⁻¹ x)
    rwa [ContinuousMap.comp_assoc, hunit, ContinuousMap.comp_id] at this
  have h₁ := back n (by omega) c (M.glueNonsep (n := n + 1) h).hom
    (isPushforward_pullback_forget_glueNonsep hM hG h hs hs' hβ)
  have h₂ := back (n + 1) (by omega) c₂ (M.glueNonsep (n := n + 2) h).hom
    (isPushforward_pullback_forget_glueNonsep hM hG (n := n + 1) h (by omega) (by omega) h₁)
  refine (congrArg (fun t => IsPushforward _ _ _ t _) ?_).mp h₂
  refine (congrArg _ (congrArg _ (singularCohomologyRingMap_map ℂ _ _ y))).trans ?_
  refine ((congrArg _ (singularCohomologyRingMap_map ℂ _ _ y)).trans
    (singularCohomologyRingMap_map ℂ _ _ y)).trans ?_
  have hπ : (pairExchange n : Equiv.Perm (Fin (n + 4))) = (extendPerm c⁻¹) * c₂⁻¹ :=
    pairExchange_eq_extendPerm_mul n
  rw [forgetNew, hπ]
  congr 1
  rw [← ContinuousMap.comp_assoc, ← relabel_hom_comp, ← ContinuousMap.comp_assoc]
  show singularCohomologyRingMap ℂ _ = singularCohomologyRingMap ℂ _
  rw [ContinuousMap.comp_assoc (M.forget hs') (M.forget _), forget_comp_relabel_extendPerm hM,
    ← ContinuousMap.comp_assoc]

end StableMappingClass.Recon
