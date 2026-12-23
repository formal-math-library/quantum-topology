/-
The powers of the Euler class on the surface with boundary.
-/
import Canon.Lemmas.StableMappingClass.Kappa.Proofs.NonVanishing
import Canon.Lemmas.StableMappingClass.Recon.Bridge.ComplexClasses
import Canon.Lemmas.StableMappingClass.Recon.Euler.PointClass

/-!
# Powers on the surface with boundary

If a power of the Euler class of the bundle of closed surfaces vanished on the surface with
boundary, the next kappa class would be zero: the cofactor of the last factor is zero on the
boundary loop, as the Euler cocycle vanishes on the section.  So by the non-vanishing of the
kappa classes the powers of the Euler class are not zero there in the stable range.

## Main results

* `StableMappingClass.Recon.eq_zero_of_map_toClosed_cupPow`: the vanishing of the kappa class.
* `StableMappingClass.Recon.map_toClosed_cupPow_complexEuler_ne_zero`: the powers are not zero.
-/

open CategoryTheory Finsupp Rep groupCohomology
open Surface.Johnson (wordStabilizer)
open StableMappingClass.Kappa

noncomputable section

namespace StableMappingClass.Recon

variable {g : ℕ}

/-- **A power that vanishes on the surface with boundary kills the next kappa class.** -/
theorem eq_zero_of_map_toClosed_cupPow (hg : 2 ≤ g) (hT : Closing.TwistKernel g)
    {ψ : groupCohomology (Rep.trivial ℚ (pointedGroup g) ℚ) 2}
    (hψ : IsExtensionClass (pointedAct g).rangeRestrict (wordTwist g) ψ)
    {G : Type} [Group G] (ρ : G →* wordStabilizer g) {n : ℕ}
    {K : groupCohomology (Rep.trivial ℚ (Closing.closedGroup g) ℚ) (2 * (n + 1))}
    (hK : IsKappaIntegral (pointedProj g) ψ g (n + 1) K)
    (h : groupCohomology.map (A := Rep.trivial ℚ (SurfaceBundle (closedAction ρ)) ℚ)
      (B := Rep.trivial ℚ (FreeOver ρ) ℚ) (toClosed ρ) (𝟙 _) (2 * n + 2)
        (cupPow (bundleEuler hT ψ (closedAction ρ)) n) = 0) :
    groupCohomology.map (A := Rep.trivial ℚ (Closing.closedGroup g) ℚ) (B := Rep.trivial ℚ G ℚ)
      ((pointedProj g).comp (closedAction ρ)) (𝟙 _) (2 * (n + 1)) K = 0 := by
  obtain ⟨B, hB⟩ := exists_splitChains ρ
  obtain ⟨z, h₁, hz, hsec, hU, hloop⟩ := exists_eulerCocycle ρ hT hψ
  have hr := rightHom_comp_toClosed ρ
  have hs : (SemidirectProduct.rightHom : SurfaceBundle (closedAction ρ) →* G).comp
      SemidirectProduct.inr = MonoidHom.id G := SemidirectProduct.rightHom_comp_inr
  have hrj := toClosed_comp_loopHom ρ
  obtain ⟨f, hf, hfi⟩ := exists_powCocycle z n
  obtain ⟨F, hF, hFi⟩ := exists_powCocycle z (n + 1)
  obtain ⟨fU, hfU, hfUx⟩ := map_π (toClosed ρ) f
  rw [← hz, ← hf] at h
  obtain ⟨H, hH⟩ := exists_eq_add_d (f := fU) (f' := 0) ((hfU.symm.trans h).trans (map_zero _).symm)
  rw [map_zero, zero_add] at hH
  let φ : ∀ m, Rep.free ℚ G (Fin m → G) ⟶
      Rep.free ℚ G (Fin (m + 2) → SurfaceBundle (closedAction ρ)) :=
    fun m => (-1 : ℚ) • B.transfer (toClosed ρ) SemidirectProduct.inr m
  have hφ₀ : φ 0 ≫ inducedBarD ℚ (SemidirectProduct.rightHom :
      SurfaceBundle (closedAction ρ) →* G) 1 = 0 := by
    simp only [φ, Linear.smul_comp, B.transfer_zero hr hs hrj, smul_zero]
  have hφ : ∀ m, φ (m + 1) ≫ inducedBarD ℚ (SemidirectProduct.rightHom :
      SurfaceBundle (closedAction ρ) →* G) (m + 2) = barComplex.d ℚ G m ≫ φ m := fun m => by
    simp only [φ, Linear.smul_comp, Linear.comp_smul, B.transfer_comm hr hs hrj]
  have hT' := isTransfer_homChains φ hφ₀ hφ
  have hv : IsFibreValue SemidirectProduct.rightHom (bundleEuler hT ψ (closedAction ρ))
      (homChains φ 0 ![]) (2 - 2 * (g : ℚ)) := ⟨hT'.1 _, z, hz, by
    rw [chainEval_homChains, pullCochain_smul, Pi.smul_apply,
      pullCochain_transfer_euler hB z h₁ hsec hU hloop, smul_eq_mul]
    ring⟩
  obtain ⟨w, hw⟩ := exists_cocycle_pullCochain
    (SemidirectProduct.rightHom : SurfaceBundle (closedAction ρ) →* G)
    (B.transfer_comm hr hs hrj (2 * (n + 1))) F
  have hκ : IsKappaIntegral SemidirectProduct.rightHom (bundleEuler hT ψ (closedAction ρ))
      g (n + 1) (π _ _ (-w)) := ⟨_, hv, hT', F, -w, by rw [hF, hz], rfl, fun t => by
    rw [map_neg, Pi.neg_apply, hw, chainEval_homChains, pullCochain_smul, Pi.smul_apply,
      smul_eq_mul, neg_one_mul]⟩
  rw [← eq_map_closedKappa hg hT hK (closedAction ρ) hκ, map_neg, neg_eq_zero]
  let eU : (Fin 2 → FreeOver ρ) → ℚ := fun t =>
    iCocycles (Rep.trivial ℚ _ ℚ) 2 z (toClosed ρ ∘ t)
  have heU : inhomogeneousCochains.d (Rep.trivial ℚ (FreeOver ρ) ℚ) 2 eU = 0 := by
    simp only [eU]
    rw [d_comp_hom, TrivialCup.d_iCocycles]
    rfl
  have hk : 2 * n + 1 + 2 = 2 * (n + 1) + 1 := by omega
  refine B.π_eq_zero (iCocycles (Rep.trivial ℚ _ ℚ) (2 * (n + 1) + 2) F)
    (fun t => by rw [hFi]; exact powCochain_comp_eq_zero hsec (n + 1) t)
    (TrivialCup.mulAt hk H eU) ?_ (fun t => ?_) w hw
  · rw [TrivialCup.d_mulAt, heU, ← hH]
    funext t
    have h0 : ∀ (a : ℚ) (s : Fin 3 → FreeOver ρ),
        a * (0 : (Fin 3 → FreeOver ρ) → ℚ) s = 0 := fun a s => mul_zero a
    simp only [Pi.add_apply, Pi.smul_apply, TrivialCup.mulAt, hfUx, hfi, hFi, powCochain, eU]
    simp [h0, Function.comp_def]
    refine congrArg₂ (· * ·) rfl (congrArg _ (funext fun i => ?_))
    exact congrArg (fun j => toClosed ρ (t j)) (Fin.ext (by simp only; omega))
  · refine mul_eq_zero_of_right _ ?_
    refine Eq.trans (congrArg (iCocycles (Rep.trivial ℚ _ ℚ) 2 z) (funext fun i => ?_))
      (hsec fun i => (t ⟨2 * n + 1 + i, by omega⟩).2)
    exact DFunLike.congr_fun hrj (t _)

/-- **The powers of the Euler class do not vanish on the surface with boundary** in the stable
range. -/
theorem map_toClosed_cupPow_bundleEuler_ne_zero {n : ℕ} (hn : 6 * (n + 1) + 3 ≤ g)
    (hT : Closing.TwistKernel g) {ψ : groupCohomology (Rep.trivial ℚ (pointedGroup g) ℚ) 2}
    (hψ : IsExtensionClass (pointedAct g).rangeRestrict (wordTwist g) ψ) :
    groupCohomology.map
      (A := Rep.trivial ℚ (SurfaceBundle (closedAction (MonoidHom.id (wordStabilizer g)))) ℚ)
      (B := Rep.trivial ℚ (FreeOver (MonoidHom.id (wordStabilizer g))) ℚ)
      (toClosed (MonoidHom.id _)) (𝟙 _) (2 * n + 2)
        (cupPow (bundleEuler hT ψ (closedAction (MonoidHom.id _))) n) ≠ 0 := fun h0 => by
  have hg : 2 ≤ g := by omega
  obtain ⟨K, hK⟩ := (existsUnique_closedKappa hg hT hψ (n + 1)).exists
  obtain ⟨κ, hspec, -, -, hne⟩ := exists_nonvanishing_kappaFamily
  exact hne g n hn ((hspec g hg n ψ K hψ hK).trans
    (eq_zero_of_map_toClosed_cupPow hg hT hψ (MonoidHom.id _) hK h0))

/-- **The powers of a complex multiple of the Euler class** do not vanish there either. -/
theorem map_toClosed_cupPow_complexEuler_ne_zero {n : ℕ} (hn : 6 * (n + 1) + 3 ≤ g)
    (hT : Closing.TwistKernel g) {ψ : groupCohomology (Rep.trivial ℚ (pointedGroup g) ℚ) 2}
    (hψ : IsExtensionClass (pointedAct g).rangeRestrict (wordTwist g) ψ) {c : ℂ} (hc : c ≠ 0) :
    groupCohomology.map
      (A := Rep.trivial ℂ (SurfaceBundle (closedAction (MonoidHom.id (wordStabilizer g)))) ℂ)
      (B := Rep.trivial ℂ (FreeOver (MonoidHom.id (wordStabilizer g))) ℂ)
      (toClosed (MonoidHom.id _)) (𝟙 _) (2 * n + 2)
        (cupPow (c • complexClass (bundleEuler hT ψ (closedAction (MonoidHom.id _)))) n) ≠ 0 := by
  rw [cupPow_smul, map_smul, cupPow_complexClass, map_complexClass, ne_eq,
    smul_eq_zero_iff_right (pow_ne_zero _ hc)]
  exact complexClass_ne_zero (map_toClosed_cupPow_bundleEuler_ne_zero hn hT hψ)

end StableMappingClass.Recon
