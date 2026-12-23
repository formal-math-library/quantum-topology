/-
The complex transfer of the bundle of closed surfaces.
-/
import Canon.Lemmas.StableMappingClass.Kappa.Proofs.NonVanishing
import Canon.Lemmas.StableMappingClass.Recon.Bridge.ComplexClasses

/-!
# The complex transfer of the bundle of closed surfaces

Extending the coefficients from the rationals to the complex numbers carries transfers, fibre
values and fibre integrals to those of the complex classes.  So the bundle of closed surfaces over
the stabiliser of the surface word has a complex transfer along which the power of its Euler
class integrates, in large genus, to a class other than zero.

## Main definitions

* `StableMappingClass.Recon.complexChain`: the extension of the coefficients of a chain.

## Main results

* `StableMappingClass.Recon.isTransfer_complexChain`, `isTransferIntegral_complexChain`: transfers and
  integrals extend.
* `StableMappingClass.Recon.exists_complexFibreData`: the transfer of the bundle.
-/

open CategoryTheory Finsupp groupCohomology
open Surface (surfaceGroup)
open Surface.Johnson (wordStabilizer)
open StableMappingClass.Kappa

noncomputable section

namespace StableMappingClass.Recon

variable {G E : Type} [Group G] [Group E] {p : E →* G}

/-- The complex chain of a rational one. -/
def complexChain (n : ℕ) : FibreChain ℚ G E n →+ FibreChain ℂ G E n :=
  mapRange.addMonoidHom (algebraMap ℚ ℂ).toAddMonoidHom

omit [Group G] [Group E] in
/-- The complex chain of a basis element. -/
theorem complexChain_single {n : ℕ} (b : G × (Fin n → E)) (r : ℚ) :
    complexChain n (single b r) = single b (r : ℂ) := by
  simp [complexChain]

omit [Group G] [Group E] in
/-- The extension is semilinear. -/
theorem complexChain_smul {n : ℕ} (r : ℚ) (c : FibreChain ℚ G E n) :
    complexChain n (r • c) = (r : ℂ) • complexChain n c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [smul_add, map_add, ha, hb]
  | single b q =>
    rw [smul_single, complexChain_single, complexChain_single, smul_single, smul_eq_mul,
      smul_eq_mul, Rat.cast_mul]

omit [Group E] in
/-- The extension commutes with translations. -/
theorem complexChain_translate {n : ℕ} (h : G) (c : FibreChain ℚ G E n) :
    complexChain n (translate h c) = translate h (complexChain n c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single b q => simp [translate, complexChain_single]

/-- The extension commutes with the boundary. -/
theorem fibreBoundary_complexChain {n : ℕ} (c : FibreChain ℚ G E (n + 1)) :
    fibreBoundary p n (complexChain (n + 1) c) = complexChain n (fibreBoundary p n c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single b q =>
    obtain ⟨γ, x⟩ := b
    rw [complexChain_single, fibreBoundary_single, fibreBoundary_single, map_add, map_sum,
      complexChain_single]
    refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun j _ => ?_)
    rw [complexChain_smul, complexChain_single]
    norm_num

omit [Group G] [Group E] in
/-- The value of a cochain of rational values on a complex chain. -/
theorem chainEval_complexChain {n : ℕ} (f : (Fin n → E) → ℚ) (c : FibreChain ℚ G E n) :
    chainEval (fun x => (f x : ℂ)) (complexChain n c) = (chainEval f c : ℚ) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb, Rat.cast_add]
  | single b q => simp [complexChain_single, chainEval_single]

/-- **Transfers extend.** -/
theorem isTransfer_complexChain {T : ∀ n, (Fin n → G) → FibreChain ℚ G E (n + 2)}
    (h : IsTransfer p T) : IsTransfer p fun n g => complexChain (n + 2) (T n g) := by
  refine ⟨fun g => ?_, fun n g => ?_⟩
  · rw [fibreBoundary_complexChain, h.1, map_zero]
  · rw [fibreBoundary_complexChain, h.2, map_add, map_sum, complexChain_translate]
    simp only [complexChain_smul, Rat.cast_pow, Rat.cast_neg, Rat.cast_one]

/-- **Fibre integrals extend.** -/
theorem isTransferIntegral_complexChain {T : ∀ n, (Fin n → G) → FibreChain ℚ G E (n + 2)} {n : ℕ}
    {a : groupCohomology (Rep.trivial ℚ E ℚ) (n + 2)} {b : groupCohomology (Rep.trivial ℚ G ℚ) n}
    (h : IsTransferIntegral p T a b) :
    IsTransferIntegral p (fun n g => complexChain (n + 2) (T n g)) (complexClass a)
      (complexClass b) := by
  obtain ⟨hT, f, w, rfl, rfl, hw⟩ := h
  refine ⟨isTransfer_complexChain hT, complexCocycle f, complexCocycle w, (complexClass_π f).symm,
    (complexClass_π w).symm, fun g => ?_⟩
  rw [iCocycles_complexCocycle, hw, funext (iCocycles_complexCocycle f), chainEval_complexChain]

/-- **The complex transfer of the bundle of closed surfaces**: the kernel of the projection has the
homology of a closed surface detected by the Euler class, and the power of this class integrates
to the complex kappa class pulled back to the stabiliser, which is not zero. -/
theorem exists_complexFibreData {g j : ℕ} (hj : 6 * (j + 1) + 3 ≤ g)
    (hT : Closing.TwistKernel g) {ψ : groupCohomology (Rep.trivial ℚ (pointedGroup g) ℚ) 2}
    (hψ : IsExtensionClass (pointedAct g).rangeRestrict (wordTwist g) ψ) :
    let p : SurfaceBundle (closedAction (MonoidHom.id (wordStabilizer g))) →* wordStabilizer g :=
      SemidirectProduct.rightHom
    (∀ i, 3 ≤ i → Limits.IsZero (groupHomology (Rep.trivial ℂ p.ker ℂ) i)) ∧
    ∃ (_ : groupHomology (Rep.trivial ℂ p.ker ℂ) 2 ≃ₗ[ℂ] ℂ)
      (e : cocycles
        (Rep.trivial ℂ (SurfaceBundle (closedAction (MonoidHom.id (wordStabilizer g)))) ℂ) 2)
      (T : ∀ n, (Fin n → wordStabilizer g) → FibreChain ℂ (wordStabilizer g)
        (SurfaceBundle (closedAction (MonoidHom.id (wordStabilizer g)))) (n + 2))
      (b : groupCohomology (Rep.trivial ℂ (wordStabilizer g) ℂ) (2 * j + 2)),
      π _ 2 e = complexClass (bundleEuler hT ψ (closedAction (MonoidHom.id _))) ∧
      (∃ z, fibreBoundary p 1 z = 0 ∧ chainEval (iCocycles _ 2 e) z ≠ 0) ∧
      IsFibreValue p (π _ 2 e) (T 0 ![]) (2 - 2 * (g : ℂ)) ∧
      IsTransferIntegral p T
        (complexClass (cupPow (bundleEuler hT ψ (closedAction (MonoidHom.id _))) (j + 1))) b ∧
      b ≠ 0 ∧ ∀ K, IsKappaIntegral (pointedProj g) ψ g (j + 1) K →
        b = complexClass (groupCohomology.map (A := Rep.trivial ℚ (Closing.closedGroup g) ℚ)
          (B := Rep.trivial ℚ (wordStabilizer g) ℚ)
          ((pointedProj g).comp (pointedAct g).rangeRestrict) (𝟙 _) (2 * (j + 1)) K) := by
  intro p
  have hg : 2 ≤ g := by omega
  let ε : surfaceGroup g ≃* p.ker := (MonoidHom.ofInjective SemidirectProduct.inl_injective).trans
    (MulEquiv.subgroupCongr SemidirectProduct.range_inl_eq_ker_rightHom)
  refine ⟨fun i hi => isZero_groupHomology_surfaceGroup ℂ (by omega : 1 ≤ g) ε _ hi, ?_⟩
  obtain ⟨e₂⟩ := nonempty_secondHomology_surfaceGroup ℂ (by omega : 1 ≤ g) ε
  obtain ⟨B, hB⟩ := exists_splitChains (MonoidHom.id (wordStabilizer g))
  obtain ⟨κ, hκ⟩ := (exists_splitKappa (MonoidHom.id (wordStabilizer g)) hT hψ hB).1 (j + 1)
  obtain ⟨K, hK⟩ := (existsUnique_closedKappa hg hT hψ (j + 1)).exists
  obtain ⟨κ₀, hspec, -, -, hne⟩ := exists_nonvanishing_kappaFamily
  have hK' : ∀ K', IsKappaIntegral (pointedProj g) ψ g (j + 1) K' → κ =
      groupCohomology.map (A := Rep.trivial ℚ (Closing.closedGroup g) ℚ)
        (B := Rep.trivial ℚ (wordStabilizer g) ℚ)
        ((pointedProj g).comp (pointedAct g).rangeRestrict) (𝟙 _) (2 * (j + 1)) K' :=
    fun K' h => eq_map_closedKappa hg hT h (closedAction (MonoidHom.id _)) hκ
  have hκ₀ : κ ≠ 0 := by
    rw [hK' K hK]
    intro h0
    exact hne g j hj ((hspec g hg j ψ K hψ hK).trans h0)
  obtain ⟨T, hv, hint⟩ := hκ
  obtain ⟨hz, f, hf, hfv⟩ := hv
  have hval : chainEval (iCocycles _ 2 (complexCocycle f)) (complexChain 2 (T 0 ![])) =
      2 - 2 * (g : ℂ) := by
    rw [funext (iCocycles_complexCocycle f), chainEval_complexChain, hfv]
    simp
  refine ⟨e₂, complexCocycle f, fun n x => complexChain (n + 2) (T n x), complexClass κ,
    by rw [← hf, complexClass_π], ⟨_, by rw [fibreBoundary_complexChain, hz, map_zero], ?_⟩,
    ⟨by rw [fibreBoundary_complexChain, hz, map_zero], complexCocycle f, rfl, hval⟩,
    isTransferIntegral_complexChain hint, complexClass_ne_zero hκ₀, fun K' h =>
      congrArg complexClass (hK' K' h)⟩
  rw [hval, sub_ne_zero]
  intro h0
  have : (1 : ℂ) = (g : ℂ) := mul_left_cancel₀ two_ne_zero (by rw [mul_one]; exact h0)
  norm_cast at this
  omega

end StableMappingClass.Recon
