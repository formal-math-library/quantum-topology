/-
The complex class of a moving point against the Euler class.
-/
import Canon.Lemmas.StableMappingClass.Kappa.IntegralDual
import Canon.Lemmas.StableMappingClass.Kappa.SignedEuler
import Canon.Lemmas.StableMappingClass.Recon.Bridge.ComplexClasses
import Canon.Lemmas.StableMappingClass.Recon.Euler.PointClass

/-!
# Complex classes of a moving point

The classes of the moduli spaces have complex coefficients.  A complex class of the bundle of
closed surfaces with the four properties of a moving point is a non-zero complex multiple of the
Euler class: every rational functional of it is a rational multiple of the Euler class, with
factor the functional of the value on the fibre divided by that of the Euler class, and a complex
cocycle all of whose rational functionals are coboundaries is one, as `ℂ` is divisible.

## Main results

* `StableMappingClass.Recon.exists_eq_d_of_forall_functional`: detection by the functionals.
* `StableMappingClass.Recon.exists_eq_smul_complexEuler`: the comparison with the Euler class.
-/

open CategoryTheory Finsupp groupCohomology
open Surface (surfaceGroup)
open Surface.Johnson (wordStabilizer)
open StableMappingClass.Closing (TrivDeg bdry trivCx)
open StableMappingClass.Kappa

noncomputable section

namespace StableMappingClass.Recon

variable {G H : Type} [Group G] [Group H]

/-- **A complex cochain whose rational functionals are coboundaries is a coboundary.** -/
theorem exists_eq_d_of_forall_functional {n : ℕ} (a : (Fin (n + 1) → G) → ℂ)
    (h : ∀ r : ℂ →ₗ[ℚ] ℚ, ∃ b, inhomogeneousCochains.d (Rep.trivial ℚ G ℚ) n b =
      fun t => r (a t)) :
    ∃ b, inhomogeneousCochains.d (Rep.trivial ℂ G ℂ) n b = a := by
  let T : TrivDeg G (n + 1) →ₗ[ℤ] TrivDeg G n := (bdry (trivCx G) n).toIntLinearMap
  let L : TrivDeg G (n + 1) →ₗ[ℤ] ℂ := linearCombination ℤ a
  have hL : ∀ (r : ℂ →ₗ[ℚ] ℚ) v, r (L v) = intEval (fun t => r (a t)) v := fun r v => by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | single t q =>
      simp only [L, linearCombination_single, intEval_single]
      rw [map_zsmul, zsmul_eq_mul]
  have hker : LinearMap.ker T ≤ LinearMap.ker L := fun v hv => by
    refine LinearMap.mem_ker.2 ((Module.forall_dual_apply_eq_zero_iff ℚ (L v)).1 fun r => ?_)
    obtain ⟨b, hb⟩ := h r
    rw [hL, ← hb, intEval_d, show bdry (trivCx G) n v = 0 from LinearMap.mem_ker.1 hv, map_zero]
  let L₀ : LinearMap.range T →ₗ[ℤ] ℂ :=
    (Submodule.liftQ _ L hker) ∘ₗ T.quotKerEquivRange.symm.toLinearMap
  obtain ⟨φ, hφ⟩ := (Module.Baer.of_divisible ℂ).extension_property (LinearMap.range T).subtype
    (Submodule.subtype_injective _) L₀
  have key : ∀ v, φ (T v) = L v := fun v => by
    refine (LinearMap.congr_fun hφ ⟨T v, LinearMap.mem_range_self T v⟩).trans ?_
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.quotKerEquivRange_symm_apply_image]
    rfl
  refine ⟨fun s => φ (single s 1), funext fun t => sub_eq_zero.1
    ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun r => ?_)⟩
  have hφr : ∀ u : TrivDeg G n, intEval (fun s => r (φ (single s 1))) u = r (φ u) := fun u => by
    induction u using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | single s q =>
      rw [intEval_single, ← smul_single_one s q, map_zsmul, map_zsmul, zsmul_eq_mul]
  rw [map_sub, ← d_comp_linear, sub_eq_zero]
  have e := intEval_d (fun s => r (φ (single s 1))) (single t 1)
  rw [hφr, show bdry (trivCx G) n (single t 1) = T (single t 1) from rfl, key, hL, intEval_single,
    intEval_single, Int.cast_one, one_mul, one_mul] at e
  exact e

/-- A rational functional of a complex cocycle. -/
def functionalCocycle (r : ℂ →ₗ[ℚ] ℚ) {n : ℕ} (w : cocycles (Rep.trivial ℂ G ℂ) n) :
    cocycles (Rep.trivial ℚ G ℚ) n :=
  cocyclesMk (A := Rep.trivial ℚ G ℚ) (fun y => r (iCocycles (Rep.trivial ℂ G ℂ) n w y))
    (funext fun x => by
      rw [d_comp_linear, TrivialCup.d_iCocycles]
      exact map_zero r)

/-- Its values. -/
theorem iCocycles_functionalCocycle (r : ℂ →ₗ[ℚ] ℚ) {n : ℕ} (w : cocycles (Rep.trivial ℂ G ℂ) n)
    (y : Fin n → G) :
    iCocycles (Rep.trivial ℚ G ℚ) n (functionalCocycle r w) y =
      r (iCocycles (Rep.trivial ℂ G ℂ) n w y) := by
  rw [functionalCocycle, iCocycles_mk]

/-- Functionals of cocycles with one class have one class. -/
theorem π_functionalCocycle_congr (r : ℂ →ₗ[ℚ] ℚ) {n : ℕ}
    {w w' : cocycles (Rep.trivial ℂ G ℂ) (n + 1)} (h : π _ (n + 1) w = π _ (n + 1) w') :
    π _ (n + 1) (functionalCocycle r w) = π _ (n + 1) (functionalCocycle r w') := by
  obtain ⟨v, hv⟩ := exists_eq_add_d h
  refine π_eq_of_sub_eq_d (fun y => r (v y)) (funext fun x => ?_)
  rw [Pi.sub_apply, iCocycles_functionalCocycle, iCocycles_functionalCocycle, d_comp_linear,
    congrFun hv x, Pi.add_apply, map_add, add_sub_cancel_left]

/-- Functionals commute with pull-backs. -/
theorem map_π_functionalCocycle (r : ℂ →ₗ[ℚ] ℚ) (f : H →* G) {n : ℕ}
    (w : cocycles (Rep.trivial ℂ G ℂ) (n + 1)) {w' : cocycles (Rep.trivial ℂ H ℂ) (n + 1)}
    (h : groupCohomology.map (A := Rep.trivial ℂ G ℂ) (B := Rep.trivial ℂ H ℂ) f (𝟙 _) (n + 1)
      (π _ (n + 1) w) = π _ (n + 1) w') :
    groupCohomology.map (A := Rep.trivial ℚ G ℚ) (B := Rep.trivial ℚ H ℚ) f (𝟙 _) (n + 1)
      (π _ (n + 1) (functionalCocycle r w)) = π _ (n + 1) (functionalCocycle r w') := by
  obtain ⟨u, hu, hux⟩ := map_π f w
  obtain ⟨u', hu', hu'x⟩ := map_π f (functionalCocycle r w)
  refine hu'.trans (Eq.trans (congrArg _ ?_) (π_functionalCocycle_congr r (hu.symm.trans h)))
  apply (ModuleCat.mono_iff_injective (iCocycles _ (n + 1))).1 inferInstance
  funext y
  rw [hu'x, iCocycles_functionalCocycle, iCocycles_functionalCocycle, hux]

/-- The functional of the zero class is zero. -/
theorem π_functionalCocycle_zero (r : ℂ →ₗ[ℚ] ℚ) {n : ℕ} :
    π (Rep.trivial ℚ G ℚ) n (functionalCocycle r (0 : cocycles (Rep.trivial ℂ G ℂ) n)) = 0 := by
  rw [← map_zero (π (Rep.trivial ℚ G ℚ) n).hom]
  congr 1
  apply (ModuleCat.mono_iff_injective (iCocycles _ n)).1 inferInstance
  funext x
  rw [iCocycles_functionalCocycle, map_zero, map_zero]
  exact map_zero r

/-- **Descent of the proportionality**: if every rational functional of a complex class is a
multiple of a rational class with a non-zero value on a cycle, so is the complex class. -/
theorem exists_eq_smul_complexClass_of_functional {p : H →* G}
    {e : groupCohomology (Rep.trivial ℚ H ℚ) 2} {x : FibreChain ℚ G H 2} {v : ℚ}
    (hv : IsFibreValue p e x v) (hv0 : v ≠ 0) (w : cocycles (Rep.trivial ℂ H ℂ) 2)
    (hw : ∀ r : ℂ →ₗ[ℚ] ℚ, ∃ q : ℚ, π _ 2 (functionalCocycle r w) = q • e) :
    ∃ c : ℂ, π _ 2 w = c • complexClass e := by
  obtain ⟨hx, ze, rfl, hzev⟩ := hv
  let c : ℂ := v⁻¹ • x.sum fun b q => q • iCocycles (Rep.trivial ℂ H ℂ) 2 w b.2
  -- the functional of `c` is the factor of the functional of the class
  have hmul : ∀ r : ℂ →ₗ[ℚ] ℚ, π _ 2 (functionalCocycle r w) = π _ 2 (r c • ze) := fun r => by
    obtain ⟨q, hq⟩ := hw r
    have h1 : IsFibreValue p (q • π _ 2 ze) x
        (chainEval (iCocycles (Rep.trivial ℚ H ℚ) 2 (functionalCocycle r w)) x) :=
      ⟨hx, _, hq, rfl⟩
    have hval := h1.unique (IsFibreValue.smul ⟨hx, ze, rfl, hzev⟩ q)
    rw [hq, map_smul, show r c = q from ?_]
    simp only [c, map_smul, map_finsuppSum, smul_eq_mul]
    rw [show x.sum (fun b t => t * r (iCocycles (Rep.trivial ℂ H ℂ) 2 w b.2)) =
      chainEval (iCocycles (Rep.trivial ℚ H ℚ) 2 (functionalCocycle r w)) x by
        rw [chainEval, Finsupp.lsum_apply]
        refine Finsupp.sum_congr fun b _ => ?_
        rw [LinearMap.toSpanSingleton_apply, smul_eq_mul, iCocycles_functionalCocycle],
      hval, ← mul_assoc, mul_comm v⁻¹, mul_assoc, inv_mul_cancel₀ hv0, mul_one]
  obtain ⟨b, hb⟩ := exists_eq_d_of_forall_functional
    (iCocycles (Rep.trivial ℂ H ℂ) 2 (w - c • complexCocycle ze)) fun r => by
      obtain ⟨b, hb⟩ := exists_eq_add_d (hmul r)
      refine ⟨b, funext fun t => ?_⟩
      have e := congrFun hb t
      rw [iCocycles_functionalCocycle, Pi.add_apply, map_smul, Pi.smul_apply] at e
      rw [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, iCocycles_complexCocycle, map_sub,
        show c • ((iCocycles (Rep.trivial ℚ H ℚ) 2 ze t : ℚ) : ℂ) =
          (iCocycles (Rep.trivial ℚ H ℚ) 2 ze t : ℚ) • c by
            rw [Rat.smul_def, smul_eq_mul, mul_comm], map_smul, e, smul_eq_mul, smul_eq_mul]
      ring
  have hzero : π _ 2 (w - c • complexCocycle ze) = 0 := by
    refine Eq.trans (π_eq_of_sub_eq_d (n := 1) (w' := 0) b ?_) (map_zero _)
    rw [map_zero, sub_zero, hb]
  rw [map_sub, map_smul, sub_eq_zero, ← complexClass_π] at hzero
  exact ⟨c, hzero⟩

variable {g : ℕ}

/-- **A complex class of a moving point is a non-zero multiple of the Euler class.** -/
theorem exists_eq_smul_complexEuler (hg : 2 ≤ g) (hT : Closing.TwistKernel g)
    (hT' : Closing.TwistKernel (g + 1))
    {ψ : groupCohomology (Rep.trivial ℚ (pointedGroup g) ℚ) 2}
    (hψ : IsExtensionClass (pointedAct g).rangeRestrict (wordTwist g) ψ)
    (y : groupCohomology
      (Rep.trivial ℂ (SurfaceBundle (closedAction (MonoidHom.id (wordStabilizer g)))) ℂ) 2)
    (hsec : groupCohomology.map
      (A := Rep.trivial ℂ (SurfaceBundle (closedAction (MonoidHom.id (wordStabilizer g)))) ℂ)
      (B := Rep.trivial ℂ (wordStabilizer g) ℂ) SemidirectProduct.inr (𝟙 _) 2 y = 0)
    (hdisc : groupCohomology.map
      (A := Rep.trivial ℂ (SurfaceBundle (closedAction (MonoidHom.id (wordStabilizer g)))) ℂ)
      (B := Rep.trivial ℂ (formGroup g) ℂ) (discBundle g) (𝟙 _) 2 y = 0)
    (hfibre : groupCohomology.map
      (A := Rep.trivial ℂ (SurfaceBundle (closedAction (MonoidHom.id (wordStabilizer g)))) ℂ)
      (B := Rep.trivial ℂ (surfaceGroup g) ℂ) SemidirectProduct.inl (𝟙 _) 2 y ≠ 0)
    {θ : wordStabilizer g} {a : surfaceGroup g} (hθ : pointedAct g θ = MulAut.conj a)
    (ξ : surfaceGroup g →* Multiplicative ℤ) (hξ : (ξ a).toAdd ≠ 0)
    (hpush : groupCohomology.map
        (A := Rep.trivial ℂ (SurfaceBundle (closedAction (MonoidHom.id (wordStabilizer g)))) ℂ)
        (B := Rep.trivial ℂ (SurfaceBundle (closedAction (zpowersHom (wordStabilizer g) θ))) ℂ)
        (pushBundle θ) (𝟙 _) 2 y =
      groupCohomology.map (A := Rep.trivial ℂ (surfaceGroup g) ℂ)
        (B := Rep.trivial ℂ (SurfaceBundle (closedAction (zpowersHom (wordStabilizer g) θ))) ℂ)
        (pushRetraction hθ) (𝟙 _) 2
        (groupCohomology.map
          (A := Rep.trivial ℂ (SurfaceBundle (closedAction (MonoidHom.id (wordStabilizer g)))) ℂ)
          (B := Rep.trivial ℂ (surfaceGroup g) ℂ) SemidirectProduct.inl (𝟙 _) 2 y)) :
    ∃ c : ℂ, c ≠ 0 ∧
      y = c • complexClass (bundleEuler hT ψ (closedAction (MonoidHom.id _))) := by
  obtain ⟨w, rfl⟩ : ∃ w, π _ 2 w = y := by
    induction y using groupCohomology_induction_on with
    | h w => exact ⟨w, rfl⟩
  obtain ⟨B, hB⟩ := exists_splitChains (MonoidHom.id (wordStabilizer g))
  obtain ⟨κ, T, hv, -⟩ := (exists_splitKappa (MonoidHom.id (wordStabilizer g)) hT hψ hB).1 0
  have hv0 : (2 - 2 * (g : ℚ)) ≠ 0 := by
    have : (2 : ℚ) ≤ g := by exact_mod_cast hg
    linarith
  obtain ⟨c, hc⟩ := exists_eq_smul_complexClass_of_functional hv hv0 w fun r => by
    obtain ⟨wf, hwf, -⟩ := map_π (SemidirectProduct.inl : surfaceGroup g →*
      SurfaceBundle (closedAction (MonoidHom.id (wordStabilizer g)))) w
    obtain ⟨wr, hwr, -⟩ := map_π (pushRetraction hθ) wf
    refine exists_eq_smul_bundleEuler hT hψ (by omega) hT' _
      ((map_π_functionalCocycle r _ w (hsec.trans (map_zero _).symm)).trans
        (π_functionalCocycle_zero r))
      ((map_π_functionalCocycle r _ w (hdisc.trans (map_zero _).symm)).trans
        (π_functionalCocycle_zero r)) hθ ξ hξ ?_
    refine (map_π_functionalCocycle r _ w (hpush.trans ((congrArg _ hwf).trans hwr))).trans ?_
    exact (((congrArg _ (map_π_functionalCocycle r _ w hwf)).trans
      (map_π_functionalCocycle r _ wf hwr))).symm
  refine ⟨c, fun h0 => hfibre ?_, hc⟩
  rw [hc, h0, zero_smul, map_zero]

end StableMappingClass.Recon
