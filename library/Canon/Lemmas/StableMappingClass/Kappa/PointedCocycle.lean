/-
A cocycle of the Euler class on the pointed group, with its primitives on the free extension.
-/
import Canon.Lemmas.StableMappingClass.Kappa.FibreNaturality
import Canon.Lemmas.StableMappingClass.Kappa.LinkingCocycle
import Canon.Lemmas.StableMappingClass.Kappa.ProductRule
import Canon.Lemmas.StableMappingClass.Kappa.SplitKappa

/-!
# A normalised cocycle of the Euler class

A normalised cocycle of the class of the extension by the twist, pulled back to the universal
extension by the free group, is the differential of a function on the free group, with the value
`n (2 g - 2)` at the `n`th power of the word, and is minus the linking cochain up to the
differential of a function with the value `n` at the `n`th power of the twist.

## Main definitions and results

* `StableMappingClass.Kappa.bundlePointed`: the universal map to the pointed group.
* `StableMappingClass.Kappa.exists_pointedCocycle`: the cocycle.
-/

open CategoryTheory groupCohomology
open Surface (surfaceRelator surfaceGroup)
open Surface.Johnson (wordStabilizer form expo)

noncomputable section

namespace StableMappingClass.Kappa

variable {g : ℕ}

/-- The universal extension as the extension of the identity. -/
def idBundle : FreeBundle g →* FreeOver (MonoidHom.id (wordStabilizer g)) :=
  SemidirectProduct.map (MonoidHom.id _) (MonoidHom.id _) fun _ => rfl

/-- The map of the universal extension to the pointed group. -/
def bundlePointed (hT : Closing.TwistKernel g) : FreeBundle g →* pointedGroup g :=
  ((pointMap hT _).comp (toClosed (MonoidHom.id (wordStabilizer g)))).comp idBundle

/-- The map of any extension factors through the universal one. -/
theorem pointMap_toClosed (hT : Closing.TwistKernel g) {G : Type} [Group G]
    (ρ : G →* wordStabilizer g) (y : FreeOver ρ) :
    pointMap hT (closedAction ρ) (toClosed ρ y) = bundlePointed hT (toFreeBundle ρ y) :=
  rfl

/-- **The cocycle.** -/
theorem exists_pointedCocycle (hT : Closing.TwistKernel g) (hT' : Closing.TwistKernel (g + 1))
    {ψ : groupCohomology (Rep.trivial ℚ (pointedGroup g) ℚ) 2}
    (hψ : IsExtensionClass (pointedAct g).rangeRestrict (wordTwist g) ψ) :
    ∃ (z : cocycles (Rep.trivial ℚ (pointedGroup g) ℚ) 2)
      (V : FreeGroup (Fin g ⊕ Fin g) → ℚ) (Ψ : FreeBundle g → ℚ),
      π _ 2 z = ψ ∧
      (∀ a, iCocycles (Rep.trivial ℚ (pointedGroup g) ℚ) 2 z ![a, 1] = 0) ∧
      (∀ a b, iCocycles (Rep.trivial ℚ (pointedGroup g) ℚ) 2 z
          ![bundlePointed hT (SemidirectProduct.inl a),
              bundlePointed hT (SemidirectProduct.inl b)] =
        V b - V (a * b) + V a) ∧
      (∀ n : ℕ, V (surfaceRelator g ^ n) = n * (2 * (g : ℚ) - 2)) ∧
      (∀ y y', iCocycles (Rep.trivial ℚ (pointedGroup g) ℚ) 2 z
          ![bundlePointed hT y, bundlePointed hT y'] =
        Ψ (y * y') - Ψ y - Ψ y' - (linkingCochain y y' : ℤ)) ∧
      ∀ n : ℕ, Ψ (SemidirectProduct.inr (wordTwist g ^ n)) = n := by
  obtain ⟨hq, hc, ht, hk, -⟩ := id hψ
  obtain ⟨σ, c, hσ, hσ1, hfs⟩ := exists_pointedFactorSet hT
  let z : cocycles (Rep.trivial ℚ (pointedGroup g) ℚ) 2 :=
    cocyclesMk (A := Rep.trivial ℚ (pointedGroup g) ℚ) (fun x => (c (x 0) (x 1) : ℚ))
      (d_factorSet (k := ℚ) hc ht hfs)
  have hz : ∀ x, iCocycles (Rep.trivial ℚ (pointedGroup g) ℚ) 2 z x = (c (x 0) (x 1) : ℚ) :=
    fun x => by rw [iCocycles_mk]
  have hψ' : IsExtensionClass (pointedAct g).rangeRestrict (wordTwist g) (π _ 2 z) :=
    ⟨hq, hc, ht, hk, σ, c, z, hσ, hfs, hz, rfl⟩
  have hex : ∀ θ, ∃ n : ℤ, θ = wordTwist g ^ n * σ ((pointedAct g).rangeRestrict θ) := fun θ => by
    have hm : θ * (σ ((pointedAct g).rangeRestrict θ))⁻¹ ∈ (pointedAct g).rangeRestrict.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hσ, mul_inv_cancel]
    rw [hk, Subgroup.mem_zpowers_iff] at hm
    obtain ⟨n, hn⟩ := hm
    exact ⟨n, by rw [hn, inv_mul_cancel_right]⟩
  choose m hm using hex
  have uniq : ∀ {θ : wordStabilizer g} {n : ℤ} {A : pointedGroup g},
      θ = wordTwist g ^ n * σ A → m θ = n := by
    intro θ n A hθ
    have h1 : ((pointedAct g).rangeRestrict : wordStabilizer g →* pointedGroup g)
        (wordTwist g) = 1 := Subtype.ext pointedAct_wordTwist
    have hA : (pointedAct g).rangeRestrict θ = A := by
      rw [hθ, map_mul, map_zpow, h1, one_zpow, one_mul, hσ]
    have h := (hm θ).symm.trans hθ
    rw [hA] at h
    exact (zpow_eq_zpow_iff_of_not_isOfFinOrder ht).1 (mul_right_cancel h)
  have hmul : ∀ a b, m (a * b) =
      m a + m b + c ((pointedAct g).rangeRestrict a) ((pointedAct g).rangeRestrict b) :=
    fun a b => by
      refine uniq (A := (pointedAct g).rangeRestrict a * (pointedAct g).rangeRestrict b) ?_
      conv_lhs => rw [hm a, hm b]
      rw [zpow_add, zpow_add, mul_assoc, ← mul_assoc (σ _) (wordTwist g ^ _),
        zpow_mul_comm_of_mem_center hc, mul_assoc (wordTwist g ^ _) (σ _), hfs]
      simp only [mul_assoc]
  have htw : ∀ (n : ℤ) θ, m (wordTwist g ^ n * θ) = n + m θ := fun n θ =>
    uniq (A := (pointedAct g).rangeRestrict θ) (by
      conv_lhs => rw [hm θ]
      rw [← mul_assoc, ← zpow_add])
  have htpow : ∀ n : ℤ, m (wordTwist g ^ n) = n := fun n =>
    uniq (A := 1) (by rw [hσ1, mul_one])
  have hc1 : ∀ a, c a 1 = 0 := fun a => by
    have h := hfs a 1
    rw [hσ1, mul_one, mul_one] at h
    exact ((zpow_eq_zpow_iff_of_not_isOfFinOrder ht).1
      ((zpow_zero _).trans (mul_eq_right.1 h.symm).symm)).symm
  obtain ⟨lift, hl, hdef, hinr, hR⟩ := exists_bundleLift (mem_zpowers_of_twistKernel hT)
  have hΘ : ∀ y, (pointedAct g).rangeRestrict (lift y) = bundlePointed hT y := fun y =>
    (rangeRestrict_lift (MonoidHom.id (wordStabilizer g)) hT lift hl (idBundle y)).trans rfl
  obtain ⟨q, hq', hqR⟩ := exists_formPotential g
  obtain ⟨N, hN, hNinr, -⟩ := exists_linkingPotential hT'
  have hform : ∀ y y', (c (bundlePointed hT y) (bundlePointed hT y') : ℤ) =
      form (expo y.left) (expo ((y.right : MulAut _) y'.left)) + m (lift (y * y')) -
        m (lift y) - m (lift y') := fun y y' => by
    have e := congrArg m (hdef y y')
    rw [hmul, htw, hΘ, hΘ] at e
    linarith
  have hpow : ∀ n : ℕ, m (lift (SemidirectProduct.inl (surfaceRelator g ^ n))) = 2 * n ∧
      q (surfaceRelator g ^ n) = 2 * g * n := by
    intro n
    induction n with
    | zero =>
      have h0 := hinr 1
      rw [map_one] at h0
      refine ⟨?_, ?_⟩
      · rw [pow_zero, map_one, h0]
        simpa using htpow 0
      · simpa using (hq' 1 1).symm
    | succ n ih =>
      have hzero : expo (surfaceRelator g ^ n) = 0 := by
        clear ih
        induction n with
        | zero => simp
        | succ n ih => rw [pow_succ, Surface.Johnson.expo_mul, ih, expo_surfaceRelator, add_zero]
      have e := hdef (SemidirectProduct.inl (surfaceRelator g ^ n))
        (SemidirectProduct.inl (surfaceRelator g))
      rw [SemidirectProduct.left_inl, hzero, map_zero, LinearMap.zero_apply, zpow_zero, one_mul,
        hR, ← map_mul SemidirectProduct.inl] at e
      refine ⟨?_, ?_⟩
      · rw [pow_succ, ← e, (wordTwist_commute _).zpow_left 2 |>.eq.symm, htw, ih.1]
        push_cast
        ring
      · have h := hq' (surfaceRelator g ^ n) (surfaceRelator g)
        rw [hzero, map_zero, LinearMap.zero_apply] at h
        rw [pow_succ]
        push_cast
        linarith [ih.2]
  refine ⟨z, fun w => ((q w - m (lift (SemidirectProduct.inl w)) : ℤ) : ℚ),
    fun y => ((N y + m (lift y) : ℤ) : ℚ), hψ'.unique hψ, fun a => by simp [hz, hc1],
    fun a b => ?_, fun n => ?_, fun y y' => ?_, fun n => ?_⟩
  · rw [hz]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hform, SemidirectProduct.left_inl,
      SemidirectProduct.right_inl, OneMemClass.coe_one, MulAut.one_apply, hq', map_mul]
    push_cast
    ring
  · simp only [(hpow n).1, (hpow n).2]
    push_cast
    ring
  · rw [hz]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hform, hN]
    push_cast
    ring
  · simp only [hNinr, hinr, zero_add]
    rw [← zpow_natCast, htpow]
    simp

end StableMappingClass.Kappa
