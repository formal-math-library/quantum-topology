/-
The intersection form against the linking cochain of the ribbon order.
-/
import Canon.Lemmas.StableMappingClass.Kappa.DiscDerivative
import Canon.Lemmas.StableMappingClass.Kappa.DiscKernel
import Canon.Lemmas.StableMappingClass.Kappa.PushLift

/-!
# The linking cochain

On the semidirect product of the free group of the surface with one boundary circle by the
stabiliser of the relator, the intersection form and the linking cochain of the ribbon order add
up to a coboundary: lift a transformation to a pair of two discs and take the winding less the
exponent of the disc.  The lift does not matter, as two differ by a twist round the disc.

## Main results

* `StableMappingClass.Kappa.exists_linkingPotential`: the comparison.
-/

open Surface Surface.Johnson StableMappingClass.FreeModel

noncomputable section

namespace StableMappingClass.Kappa

variable {g : ℕ}

/-- The winding of a power of the disc. -/
theorem discWinding_disc_zpow (n : ℤ) :
    discWinding (⟨disc ^ n, 1⟩ : DiscPair g) = n := by
  have h : ∀ n : ℤ, discDeriv (disc ^ n : DiscFree g) = (n : MonoidAlgebra ℤ _) := fun n => by
    induction n with
    | zero => simp
    | succ i ih => rw [zpow_add_one, discDeriv_mul, ih, map_zpow, forget_disc, one_zpow,
        ← MonoidAlgebra.one_def, one_mul, discDeriv_disc, Int.cast_add, Int.cast_one]
    | pred i ih => rw [zpow_sub_one, discDeriv_mul, ih, map_zpow, forget_disc, one_zpow,
        ← MonoidAlgebra.one_def, one_mul, discDeriv_inv, discDeriv_disc, forget_disc, inv_one,
        ← MonoidAlgebra.one_def, one_mul, Int.cast_sub, Int.cast_one, sub_eq_add_neg]
  simp [discWinding, h, MonoidAlgebra.intCast_def]

/-- The exponent of a power of the disc. -/
theorem discIndex_disc_zpow (n : ℤ) : discIndex (⟨disc ^ n, 1⟩ : DiscPair g) = n := by
  simp [discIndex]

/-- The defect of the winding less the exponent. -/
theorem discWinding_sub_discIndex_mul (x y : formGroup g) :
    discWinding ((x * y : formGroup g) : DiscPair g) - discIndex
        ((x * y : formGroup g) : DiscPair g) =
      discWinding (x : DiscPair g) - discIndex (x : DiscPair g) +
        (discWinding (y : DiscPair g) - discIndex (y : DiscPair g)) +
        linkingCochain (bundleHom g x) (bundleHom g y) +
        form (expo (bundleHom g x).left)
          (expo (((bundleHom g x).right : MulAut _) (bundleHom g y).left)) := by
  rw [Subgroup.coe_mul, discWinding_mul x.2.1, discIndex_mul x.2.1 x.2.2]
  simp only [linkingCochain, bundleHom_left, bundleHom_right, forgetHom_apply, coe_toDisc]
  rw [form_flip (expo (pushPart (x : DiscPair g)))]
  ring

/-- **The intersection form is minus the linking cochain up to a coboundary.** -/
theorem exists_linkingPotential (hT : Closing.TwistKernel (g + 1)) :
    ∃ N : FreeBundle g → ℤ,
      (∀ y z, N (y * z) = N y + N z + linkingCochain y z +
        form (expo y.left) (expo ((y.right : MulAut _) z.left))) ∧
      (∀ θ, N (SemidirectProduct.inr θ) = 0) ∧
      N ⟨(surfaceRelator g)⁻¹, wordTwist g⟩ = 0 := by
  choose pre hpre using surjective_bundleHom g
  let ν : formGroup g → ℤ := fun x => discWinding (x : DiscPair g) - discIndex (x : DiscPair g)
  have hwd : ∀ x x', bundleHom g x = bundleHom g x' → ν x = ν x' := by
    intro x x' h
    set k := x'⁻¹ * x with hk'
    have hk : bundleHom g k = 1 := by rw [map_mul, map_inv, h, inv_mul_cancel]
    obtain ⟨n, hn⟩ := eq_disc_zpow hT k.2.1 (congrArg SemidirectProduct.left hk) fun v =>
      congrArg (fun z : FreeBundle g => (z.right : MulAut _) v) hk
    have hν : discWinding (k : DiscPair g) - discIndex (k : DiscPair g) = 0 := by
      rw [hn, discWinding_disc_zpow, discIndex_disc_zpow, sub_self]
    have hm := discWinding_sub_discIndex_mul x' k
    rw [show x' * k = x by rw [hk', mul_inv_cancel_left], hk, hν] at hm
    simpa [ν, linkingCochain, linking] using hm
  refine ⟨fun y => ν (pre y), fun y z => ?_, fun θ => ?_, ?_⟩ <;> beta_reduce
  · rw [hwd _ (pre y * pre z) (by rw [map_mul, hpre, hpre, hpre])]
    exact (discWinding_sub_discIndex_mul (pre y) (pre z)).trans (by rw [hpre, hpre])
  · rw [hwd _ (extendHom g θ) (by rw [hpre, bundleHom_extendHom])]
    simp [ν, extendHom, discWinding, discIndex]
  · have hX : (⟨(incl (surfaceRelator g) * disc)⁻¹, MulAut.conj (incl (surfaceRelator g) * disc)⟩ :
        DiscPair g) ∈ formGroup g := by
      refine ⟨⟨by simp [mul_assoc], by simp [mul_assoc]⟩, fun v => ?_⟩
      simp [pushPart, expo_surfaceRelator]
    have hk : bundleHom g ⟨_, hX⟩ = ⟨(surfaceRelator g)⁻¹, wordTwist g⟩ := by
      refine SemidirectProduct.ext ?_ (Subtype.ext (MulEquiv.ext fun v => ?_))
      · simp [pushPart]
      · simp [forgetEnd_apply]
    rw [hwd _ ⟨_, hX⟩ (by rw [hpre, hk])]
    simp [ν, discWinding, discIndex, discDeriv_mul, discDeriv_inv, MonoidAlgebra.one_def]

end StableMappingClass.Kappa
