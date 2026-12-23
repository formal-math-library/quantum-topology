/-
The Fox sum of a two-cocycle does not change with the standard generators.
-/
import Canon.Lemmas.SU2Rep.TwistPairing
import Canon.Lemmas.SU2Rep.StandardGenerators

/-!
# Fox sums under endomorphisms that fix the product of commutators

Let new generators be conjugates, by one element, of the images of old ones under an endomorphism
of the free group that fixes the product of the commutators.  In the central extension of a
two-cocycle the product of the commutators of lifts does not depend on the lifts, so the Fox sums
of the cocycle over the old and over the new generators agree, and so do the Goldman forms.

## Main results

* `SU2Rep.foxSum_eq_of_relatorEndomorphism`
* `SU2Rep.goldmanForm_eq_of_relatorEndomorphism`
-/

noncomputable section

open Matrix

namespace SU2Rep

variable {g : ℕ} {Γ : Type*} [Group Γ]

/-- Central factors drop out of a commutator. -/
theorem commutator_mul_of_forall_commute {p q z w : Γ} (hz : ∀ y, Commute z y)
    (hw : ∀ y, Commute w y) :
    z * p * (w * q) * (z * p)⁻¹ * (w * q)⁻¹ = p * q * p⁻¹ * q⁻¹ := by
  calc z * p * (w * q) * (z * p)⁻¹ * (w * q)⁻¹
      = z * (p * w) * q * p⁻¹ * z⁻¹ * (q⁻¹ * w⁻¹) := by group
    _ = z * (w * p) * q * p⁻¹ * z⁻¹ * (q⁻¹ * w⁻¹) := by rw [(hw p).eq]
    _ = z * (w * (p * q * p⁻¹)) * z⁻¹ * (q⁻¹ * w⁻¹) := by group
    _ = (w * (p * q * p⁻¹)) * z * z⁻¹ * (q⁻¹ * w⁻¹) := by rw [(hz _).eq]
    _ = w * (p * q * p⁻¹ * q⁻¹) * w⁻¹ := by group
    _ = p * q * p⁻¹ * q⁻¹ := by rw [(hw _).eq]; group

variable {a b a' b' : Fin g → Γ}

/-- Generators that come from others by an endomorphism fixing the product of the commutators and
a conjugation have the same Fox sums. -/
theorem foxSum_eq_of_relatorEndomorphism (f : TwoCocycle Γ) (hR : commutatorProd a b g = 1)
    (s : FreeGroup (Fin g × Fin 2) →* FreeGroup (Fin g × Fin 2))
    (hs : s (commutatorProd (fun i => FreeGroup.of (i, 0)) (fun i => FreeGroup.of (i, 1)) g) =
      commutatorProd (fun i => FreeGroup.of (i, 0)) (fun i => FreeGroup.of (i, 1)) g) (γ : Γ)
    (h : ∀ j, ![a' j.1, b' j.1] j.2 =
      γ * FreeGroup.lift (fun k => ![a k.1, b k.1] k.2) (s (FreeGroup.of j)) * γ⁻¹) :
    foxSum a' b' f.toFun = foxSum a b f.toFun := by
  set R : FreeGroup (Fin g × Fin 2) :=
    commutatorProd (fun i => FreeGroup.of (i, 0)) (fun i => FreeGroup.of (i, 1)) g with hRdef
  set L : Fin g × Fin 2 → f.Ext := fun j => ⟨0, ![a j.1, b j.1] j.2⟩
  set G : f.Ext := ⟨0, γ⟩
  set ψ : FreeGroup (Fin g × Fin 2) →* f.Ext :=
    (MulAut.conj G).toMonoidHom.comp ((FreeGroup.lift L).comp s)
  -- elements over `1` are central
  have hc : ∀ p : f.Ext, p.elt = 1 → ∀ q, Commute p q := fun p hp q =>
    TwoCocycle.Ext.ext' (by
      simp only [TwoCocycle.Ext.mul_val, hp, f.one_left, f.one_right]
      ring) (by simp only [TwoCocycle.Ext.mul_elt, hp, one_mul, mul_one])
  have hproj : ∀ x, (FreeGroup.lift L x).elt = FreeGroup.lift (fun k => ![a k.1, b k.1] k.2) x :=
    DFunLike.congr_fun (FreeGroup.ext_hom ((TwoCocycle.Ext.proj f).comp (FreeGroup.lift L))
      (FreeGroup.lift fun k => ![a k.1, b k.1] k.2) fun j => by
        simp [L, TwoCocycle.Ext.proj])
  have hψ : ∀ j, (ψ (FreeGroup.of j)).elt = ![a' j.1, b' j.1] j.2 := fun j => by
    rw [h, ← hproj]
    simp [ψ, G, TwoCocycle.Ext.mul_elt, TwoCocycle.Ext.inv_elt, mul_assoc]
  set z : Fin g × Fin 2 → f.Ext :=
    fun j => ψ (FreeGroup.of j) * (⟨0, ![a' j.1, b' j.1] j.2⟩ : f.Ext)⁻¹
  have hz : ∀ j y, Commute (z j) y := fun j => hc _ (by
    simp [z, TwoCocycle.Ext.mul_elt, TwoCocycle.Ext.inv_elt, hψ])
  have hL : commutatorProd (fun i => (⟨0, a i⟩ : f.Ext)) (fun i => ⟨0, b i⟩) g =
      FreeGroup.lift L R := by
    rw [hRdef, map_commutatorProd]
    simp [L]
  have h' : commutatorProd (fun i => (⟨0, a' i⟩ : f.Ext)) (fun i => ⟨0, b' i⟩) g = ψ R := by
    rw [hRdef, map_commutatorProd]
    unfold commutatorProd
    congr 3
    funext i
    have e : ∀ j, ψ (FreeGroup.of j) = z j * ⟨0, ![a' j.1, b' j.1] j.2⟩ := fun j => by
      simp [z]
    dsimp only
    rw [e, e, commutator_mul_of_forall_commute (hz _) (hz _)]
    rfl
  have key : ψ R = FreeGroup.lift L R := by
    have h1 : (FreeGroup.lift L R).elt = 1 := by
      rw [hproj, hRdef, map_commutatorProd]
      simpa using hR
    simp only [ψ, MonoidHom.comp_apply, hs, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    rw [← (hc _ h1 G).eq, mul_inv_cancel_right]
  have e := congrArg TwoCocycle.Ext.val (h'.trans (key.trans hL.symm))
  rw [f.commutatorProd_lift_self, f.commutatorProd_lift_self] at e
  exact add_left_cancel e

/-- So they have the same Goldman form on crossed homomorphisms. -/
theorem goldmanForm_eq_of_relatorEndomorphism (hR : commutatorProd a b g = 1)
    (s : FreeGroup (Fin g × Fin 2) →* FreeGroup (Fin g × Fin 2))
    (hs : s (commutatorProd (fun i => FreeGroup.of (i, 0)) (fun i => FreeGroup.of (i, 1)) g) =
      commutatorProd (fun i => FreeGroup.of (i, 0)) (fun i => FreeGroup.of (i, 1)) g) (γ : Γ)
    (h : ∀ j, ![a' j.1, b' j.1] j.2 =
      γ * FreeGroup.lift (fun k => ![a k.1, b k.1] k.2) (s (FreeGroup.of j)) * γ⁻¹)
    {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ} {u v : Γ → Matrix (Fin 2) (Fin 2) ℂ}
    (hu : u ∈ cocycles ρ) (hv : v ∈ cocycles ρ) :
    goldmanForm a' b' ρ u v = goldmanForm a b ρ u v :=
  foxSum_eq_of_relatorEndomorphism (TwoCocycle.ofCupForm ρ hu.2 hv.2) hR s hs γ h

end SU2Rep
