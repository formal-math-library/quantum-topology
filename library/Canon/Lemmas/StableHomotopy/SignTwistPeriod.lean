import Canon.AlgebraicTopology.StableHomotopy.SignTwist
import Canon.Lemmas.StableHomotopy.ExpTorsor
import Canon.Lemmas.StableHomotopy.HomotopyGroupCommGrpAdditive
import Canon.Lemmas.StableHomotopy.LoopSuspensionEquivalence
import Canon.Lemmas.StableHomotopy.StableHopf
import Canon.Lemmas.StableHomotopy.SuspensionShift

/-!
# Spectra whose homotopy group is the group of periods of the exponential

A homotopy group of a spectrum is identified with `ℤ(1) = 2π√-1 ℤ`, the kernel of the
exponential, by an injective homomorphism to `ℂ`, written multiplicatively, whose image is the
kernel. Such an identification passes along isomorphisms of groups; so it passes from `π_0 J` to
`π_j` of the `j`-fold suspension of the twist `J^γ` of `J` with the trivial involution. The group
`π_0` of the sphere spectrum has one, as it is infinite cyclic.

A self-map of `Ω (J ∧ S¹)` that is the reversal of loops on the image of `J` induces the inversion
on the homotopy groups, and the suspension of a self-map that induces the inversion induces the
inversion.
-/

universe u

open CategoryTheory

namespace Complex

/-- An identification of a group with the periods of the exponential passes along an isomorphism
of groups. -/
theorem exists_injective_range_eq_of_mulEquiv {K K' : Type*} [Group K] [Group K'] (e : K ≃* K')
    (h : ∃ κ : K →* Multiplicative ℂ, Function.Injective κ ∧
      Set.range κ = {ζ | exp (Multiplicative.toAdd ζ) = 1}) :
    ∃ κ : K' →* Multiplicative ℂ, Function.Injective κ ∧
      Set.range κ = {ζ | exp (Multiplicative.toAdd ζ) = 1} := by
  obtain ⟨κ, hκ, hr⟩ := h
  refine ⟨κ.comp e.symm.toMonoidHom, hκ.comp e.symm.injective, ?_⟩
  rw [← hr]
  exact e.symm.surjective.range_comp κ

end Complex

namespace SequentialSpectrum

/-- The group `π_0` of the sphere spectrum is identified with the periods of the exponential: the
`n`-th power of the fundamental class goes to `2π√-1 n`. -/
theorem exists_injective_range_eq_sphereSpectrum :
    ∃ κ : sphereSpectrum.{0}.homotopyGroup 0 →* Multiplicative ℂ, Function.Injective κ ∧
      Set.range κ = {ζ | Complex.exp (Multiplicative.toAdd ζ) = 1} :=
  Complex.exists_injective_range_eq_of_mulEquiv sphereHomotopyGroupZeroEquiv.{0}
    ⟨Complex.periodHom, Complex.periodHom_injective, Complex.range_periodHom⟩

/-- A self-map of `Ω (J ∧ S¹)` that on the image of `J` is the reversal of loops induces the
inversion on the homotopy groups: the map `J → Ω (J ∧ S¹)` is a weak equivalence. -/
theorem homotopyGroupMap_eq_inv_of_loopUnit_comp (J : SequentialSpectrum.{u})
    (a : J.suspension.loop ⟶ J.suspension.loop)
    (ha : J.loopUnit ≫ a = J.loopUnit ≫ loopInv J.suspension) (k : ℤ)
    (z : J.suspension.loop.homotopyGroup k) : a.homotopyGroupMap k z = z⁻¹ := by
  obtain ⟨w, rfl⟩ := (J.weakEquivalences_loopUnit k).2 z
  rw [← Hom.homotopyGroupMap_comp, ha, Hom.homotopyGroupMap_comp, homotopyGroupMap_loopInv]

/-- If a self-map of a spectrum induces the inversion on all homotopy groups, then so does its
suspension on the homotopy groups of the suspension. -/
theorem homotopyGroupMap_suspensionMap_eq_inv (X : SequentialSpectrum.{u}) (a : X ⟶ X)
    (h : ∀ (k : ℤ) (z : X.homotopyGroup k), a.homotopyGroupMap k z = z⁻¹) (k : ℤ)
    (z : X.suspension.homotopyGroup k) : (suspensionMap a).homotopyGroupMap k z = z⁻¹ := by
  obtain ⟨j, rfl⟩ : ∃ j : ℤ, k = j + 1 := ⟨k - 1, by ring⟩
  obtain ⟨x, rfl⟩ := (X.suspensionHomotopyGroupEquiv j).surjective z
  exact (Hom.homotopyGroupMap_suspensionHomotopyGroupEquiv a j x).trans
    ((congrArg _ (h j x)).trans (map_inv _ x))

end SequentialSpectrum

namespace GSpectrum

/-- If `π_0 J` is identified with the periods of the exponential, so is `π_j` of the `j`-fold
suspension `Σʲ (J^γ)` of the twist of `J` with the trivial involution. -/
theorem exists_injective_range_eq_iterate_suspension_gammaTwist_trivial
    {J : SequentialSpectrum.{0}}
    (hJ : ∃ κ : J.homotopyGroup 0 →* Multiplicative ℂ, Function.Injective κ ∧
      Set.range κ = {ζ | Complex.exp (Multiplicative.toAdd ζ) = 1}) (j : ℕ) :
    ∃ κ : (suspension^[j] (gammaTwist ((trivial ℤˣ).obj J))).toSequentialSpectrum.homotopyGroup
        j →* Multiplicative ℂ, Function.Injective κ ∧
      Set.range κ = {ζ | Complex.exp (Multiplicative.toAdd ζ) = 1} := by
  induction j with
  | zero =>
    exact Complex.exists_injective_range_eq_of_mulEquiv
      (MulEquiv.ofBijective (J.loopUnit.homotopyGroupMap 0) (J.weakEquivalences_loopUnit 0)) hJ
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    have h := Complex.exists_injective_range_eq_of_mulEquiv
      ((suspension^[j] (gammaTwist ((trivial ℤˣ).obj J))).toSequentialSpectrum
        |>.suspensionHomotopyGroupEquiv j) ih
    rwa [show ((j : ℤ) + 1) = ((j + 1 : ℕ) : ℤ) by push_cast; ring] at h

end GSpectrum
