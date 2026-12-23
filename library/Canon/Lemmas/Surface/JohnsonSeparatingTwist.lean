/-
The Johnson value of a separating twist, on the fundamental group.
-/
import Canon.Surface.JohnsonHomomorphism
import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# Separating twists have Johnson value zero

The twist along a separating curve of a surface with one boundary circle conjugates the free
generators on one side by the class of the curve, which is a product of commutators, and fixes
those on the other side.  Such an endomorphism moves every element by an element of the second
term of the lower central series, so its Johnson value is zero.

## Main results

* `Surface.isJohnsonValue_zero_of_displacement_mem`: a map with displacement in that term.
* `Surface.isJohnsonValue_zero_of_conj_commutator`: conjugation of some generators by a product of
  commutators.
-/

open scoped commutatorElement

namespace Surface

/-- A map which moves every element by an element of the second term of the lower central series
has Johnson value zero. -/
theorem isJohnsonValue_zero_of_displacement_mem {G A : Type*} [Group G] [AddCommGroup A]
    [Module ℤ A] {h : G → A} {Q : LinearMap.BilinForm ℤ A} {θ : G → G}
    (hθ : ∀ x, θ x * x⁻¹ ∈ (⊤ : Subgroup G).lowerCentralSeries 2) :
    IsJohnsonValue h Q θ 0 := fun x =>
  ⟨0, Fin.elim0, Fin.elim0, by simpa using hθ x, by simp⟩

/-- The endomorphism of a free group which conjugates some generators by an element of the
commutator subgroup and fixes the others has Johnson value zero. -/
theorem isJohnsonValue_zero_of_conj_commutator {α A : Type*} [AddCommGroup A] [Module ℤ A]
    {h : FreeGroup α → A} {Q : LinearMap.BilinForm ℤ A} {ζ : FreeGroup α}
    (hζ : ζ ∈ (⊤ : Subgroup (FreeGroup α)).lowerCentralSeries 1) {θ : FreeGroup α →* FreeGroup α}
    (hθ : ∀ i, θ (FreeGroup.of i) = ζ * FreeGroup.of i * ζ⁻¹ ∨
      θ (FreeGroup.of i) = FreeGroup.of i) :
    IsJohnsonValue h Q θ 0 := by
  refine isJohnsonValue_zero_of_displacement_mem fun x => ?_
  let p := QuotientGroup.mk' ((⊤ : Subgroup (FreeGroup α)).lowerCentralSeries 2)
  have hp : p.comp θ = p := FreeGroup.ext_hom _ _ fun i => by
    rcases hθ i with h' | h' <;> rw [MonoidHom.comp_apply, h']
    have hc : Commute (p ζ) (p (FreeGroup.of i)) :=
      commutatorElement_eq_one_iff_commute.1 <| (map_commutatorElement p _ _).symm.trans
        ((QuotientGroup.eq_one_iff _).2
          (Subgroup.commutator_mem_commutator hζ (Subgroup.mem_top _)))
    rw [map_mul, map_mul, map_inv, hc.eq, mul_inv_cancel_right]
  refine (QuotientGroup.eq_one_iff _).1 (show p (θ x * x⁻¹) = 1 from ?_)
  rw [map_mul, map_inv, mul_inv_eq_one]
  exact DFunLike.congr_fun hp x

end Surface
