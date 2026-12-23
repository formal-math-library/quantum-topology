import Canon.LanglandsStatement.CentralTwist
import Canon.Lemmas.MainEquivalence.LeviWeights.GroupContraction

/-!
# Central one-parameter groups and degrees

A central one-parameter group of an affine group factors through the centre. So a character on
which it acts by a weight that is not zero has a degree of infinite order in the group of the
characters of the centre.

## Main result

* `MainEquivalence.CentralDegree.eq_zero_of_zsmul_eq_zero`
-/

universe u

open HopfAlgebra WithConv SatakeTheory.MainEquivalence
open LanglandsStatement (IsCentreInclusion)

namespace MainEquivalence.CentralDegree

variable {k L : Type u} [Field k] [CommRing L] [HopfAlgebra k L]
  {ζ : L →ₐc[k] AddMonoidAlgebra k ℤ} (hζ : IsCentralCocharacter ζ)

include hζ

/-- A central one-parameter group lies in the centre. -/
theorem eq_zero_of_isCentralCocharacter {M : Type u} [CommRing M] [HopfAlgebra k M]
    {φ : L →ₐc[k] M} (hφ : IsCentreInclusion φ) {a : L} (ha : φ a = 0) : ζ a = 0 := by
  refine (hφ.2.2 (AddMonoidAlgebra k ℤ) (ζ : L →ₐ[k] _)).2 (fun S _ _ f h => ?_) a ha
  have h₁ (K : Type u) [CommRing K] [HopfAlgebra k K] (f : K →ₐ[k] S) :
      (Points.ofAlgHom k K f).val = toConv f := rfl
  have h₂ := congrArg Units.val
    (hζ (.of k S) (Points.ofAlgHom k _ f) (Points.ofAlgHom k _ h.ofConv)).eq
  rw [Units.val_mul, Units.val_mul, h₁] at h₂
  exact h₂

/-- **The degree of a character has infinite order** if a central one-parameter group acts on it by
a weight that is not zero. -/
theorem eq_zero_of_zsmul_eq_zero {Γ : Type} [AddCommGroup Γ] {φ : L →ₐc[k] AddMonoidAlgebra k Γ}
    (hφ : IsCentreInclusion φ) {γ : L} {l : Γ} (hl : φ γ = AddMonoidAlgebra.single l 1) {m : ℤ}
    (hm : ζ γ = AddMonoidAlgebra.single m 1) (hm' : m ≠ 0) (n : ℤ) (hn : n • l = 0) : n = 0 := by
  have h : n.natAbs • l = 0 := by
    obtain h | h := n.natAbs_eq
    · rw [← natCast_zsmul, ← h, hn]
    · rw [← natCast_zsmul, ← neg_eq_zero, ← neg_zsmul, ← h, hn]
  have h₁ : φ (γ ^ n.natAbs - 1) = 0 := by
    rw [map_sub, map_pow, map_one, hl, AddMonoidAlgebra.single_pow, h, one_pow, sub_eq_zero]
    rfl
  have h₂ := eq_zero_of_isCentralCocharacter hζ hφ h₁
  rw [map_sub, map_pow, map_one, hm, AddMonoidAlgebra.single_pow, one_pow, sub_eq_zero,
    AddMonoidAlgebra.one_def] at h₂
  simpa [hm'] using (AddMonoidAlgebra.single_left_inj one_ne_zero).1 h₂

end MainEquivalence.CentralDegree
