/-
The augmentation of the regular representation of the group of order two: an epimorphism
that has no section in characteristic two.
-/
import Canon.Lemmas.TensorCat.CyclicTwoRep

/-!
# The augmentation of the regular representation of the group of order two

For a field `k`, the regular representation `swapPlane k` of the group of order two maps onto
the trivial representation by `(a, b) ↦ a + b`. This morphism of `FDRep k (Multiplicative
(ZMod 2))` is an epimorphism, and in characteristic two it has no section: a fixed vector of
the regular representation is of the form `(a, a)`, with image `a + a = 0`. So in
characteristic two not every epimorphism of representations of the group of order two
splits.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe u

variable (k : Type u) [Field k]

/-- The augmentation of the regular representation of the group of order two: the morphism
to the trivial representation that sends `(a, b)` to `a + b`. -/
noncomputable def swapAugmentation :
    swapPlane k ⟶ 𝟙_ (FDRep k (Multiplicative (ZMod 2))) :=
  swapOrbitHom (𝟙_ (FDRep k (Multiplicative (ZMod 2)))) (1 : k)

/-- The generator of the group of order two fixes the vector `1` of the trivial
representation. -/
theorem fdRep_cyclicTwo_unit_ρ_generator :
    (𝟙_ (FDRep k (Multiplicative (ZMod 2)))).ρ (Multiplicative.ofAdd 1) (1 : k) = (1 : k) := by
  have h : Action.ρ (𝟙_ (FDRep k (Multiplicative (ZMod 2)))) (Multiplicative.ofAdd 1) = 𝟙 _ :=
    Action.tensorUnit_ρ
  rw [← FDRep.hom_hom_action_ρ, h]
  rfl

/-- The augmentation sends `(a, b)` to `a + b`. -/
theorem swapAugmentation_apply (p : k × k) :
    ((swapAugmentation k).hom.hom.hom p : k) = p.1 + p.2 := by
  rw [swapAugmentation, swapOrbitHom_apply, fdRep_cyclicTwo_unit_ρ_generator]
  show p.1 * 1 + p.2 * 1 = p.1 + p.2
  rw [mul_one, mul_one]

/-- The augmentation is an epimorphism: it is a nonzero morphism to a simple object. -/
theorem swapAugmentation_epi : Epi (swapAugmentation k) := by
  have := fdRep_simple_unit k (Multiplicative (ZMod 2))
  refine epi_of_nonzero_to_simple fun h0 => ?_
  have h1 := swapAugmentation_apply k (1, 0)
  rw [h0] at h1
  have h2 : (0 : k) = 1 + 0 := h1
  simp at h2

/-- Over a field of characteristic two the augmentation of the regular representation of the
group of order two has no section: the image of `1` would be a vector `(a, a)` fixed by the
swap, which the augmentation sends to `a + a = 0`. -/
theorem swapAugmentation_not_section [CharP k 2]
    (s : 𝟙_ (FDRep k (Multiplicative (ZMod 2))) ⟶ swapPlane k) :
    s ≫ swapAugmentation k ≠ 𝟙 _ := by
  intro hs
  let v : k × k := s.hom.hom.hom (1 : k)
  have hfix : swapRep k (Multiplicative.ofAdd 1) v = v := by
    have h1 := fdRep_hom_comm_apply s (Multiplicative.ofAdd 1) (1 : k)
    rw [fdRep_cyclicTwo_unit_ρ_generator] at h1
    exact h1.symm
  rw [swapRep_generator] at hfix
  have hv : v.2 = v.1 := congrArg Prod.fst hfix
  have h4 : ((s ≫ swapAugmentation k).hom.hom.hom (1 : k) : k) = v.1 + v.2 :=
    swapAugmentation_apply k v
  rw [hs, hv, CharTwo.add_self_eq_zero] at h4
  exact one_ne_zero (h4 : (1 : k) = 0)

end TensorCat
