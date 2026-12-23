/-
Sums over the simple objects of graded vector spaces of functions of the twist and the
dimension.
-/
import Canon.Lemmas.TensorCat.PointedExamples
import Canon.Lemmas.TensorCat.VecG.Modular
import Canon.Lemmas.TensorCat.VecG.TrivialTwist

/-!
# Sums over the simple objects of `Vec_G^(ω,c)`

For an abelian 3-cocycle `ζ = (ω, c)` on a finite abelian group `G`, a sum over the classes of
simple objects of `Vec_G^(ω,c)` of a function `F` of the twist and the dimension is a sum over
`G`:

* with the twist `c(g, g)` every dimension is `1`, and the sum is `∑ F (c(g, g)) 1`
  (`TensorCat.VecG.finsum_simpleClass_twist`);
* with the trivial twist, when the braiding is symmetric, the dimension of the object of
  degree `g` is `c(g, g)⁻¹`, and the sum is `∑ F 1 (c(g, g)⁻¹)`
  (`TensorCat.VecG.finsum_simpleClass_refl`);
* for the cyclic abelian 3-cocycle of `ξ` on the group of order `2` the first sum is
  `F 1 1 + F ξ 1` (`TensorCat.VecG.finsum_simpleClass_twist_cyclic_two`).
-/

universe u v

open CategoryTheory MonoidalCategory

namespace TensorCat

namespace VecG

open groupCohomology groupCohomology.mulAbelianCocycles₃

variable {k : Type u} [Field k] {G : Type v} [CommGroup G] [Fintype G]
  (ζ : mulAbelianCocycles₃ G kˣ)

/-- A sum over the classes of simple objects of `Vec_G^(ω,c)` with the twist `c(g, g)` of a
function `F` of the twist and the dimension is the sum of `F (c(g, g)) 1` over the group. -/
theorem finsum_simpleClass_twist {M : Type*} [AddCommMonoid M] (F : k → k → M) :
    ∑ᶠ a : SimpleClass (VecG k (toCocycle ζ)),
        F (twistScalar k (twist ζ) a.out) (ribbonScalarDim k (twist ζ) a.out) =
      ∑ g : G, F ((ζ.1.2 g g : kˣ) : k) 1 := by
  rw [← finsum_comp_equiv (simpleClassEquiv k (toCocycle ζ)), finsum_eq_sum_of_fintype]
  simp only [twistScalar_twist_out, ribbonScalarDim_twist_out]

/-- When the braiding is symmetric, a sum over the classes of simple objects of `Vec_G^(ω,c)`
with the trivial twist of a function `F` of the twist and the dimension is the sum of
`F 1 (c(g, g)⁻¹)` over the group. -/
theorem finsum_simpleClass_refl {M : Type*} [AddCommMonoid M] (F : k → k → M) :
    ∑ᶠ a : SimpleClass (VecG k (toCocycle ζ)),
        F (twistScalar k (Iso.refl (𝟭 (VecG k (toCocycle ζ)))) a.out)
          (ribbonScalarDim k (Iso.refl (𝟭 (VecG k (toCocycle ζ)))) a.out) =
      ∑ g : G, F 1 (((ζ.1.2 g g)⁻¹ : kˣ) : k) := by
  rw [← finsum_comp_equiv (simpleClassEquiv k (toCocycle ζ)), finsum_eq_sum_of_fintype]
  simp only [twistScalar_refl_out, ribbonScalarDim_refl_out]

/-- For the cyclic abelian 3-cocycle of `ξ` on the group of order `2`, whose simple objects
have the twists `1` and `ξ` and the dimension `1`, a sum over the classes of simple objects of
a function `F` of the twist and the dimension is `F 1 1 + F ξ 1`. -/
theorem finsum_simpleClass_twist_cyclic_two {M : Type*} [AddCommMonoid M] (ξ : kˣ)
    (h₁ : ξ ^ (2 * 2) = 1) (h₂ : ξ ^ (2 * 2) = 1) (F : k → k → M) :
    ∑ᶠ a : SimpleClass (VecG k (toCocycle (cyclic (n := 2) ξ h₁ h₂))),
        F (twistScalar k (twist (cyclic (n := 2) ξ h₁ h₂)) a.out)
          (ribbonScalarDim k (twist (cyclic (n := 2) ξ h₁ h₂)) a.out) =
      F 1 1 + F (ξ : k) 1 := by
  rw [finsum_simpleClass_twist, Fintype.sum_equiv Multiplicative.toAdd
    (fun g => F (((cyclic (n := 2) ξ h₁ h₂).1.2 g g : kˣ) : k) 1)
    (fun x : ZMod 2 => F ((ξ ^ (x.val * x.val) : kˣ) : k) 1) (fun _ => rfl),
    Pointed.sum_zmod_two]
  simp [ZMod.val_one]

end VecG

end TensorCat
