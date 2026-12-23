import Canon.Lemmas.AbelianCocycle.Cyclic
import Canon.Lemmas.TensorCat.GaussSum
import Canon.Lemmas.TensorCat.PointedExamples
import Canon.Lemmas.TensorCat.VecG.Modular
import Canon.Lemmas.TensorCat.VecG.SuperModels
import Canon.Lemmas.TensorCat.VecG.TrivialTwist

/-!
# Gauss sums of graded vector spaces

For an abelian 3-cocycle `ζ = (ω, c)` on a finite abelian group `G` with values in the units of
a field `k`, the pre-modular category `TensorCat.VecG k ζ.toCocycle` with the twist
`TensorCat.VecG.twist ζ` has the Gauss sums `∑_g c(g, g)^{±1}` of the quadratic function
`c(g, g)` (`TensorCat.VecG.gaussSum_twist`) and the dimension `|G|`
(`TensorCat.VecG.premodularDim_twist`).  The values are computed

* for the trivial cocycle: both Gauss sums are `|G|`;
* for the model of super vector spaces: both Gauss sums are `0`, the dimension is `2`;
* for the cyclic abelian 3-cocycle of `ξ` on the group with two elements: the Gauss sums are
  `1 + ξ^{±1}`, the dimension is `2`;
* for a symmetric braiding with the trivial twist, where the dimensions are the signs
  `c(g, g)⁻¹`: both Gauss sums and the dimension are `|G|`.
-/

universe u v

namespace TensorCat

namespace VecG

open CategoryTheory MonoidalCategory groupCohomology groupCohomology.mulAbelianCocycles₃

variable {k : Type u} [Field k] {G : Type v} [CommGroup G] (ζ : mulAbelianCocycles₃ G kˣ)

/-- The Gauss sums of `Vec_G^(ω,c)` with the twist `c(g, g)` are the Gauss sums
`∑_g c(g, g)^{±1}` of the quadratic function `c(g, g)`. -/
theorem gaussSum_twist [Fintype G] (ε : ℤˣ) :
    gaussSum k (twist ζ) ε = ∑ g : G, ((ζ.1.2 g g : kˣ) : k) ^ (ε : ℤ) := by
  rw [(isPremodular_twist ζ).gaussSum_eq, gaussSumAux,
    ← finsum_comp_equiv (simpleClassEquiv k (toCocycle ζ)), finsum_eq_sum_of_fintype]
  simp only [twistScalar_twist_out, ribbonScalarDim_twist_out, one_pow, mul_one]

section Trivial

variable (k G)

/-- With the trivial abelian 3-cocycle both Gauss sums are the order of the group. -/
theorem gaussSum_twist_one [Fintype G] (ε : ℤˣ) :
    gaussSum k (twist (1 : mulAbelianCocycles₃ G kˣ)) ε = (Fintype.card G : k) := by
  rw [gaussSum_twist]
  have h : ∀ g : G, (((1 : mulAbelianCocycles₃ G kˣ).1.2 g g : kˣ) : k) = 1 := fun _ => rfl
  simp only [h, one_zpow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

end Trivial

section SuperVec

variable (k)

/-- Both Gauss sums of the model of super vector spaces are `1 - 1 = 0`. -/
theorem gaussSum_twist_sVec (ε : ℤˣ) : gaussSum k (twist (sVecCocycle k)) ε = 0 := by
  rw [gaussSum_twist, Fintype.sum_equiv Multiplicative.toAdd
    (fun g => (((sVecCocycle k).1.2 g g : kˣ) : k) ^ (ε : ℤ))
    (fun x : ZMod 2 => (((sVecCocycle k).1.2 (Multiplicative.ofAdd x)
      (Multiplicative.ofAdd x) : kˣ) : k) ^ (ε : ℤ)) (fun _ => rfl), Pointed.sum_zmod_two]
  simp only [sVecCocycle_braid, toAdd_ofAdd, mul_zero, mul_one, zsign_zero, zsign_one]
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp

/-- The dimension of the model of super vector spaces is `2`. -/
theorem premodularDim_twist_sVec : premodularDim k (twist (sVecCocycle k)) = 2 := by
  rw [premodularDim_twist, Nat.card_eq_fintype_card]
  simp only [Fintype.card_multiplicative, ZMod.card, Nat.cast_ofNat]

end SuperVec

section TrivialTwist

variable (hsym : ∀ g h, ζ.1.2 g h * ζ.1.2 h g = 1)

include hsym in
/-- When the braiding is symmetric, the scalars `c(g, g)⁻¹` are signs. -/
theorem inv_braid_self_sq (g : G) : ((((ζ.1.2 g g)⁻¹ : kˣ) : k)) ^ 2 = 1 := by
  rw [← Units.val_pow_eq_pow_val, inv_pow, sq, hsym, inv_one, Units.val_one]

include hsym in
/-- With a symmetric braiding and the trivial twist, both Gauss sums of graded vector spaces are
the order of the group: every twist is `1` and every dimension is a sign. -/
theorem gaussSum_refl [Fintype G] (ε : ℤˣ) :
    gaussSum k (Iso.refl (𝟭 (VecG k (toCocycle ζ)))) ε = (Fintype.card G : k) := by
  rw [(isPremodular_refl ζ hsym).gaussSum_eq, gaussSumAux,
    ← finsum_comp_equiv (simpleClassEquiv k (toCocycle ζ)), finsum_eq_sum_of_fintype]
  simp only [twistScalar_refl_out, ribbonScalarDim_refl_out, inv_braid_self_sq ζ hsym, one_zpow,
    mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

include hsym in
/-- With a symmetric braiding and the trivial twist, the dimension of the category of graded
vector spaces is the order of the group. -/
theorem premodularDim_refl [Fintype G] :
    premodularDim k (Iso.refl (𝟭 (VecG k (toCocycle ζ)))) = (Fintype.card G : k) := by
  rw [(isPremodular_refl ζ hsym).premodularDim_eq, premodularDimAux,
    ← finsum_comp_equiv (simpleClassEquiv k (toCocycle ζ)), finsum_eq_sum_of_fintype]
  simp only [ribbonScalarDim_refl_out, inv_braid_self_sq ζ hsym, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one]

end TrivialTwist

section CyclicTwo

variable (ξ : kˣ) (h₁ : ξ ^ (2 * 2) = 1) (h₂ : ξ ^ (2 * 2) = 1)

/-- For the cyclic abelian 3-cocycle of `ξ` on the group with two elements, whose twists are
`1` and `ξ`, the Gauss sums are `1 + ξ^{±1}`. -/
theorem gaussSum_twist_cyclic_two (ε : ℤˣ) :
    gaussSum k (twist (cyclic (n := 2) ξ h₁ h₂)) ε = 1 + (ξ : k) ^ (ε : ℤ) := by
  rw [gaussSum_twist, Fintype.sum_equiv Multiplicative.toAdd
    (fun g => (((cyclic (n := 2) ξ h₁ h₂).1.2 g g : kˣ) : k) ^ (ε : ℤ))
    (fun x : ZMod 2 => ((ξ ^ (x.val * x.val) : kˣ) : k) ^ (ε : ℤ)) (fun _ => rfl),
    Pointed.sum_zmod_two]
  simp [ZMod.val_one]

/-- The dimension of graded vector spaces of the group with two elements is `2`. -/
theorem premodularDim_twist_cyclic_two :
    premodularDim k (twist (cyclic (n := 2) ξ h₁ h₂)) = 2 := by
  rw [premodularDim_twist, Nat.card_eq_fintype_card]
  simp only [Fintype.card_multiplicative, ZMod.card, Nat.cast_ofNat]

end CyclicTwo

end VecG

end TensorCat
