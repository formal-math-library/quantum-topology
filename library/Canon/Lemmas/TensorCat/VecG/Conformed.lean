import Canon.Lemmas.TensorCat.Conformed
import Canon.Lemmas.TensorCat.VecG.GaussSum
import Canon.Lemmas.TensorCat.VecG.Modularization

/-!
# The values of Crane, Kauffman and Yetter for graded vector spaces

For an abelian 3-cocycle `ζ = (ω, c)` on a finite abelian group `G` with values in the units of
a field `k`, the pre-modular category `TensorCat.VecG k ζ.toCocycle` with the twist
`TensorCat.VecG.twist ζ` has

* the Gauss sums `a_± = ∑_g c(g, g)^{±1}` (`TensorCat.VecG.gaussSum_twist`, in
  `Canon.Lemmas.TensorCat.VecG.GaussSum`),
* the value `b = ∑_{g,h} c(g, h) c(h, g)` of the Hopf link (`TensorCat.VecG.hopfValue_twist`),
* the dimension `N = |G|` (`TensorCat.VecG.premodularDim_twist`).

With the trivial cocycle these are `a_± = N = |G|` and `b = |G|²`; for the model of super vector
spaces, `a_± = 0`, `b = 4` and `N = 2`; for the cyclic abelian 3-cocycle of `ξ` on the group with
two elements, `a_± = 1 + ξ^{±1}`, `b = 3 + ξ²` and `N = 2`.  When the braiding is symmetric, the
identity is another ribbon structure, for which the dimensions are the signs `c(g, g)⁻¹` and
`a_± = N = |G|`, `b = |G|²`.
-/

universe u v

namespace TensorCat

namespace VecG

open CategoryTheory MonoidalCategory groupCohomology groupCohomology.mulAbelianCocycles₃

variable {k : Type u} [Field k] {G : Type v} [CommGroup G] (ζ : mulAbelianCocycles₃ G kˣ)

/-- The endomorphisms of a simple graded vector space are the scalars. -/
instance {G : Type v} [Group G] {ω : mulCocycles₃ G kˣ} :
    Fact (∀ X : VecG k ω, Simple X → IsSimpleObject k X) :=
  ⟨fun X _ => bijective_algebraMap_end_of_simple X⟩

/-- The value of the Hopf link of `Vec_G^(ω,c)` with the twist `c(g, g)` is the sum
`∑_{g,h} c(g, h) c(h, g)` of the double braiding scalars. -/
theorem hopfValue_twist [Fintype G] :
    hopfValue k (twist ζ) = ∑ g : G, ∑ h : G, ((ζ.1.2 g h * ζ.1.2 h g : kˣ) : k) := by
  rw [(isPremodular_twist ζ).hopfValue_eq, hopfValueAux,
    ← finsum_comp_equiv ((simpleClassEquiv k (toCocycle ζ)).prodCongr
      (simpleClassEquiv k (toCocycle ζ))),
    finsum_eq_sum_of_fintype, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun h _ => ?_
  change ribbonScalarDim k (twist ζ) (simpleClassEquiv k (toCocycle ζ) g).out *
    ribbonScalarDim k (twist ζ) (simpleClassEquiv k (toCocycle ζ) h).out *
      sMatrix k (twist ζ) (simpleClassEquiv k (toCocycle ζ) g)
        (simpleClassEquiv k (toCocycle ζ) h) = _
  rw [ribbonScalarDim_twist_out, ribbonScalarDim_twist_out, sMatrix_twist, one_mul, one_mul,
    Units.val_mul]

/-- `Vec_G^(ω,c)` is 3-conformed exactly when the two Gauss sums `∑_g c(g, g)^{±1}` are not
zero. -/
theorem isThreeConformed_twist_iff [Fintype G] :
    IsThreeConformed k (twist ζ) ↔
      ∑ g : G, ((ζ.1.2 g g : kˣ) : k) ≠ 0 ∧ ∑ g : G, ((ζ.1.2 g g : kˣ) : k)⁻¹ ≠ 0 := by
  rw [isThreeConformed_iff, gaussSum_twist, gaussSum_twist]
  simp only [Units.val_one, zpow_one, Units.val_neg, zpow_neg]
  exact (and_iff_right (isPremodular_twist ζ)).trans (and_iff_right Fact.out)

/-- `Vec_G^(ω,c)` is 4-conformed exactly when the sum `∑_{g,h} c(g, h) c(h, g)` and the order of
the group are not zero in `k`. -/
theorem isFourConformed_twist_iff [Fintype G] :
    IsFourConformed k (twist ζ) ↔
      ∑ g : G, ∑ h : G, ((ζ.1.2 g h * ζ.1.2 h g : kˣ) : k) ≠ 0 ∧ (Fintype.card G : k) ≠ 0 := by
  rw [isFourConformed_iff, hopfValue_twist, premodularDim_twist, Nat.card_eq_fintype_card]
  exact (and_iff_right (isPremodular_twist ζ)).trans (and_iff_right Fact.out)

section Trivial

variable (k G)

/-- With the trivial abelian 3-cocycle the value of the Hopf link is the square of the order of
the group. -/
theorem hopfValue_twist_one [Fintype G] :
    hopfValue k (twist (1 : mulAbelianCocycles₃ G kˣ)) = (Fintype.card G : k) ^ 2 := by
  rw [hopfValue_twist]
  have h : ∀ g h : G, (((1 : mulAbelianCocycles₃ G kˣ).1.2 g h *
      (1 : mulAbelianCocycles₃ G kˣ).1.2 h g : kˣ) : k) = 1 := fun _ _ => by
    change (((1 : kˣ) * (1 : kˣ) : kˣ) : k) = 1
    rw [mul_one, Units.val_one]
  simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  ring

/-- With the trivial abelian 3-cocycle, graded vector spaces of a finite abelian group are
3-conformed exactly when the order of the group is not zero in `k`. -/
theorem isThreeConformed_twist_one_iff [Fintype G] :
    IsThreeConformed k (twist (1 : mulAbelianCocycles₃ G kˣ)) ↔ (Fintype.card G : k) ≠ 0 := by
  rw [isThreeConformed_iff, gaussSum_twist_one, gaussSum_twist_one]
  exact ⟨fun h => h.2.2.1, fun h => ⟨isPremodular_twist _, Fact.out, h, h⟩⟩

/-- With the trivial abelian 3-cocycle, graded vector spaces of a finite abelian group are
4-conformed exactly when the order of the group is not zero in `k`. -/
theorem isFourConformed_twist_one_iff [Fintype G] :
    IsFourConformed k (twist (1 : mulAbelianCocycles₃ G kˣ)) ↔ (Fintype.card G : k) ≠ 0 := by
  rw [isFourConformed_iff, hopfValue_twist_one, premodularDim_twist, Nat.card_eq_fintype_card]
  exact ⟨fun h => h.2.2.2, fun h => ⟨isPremodular_twist _, Fact.out, pow_ne_zero 2 h, h⟩⟩

end Trivial

section SuperVec

variable (k)

/-- The value of the Hopf link of the model of super vector spaces is `4`: the category is
symmetric, so each of the four double braidings is trivial. -/
theorem hopfValue_twist_sVec : hopfValue k (twist (sVecCocycle k)) = 4 := by
  rw [hopfValue_twist]
  simp only [sVecCocycle_pairing, Units.val_one, Finset.sum_const, Finset.card_univ,
    Fintype.card_multiplicative, ZMod.card, nsmul_eq_mul, mul_one]
  norm_num

/-- The model of super vector spaces is not 3-conformed: its Gauss sums vanish. -/
theorem not_isThreeConformed_twist_sVec : ¬ IsThreeConformed k (twist (sVecCocycle k)) :=
  fun h => h.2 1 (gaussSum_twist_sVec k 1)

/-- The model of super vector spaces is 4-conformed when `2 ≠ 0` in `k`. -/
theorem isFourConformed_twist_sVec (h2 : (2 : k) ≠ 0) :
    IsFourConformed k (twist (sVecCocycle k)) := by
  refine ⟨isPremodular_twist _, ?_, ?_⟩
  · rw [hopfValue_twist_sVec, show (4 : k) = 2 * 2 by norm_num]
    exact mul_ne_zero h2 h2
  · rw [premodularDim_twist_sVec]
    exact h2

end SuperVec

section TrivialTwist

variable (hsym : ∀ g h, ζ.1.2 g h * ζ.1.2 h g = 1)

include hsym in
/-- With a symmetric braiding and the trivial twist, the value of the Hopf link of graded vector
spaces is the square of the order of the group: `∑_{g,h} (d_g d_h)²` with signs `d_g`. -/
theorem hopfValue_refl [Fintype G] :
    hopfValue k (Iso.refl (𝟭 (VecG k (toCocycle ζ)))) = (Fintype.card G : k) ^ 2 := by
  rw [(isPremodular_refl ζ hsym).hopfValue_eq, hopfValueAux,
    ← finsum_comp_equiv ((simpleClassEquiv k (toCocycle ζ)).prodCongr
      (simpleClassEquiv k (toCocycle ζ))),
    finsum_eq_sum_of_fintype, Fintype.sum_prod_type]
  have h1 : ∀ g h : G,
      ribbonScalarDim k (Iso.refl (𝟭 (VecG k (toCocycle ζ))))
          (simpleClassEquiv k (toCocycle ζ) g).out *
        ribbonScalarDim k (Iso.refl (𝟭 (VecG k (toCocycle ζ))))
          (simpleClassEquiv k (toCocycle ζ) h).out *
        sMatrix k (Iso.refl (𝟭 (VecG k (toCocycle ζ)))) (simpleClassEquiv k (toCocycle ζ) g)
          (simpleClassEquiv k (toCocycle ζ) h) = 1 := fun g h => by
    rw [ribbonScalarDim_refl_out, ribbonScalarDim_refl_out, sMatrix_refl ζ hsym]
    linear_combination (((ζ.1.2 h h)⁻¹ : kˣ) : k) ^ 2 * inv_braid_self_sq ζ hsym g +
      inv_braid_self_sq ζ hsym h
  calc ∑ g : G, ∑ h : G, _ = ∑ _g : G, ∑ _h : G, (1 : k) :=
        Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun h _ => h1 g h
    _ = (Fintype.card G : k) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
        ring

end TrivialTwist

section CyclicTwo

variable (ξ : kˣ) (h₁ : ξ ^ (2 * 2) = 1) (h₂ : ξ ^ (2 * 2) = 1)

/-- For the cyclic abelian 3-cocycle of `ξ` on the group with two elements, whose double
braiding scalars are `1, 1, 1, ξ²`, the value of the Hopf link is `3 + ξ²`. -/
theorem hopfValue_twist_cyclic_two :
    hopfValue k (twist (cyclic (n := 2) ξ h₁ h₂)) = 3 + (ξ : k) ^ 2 := by
  rw [hopfValue_twist, Fintype.sum_equiv Multiplicative.toAdd
    (fun g => ∑ h : Multiplicative (ZMod 2), (((cyclic (n := 2) ξ h₁ h₂).1.2 g h *
      (cyclic (n := 2) ξ h₁ h₂).1.2 h g : kˣ) : k))
    (fun x : ZMod 2 => ∑ y : ZMod 2, ((ξ ^ (x.val * y.val) * ξ ^ (y.val * x.val) : kˣ) : k))
    (fun g => Fintype.sum_equiv Multiplicative.toAdd _ _ fun _ => rfl),
    Pointed.sum_zmod_two, Pointed.sum_zmod_two, Pointed.sum_zmod_two]
  simp only [ZMod.val_zero, ZMod.val_one, mul_zero, mul_one, pow_zero, pow_one, Units.val_one,
    Units.val_mul]
  ring

end CyclicTwo

end VecG

end TensorCat
