import Canon.Lemmas.TensorCat.TwistScalar
import Canon.Lemmas.TensorCat.VecG.GaussSum

/-!
# Central charges of graded vector spaces over the complex numbers

For an abelian 3-cocycle `ζ = (ω, c)` on a finite abelian group `G` with complex values, the
twist `c(g, g)` of `TensorCat.VecG ℂ ζ.toCocycle` gives every simple object the dimension `1`,
so it is positive (`TensorCat.VecG.isPositiveTwist_twist`), and the multiplicative central
charge is the normalised Gauss sum `(∑_g c(g, g)) / √|G|` of the quadratic function `c(g, g)`
(`TensorCat.VecG.centralCharge_twist`).  The values are computed

* for the toric code: Gauss sum `2`, dimension `4`, central charges `1` and `0`;
* for the three fermion category: Gauss sum `-2`, central charges `-1` and `4` modulo `8`;
* for the toric code with the ribbon structure `c(g, g) χ(g)` of the character
  `χ(a, b) = (-1)^(a + b)` (`TensorCat.VecG.toricParityChar`), which is not positive: Gauss sum
  `-2`, central charges `-1` and `4` modulo `8`.
-/

universe v

namespace TensorCat

namespace VecG

open CategoryTheory MonoidalCategory groupCohomology groupCohomology.mulAbelianCocycles₃

section Positive

variable {G : Type v} [CommGroup G] (ζ : mulAbelianCocycles₃ G ℂˣ)

/-- The twist `c(g, g)` of the graded vector spaces of a finite abelian group over `ℂ` is
positive: the category is pre-modular and every simple object has dimension `1`. -/
theorem isPositiveTwist_twist [Finite G] : IsPositiveTwist (RingHom.id ℂ) (twist ζ) := by
  refine ⟨isPremodular_twist ζ, fun a => ?_⟩
  obtain ⟨g, rfl⟩ := (simpleClassEquiv ℂ (toCocycle ζ)).surjective a
  exact ⟨1, one_pos, by rw [ribbonScalarDim_twist_out]; simp⟩

/-- The multiplicative central charge of the graded vector spaces of a finite abelian group
over `ℂ` with the twist `c(g, g)` is the normalised Gauss sum `(∑_g c(g, g)) / √|G|`. -/
theorem centralCharge_twist [Fintype G] :
    centralCharge (RingHom.id ℂ) (twist ζ) =
      (∑ g : G, ((ζ.1.2 g g : ℂˣ) : ℂ)) / (Real.sqrt (Fintype.card G) : ℝ) := by
  rw [centralCharge_id, gaussSum_twist, premodularDim_twist, Nat.card_eq_fintype_card,
    Complex.natCast_re]
  simp only [Units.val_one, zpow_one]

end Positive

/-- A sum over the group `ℤ/2 × ℤ/2`, written multiplicatively. -/
theorem sum_multiplicative_zmod_two_prod {M : Type*} [AddCommMonoid M]
    (f : Multiplicative (ZMod 2 × ZMod 2) → M) :
    ∑ g, f g = f (Multiplicative.ofAdd (0, 0)) + f (Multiplicative.ofAdd (0, 1)) +
      f (Multiplicative.ofAdd (1, 0)) + f (Multiplicative.ofAdd (1, 1)) := by
  rw [Fintype.sum_equiv Multiplicative.toAdd f (fun x => f (Multiplicative.ofAdd x))
    (fun _ => rfl), Pointed.sum_zmod_two_prod]

/-- The positive square root of the order `4` of the group `ℤ/2 × ℤ/2` is `2`. -/
theorem sqrt_card_zmod_two_prod :
    Real.sqrt (Fintype.card (Multiplicative (ZMod 2 × ZMod 2))) = 2 := by
  have h : (Fintype.card (Multiplicative (ZMod 2 × ZMod 2)) : ℝ) = 2 ^ 2 := by
    simp only [Fintype.card_multiplicative, Fintype.card_prod, ZMod.card]
    norm_num
  rw [h, Real.sqrt_sq (by norm_num)]

/-- The Gauss sum of the toric code is `1 + 1 + 1 - 1 = 2`. -/
theorem gaussSum_twist_toricCocycle : gaussSum ℂ (twist (toricCocycle ℂ)) 1 = 2 := by
  rw [gaussSum_twist, sum_multiplicative_zmod_two_prod]
  simp only [toricCocycle_braid_self, toAdd_ofAdd]
  norm_num

/-- The dimension of the toric code is `4`. -/
theorem premodularDim_twist_toricCocycle : premodularDim ℂ (twist (toricCocycle ℂ)) = 4 := by
  rw [premodularDim_twist, Nat.card_eq_fintype_card]
  simp only [Fintype.card_multiplicative, Fintype.card_prod, ZMod.card, Nat.cast_ofNat,
    Nat.reduceMul]

/-- The multiplicative central charge of the toric code is `2 / √4 = 1`. -/
theorem centralCharge_twist_toricCocycle :
    centralCharge (RingHom.id ℂ) (twist (toricCocycle ℂ)) = 1 := by
  rw [centralCharge_twist, sqrt_card_zmod_two_prod, sum_multiplicative_zmod_two_prod]
  simp only [toricCocycle_braid_self, toAdd_ofAdd]
  norm_num

/-- The additive central charge of the toric code is `0`. -/
theorem additiveCentralCharge_twist_toricCocycle :
    additiveCentralCharge (twist (toricCocycle ℂ)) = 0 := by
  rw [additiveCentralCharge_eq, centralCharge_twist_toricCocycle, chargeOfPhase_one]

/-- The multiplicative central charge of the three fermion category is `-2 / √4 = -1`. -/
theorem centralCharge_twist_threeFermionCocycle :
    centralCharge (RingHom.id ℂ) (twist (threeFermionCocycle ℂ)) = -1 := by
  have hne : ∀ x : ZMod 2 × ZMod 2, x ≠ 0 → Multiplicative.ofAdd x ≠ 1 := fun x hx h =>
    hx (Multiplicative.ofAdd.injective h)
  rw [centralCharge_twist, sqrt_card_zmod_two_prod, sum_multiplicative_zmod_two_prod]
  simp only [threeFermionCocycle_braid_self]
  rw [if_pos (show Multiplicative.ofAdd ((0, 0) : ZMod 2 × ZMod 2) = 1 from rfl),
    if_neg (hne (0, 1) (by decide)), if_neg (hne (1, 0) (by decide)),
    if_neg (hne (1, 1) (by decide))]
  norm_num

/-- The additive central charge of the three fermion category is `4` modulo `8`. -/
theorem additiveCentralCharge_twist_threeFermionCocycle :
    additiveCentralCharge (twist (threeFermionCocycle ℂ)) = ((4 : ℚ) : AddCircle (8 : ℚ)) := by
  rw [additiveCentralCharge_eq, centralCharge_twist_threeFermionCocycle, chargeOfPhase_neg_one]

section CharacterTwist

variable {k : Type v} [Field k] {G : Type v} [CommGroup G] (ζ : mulAbelianCocycles₃ G kˣ)
  (χ : G →* kˣ)

/-- The twist `c(g, g)` multiplied by a character `χ` with values of square `1` makes the
graded vector spaces of a finite abelian group a pre-modular category. -/
theorem isPremodular_twist_trans_charAut [Finite G] (hχ : ∀ g, χ g ^ 2 = 1) :
    IsPremodular k (twist ζ ≪≫ charAut (toCocycle ζ) χ) :=
  ⟨inferInstance, isRibbon_twist_trans_charAut ζ χ hχ⟩

/-- For the twist multiplied by a character `χ`, the twist of the chosen simple object of the
class of `g` is `c(g, g) χ(g)`. -/
theorem twistScalar_twist_trans_charAut_out (g : G) :
    twistScalar k (twist ζ ≪≫ charAut (toCocycle ζ) χ) (simpleClassEquiv k (toCocycle ζ) g).out =
      ζ.1.2 g g * χ g := by
  obtain ⟨e⟩ := nonempty_out_simpleClassEquiv_iso k (toCocycle ζ) g
  rw [twistScalar_eq_of_iso k _ e]
  exact endScalar_twist_trans_charAut_single ζ χ g

/-- For the twist multiplied by a character `χ`, the dimension of the chosen simple object of
the class of `g` is `χ(g)`. -/
theorem ribbonScalarDim_twist_trans_charAut_out (g : G) :
    ribbonScalarDim k (twist ζ ≪≫ charAut (toCocycle ζ) χ)
      (simpleClassEquiv k (toCocycle ζ) g).out = χ g :=
  endScalar_ribbonDim_twist_trans_charAut_out ζ χ g

/-- The Gauss sums of the graded vector spaces of a finite abelian group with the twist
`c(g, g) χ(g)`, for a character `χ` with values of square `1`, are the sums
`∑_g (c(g, g) χ(g))^{±1}`: the dimensions `χ(g)` enter by their squares. -/
theorem gaussSum_twist_trans_charAut [Fintype G] (hχ : ∀ g, χ g ^ 2 = 1) (ε : ℤˣ) :
    gaussSum k (twist ζ ≪≫ charAut (toCocycle ζ) χ) ε =
      ∑ g : G, ((ζ.1.2 g g * χ g : kˣ) : k) ^ (ε : ℤ) := by
  have h : ∀ g : G, ((χ g : kˣ) : k) ^ 2 = 1 := fun g => by
    rw [← Units.val_pow_eq_pow_val, hχ, Units.val_one]
  rw [(isPremodular_twist_trans_charAut ζ χ hχ).gaussSum_eq, gaussSumAux,
    ← finsum_comp_equiv (simpleClassEquiv k (toCocycle ζ)), finsum_eq_sum_of_fintype]
  simp only [twistScalar_twist_trans_charAut_out, ribbonScalarDim_twist_trans_charAut_out, h,
    mul_one, Units.val_mul]

/-- With the twist `c(g, g) χ(g)`, for a character `χ` with values of square `1`, the
dimension of the graded vector spaces of a finite abelian group is still the order of the
group. -/
theorem premodularDim_twist_trans_charAut [Finite G] (hχ : ∀ g, χ g ^ 2 = 1) :
    premodularDim k (twist ζ ≪≫ charAut (toCocycle ζ) χ) = (Nat.card G : k) := by
  have h : ∀ g : G, ((χ g : kˣ) : k) ^ 2 = 1 := fun g => by
    rw [← Units.val_pow_eq_pow_val, hχ, Units.val_one]
  rw [(isPremodular_twist_trans_charAut ζ χ hχ).premodularDim_eq, premodularDimAux,
    ← finsum_comp_equiv (simpleClassEquiv k (toCocycle ζ))]
  simp only [ribbonScalarDim_twist_trans_charAut_out, h]
  have := Fintype.ofFinite G
  rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card,
    nsmul_eq_mul, mul_one]

end CharacterTwist

section ToricParity

/-- The character `(a, b) ↦ (-1)^(a + b)` of the group `ℤ/2 × ℤ/2`, with complex values. -/
def toricParityChar : Multiplicative (ZMod 2 × ZMod 2) →* ℂˣ where
  toFun p := zsign ℂ (p.toAdd.1 + p.toAdd.2)
  map_one' := by
    change zsign ℂ (0 + 0) = 1
    rw [add_zero, zsign_zero]
  map_mul' p q := by
    change zsign ℂ ((p.toAdd.1 + q.toAdd.1) + (p.toAdd.2 + q.toAdd.2)) = _
    rw [← zsign_add]
    congr 1
    ring

/-- The values of the character `(a, b) ↦ (-1)^(a + b)`. -/
theorem toricParityChar_apply (p : Multiplicative (ZMod 2 × ZMod 2)) :
    toricParityChar p = zsign ℂ (p.toAdd.1 + p.toAdd.2) := rfl

/-- The character `(a, b) ↦ (-1)^(a + b)` has values of square `1`. -/
theorem toricParityChar_sq (p : Multiplicative (ZMod 2 × ZMod 2)) : toricParityChar p ^ 2 = 1 := by
  rw [toricParityChar_apply, sq, ← zsign_add]
  have h : ∀ x : ZMod 2, x + x = 0 := by decide
  rw [h, zsign_zero]

/-- The ribbon structure `c(g, g) χ(g)` of the toric code, for the character
`χ(a, b) = (-1)^(a + b)`: its twists are `1`, `-1`, `-1`, `-1`. -/
def toricParityTwist : 𝟭 (VecG ℂ (toCocycle (toricCocycle ℂ))) ≅
    𝟭 (VecG ℂ (toCocycle (toricCocycle ℂ))) :=
  twist (toricCocycle ℂ) ≪≫ charAut (toCocycle (toricCocycle ℂ)) toricParityChar

/-- The toric code with the ribbon structure `c(g, g) χ(g)` is pre-modular. -/
theorem isPremodular_toricParityTwist : IsPremodular ℂ toricParityTwist :=
  isPremodular_twist_trans_charAut _ _ toricParityChar_sq

/-- For the ribbon structure `c(g, g) χ(g)` of the toric code the simple object of degree
`(1, 0)` has dimension `-1`. -/
theorem ribbonScalarDim_toricParityTwist_single :
    ribbonScalarDim ℂ toricParityTwist
      (single ℂ (toCocycle (toricCocycle ℂ)) (Multiplicative.ofAdd (1, 0))) = -1 := by
  have h := endScalar_ribbonDim_twist_trans_charAut_single (toricCocycle ℂ) toricParityChar
    (Multiplicative.ofAdd (1, 0))
  rw [toricParityChar_apply] at h
  simp only [toAdd_ofAdd, add_zero, zsign_one, Units.val_neg, Units.val_one] at h
  exact h

/-- The multiplicative central charge of the toric code with the ribbon structure
`c(g, g) χ(g)` is `-2 / √4 = -1`. -/
theorem centralCharge_toricParityTwist : centralCharge (RingHom.id ℂ) toricParityTwist = -1 := by
  rw [centralCharge_id, toricParityTwist, gaussSum_twist_trans_charAut _ _ toricParityChar_sq,
    premodularDim_twist_trans_charAut _ _ toricParityChar_sq, Nat.card_eq_fintype_card,
    Complex.natCast_re, sqrt_card_zmod_two_prod, sum_multiplicative_zmod_two_prod]
  have h2 : (1 : ZMod 2) + 1 = 0 := by decide
  simp only [toricCocycle_braid_self, toricParityChar_apply, toAdd_ofAdd, add_zero, zero_add, h2,
    zsign_zero, zsign_one]
  norm_num

/-- The additive central charge of the toric code with the ribbon structure `c(g, g) χ(g)` is
`4` modulo `8`. -/
theorem additiveCentralCharge_toricParityTwist :
    additiveCentralCharge toricParityTwist = ((4 : ℚ) : AddCircle (8 : ℚ)) := by
  rw [additiveCentralCharge_eq, centralCharge_toricParityTwist, chargeOfPhase_neg_one]

end ToricParity

end VecG

/-- The class of `4` in `ℚ/8ℤ` is not `0`. -/
theorem four_ne_zero_addCircle : ((4 : ℚ) : AddCircle (8 : ℚ)) ≠ 0 := by
  intro h
  have h1 := congrArg chargePhase h
  rw [chargePhase_four, chargePhase_zero] at h1
  norm_num at h1

/-- Twice the class of `4` in `ℚ/8ℤ` is `0`. -/
theorem two_nsmul_four_addCircle : (2 : ℕ) • ((4 : ℚ) : AddCircle (8 : ℚ)) = 0 := by
  rw [← chargePhase_eq_one_iff, chargePhase_nsmul, chargePhase_four]
  norm_num

end TensorCat
