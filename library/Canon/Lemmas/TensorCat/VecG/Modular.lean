/-
The modular data of graded vector spaces with the braiding of an abelian 3-cocycle.
-/
import Canon.Lemmas.TensorCat.VecG.Ribbon
import Canon.TensorCat.Modular
import Canon.TensorCat.ModularRep
import Canon.Lemmas.TensorCat.ModularRep

/-!
# The modular data of `Vec_G^(ω,c)`

For an abelian 3-cocycle `ζ = (ω, c)` on a finite abelian group `G` with values in the units
of a field `k`, the braided category `TensorCat.VecG k ζ.toCocycle` with the twist
`TensorCat.VecG.twist ζ` is pre-modular.  Through the identification
`TensorCat.VecG.simpleClassEquiv` of the classes of simple objects with `G`:

* the twist of `g` is `c g g`, its dimension is `1`, and the dimension of the category is the
  order of `G`;
* the S-matrix has entries `c g h * c h g`;
* the category is modular exactly when no `g ≠ 1` has `c g h * c h g = 1` for all `h`
  (`TensorCat.VecG.isModular_twist_iff`).

Example: with the cyclic abelian 3-cocycle of `ξ` on the cyclic group of order `n`, whose twist
scalars are `ξ ^ (a * a)`, the category is modular exactly when `ξ ^ 2` has order `n`
(`TensorCat.VecG.isModular_twist_cyclic_iff`); for `n = 2` and `ξ` a square root of `-1` this is
the semion category, whose associator is not trivial.
-/

universe u v

open CategoryTheory MonoidalCategory

namespace TensorCat

namespace VecG

open groupCohomology groupCohomology.mulAbelianCocycles₃

variable {k : Type u} [Field k] {G : Type v} [CommGroup G] (ζ : mulAbelianCocycles₃ G kˣ)

/-- The twist scalar of the one-dimensional object `δ_g` is `c g g`. -/
theorem twistScalar_twist_single (g : G) :
    twistScalar k (twist ζ) (single k (toCocycle ζ) g) = ζ.1.2 g g :=
  endScalar_twist_single ζ g

/-- The twist scalar of the chosen simple object of the class of `g` is `c g g`. -/
theorem twistScalar_twist_out (g : G) :
    twistScalar k (twist ζ) (simpleClassEquiv k (toCocycle ζ) g).out =
      ζ.1.2 g g :=
  endScalar_twist_out ζ g

/-- The dimension of the one-dimensional object `δ_g` is `1`. -/
theorem ribbonScalarDim_twist_single (g : G) :
    ribbonScalarDim k (twist ζ) (single k (toCocycle ζ) g) = 1 :=
  endScalar_ribbonDim_twist_single ζ g

/-- The dimension of the chosen simple object of the class of `g` is `1`. -/
theorem ribbonScalarDim_twist_out (g : G) :
    ribbonScalarDim k (twist ζ) (simpleClassEquiv k (toCocycle ζ) g).out = 1 :=
  endScalar_ribbonDim_twist_out ζ g

/-- The entry of the S-matrix at the classes of `g` and `h` is `c g h * c h g`. -/
theorem sMatrix_twist (g h : G) :
    sMatrix k (twist ζ) (simpleClassEquiv k (toCocycle ζ) g)
      (simpleClassEquiv k (toCocycle ζ) h) = ζ.1.2 g h * ζ.1.2 h g :=
  endScalar_sPairing_twist_out ζ g h

/-- With the twist `c g g`, the category `Vec_G^(ω,c)` of a finite abelian group over a field
is pre-modular. -/
theorem isPremodular_twist [Finite G] : IsPremodular k (twist ζ) :=
  ⟨inferInstance, isRibbon_twist ζ⟩

/-- The dimension of the category `Vec_G^(ω,c)` of a finite abelian group is the order of the
group, as an element of `k`. -/
theorem premodularDim_twist [Finite G] : premodularDim k (twist ζ) = (Nat.card G : k) := by
  rw [premodularDim, if_pos (isPremodular_twist ζ), premodularDimAux,
    ← finsum_comp_equiv (simpleClassEquiv k (toCocycle ζ))]
  simp only [ribbonScalarDim_twist_out, one_pow]
  have := Fintype.ofFinite G
  rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card,
    nsmul_eq_mul, mul_one]

/-- The category `Vec_G^(ω,c)` of a finite abelian group over a field is modular exactly when
no element of the group other than `1` has trivial double braiding scalar `c g h * c h g` with
every element `h`. -/
theorem isModular_twist_iff [Finite G] :
    IsModular k (twist ζ) ↔ ∀ g, (∀ h, ζ.1.2 g h * ζ.1.2 h g = 1) → g = 1 := by
  rw [← nondegenerate_endScalar_sPairing_twist_iff]
  exact ⟨fun h => h.2.2, fun h => ⟨isPremodular_twist ζ, inferInstance, h⟩⟩

section Cyclic

variable {n : ℕ} [NeZero n] (ξ : kˣ) (h₁ : ξ ^ (2 * n) = 1) (h₂ : ξ ^ (n * n) = 1)

/-- Graded vector spaces of the cyclic group of order `n` with the cyclic abelian 3-cocycle of
`ξ`, whose twist scalars are `ξ ^ (a * a)`, are modular exactly when `ξ ^ 2` has order `n`. -/
theorem isModular_twist_cyclic_iff :
    IsModular k (twist (cyclic ξ h₁ h₂)) ↔ orderOf (ξ ^ 2) = n :=
  (isModular_twist_iff _).trans (cyclicBraid_radical_trivial_iff ξ h₁)

/-- The twist scalar of the class of `a` for the cyclic abelian 3-cocycle of `ξ` is
`ξ ^ (a * a)`. -/
theorem twistScalar_twist_cyclic (a : Multiplicative (ZMod n)) :
    twistScalar k (twist (cyclic ξ h₁ h₂))
      (simpleClassEquiv k (toCocycle (cyclic ξ h₁ h₂))
        a).out = ((ξ ^ (a.toAdd.val * a.toAdd.val) : kˣ) : k) :=
  twistScalar_twist_out _ a

/-- The diagonal matrix of the twist scalars for the cyclic abelian 3-cocycle of `ξ` has the
order of `ξ`. -/
theorem orderOf_diagonal_twistScalar_twist_cyclic
    [Fintype (SimpleClass (VecG k (toCocycle (cyclic ξ h₁ h₂))))]
    [DecidableEq (SimpleClass (VecG k (toCocycle (cyclic ξ h₁ h₂))))] :
    orderOf (Matrix.diagonal fun a : SimpleClass (VecG k (toCocycle (cyclic ξ h₁ h₂))) =>
      twistScalar k (twist (cyclic ξ h₁ h₂)) a.out) = orderOf ξ := by
  rw [orderOf_eq_orderOf_iff]
  intro m
  rw [Matrix.diagonal_pow, ← Matrix.diagonal_one, Matrix.diagonal_eq_diagonal_iff]
  constructor
  · intro h
    rcases Nat.lt_or_ge 1 n with h1n | h1n
    · have : Fact (1 < n) := ⟨h1n⟩
      have h1 := h (simpleClassEquiv k (toCocycle (cyclic ξ h₁ h₂)) (Multiplicative.ofAdd 1))
      rw [Pi.pow_apply, twistScalar_twist_cyclic, toAdd_ofAdd, ZMod.val_one, mul_one, pow_one,
        ← Units.val_pow_eq_pow_val] at h1
      exact Units.ext h1
    · have hn : n = 1 := le_antisymm h1n (Nat.pos_of_ne_zero (NeZero.ne n))
      subst hn
      have hξ : ξ = 1 := by simpa using h₂
      rw [hξ, one_pow]
  · intro h a
    obtain ⟨g, rfl⟩ := (simpleClassEquiv k (toCocycle (cyclic ξ h₁ h₂))).surjective a
    rw [Pi.pow_apply, twistScalar_twist_cyclic, ← Units.val_pow_eq_pow_val, ← pow_mul,
      mul_comm, pow_mul, h, one_pow, Units.val_one]

end Cyclic

end VecG

end TensorCat
