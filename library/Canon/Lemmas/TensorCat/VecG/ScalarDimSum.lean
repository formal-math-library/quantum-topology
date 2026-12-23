/-
Sums over the classes of simple objects of graded vector spaces of functions of their
dimensions.
-/
import Canon.Lemmas.TensorCat.PivotalDim
import Canon.Lemmas.TensorCat.VecG.CenterLift
import Canon.Lemmas.TensorCat.VecG.CharacterPivotal
import Canon.Lemmas.TensorCat.VecG.Simples

/-!
# Sums of functions of the dimensions of the simple objects of `Vec_G^ω`

The classes of simple objects of `TensorCat.VecG k ω` are the classes of the one-dimensional
objects `δ_g`, one for each `g : G`.  For the canonical pivotal structure every `δ_g` has
dimension `1`, and for the structure twisted by a character `χ` it has dimension `(χ g)⁻¹`.
So a sum over the classes of a function `f` of the dimension of the chosen representative is a
sum over the group:

* `TensorCat.VecG.finsum_comp_scalarDim_out`: `∑ f(d_a) = ∑_{g : G} f(1)`;
* `TensorCat.VecG.finsum_comp_characterPivotal_scalarDim_out`:
  `∑ f(d_a) = ∑_{g : G} f((χ g)⁻¹)`.
-/

universe u v

open CategoryTheory MonoidalCategory

namespace TensorCat

namespace VecG

variable {k : Type u} [Field k] {G : Type v} [Group G] {ω : groupCohomology.mulCocycles₃ G kˣ}

/-- For the pivotal structure twisted by a character `χ`, the scalar dimension of the
one-dimensional object `δ_g` is `(χ g)⁻¹`. -/
theorem characterPivotal_scalarDim_single (χ : G →* kˣ) (g : G) :
    @PivotalCategoryB.scalarDim _ _ _ _ k _ _ _ (characterPivotal χ) (single k ω g) =
      (((χ g)⁻¹ : kˣ) : k) := by
  change endScalar k (@PivotalCategoryB.leftTrace _ _ _ _ (characterPivotal χ) _
    (𝟙 (single k ω g))) = _
  rw [characterPivotal_leftTrace_id_single]
  exact endScalar_smul_id k (id_unit_ne_zero ω) _

/-- For the pivotal structure twisted by a character `χ`, the scalar dimension of the chosen
simple object of the class of `δ_g` is `(χ g)⁻¹`. -/
theorem characterPivotal_scalarDim_out (χ : G →* kˣ) (g : G) :
    @PivotalCategoryB.scalarDim _ _ _ _ k _ _ _ (characterPivotal χ)
        (simpleClassEquiv k ω g).out = (((χ g)⁻¹ : kˣ) : k) := by
  obtain ⟨e⟩ := nonempty_out_simpleClassEquiv_iso k ω g
  let _ := characterPivotal (ω := ω) χ
  rw [PivotalCategoryB.scalarDim_eq_of_iso k e]
  exact characterPivotal_scalarDim_single χ g

/-- For the pivotal structure twisted by a character `χ`, the sum over the classes of simple
objects of a function of the dimension of the chosen representative is the sum over the group
of its values at the scalars `(χ g)⁻¹`. -/
theorem finsum_comp_characterPivotal_scalarDim_out (χ : G →* kˣ) (f : k → k) :
    ∑ᶠ a : SimpleClass (VecG k ω),
        f (@PivotalCategoryB.scalarDim _ _ _ _ k _ _ _ (characterPivotal χ) a.out) =
      ∑ᶠ g : G, f (((χ g)⁻¹ : kˣ) : k) := by
  rw [← finsum_comp_equiv (simpleClassEquiv k ω)]
  exact finsum_congr fun g => by rw [characterPivotal_scalarDim_out]

/-- The scalar dimension of the chosen simple object of the class of `δ_g` is `1`. -/
theorem scalarDim_out (g : G) :
    PivotalCategoryB.scalarDim k (simpleClassEquiv k ω g).out = 1 := by
  obtain ⟨e⟩ := nonempty_out_simpleClassEquiv_iso k ω g
  rw [PivotalCategoryB.scalarDim_eq_of_iso k e, scalarDim_eq,
    show Fintype.card (single k ω g).ι = 1 from Fintype.card_unique, Nat.cast_one]

/-- The sum over the classes of simple objects of a function of the dimension of the chosen
representative is the sum over the group of its value at `1`. -/
theorem finsum_comp_scalarDim_out (f : k → k) :
    ∑ᶠ a : SimpleClass (VecG k ω), f (PivotalCategoryB.scalarDim k a.out) =
      ∑ᶠ _ : G, f 1 := by
  rw [← finsum_comp_equiv (simpleClassEquiv k ω)]
  exact finsum_congr fun g => by rw [scalarDim_out]

/-- The sum over the classes of simple objects of a function of the dimension of the chosen
representative, for a finite group: the order of the group times the value at `1`. -/
theorem finsum_comp_scalarDim_out_eq_card [Finite G] (f : k → k) :
    ∑ᶠ a : SimpleClass (VecG k ω), f (PivotalCategoryB.scalarDim k a.out) =
      (Nat.card G : k) * f 1 := by
  have := Fintype.ofFinite G
  rw [finsum_comp_scalarDim_out, finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Nat.card_eq_fintype_card]

/-- The sign character of the group with two elements takes its values among the square roots
of `1`. -/
theorem toricSignChar_mul_self (k : Type u) [Field k] (g : Multiplicative (ZMod 2)) :
    toricSignChar k g * toricSignChar k g = 1 := by
  rw [toricSignChar_apply]
  split_ifs <;> simp

/-- The sum over the group with two elements of a function of the inverses of the values of
the sign character. -/
theorem finsum_comp_inv_toricSignChar (k : Type u) [Field k] (f : k → k) :
    ∑ᶠ g : Multiplicative (ZMod 2), f ((((toricSignChar k) g)⁻¹ : kˣ) : k) =
      f 1 + f (-1) := by
  rw [finsum_eq_sum_of_fintype]
  have h : (Finset.univ : Finset (Multiplicative (ZMod 2))) = {1, zmodTwoGen} := by
    decide
  rw [h, Finset.sum_pair zmodTwoGen_ne_one.symm, toricSignChar_apply,
    toricSignChar_apply, if_pos rfl, if_neg zmodTwoGen_ne_one]
  simp

end VecG

end TensorCat
