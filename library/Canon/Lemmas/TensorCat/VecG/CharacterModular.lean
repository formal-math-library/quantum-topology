/-
The modular data of graded vector spaces with the twist of an abelian 3-cocycle multiplied by a
character.
-/
import Canon.Lemmas.TensorCat.VecG.Modular

/-!
# The modular data of `Vec_G^(ω,c)` with a twist multiplied by a character

For an abelian 3-cocycle `ζ = (ω, c)` on a finite abelian group `G` and a character `χ` of `G`
with values of square `1`, the twist `c g g * χ g` is again a ribbon structure on
`TensorCat.VecG k ζ.toCocycle`.  Through the identification `TensorCat.VecG.simpleClassEquiv`
of the classes of simple objects with `G`:

* the twist of `g` is `c g g * χ g` and its dimension is `χ g`;
* the S-matrix has entries `c g h * c h g * (χ g * χ h)`: it is the S-matrix of the twist
  `c g g` multiplied on both sides by the diagonal matrix of the values of `χ`;
* the category is modular for the one twist exactly when it is for the other
  (`TensorCat.VecG.isModular_twist_trans_charAut_iff`).

So one braided category may carry several modular structures, with different Gauss sums.
-/

universe u v

open CategoryTheory MonoidalCategory

namespace TensorCat

namespace VecG

open groupCohomology groupCohomology.mulAbelianCocycles₃

variable {k : Type u} [Field k] {G : Type v} [CommGroup G] (ζ : mulAbelianCocycles₃ G kˣ)
  (χ : G →* kˣ)

/-- For the twist multiplied by a character `χ`, the twist scalar of the chosen simple object
of the class of `g` is `c g g * χ g`. -/
theorem twistScalar_twist_trans_charAut_out (g : G) :
    twistScalar k (twist ζ ≪≫ charAut (toCocycle ζ) χ)
      (simpleClassEquiv k (toCocycle ζ) g).out = ζ.1.2 g g * χ g := by
  obtain ⟨e⟩ := nonempty_out_simpleClassEquiv_iso k (toCocycle ζ) g
  rw [twistScalar, endScalar_app_eq_of_iso k (twist ζ ≪≫ charAut (toCocycle ζ) χ).hom e,
    endScalar_twist_trans_charAut_single]

/-- For the twist multiplied by a character `χ`, the dimension of the chosen simple object of
the class of `g` is `χ g`. -/
theorem ribbonScalarDim_twist_trans_charAut_out (g : G) :
    ribbonScalarDim k (twist ζ ≪≫ charAut (toCocycle ζ) χ)
      (simpleClassEquiv k (toCocycle ζ) g).out = χ g :=
  endScalar_ribbonDim_twist_trans_charAut_out ζ χ g

/-- For the twist multiplied by a character `χ`, the trace of the double braiding of two
objects is the sum of the scalars `c g h * c h g * (χ g * χ h)` over the pairs of basis
vectors, of degrees `g` and `h`. -/
theorem sPairing_twist_trans_charAut (X Y : VecG k (toCocycle ζ)) :
    sPairing (twist ζ ≪≫ charAut (toCocycle ζ) χ) X Y =
      (∑ i : X.ι, ∑ j : Y.ι,
        (ζ.1.2 (X.deg i) (Y.deg j) : k) * (ζ.1.2 (Y.deg j) (X.deg i) : k) *
          ((χ (X.deg i) : k) * (χ (Y.deg j) : k))) •
        𝟙 (𝟙_ (VecG k (toCocycle ζ))) := by
  rw [sPairing, ribbonTrace_twist_trans_charAut, double_braiding_eq]
  congr 1
  change ∑ p : X.ι × Y.ι, _ = _
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h2 : ((χ ((X ⊗ Y).deg (i, j)) : kˣ) : k) = (χ (X.deg i) : k) * (χ (Y.deg j) : k) := by
    change ((χ (X.deg i * Y.deg j) : kˣ) : k) = _
    rw [map_mul, Units.val_mul]
  rw [h2]
  exact congrArg (· * _) (if_pos rfl)

/-- For the twist multiplied by a character `χ`, the trace of the double braiding of `δ_g` and
`δ_h` is `c g h * c h g * (χ g * χ h)`. -/
theorem sPairing_twist_trans_charAut_single (g h : G) :
    sPairing (twist ζ ≪≫ charAut (toCocycle ζ) χ) (single k (toCocycle ζ) g)
        (single k (toCocycle ζ) h) =
      ((ζ.1.2 g h * ζ.1.2 h g * (χ g * χ h) : kˣ) : k) •
        𝟙 (𝟙_ (VecG k (toCocycle ζ))) := by
  rw [sPairing_twist_trans_charAut]
  congr 1
  change ∑ _i : PUnit, ∑ _j : PUnit,
    (ζ.1.2 g h : k) * (ζ.1.2 h g : k) * ((χ g : k) * (χ h : k)) = _
  simp

/-- For the twist multiplied by a character `χ`, the trace of the double braiding of the
chosen simple objects of the classes of `g` and `h` is the scalar
`c g h * c h g * (χ g * χ h)`. -/
theorem endScalar_sPairing_twist_trans_charAut_out (g h : G) :
    endScalar k (sPairing (twist ζ ≪≫ charAut (toCocycle ζ) χ)
      (simpleClassEquiv k (toCocycle ζ) g).out (simpleClassEquiv k (toCocycle ζ) h).out) =
      ζ.1.2 g h * ζ.1.2 h g * (χ g * χ h) := by
  obtain ⟨e⟩ := nonempty_out_simpleClassEquiv_iso k (toCocycle ζ) g
  obtain ⟨e'⟩ := nonempty_out_simpleClassEquiv_iso k (toCocycle ζ) h
  rw [sPairing_congr _ e e', sPairing_twist_trans_charAut_single]
  exact endScalar_smul_id k (id_unit_ne_zero _) _

/-- The matrix of the traces of the double braidings for the twist multiplied by a character
is non-degenerate exactly when the matrix for the twist `c g g` is: the one is the other
multiplied on both sides by the invertible diagonal matrix of the values of the character. -/
theorem nondegenerate_endScalar_sPairing_twist_trans_charAut_iff [Finite G] :
    (Matrix.of fun a b : SimpleClass (VecG k (toCocycle ζ)) =>
      endScalar k (sPairing (twist ζ ≪≫ charAut (toCocycle ζ) χ) a.out b.out)).Nondegenerate ↔
      ∀ g, (∀ h, ζ.1.2 g h * ζ.1.2 h g = 1) → g = 1 := by
  classical
  have := Fintype.ofFinite G
  have : Fintype (SimpleClass (VecG k (toCocycle ζ))) :=
    Fintype.ofEquiv G (simpleClassEquiv k (toCocycle ζ))
  rw [← nondegenerate_endScalar_sPairing_twist_iff, Matrix.nondegenerate_iff_det_ne_zero,
    Matrix.nondegenerate_iff_det_ne_zero]
  have hS : (Matrix.of fun a b : SimpleClass (VecG k (toCocycle ζ)) =>
      endScalar k (sPairing (twist ζ ≪≫ charAut (toCocycle ζ) χ) a.out b.out)) =
      Matrix.diagonal (fun a => (χ ((simpleClassEquiv k (toCocycle ζ)).symm a) : k)) *
        (Matrix.of fun a b : SimpleClass (VecG k (toCocycle ζ)) =>
          endScalar k (sPairing (twist ζ) a.out b.out)) *
        Matrix.diagonal (fun a => (χ ((simpleClassEquiv k (toCocycle ζ)).symm a) : k)) := by
    ext a b
    obtain ⟨g, rfl⟩ := (simpleClassEquiv k (toCocycle ζ)).surjective a
    obtain ⟨h, rfl⟩ := (simpleClassEquiv k (toCocycle ζ)).surjective b
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply, Matrix.of_apply,
      endScalar_sPairing_twist_trans_charAut_out, endScalar_sPairing_twist_out,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    ring
  have hd : ∏ a : SimpleClass (VecG k (toCocycle ζ)),
      (χ ((simpleClassEquiv k (toCocycle ζ)).symm a) : k) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun a _ => Units.ne_zero _
  rw [hS, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
  exact ⟨fun h h0 => h (by rw [h0, mul_zero, zero_mul]), fun h => mul_ne_zero (mul_ne_zero hd h) hd⟩

/-- With the twist `c g g * χ g`, for a character `χ` with values of square `1`, the category
`Vec_G^(ω,c)` of a finite abelian group is pre-modular. -/
theorem isPremodular_twist_trans_charAut [Finite G] (hχ : ∀ g, χ g ^ 2 = 1) :
    IsPremodular k (twist ζ ≪≫ charAut (toCocycle ζ) χ) :=
  ⟨inferInstance, isRibbon_twist_trans_charAut ζ χ hχ⟩

/-- With the twist `c g g * χ g`, for a character `χ` with values of square `1`, the category
`Vec_G^(ω,c)` of a finite abelian group is modular exactly when it is with the twist `c g g`:
when no element of the group other than `1` has trivial double braiding scalar with every
element. -/
theorem isModular_twist_trans_charAut_iff [Finite G] (hχ : ∀ g, χ g ^ 2 = 1) :
    IsModular k (twist ζ ≪≫ charAut (toCocycle ζ) χ) ↔
      ∀ g, (∀ h, ζ.1.2 g h * ζ.1.2 h g = 1) → g = 1 := by
  rw [← nondegenerate_endScalar_sPairing_twist_trans_charAut_iff ζ χ]
  exact ⟨fun h => h.2.2, fun h => ⟨isPremodular_twist_trans_charAut ζ χ hχ, inferInstance, h⟩⟩

/-- A sum over the classes of simple objects of `Vec_G^(ω,c)` with the twist `c g g * χ g` of
a function `F` of the twist and the dimension is the sum of `F (c g g * χ g) (χ g)` over the
group. -/
theorem finsum_simpleClass_twist_trans_charAut [Fintype G] {M : Type*} [AddCommMonoid M]
    (F : k → k → M) :
    ∑ᶠ a : SimpleClass (VecG k (toCocycle ζ)),
        F (twistScalar k (twist ζ ≪≫ charAut (toCocycle ζ) χ) a.out)
          (ribbonScalarDim k (twist ζ ≪≫ charAut (toCocycle ζ) χ) a.out) =
      ∑ g : G, F ((ζ.1.2 g g : k) * (χ g : k)) (χ g : k) := by
  rw [← finsum_comp_equiv (simpleClassEquiv k (toCocycle ζ)), finsum_eq_sum_of_fintype]
  simp only [twistScalar_twist_trans_charAut_out, ribbonScalarDim_twist_trans_charAut_out]

end VecG

end TensorCat
