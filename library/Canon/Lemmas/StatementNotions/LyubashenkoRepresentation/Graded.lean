import Canon.Lemmas.TensorCat.VecG.ModularIntegral
import Canon.TensorCat.CoendSTransform

/-!
# The operators of the coend for a pointed modular category

For graded vector spaces of a finite abelian group whose associator is trivial, the coend has the
basis `e_g`; the counit, the monodromies and the quantum Fourier transform are given by the pairing
of the group.

## Main definitions

* `StatementNotions.rightMonodromyIso`: the right monodromy with an object.

## Main results

* `StatementNotions.mat_sTransformMinus`: the entries of the quantum Fourier transform.
* `StatementNotions.tailTwist_eq_whiskerRight`: objects of trivial degree have no monodromy.
-/

noncomputable section

open CategoryTheory MonoidalCategory groupCohomology
open groupCohomology.mulAbelianCocycles₃ (toCocycle)

namespace StatementNotions

open TensorCat TensorCat.VecG

variable {k : Type} [Field k] {G : Type} [CommGroup G] [Fintype G] [DecidableEq G]
  {ζ : mulAbelianCocycles₃ G kˣ}

variable (ζ) in
/-- The right monodromy of the coend with an object: it multiplies `e_g ⊗ x` by the pairing of `g`
with the degree of `x`. -/
def rightMonodromyIso (X : VecG k (toCocycle ζ)) :
    coendObj k (toCocycle ζ) ⊗ X ≅ coendObj k (toCocycle ζ) ⊗ X :=
  monoIso (Equiv.refl (G × X.ι)) (Obj.DegPreserving.refl _) fun p => pairingScalar ζ p.1 (X.deg p.2)

variable (h1 : ∀ a b c, (toCocycle ζ).1 a b c = 1)
include h1

/-- The counit of the coend. -/
theorem isCoendCounit_coendCounit :
    IsCoendCounit (𝟭 _) (coendObj k (toCocycle ζ)) coendι (coendCounit k ζ) :=
  ⟨isDualCoend_coendObj, fun L => by simpa using coendι_comp_coendCounit ζ h1 L⟩

/-- The monodromy of the coend with itself. -/
theorem isCoendMonodromy_coendMonodromyIso :
    IsCoendMonodromy (𝟭 _) (coendObj k (toCocycle ζ)) coendι (coendMonodromyIso ζ).hom :=
  ⟨isDualCoend_coendObj, fun _ a b h => coendι_tensorHom_jointly_epi ζ a b h, fun L M =>
    (tensorHom_coendι_comp_coendMonodromyIso ζ h1 L M).trans (by simp [onTensor]; rfl)⟩

/-- The right monodromy of the coend. -/
theorem isRightMonodromy_rightMonodromyIso (X : VecG k (toCocycle ζ)) :
    IsRightMonodromy (𝟭 _) (coendObj k (toCocycle ζ)) coendι X (rightMonodromyIso ζ X).hom :=
  ⟨isDualCoend_coendObj, fun L =>
    (whiskerRight_coendι_comp_coendRightMonodromy ζ h1 L X).trans (by simp [onTensor]; rfl)⟩

/-- The counit on the first factor after the monodromy. -/
private theorem mat_monodromy_counit (p : G × G) (h : G) :
    mat ((coendMonodromyIso ζ).hom ≫ coendCounit k ζ ▷ coendObj k (toCocycle ζ) ≫
      (λ_ (coendObj k (toCocycle ζ))).hom) p h =
        if p.2 = h then (pairingScalar ζ p.1 p.2 : k) else 0 := by
  rw [coendMonodromyIso, monoIso_hom, mat_mono_comp, mat_comp_leftUnitor_hom, h1, inv_one,
    Units.val_one, mul_one, mat_whiskerRight]
  exact (mul_ite _ _ _ _).trans (if_congr Iff.rfl (mul_one _) (mul_zero _))

/-- **The quantum Fourier transform** of the integral `c ∑ e_g` is `c` times the pairing. -/
theorem mat_sTransformMinus (c : k) (g h : G) :
    mat (sTransformMinus (𝟭 _) (isCoendCounit_coendCounit h1)
      (isCoendMonodromy_coendMonodromyIso h1) (coendUniform ζ c)) g h =
        c * (pairingScalar ζ g h : k) := by
  have hΛ : ∀ q : G × G, mat (coendObj k (toCocycle ζ) ◁ coendUniform ζ c) (g, PUnit.unit) q =
      if g = q.1 then c else 0 := fun q => mat_whiskerLeft _ _ _ _
  rw [sTransformMinus, mat_rightUnitor_inv_comp, h1, inv_one, Units.val_one, one_mul,
    mat_comp_apply]
  refine (Finset.sum_congr rfl fun q _ => congrArg₂ (· * ·) (hΛ q)
    (mat_monodromy_counit h1 q h)).trans ?_
  refine (Fintype.sum_prod_type _).trans ?_
  simp [ite_mul]

/-- The twist and the right monodromy of an object of trivial degree are trivial. -/
theorem tailTwist_eq_whiskerRight {X : VecG k (toCocycle ζ)} (hX : ∀ x, X.deg x = 1)
    (T : coendObj k (toCocycle ζ) ≅ coendObj k (toCocycle ζ)) :
    (T ⊗ᵢ (twist ζ).app X) ≪≫ rightMonodromyIso ζ X = T ▷ᵢ X := by
  have hR : (rightMonodromyIso ζ X).hom = 𝟙 _ := hom_ext fun p q => by
    refine if_congr Iff.rfl ?_ rfl
    change (pairingScalar ζ p.1 (X.deg p.2) : k) = 1
    rw [hX, pairingScalar_eq_of_assoc ζ h1, ζ.2.pairing_one_right, Units.val_one]
  have hθ : (twist ζ).hom.app X = 𝟙 _ := hom_ext fun x y => by
    refine if_congr Iff.rfl ?_ rfl
    change (ζ.1.2 (X.deg x) (X.deg x) : k) = 1
    rw [hX, ζ.2.quad_one, Units.val_one]
  ext1
  rw [Iso.trans_hom, hR, tensorIso_hom, Iso.app_hom, hθ]
  exact (Category.comp_id _).trans (tensorHom_id _ _)

end StatementNotions

end
