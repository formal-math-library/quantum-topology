/-
The braiding and the twist of the tilting comodules of quantum `SL_n`.
-/
import Canon.Lemmas.Comodule.RFormTrace
import Canon.Lemmas.QuantumMatrix.RFormKink
import Canon.Lemmas.VerlindeSL.JucysMurphy
import Canon.TensorCat.Ribbon
import Mathlib.CategoryTheory.Monoidal.Subcategory

/-!
# The braided category of tilting comodules

For `c ^ n * q = 1` the r-form of `O_q(SL_n)` braids the tilting comodules
(`VerlindeSL.tiltingBraided`), extending the braiding with the vector comodule
(`VerlindeSL.braidMap_vectorComodule`). The kink of the pivot is invertible on them and gives a
twist (`VerlindeSL.tiltingTwist`, `VerlindeSL.isTwist_tiltingTwist`), equal to `c * q ^ n` on the
vector comodule.
-/

open scoped TensorProduct

open CategoryTheory CategoryTheory.Limits MonoidalCategory QuantumGroup FDComod

namespace VerlindeSL

variable {q : ℂˣ} {n : ℕ} {c : ℂ} (hc : c ^ n * (q : ℂ) = 1)

/-- The braiding of the r-form with the vector comodule is the braiding `braidLin`. -/
theorem braidMap_vectorComodule (X : FDComod ℂ (OqSL ℂ q n).1) :
    (OqSL.rForm hc).braidMap X (OqSL.vectorComodule q n) = braidLin hc X := by
  refine TensorProduct.ext (LinearMap.ext fun x => (Pi.basisFun ℂ (Fin n)).ext fun j => ?_)
  simp only [TensorProduct.mk_apply, LinearMap.compr₂ₛₗ_apply,
    Pi.basisFun_apply]
  rw [braidLin_tmul_single, RForm.braidMap_tmul]
  erw [OqSL.vectorCoact_single]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine (LinearMap.lTensor_tmul _ _ _ _).trans ?_
  rw [LinearMap.flip_apply, LinearMap.comp_apply, actLin_apply, OqSL.rForm_form_x]

/-- The coefficients of the vector comodule in the standard basis are the generators. -/
theorem coeff_vectorComodule (i j : Fin n) :
    coeff (OqSL.vectorComodule q n) (Pi.basisFun ℂ (Fin n)) i j = OqSL.x i j := by
  rw [coeff, Pi.basisFun_apply]
  erw [OqSL.vectorCoact_single]
  rw [map_sum, Finset.sum_eq_single i]
  · rw [← Pi.basisFun_apply, coordTensor_basis_tmul, if_pos rfl]
  · intro u _ hu
    rw [← Pi.basisFun_apply, coordTensor_basis_tmul, if_neg (Ne.symm hu)]
  · exact fun h => absurd (Finset.mem_univ i) h

/-- A linear form acts on a matrix comodule with scalar values as that scalar. -/
theorem act_eq_smul_id {k A : Type*} [Field k] [Semiring A] [Bialgebra k A] {d : ℕ}
    (X : FDComod k A) (b : Module.Basis (Fin d) k X) (φ : A →ₗ[k] k) (a : k)
    (h : ∀ i j, φ (coeff X b i j) = if i = j then a else 0) : act φ X = a • LinearMap.id := by
  refine b.ext fun j => ?_
  rw [act_basis φ X b]
  simp only [h, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    LinearMap.smul_apply, LinearMap.id_apply]

/-- The kink of the pivot on a comodule. -/
noncomputable def kink (X : FDComod ℂ (OqSL ℂ q n).1) : X ⟶ X :=
  (OqSL.rForm hc).kinkHom (pivot q n) antipode_antipode_hitL_pivot X

theorem toLinearMap_kink (X : FDComod ℂ (OqSL ℂ q n).1) :
    FDComod.Hom.toLinearMap (kink hc X) =
      act ((OqSL.rForm hc).kinkForm (pivot q n)) X := rfl

theorem kink_naturality {X Y : FDComod ℂ (OqSL ℂ q n).1} (f : X ⟶ Y) :
    f ≫ kink hc Y = kink hc X ≫ f :=
  (OqSL.rForm hc).kinkHom_naturality _ _ f

/-- The kink of the vector comodule is `c * q ^ n`. -/
theorem act_kink_vectorComodule :
    act ((OqSL.rForm hc).kinkForm (pivot q n)) (OqSL.vectorComodule q n) =
      (c * (q : ℂ) ^ n) • LinearMap.id :=
  act_eq_smul_id (OqSL.vectorComodule q n) (Pi.basisFun ℂ (Fin n)) _ _ fun i j => by
    rw [coeff_vectorComodule, kinkForm_x]

/-- The kink is bijective on every comodule: with the Drinfeld form it gives the pivot. -/
theorem bijective_kink (X : FDComod ℂ (OqSL ℂ q n).1) :
    Function.Bijective (FDComod.Hom.toLinearMap (kink hc X)) := by
  let b := Module.finBasis ℂ X
  let U : X →ₗ[ℂ] X := b.constr ℂ fun j =>
    ∑ a, (OqSL.rForm hc).drinfeldMatrix (coeff X b) a j • b a
  have h : U ∘ₗ act ((OqSL.rForm hc).kinkForm (pivot q n)) X = pivotMap X := by
    refine b.ext fun l => ?_
    have hp : pivotMap X (b l) = ∑ a, pivot q n (coeff X b a l) • b a :=
      act_basis (pivot q n).toLinearMap X b l
    rw [LinearMap.comp_apply, act_basis _ X b, map_sum, hp]
    simp only [map_smul, U, b.constr_basis, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_smul, ← (OqSL.rForm hc).sum_drinfeld_mul_kinkForm (pivot q n)
      antipode_antipode_hitL_pivot (isComatrix_coeff X b) a l]
    simp only [mul_comm]
  have hinj : Function.Injective (act ((OqSL.rForm hc).kinkForm (pivot q n)) X) :=
    Function.Injective.of_comp (f := U) (by
      rw [← LinearMap.coe_comp, h]
      exact (pivotMap_bijective X).1)
  exact ⟨hinj, LinearMap.surjective_of_injective hinj⟩

/-- The braiding of the tilting comodules of `O_q(SL_n)` for the scalar `c`. -/
@[instance_reducible]
noncomputable def tiltingBraided : BraidedCategory (tilting q n).FullSubcategory :=
  let _ := (OqSL.rForm hc).braidedCategory
  ObjectProperty.fullBraidedSubcategory _

/-- The twist of the tilting comodules: the kink of the pivot. -/
noncomputable def tiltingTwist :
    𝟭 (tilting q n).FullSubcategory ≅ 𝟭 (tilting q n).FullSubcategory :=
  NatIso.ofComponents
    (fun X => (tilting q n).isoMk (FDComod.isoOfLinearEquiv
      (LinearEquiv.ofBijective _ (bijective_kink hc X.obj))
      (FDComod.Hom.comm (kink hc X.obj))))
    (fun f => ObjectProperty.hom_ext _ (kink_naturality hc f.hom))

/-- The twist of the tilting comodules satisfies the balancing axiom. -/
theorem isTwist_tiltingTwist :
    @TensorCat.IsTwist _ _ _ (tiltingBraided hc) (tiltingTwist hc) := by
  let _ := tiltingBraided hc
  intro X Y
  have h : (tiltingTwist hc).hom.app (X ⊗ Y) =
      ((tiltingTwist hc).hom.app X ⊗ₘ (tiltingTwist hc).hom.app Y) ≫
        (β_ X Y).hom ≫ (β_ Y X).hom :=
    ObjectProperty.hom_ext _ (FDComod.hom_ext
      ((OqSL.rForm hc).act_kinkForm_tensor _ antipode_antipode_hitL_pivot X.obj Y.obj))
  rw [h]
  simp only [Functor.id_obj]
  rw [BraidedCategory.braiding_naturality_assoc, BraidedCategory.braiding_naturality]

/-- The twist of the vector comodule is the scalar `c * q ^ n`. -/
theorem tiltingTwist_app_vector :
    (tiltingTwist hc).hom.app ⟨OqSL.vectorComodule q n, tilting_vectorComodule q n⟩ =
      (c * (q : ℂ) ^ n) • 𝟙 (⟨OqSL.vectorComodule q n, tilting_vectorComodule q n⟩ :
        (tilting q n).FullSubcategory) :=
  ObjectProperty.hom_ext _ (FDComod.hom_ext (act_kink_vectorComodule hc))

end VerlindeSL
