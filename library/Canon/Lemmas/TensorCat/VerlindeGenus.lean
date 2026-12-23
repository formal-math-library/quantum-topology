import Canon.BraidRep.Basic
import Canon.Lemmas.Semisimple.GenusCount
import Canon.Lemmas.TensorCat.FusionRules
import Canon.Lemmas.TensorCat.FusionSystem
import Canon.Lemmas.TensorCat.Premodular
import Canon.Lemmas.TensorCat.SMatrixSymmetry

/-!
# The unit multiplicity in the tensor powers of `⨁ V ⊗ V*` in a modular category

Let `C` be a modular category over an algebraically closed field `k`, with twist `θ`, and let
`H = ⨁ V ⊗ V*`, the sum over the representatives `V` of the isomorphism classes of simple
objects. For `D ^ 2 = ∑ d(V) ^ 2`, the dimension of the space of morphisms from the unit object
to the `g`-th tensor power of `H` is `∑ (D / d(V)) ^ (2 g - 2)` in `k`
(`TensorCat.IsModular.natCast_finrank_unit_hom_tensorPow`).

The proof puts together the count of `Canon.Lemmas.Semisimple.GenusCount`, which rests on
hypotheses on the fusion multiplicities, the S-matrix and the dimensions alone, with the
properties of these on the classes of simple objects: the fusion rules of
`Canon.Lemmas.TensorCat.FusionRules`, the character property of the rows of the S-matrix
(`TensorCat.sMatrix_mul_sMatrix`), its symmetry and its behaviour under duality.
-/

open CategoryTheory CategoryTheory.Limits Module MonoidalCategory

universe w v u

namespace TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [IsFusion k C]
  [Fintype (SimpleClass C)]

/-- **The genus `g` count in a modular category.** Let `θ` be a modular structure on a braided
fusion category over an algebraically closed field `k`, let `H = ⨁ V ⊗ V*`, the sum over the
representatives of the classes of simple objects, and let `D ^ 2` be the sum of the squares of
the dimensions of the simple objects. Then the dimension of the space of morphisms from the
unit object to the `g`-th tensor power of `H` is `∑ (D / d(V)) ^ (2 g - 2)` in `k`. -/
theorem IsModular.natCast_finrank_unit_hom_tensorPow {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsModular k θ)
    [HasBiproduct fun a : SimpleClass C => a.out ⊗ (a.outᘁ : C)] {D : k}
    (hD : D ^ 2 = premodularDim k θ) (g : ℕ) :
    (finrank k
      (𝟙_ C ⟶ BraidRep.tensorPow (⨁ fun a : SimpleClass C => a.out ⊗ (a.outᘁ : C)) g) : k) =
        ∑ a : SimpleClass C, (D / ribbonScalarDim k θ a.out) ^ (2 * (g : ℤ) - 2) := by
  classical
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  let _ : ∀ a : SimpleClass C, HasLeftDual a.out := fun a =>
    { leftDual := (IsMultitensor.exists_leftDual k a.out).choose
      exact := (IsMultitensor.exists_leftDual k a.out).choose_spec.some }
  have hrib : IsRibbon θ := hθ.1.2
  have hsplit : ∀ X : C, Simple X → ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X := fun X _ f =>
    (exists_smul_id_eq (IsLocallyFinite.bijective_algebraMap_end k X) f).imp fun _ h => h.symm
  obtain ⟨e1⟩ := SimpleClass.nonempty_unit_out_iso (C := C) k
  have hdet : IsUnit (sMatrix k θ).det :=
    isUnit_iff_ne_zero.mpr (Matrix.nondegenerate_iff_det_ne_zero.mp hθ.2.2)
  have hD' : D ^ 2 = ∑ a : SimpleClass C, ribbonScalarDim k θ a.out ^ 2 := by
    rw [hD, premodularDim, if_pos hθ.1, premodularDimAux, finsum_eq_sum_of_fintype]
  exact Semisimple.natCast_finrank_unit_hom_pow_left (k := k)
    (V := fun a : SimpleClass C => a.out) (one := SimpleClass.unit k C)
    (dual := SimpleClass.dual k) (S := sMatrix k θ)
    (d := fun a : SimpleClass C => ribbonScalarDim k θ a.out) (finrank_hom_eq_sum_simpleClass k hsplit)
    (SimpleClass.finrank_hom_out k hsplit) e1.symm
    (W := fun a : SimpleClass C => (a.outᘁ : C))
    (fun a => (SimpleClass.nonempty_dual_out_iso k a (a.outᘁ : C)).some.symm)
    (P := BraidRep.tensorPow (⨁ fun a : SimpleClass C => a.out ⊗ (a.outᘁ : C)))
    (Iso.refl _) (fun g => Iso.refl _)
    hdet (SimpleClass.dual_involutive k) (SimpleClass.fusionCoeff_dual_unit k)
    (SimpleClass.fusionCoeff_dual_frobenius k) (fun x y z => fusionCoeff_comm k x.out y.out z.out)
    (sMatrix_mul_sMatrix k θ hrib.1) (sMatrix_symm k θ) (sMatrix_unit_right k θ)
    (hrib.sMatrix_dual_dual k) (fun a => ribbonScalarDim_ne_zero k θ a.out)
    (hrib.ribbonScalarDim_dual_out k) (ribbonScalarDim_unit_out k θ hrib.1) hD' g

end TensorCat
