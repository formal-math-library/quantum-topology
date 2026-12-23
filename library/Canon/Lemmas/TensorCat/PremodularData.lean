import Canon.Lemmas.ModularData.PremodularData
import Canon.Lemmas.TensorCat.ModularRelations
import Canon.Lemmas.TensorCat.RibbonDataOfPremodular

/-!
# The numerical data of a pre-modular category are pre-modular data

The fusion rule, the `S`-matrix, the dimensions and the twists of the classes of simple objects
of a pre-modular category over an algebraically closed field `k` satisfy the identities bundled
in `ModularData.IsPremodularData`.  In characteristic zero all these numbers are algebraic, so
the data are defined over the subfield of the algebraic elements of `k`, from where they can be
moved to the complex numbers.

* `TensorCat.IsRibbon.isPremodularData`: the numbers of a pre-modular category are pre-modular
  data.
* `TensorCat.IsRibbon.exists_algebraic_isPremodularData`: in characteristic zero they are
  pre-modular data over the subfield of the algebraic elements, with an invertible `S`-matrix
  if the category is modular.
-/

open CategoryTheory MonoidalCategory

universe w v u

namespace TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  [IsFusion k C] [Fintype (SimpleClass C)]

/-- The fusion rule, the `S`-matrix, the dimensions and the twists of the classes of simple
objects of a pre-modular category are pre-modular data. -/
theorem IsRibbon.isPremodularData {θ : 𝟭 C ≅ 𝟭 C} (hR : IsRibbon θ) :
    ModularData.IsPremodularData
      (fun x y z : SimpleClass C => fusionCoeff k x.out y.out z.out)
      (SimpleClass.dual k) (SimpleClass.unit k C) (sMatrix k θ)
      (fun x => ribbonScalarDim k θ x.out) (fun x => twistScalar k θ x.out) where
  hdual := SimpleClass.dual_involutive k
  hN1 := SimpleClass.fusionCoeff_dual_unit k
  hfrob := SimpleClass.fusionCoeff_dual_frobenius k
  hcomm x y z := fusionCoeff_comm k x.out y.out z.out
  hassoc := SimpleClass.fusionCoeff_assoc_of_split k fun X _ =>
    exists_eq_smul_id_of_surjective_algebraMap (IsLocallyFinite.bijective_algebraMap_end k X).2
  hS := sMatrix_mul_sMatrix k θ hR.1
  hsymm := sMatrix_symm k θ
  hone := sMatrix_unit_right k θ
  hSdual := hR.sMatrix_dual_dual k
  hd x := ribbonScalarDim_ne_zero k θ x.out
  hddual := hR.ribbonScalarDim_dual_out k
  hd1 := ribbonScalarDim_unit_out k θ hR.1
  hθ := hR.1.twistScalar_mul_twistScalar_mul_sMatrix k
  hθdual := hR.twistScalar_dual_out k
  hθ1 := hR.1.twistScalar_unit_out k
  hθ0 := twistScalar_out_ne_zero k θ

/-- The numbers of a pre-modular category over a field of characteristic zero are algebraic:
they are pre-modular data over the subfield of the algebraic elements; if the category is
modular, the `S`-matrix is invertible there. -/
theorem IsRibbon.exists_algebraic_isPremodularData [DecidableEq (SimpleClass C)] [CharZero k]
    {θ : 𝟭 C ≅ 𝟭 C} (hR : IsRibbon θ) :
    ∃ (d t : SimpleClass C → algebraicClosure ℚ k)
      (S : Matrix (SimpleClass C) (SimpleClass C) (algebraicClosure ℚ k)),
      (∀ x, (d x : k) = ribbonScalarDim k θ x.out) ∧ (∀ x, (t x : k) = twistScalar k θ x.out) ∧
      (∀ x y, (S x y : k) = sMatrix k θ x y) ∧
      ModularData.IsPremodularData
        (fun x y z : SimpleClass C => fusionCoeff k x.out y.out z.out)
        (SimpleClass.dual k) (SimpleClass.unit k C) S d t ∧
      (IsModular k θ → IsUnit S.det) := by
  have hpre : IsPremodular k θ := ⟨inferInstance, hR⟩
  let ι : algebraicClosure ℚ k →+* k := algebraMap (algebraicClosure ℚ k) k
  let d : SimpleClass C → algebraicClosure ℚ k := fun x =>
    ⟨ribbonScalarDim k θ x.out, mem_algebraicClosure_iff.mpr
      ((hpre.isIntegral_ribbonScalarDim k x).tower_top (A := ℚ)).isAlgebraic⟩
  let t : SimpleClass C → algebraicClosure ℚ k := fun x =>
    ⟨twistScalar k θ x.out, mem_algebraicClosure_iff.mpr (hpre.isAlgebraic_twistScalar k x)⟩
  let S : Matrix (SimpleClass C) (SimpleClass C) (algebraicClosure ℚ k) := Matrix.of fun x y =>
    ⟨sMatrix k θ x y, mem_algebraicClosure_iff.mpr (hpre.isAlgebraic_sMatrix k x y)⟩
  have hS : S.map ι = sMatrix k θ := rfl
  refine ⟨d, t, S, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, ?_, fun hm => ?_⟩
  · exact ModularData.IsPremodularData.of_map ι (S₀ := S) (d₀ := d) (θ₀ := t)
      (hR.isPremodularData k)
  · have h1 : IsUnit (S.map ι).det := by
      rw [hS]
      exact hm.isUnit_det_sMatrix k
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, isUnit_iff_ne_zero] at h1
    rw [isUnit_iff_ne_zero]
    intro h0
    exact h1 (by rw [h0, map_zero])

end TensorCat
