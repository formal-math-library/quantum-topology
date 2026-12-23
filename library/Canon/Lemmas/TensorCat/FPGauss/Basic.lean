/-
The Frobenius–Perron Gauss sum of a braided fusion category over the complex numbers.
-/
import Canon.Lemmas.TensorCat.EndScalar
import Canon.Lemmas.TensorCat.FPGauss.KinkTrace
import Canon.Lemmas.TensorCat.FPdimCatEquivalence
import Canon.Lemmas.TensorCat.SimpleClassSum

/-!
# The Frobenius–Perron Gauss sum

For a braided fusion category `C` over the complex numbers, the Frobenius–Perron Gauss sum is

`∑ κ(X) · FPdim(X)`

over the isomorphism classes of simple objects, where `κ(X)` is the scalar of the closed kink
`𝟙 ⟶ X ⊗ Xᘁ ⟶ Xᘁ ⊗ X ⟶ 𝟙` of `TensorCat.kinkTrace`. It involves neither a twist nor a
pivotal structure, so it is an invariant of the braided fusion category; for a ribbon
structure with positive dimensions it is the Gauss sum `τ⁻`.

* `TensorCat.fpGaussSum C`: the sum.
* `TensorCat.fpGaussSum_eq_sum_of_complete`: it can be computed on any finite system of
  representatives of the simple objects, with any right duals.
* `TensorCat.fpGaussSum_eq_of_equivalence`: braided equivalent fusion categories have the same
  Frobenius–Perron Gauss sum.
-/

open CategoryTheory MonoidalCategory

universe v₁ v₂ u₁ u₂

namespace TensorCat

section Defs

variable (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C]

/-- The Frobenius–Perron Gauss sum of a braided fusion category over `ℂ`: the sum over the
classes of simple objects of the scalar of the closed kink of the chosen representative times
its Frobenius–Perron dimension. -/
noncomputable def fpGaussSum : ℂ :=
  ∑ᶠ a : SimpleClass C,
    endScalar ℂ (kinkTrace a.out (a.outᘁ : C) (𝟙 a.out)) * ((FPdim a.out : ℝ) : ℂ)

variable {C}

/-- **The Frobenius–Perron Gauss sum on a system of representatives.** For a finite family of
simple objects that are pairwise non-isomorphic and contain an isomorphic copy of every simple
object, with any right duals, the Frobenius–Perron Gauss sum is the sum over the family of the
scalars of the closed kinks times the Frobenius–Perron dimensions. -/
theorem fpGaussSum_eq_sum_of_complete {ι : Type*} [Fintype ι] (S S' : ι → C)
    [∀ i, Simple (S i)] [∀ i, ExactPairing (S i) (S' i)]
    (hinj : ∀ i j, Nonempty (S i ≅ S j) → i = j)
    (hsurj : ∀ X : C, Simple X → ∃ i, Nonempty (X ≅ S i)) :
    fpGaussSum C =
      ∑ i, endScalar ℂ (kinkTrace (S i) (S' i) (𝟙 (S i))) * ((FPdim (S i) : ℝ) : ℂ) := by
  unfold fpGaussSum
  rw [SimpleClass.finsum_eq_sum_of_complete S hinj hsurj]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso (S i)
  rw [kinkTrace_id_eq_of_iso _ (S' i) e, FrobeniusPerron.FPdim_eq_of_iso e]

end Defs

section Equivalence

open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]
  [BraidedCategory D] [RightRigidCategory D]

/-- **The Frobenius–Perron Gauss sum is an invariant of braided equivalence.** Braided fusion
categories over `ℂ` that are equivalent by a linear braided monoidal functor have the same
Frobenius–Perron Gauss sum. -/
theorem fpGaussSum_eq_of_equivalence [IsFusion ℂ C] [IsFusion ℂ D] (F : C ⥤ D) [F.Braided]
    [F.Additive] [F.Linear ℂ] [F.IsEquivalence] : fpGaussSum D = fpGaussSum C := by
  unfold fpGaussSum
  rw [← finsum_comp_equiv (SimpleClass.equivOfEquivalence F.asEquivalence)]
  refine finsum_congr fun a => ?_
  obtain ⟨f⟩ : Nonempty ((SimpleClass.equivOfEquivalence F.asEquivalence a).out ≅ F.obj a.out) :=
    SimpleClass.nonempty_out_map_iso F a
  have hunitC : Function.Bijective (algebraMap ℂ (End (𝟙_ C))) := IsTensor.unit_end
  have hunitD : Function.Bijective (algebraMap ℂ (End (𝟙_ D))) := IsTensor.unit_end
  let _ : ExactPairing (F.obj a.out) (F.obj (a.outᘁ : C)) :=
    Functor.Monoidal.mapExactPairing F a.out _
  have h1 : kinkTrace (F.obj a.out) (F.obj (a.outᘁ : C)) (𝟙 (F.obj a.out)) =
      endScalar ℂ (kinkTrace a.out (a.outᘁ : C) (𝟙 a.out)) • 𝟙 (𝟙_ D) := by
    rw [← F.map_id, kinkTrace_map, ← endScalar_smul_id_eq hunitC (kinkTrace a.out _ (𝟙 a.out)),
      F.map_smul, F.map_id, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
      Functor.Monoidal.ε_η, endScalar_smul_id_eq hunitC]
  rw [kinkTrace_id_eq_of_iso _ (F.obj (a.outᘁ : C)) f, h1,
    endScalar_smul_id ℂ (id_ne_zero_of_bijective_algebraMap hunitD),
    FrobeniusPerron.FPdim_eq_of_iso f, FrobeniusPerron.FPdim_map_obj ℂ ℂ F a.out]

end Equivalence

end TensorCat
