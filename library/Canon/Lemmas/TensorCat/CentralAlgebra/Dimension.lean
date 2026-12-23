/-
The dimension of the algebra of a tensor functor, and the criterion for fullness.
-/
import Canon.Lemmas.TensorCat.FPdimComparison
import Canon.Lemmas.TensorCat.FullOfUnit
import Canon.Lemmas.TensorCat.FusionSubcategory
import Canon.Lemmas.TensorCat.HomSymm
import Canon.Lemmas.Ostrik.Representable
import Canon.Lemmas.TensorCat.SubcategoryLift
import Canon.Lemmas.TensorCat.SurjectiveFunctorFPdim

/-!
# The object that represents the morphisms to the unit along a tensor functor

Let `F : C ⥤ D` be a linear monoidal functor between fusion categories over an algebraically
closed field.

* `TensorCat.full_of_forall_hom_unit_eq_zero`: `F` is full when no simple object other than the
  unit has a non-zero morphism from its image to the unit.
* `TensorCat.FPdimCat_eq_mul_FPdim_of_surjective`: if `dim Hom(X, A) = dim Hom(F X, 𝟙)` for every
  `X` and `F` is surjective, then `FPdim C` is `FPdim A` times `FPdim D` (Etingof, Gelaki,
  Nikshych and Ostrik, *Tensor categories*, Lemma 6.2.4).
-/

universe w v u v' u'

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [IsFusion k C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D] [MonoidalCategory D] [IsFusion k D]
  (F : C ⥤ D) [F.Monoidal] [F.Additive] [F.Linear k]

include k in
/-- A linear monoidal functor between fusion categories is full when the unit is the only simple
object whose image has a non-zero morphism to the unit object. -/
theorem full_of_forall_hom_unit_eq_zero
    (h : ∀ X : C, Simple X → ∀ f : F.obj X ⟶ 𝟙_ D, f ≠ 0 → Nonempty (X ≅ 𝟙_ C)) : F.Full := by
  classical
  let _ : RigidCategory C := IsMultitensor.rigidCategory k C
  have := IsLocallyFinite.hasKernels k D
  have := fun X Y : D => IsLocallyFinite.finite_hom (k := k) X Y
  have : Simple (𝟙_ D) := IsFusion.simple_unit k D
  have : Simple (F.obj (𝟙_ C)) := Simple.of_iso (Functor.Monoidal.εIso F).symm
  refine full_of_full_unit F (fun X => ⟨Xᘁ, ⟨inferInstance⟩⟩) fun Z g => ?_
  obtain ⟨n, a, ι, π, hsum⟩ := exists_simpleClass_decomposition k Z
  have key : ∀ t, ∃ c : 𝟙_ C ⟶ (a t).out, F.map c = g ≫ F.map (π t) := fun t => by
    by_cases hg : g ≫ F.map (π t) = 0
    · exact ⟨0, by rw [F.map_zero, hg]⟩
    · have hpos : 0 < Module.finrank k (𝟙_ D ⟶ F.obj (a t).out) :=
        Module.finrank_pos_iff_exists_ne_zero.2
          ⟨(Functor.Monoidal.εIso F).hom ≫ g ≫ F.map (π t), fun h0 =>
            hg ((cancel_epi (Functor.Monoidal.εIso F).hom).1 (h0.trans comp_zero.symm))⟩
      rw [finrank_hom_comm_of_isSemisimple] at hpos
      obtain ⟨f, hf⟩ := Module.finrank_pos_iff_exists_ne_zero.1 hpos
      obtain ⟨i⟩ := h _ (SimpleClass.simple_out _) f hf
      obtain ⟨r, hr⟩ := endomorphism_simple_eq_smul_id k ((g ≫ F.map (π t)) ≫ F.map i.hom)
      refine ⟨r • i.inv, ?_⟩
      rw [F.map_smul, ← cancel_mono (F.map i.hom), ← hr, Linear.smul_comp, ← F.map_comp,
        Iso.inv_hom_id, F.map_id]
  choose c hc using key
  refine ⟨∑ t, c t ≫ ι t, ?_⟩
  rw [F.map_sum]
  calc ∑ t, F.map (c t ≫ ι t) = ∑ t, g ≫ F.map (π t ≫ ι t) :=
        Finset.sum_congr rfl fun t _ => by rw [F.map_comp, hc, Category.assoc, ← F.map_comp]
    _ = g := by rw [← Preadditive.comp_sum, ← F.map_sum, hsum, F.map_id, Category.comp_id]

omit [F.Linear k] in
include k in
/-- If `A` represents `X ↦ Hom(F X, 𝟙)` up to dimension and `F` is surjective, the dimension of
the source of `F` is that of the target times the dimension of `A`. -/
theorem FPdimCat_eq_mul_FPdim_of_surjective (A : C)
    (hA : ∀ X : C, Module.finrank k (X ⟶ A) = Module.finrank k (F.obj X ⟶ 𝟙_ D))
    (hF : ∀ Y : D, Simple Y → ∃ (X : C) (f : F.obj X ⟶ Y), f ≠ 0) :
    FPdimCat k C = FPdimCat k D * FPdim A := by
  rw [FPdimCat_eq_mul_finsum_of_surjective k F hF]
  congr 1
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype, FPdim_eq_sum_finrank_mul k A]
  exact Finset.sum_congr rfl fun a _ => by rw [hA a.out, mul_comm]

end TensorCat
