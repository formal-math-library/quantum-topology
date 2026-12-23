/-
Ostrik's theorem for module categories over multifusion categories, without indecomposability.
-/
import Canon.Lemmas.Ostrik.SeparableAlgebra
import Canon.Lemmas.DrinfeldCenter.CharZeroSeparable

/-!
# Semisimple module categories over multifusion categories

Let `C` be a multifusion category over an algebraically closed field `k` of characteristic `0`
and `M` a finite semisimple linear category on which `C` acts bilinearly.  The unit object of
`C` need not be simple and `M` need not be indecomposable.

* `TensorCat.exists_averagingDatum_of_isMultifusion`: `C` has an averaging datum.
* `TensorCat.Ostrik.exists_generator_of_isFiniteAbelian`: `M` has a generator, the direct sum of
  its simple objects.
* `TensorCat.Ostrik.exists_isSeparableAlgebra_rightMod_equivalence_of_isMultifusion`: `M` is
  equivalent, as a linear module category, to the right modules of a separable algebra of `C`.
-/

universe w v u v₂ u₂

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction

namespace TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]

omit [IsAlgClosed k] in
/-- A multifusion category in characteristic `0` has an averaging datum, additively presented:
the counit of the coend of `Z ↦ Z' ⊗ Z` has a section in the semisimple Drinfeld centre. -/
theorem exists_averagingDatum_of_isMultifusion (C : Type u) [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [hC : IsMultifusion k C] :
    ∃ D : AveragingDatum C, D.IsAdditivelyPresented := by
  obtain ⟨ab, hab⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  subst hab
  obtain ⟨rig⟩ := (inferInstance : IsMultitensor k C).rigid
  have : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB k
  have : MonoidalLinear k C := IsMultitensor.monoidalLinear
  have : PerfectField k := inferInstance
  obtain ⟨g, hg, hsep⟩ := IsFiniteAbelian.exists_separable_generator k C
  obtain ⟨D₀, hD₀⟩ := DinaturalCoend.exists_of_separable_generator (k := k) g gᘁ hg hsep
  obtain ⟨D, hD⟩ := D₀.exists_centralCoend hD₀ (fun U => ⟨Uᘁ, ⟨inferInstance⟩⟩)
    fun U => ⟨ᘁU, ⟨inferInstance⟩⟩
  subst hD
  let X : DrinfeldCenter C := DrinfeldCenter.mk D.pt D.β
  let e : X ⟶ 𝟙_ (DrinfeldCenter C) := DrinfeldCenter.homMk D.ε fun U => D.ε_β U Uᘁ
  have hε : Epi D.ε := by
    refine ⟨fun {W} a b hab => ?_⟩
    have h2 : D.ι (𝟙_ C) (𝟙_ C) ≫ D.ε ≫ a = D.ι (𝟙_ C) (𝟙_ C) ≫ D.ε ≫ b := by
      rw [hab]
    rw [← Category.assoc, ← Category.assoc, D.ι_ε (𝟙_ C) (𝟙_ C)] at h2
    have : IsIso (ε_ (𝟙_ C) (𝟙_ C)) := by
      change IsIso (ρ_ (𝟙_ C)).hom
      infer_instance
    exact (cancel_epi _).1 h2
  have hepi : Epi ((DrinfeldCenter.forget C).map e) := hε
  have : Epi e := (DrinfeldCenter.forget C).epi_of_epi_map hepi
  obtain ⟨ψ, hψ⟩ := DrinfeldCenter.exists_comp_comp_eq_of_charZero k e
  have hσ : ψ ≫ e = 𝟙 _ := (cancel_epi e).1 (hψ.trans (Category.comp_id e).symm)
  refine ⟨{ D with
    s := (DrinfeldCenter.forget C).map ψ
    s_ε := congrArg (fun f => (DrinfeldCenter.forget C).map f) hσ
    s_β := fun U => ?_ }, hD₀⟩
  have h2 := DrinfeldCenter.halfBraiding_comm ψ U
  rw [DrinfeldCenter.halfBraiding_unit, Iso.trans_hom, Iso.symm_hom] at h2
  exact h2.trans (Category.assoc _ _ _)

namespace Ostrik

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [IsMultifusion k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
  [ActionLinear k C M]

omit [IsAlgClosed k] [CharZero k] [MonoidalPreadditive C] [MonoidalLinear k C] in
include k in
/-- A finite semisimple category with a bilinear action has a generator: every object is a
retract of a multiple of the unit object acting on the sum of the simple objects. -/
theorem exists_generator_of_isFiniteAbelian [IsFiniteAbelian k M] [IsSemisimple M] :
    ∃ m : M, ∀ n : M, ∃ (X : C) (i : n ⟶ X ⊙ₗ m) (r : X ⊙ₗ m ⟶ n), i ≫ r = 𝟙 n := by
  classical
  have : HasFiniteBiproducts M := IsLocallyFinite.hasFiniteBiproducts k M
  have : HasFiniteBiproducts C := IsLocallyFinite.hasFiniteBiproducts k C
  have : Finite (SimpleClass M) := SimpleClass.finite_of_isFiniteAbelian k M
  let _ : Fintype (SimpleClass M) := Fintype.ofFinite _
  let S : SimpleClass M → M := fun a => a.out
  refine ⟨⨁ S, fun n => ?_⟩
  obtain ⟨t, a, ι, π, hsum⟩ := exists_simpleClass_decomposition k n
  let U : Fin t → C := fun _ => 𝟙_ C
  refine ⟨⨁ U,
    ∑ j, π j ≫ biproduct.ι S (a j) ≫ (λₗ[C] (⨁ S)).inv ≫ biproduct.ι U j ⊵ₗ (⨁ S),
    ∑ j, biproduct.π U j ⊵ₗ (⨁ S) ≫ (λₗ[C] (⨁ S)).hom ≫ biproduct.π S (a j) ≫ ι j, ?_⟩
  rw [← hsum, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Preadditive.comp_sum, Finset.sum_eq_single j]
  · simp only [Category.assoc]
    rw [← comp_actionHomLeft_assoc, biproduct.ι_π_self, id_actionHomLeft, Category.id_comp,
      Iso.inv_hom_id_assoc, biproduct.ι_π_self_assoc]
  · intro l _ hl
    simp only [Category.assoc]
    rw [← comp_actionHomLeft_assoc, biproduct.ι_π_ne U (Ne.symm hl),
      ActionLinear.zero_actionHomLeft (k := k)]
    simp
  · intro h
    exact absurd (Finset.mem_univ j) h

omit [MonoidalLinear k C] in
include k in
/-- The internal endomorphisms of a generator of a semisimple module category over a
multifusion category in characteristic `0` form a separable algebra. -/
theorem isSeparableAlgebra_endMon_of_isMultifusion [IsLocallyFinite k M] [IsSemisimple M] {m : M}
    (ih : ∀ n : M, InternalHom C m n)
    (hgen : ∀ n : M, ∃ (X : C) (i : n ⟶ X ⊙ₗ m) (r : X ⊙ₗ m ⟶ n), i ≫ r = 𝟙 n) :
    IsSeparableAlgebra (endMon ih).X := by
  obtain ⟨rig⟩ := (inferInstance : IsMultitensor k C).rigid
  obtain ⟨D, hD⟩ := exists_averagingDatum_of_isMultifusion k C
  obtain ⟨q, hqn, hq⟩ := exists_natural_section_ev k ih hgen
  exact isSeparableAlgebra_endMon_of_natural_section k ih (fun U => ⟨Uᘁ, ⟨inferInstance⟩⟩)
    D hD q hqn hq

omit [MonoidalLinear k C] in
/-- **Ostrik's theorem over a multifusion category**: a finite semisimple module category in
characteristic `0`, not necessarily indecomposable, is equivalent, as a linear module category,
to the category of right modules of a separable algebra. -/
theorem exists_isSeparableAlgebra_rightMod_equivalence_of_isMultifusion [MonoidalLinear k C]
    [IsFiniteAbelian k M] [IsSemisimple M] :
    ∃ A : Mon C, IsSeparableAlgebra A.X ∧
      ∃ (F : M ⥤ TensorCat.RightMod A.X) (_ : F.LeftLinear C) (_ : F.Additive),
        F.Linear k ∧ F.IsEquivalence := by
  obtain ⟨m, hgen⟩ := exists_generator_of_isFiniteAbelian k (C := C) (M := M)
  have ih : ∀ n : M, InternalHom C m n := fun n => (nonempty_internalHom k m n).some
  obtain ⟨rig⟩ := (inferInstance : IsMultitensor k C).rigid
  have hiso : ∀ (X : C) (n : M), IsIso (tau ih X n) := fun X n => isIso_tau ih X (Xᘁ) n
  have hsep := isSeparableAlgebra_endMon_of_isMultifusion k ih hgen
  have : IsIdempotentComplete M := by
    let _ := IsLocallyFinite.toAbelian k M
    infer_instance
  have hadd := toRightModule_additive k ih
  exact ⟨endMon ih, hsep, toRightModule ih, toRightModuleLeftLinear ih hiso, hadd,
    toRightModule_linear k ih,
    toRightModule_isEquivalence ih (fun X => hiso X m) hgen hsep⟩

end Ostrik

end TensorCat
