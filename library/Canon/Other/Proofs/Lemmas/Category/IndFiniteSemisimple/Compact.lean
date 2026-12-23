import Canon.Other.Proofs.Category.Fusion.Basic
import Canon.Other.Proofs.Category.IndFusion
import Canon.Other.Proofs.Lemmas.Category.Rigidity.FullSubcategoryPairing
import Canon.Other.Proofs.Lemmas.Category.IndFiniteSemisimple.Duals
import Canon.Other.Proofs.Lemmas.Category.Semisimple.Subcategory
import Mathlib.CategoryTheory.Presentable.Retracts

/-!
# The compact objects of ind-completions of finite semisimple categories

The compact objects of the ind-completion of a finite semisimple category form an abelian
semisimple category with finitely many simple objects, and those of a cocomplete multifusion
category form a multifusion category.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
-/

open CategoryTheory Limits MonoidalCategory
open scoped ZeroObject

namespace Canon

universe w v u

attribute [local instance] Cardinal.fact_isRegular_aleph0

section Abelian

variable (k : Type w) [Field k] {M : Type u} [Category.{v} M] [Abelian M] [Linear k M]
  [IsIndFiniteSemisimple k M]

namespace IsIndFiniteSemisimple

include k in
/-- Monomorphisms split. -/
theorem exists_retraction_of_mono {X Y : M} (i : X ⟶ Y) [Mono i] :
    ∃ r : Y ⟶ X, i ≫ r = 𝟙 X := by
  have := projective k (cokernel i)
  let s := Projective.factorThru (𝟙 (cokernel i)) (cokernel.π i)
  have hs : s ≫ cokernel.π i = 𝟙 _ := Projective.factorThru_comp _ _
  refine ⟨Abelian.monoLift i (𝟙 Y - cokernel.π i ≫ s) (by simp [Preadditive.sub_comp, hs]), ?_⟩
  rw [← cancel_mono i, Category.assoc, Abelian.monoLift_comp, Preadditive.comp_sub]
  simp

include k in
/-- Subobjects of compact objects are compact. -/
theorem isClosedUnderSubobjects_compact :
    (isCardinalPresentable M Cardinal.aleph0.{v}).IsClosedUnderSubobjects where
  prop_of_mono {X Y} i _ hY := by
    obtain ⟨r, hr⟩ := exists_retraction_of_mono k i
    exact ObjectProperty.prop_of_retract _ ⟨i, r, hr⟩ hY

include k in
/-- Quotients of compact objects are compact. -/
theorem isClosedUnderQuotients_compact :
    (isCardinalPresentable M Cardinal.aleph0.{v}).IsClosedUnderQuotients where
  prop_of_epi {X Y} p _ hX := by
    have := projective k Y
    exact ObjectProperty.prop_of_retract _
      ⟨Projective.factorThru (𝟙 Y) p, p, Projective.factorThru_comp _ _⟩ hX

omit [Linear k M] [IsIndFiniteSemisimple k M] in
/-- Zero objects are compact. -/
theorem containsZero_compact [HasZeroObject M] :
    (isCardinalPresentable M Cardinal.aleph0.{v}).ContainsZero where
  exists_zero := by
    let f : PEmpty.{v + 1} → M := PEmpty.elim
    have hc : IsColimit (Cofan.mk (0 : M) (fun i : PEmpty.{v + 1} ↦ i.elim) : Cofan f) :=
      Cofan.IsColimit.mk _ (fun s ↦ 0) (fun s i ↦ i.elim) fun s m _ ↦ (isZero_zero M).eq_of_src _ _
    exact ⟨0, isZero_zero M, isFinitelyPresentable_of_cofan hc fun i ↦ i.elim⟩

include k in
/-- Finite products of compact objects are compact. -/
theorem isClosedUnderFiniteProducts_compact :
    (isCardinalPresentable M Cardinal.aleph0.{v}).IsClosedUnderFiniteProducts where
  isClosedUnderLimitsOfShape J _ := ⟨fun X ⟨p, hp⟩ ↦ by
    have := hasCoproducts (k := k) (M := M)
    have := Abelian.hasFiniteBiproducts (C := M)
    let f : ULift.{v} J → M := fun j ↦ p.diag.obj ⟨j.down⟩
    have hb : IsFinitelyPresentable.{v} (∐ f) :=
      isFinitelyPresentable_of_cofan (coproductIsCoproduct f) fun j ↦ hp ⟨j.down⟩
    have e : X ≅ ∐ f :=
      p.isLimit.conePointUniqueUpToIso (limit.isLimit _) ≪≫
        HasLimit.isoOfEquivalence (Discrete.equivalence Equiv.ulift.symm)
          (Discrete.natIso fun _ ↦ eqToIso rfl) ≪≫
        (biproduct.isoProduct f).symm ≪≫ biproduct.isoCoproduct f
    exact isCardinalPresentable_of_iso e.symm _⟩

include k in
/-- Each compact object is semisimple in the category of compact objects. -/
theorem isSemisimpleCategory_compact
    [(isCardinalPresentable M Cardinal.aleph0.{v}).IsClosedUnderSubobjects]
    [(isCardinalPresentable M Cardinal.aleph0.{v}).ContainsZero] :
    IsSemisimpleCategory (isCardinalPresentable M Cardinal.aleph0.{v}).FullSubcategory where
  isSemisimpleObject X := by
    classical
    have := hasCoproducts (k := k) (M := M)
    obtain ⟨ι, _, f, c, hf, ⟨hc⟩, ⟨a⟩⟩ :=
      (isFinitelyPresentable_iff_exists_cofan k X.obj).1 X.property
    have := Fintype.ofFinite ι
    let σ := Fintype.equivFin ι
    let P := isCardinalPresentable M Cardinal.aleph0.{v}
    have hP : P c.pt := P.prop_of_iso a.symm X.property
    let b : Bicone fun n : Fin (Fintype.card ι) ↦
        (⟨f (σ.symm n), isFinitelyPresentable_simple (k := k) _ (hf _)⟩ : P.FullSubcategory) :=
      { pt := ⟨c.pt, hP⟩
        π := fun n ↦ ObjectProperty.homMk (cofanProj hc (σ.symm n))
        ι := fun n ↦ ObjectProperty.homMk (c.inj (σ.symm n))
        ι_π := fun n m ↦ by
          ext
          rcases eq_or_ne n m with rfl | h
          · simp
          · simp [h, inj_cofanProj_ne hc fun e ↦ h (σ.symm.injective e)] }
    refine ⟨_, _, fun n ↦ (simple_fullSubcategory_iff P).2 (hf _), b,
      ⟨isBilimitOfTotal b ?_⟩, ⟨P.isoMk a.symm⟩⟩
    refine P.ι.map_injective ?_
    simp only [Functor.map_sum]
    refine Cofan.IsColimit.hom_ext hc _ _ fun i ↦ ?_
    change c.inj i ≫ ∑ n, cofanProj hc (σ.symm n) ≫ c.inj (σ.symm n) = c.inj i ≫ 𝟙 c.pt
    rw [Preadditive.comp_sum, Finset.sum_eq_single (σ i)]
    · exact (show ∀ j, j = i → c.inj i ≫ cofanProj hc j ≫ c.inj j = c.inj i ≫ 𝟙 c.pt by
        rintro j rfl; simp) _ (σ.symm_apply_apply i)
    · intro n _ hn
      rw [inj_cofanProj_ne_assoc hc (fun e ↦ hn (by simp [e])), zero_comp]
    · simp

include k in
/-- There are finitely many classes of simple compact objects. -/
theorem finite_simpleClass_compact
    [(isCardinalPresentable M Cardinal.aleph0.{v}).IsClosedUnderSubobjects]
    [(isCardinalPresentable M Cardinal.aleph0.{v}).ContainsZero] :
    Finite (SimpleClass (isCardinalPresentable M Cardinal.aleph0.{v}).FullSubcategory) :=
  have := finite_simpleClass (k := k) (M := M)
  finite_simpleClass_fullSubcategory _

end IsIndFiniteSemisimple

end Abelian

section Monoidal

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [IsIndMultifusionCategory k C]

namespace IsIndMultifusionCategory

open IsIndFiniteSemisimple

include k in
/-- The compact objects of a cocomplete multifusion category contain the unit and are closed
under tensor products. -/
theorem isMonoidal_compact : (isCardinalPresentable C Cardinal.aleph0.{v}).IsMonoidal where
  prop_unit := isFinitelyPresentable_unit k (preservesColimits_tensorLeft (k := k))
    fun X hX ↦ (hasDuals_of_compact (k := k) X hX).2
  prop_tensor X Y hX hY := by
    obtain ⟨⟨_⟩, -⟩ := hasDuals_of_compact (k := k) X hX
    have := preservesColimits_tensorLeft (k := k) (ᘁX)
    have : (tensorLeft (ᘁX)).IsCardinalAccessible Cardinal.aleph0.{v} :=
      ⟨fun J _ _ ↦ inferInstance⟩
    have : IsFinitelyPresentable.{v} Y := hY
    exact (tensorLeftAdjunction (ᘁX) X).isCardinalPresentable_leftAdjoint_obj _ Y

include k in
/-- The left dual of a compact object is compact. -/
theorem isFinitelyPresentable_leftDual (X : C) [HasLeftDual X] :
    IsFinitelyPresentable.{v} (ᘁX) := by
  have := preservesColimits_tensorRight (k := k) X
  have := isFinitelyPresentable_unit k (preservesColimits_tensorLeft (k := k))
    fun Y hY ↦ (hasDuals_of_compact (k := k) (C := C) Y hY).2
  have : (tensorRight X).IsCardinalAccessible Cardinal.aleph0.{v} :=
    ⟨fun J _ _ ↦ inferInstance⟩
  have : IsFinitelyPresentable.{v} (𝟙_ C ⊗ ᘁX) :=
    (tensorRightAdjunction (ᘁX) X).isCardinalPresentable_leftAdjoint_obj _ (𝟙_ C)
  exact isCardinalPresentable_of_iso (λ_ (ᘁX)) _

include k in
/-- The compact objects of a cocomplete multifusion category form a rigid category. -/
theorem nonempty_rigidCategory_compact
    [(isCardinalPresentable C Cardinal.aleph0.{v}).IsMonoidal] :
    Nonempty (RigidCategory (isCardinalPresentable C Cardinal.aleph0.{v}).FullSubcategory) := by
  have hd := fun X : C ↦ hasDuals_of_compact (k := k) X
  refine ⟨{ rightDual := fun X ↦ ?_, leftDual := fun X ↦ ?_ }⟩
  · let := (hd X.obj X.property).2.some
    have h : IsFinitelyPresentable.{v} X.objᘁ :=
      isFinitelyPresentable_rightDual k (preservesColimits_tensorLeft (k := k))
        (fun Y hY ↦ (hd Y hY).2) X.obj
    let Y : (isCardinalPresentable C Cardinal.aleph0.{v}).FullSubcategory := ⟨X.objᘁ, h⟩
    have : ExactPairing X.obj Y.obj := HasRightDual.exact
    exact { rightDual := Y, exact := fullSubcategoryExactPairing _ }
  · let := (hd X.obj X.property).1.some
    let Y : (isCardinalPresentable C Cardinal.aleph0.{v}).FullSubcategory :=
      ⟨ᘁX.obj, isFinitelyPresentable_leftDual k X.obj⟩
    have : ExactPairing Y.obj X.obj := HasLeftDual.exact
    exact { leftDual := Y, exact := fullSubcategoryExactPairing _ }

/-- The compact objects of a cocomplete multifusion category form a multifusion category. -/
theorem isMultifusionCategory_compact
    [(isCardinalPresentable C Cardinal.aleph0.{v}).IsClosedUnderSubobjects]
    [(isCardinalPresentable C Cardinal.aleph0.{v}).IsClosedUnderQuotients]
    [(isCardinalPresentable C Cardinal.aleph0.{v}).ContainsZero]
    [(isCardinalPresentable C Cardinal.aleph0.{v}).IsClosedUnderFiniteProducts]
    [(isCardinalPresentable C Cardinal.aleph0.{v}).IsMonoidal]
    [RigidCategory (isCardinalPresentable C Cardinal.aleph0.{v}).FullSubcategory] :
    IsMultifusionCategory k (isCardinalPresentable C Cardinal.aleph0.{v}).FullSubcategory :=
  { toIsSemisimpleCategory := isSemisimpleCategory_compact k
    finiteDimensional_hom := fun X Y ↦
      have : IsFinitelyPresentable.{v} X.obj := X.property
      have : IsFinitelyPresentable.{v} Y.obj := Y.property
      have := finite_hom k X.obj Y.obj
      finite_hom_fullSubcategory _ k X Y
    finite_simpleClass := finite_simpleClass_compact k }

end IsIndMultifusionCategory

end Monoidal

end Canon
