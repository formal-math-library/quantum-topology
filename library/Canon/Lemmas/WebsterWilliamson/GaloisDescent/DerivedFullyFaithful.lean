import Canon.Lemmas.ClassicalLanglands.AcyclicComplexes
import Canon.Lemmas.EtaleDuality.Engine.DerivedMate
import Canon.Lemmas.MicrolocalSheaf.Derived.DirectImage
import Mathlib.CategoryTheory.ObjectProperty.EpiMono
import Mathlib.CategoryTheory.Triangulated.Generators

/-!
# Exact functors that are fully faithful on bounded below derived categories

Let `G` be an exact and fully faithful functor of abelian categories with a right adjoint `F`. If
`F` is exact on the short exact sequences that start in a class of objects which contains the
injective objects, is closed under quotients and contains the values of `G`, then `G` is fully
faithful on bounded below derived categories.

## Main results

* `CategoryTheory.Adjunction.isIso_derivedPlus_unit`
* `CategoryTheory.Adjunction.full_and_faithful_mapDerivedPlus`
* `CategoryTheory.Adjunction.triangEnvelope_map`: triangulated subcategories that images of objects
  generate.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Limits

namespace CategoryTheory.Functor

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B] [Abelian B] (F : B ⥤ A)

/-- The objects such that `F` is right exact on the short exact sequences that start in a quotient
of them. -/
def adaptedQuotients : ObjectProperty B := fun X ↦
  ∀ ⦃S : ShortComplex B⦄, S.ShortExact → ∀ p : X ⟶ S.X₁, Epi p → Epi (F.map S.g)

variable {F}

theorem adaptedQuotients.of_epi {X Y : B} (hX : F.adaptedQuotients X) (f : X ⟶ Y) [Epi f] :
    F.adaptedQuotients Y := fun _ hS p _ ↦ hX hS (f ≫ p) inferInstance

theorem adaptedQuotients.biprod {X Y : B} (hX : F.adaptedQuotients X)
    (hY : F.adaptedQuotients Y) : F.adaptedQuotients (X ⊞ Y) := by
  intro S hS p hp
  have := hS.mono_f
  have := hS.epi_g
  let m := image.ι (biprod.inl ≫ p)
  let c := cokernel.π (m ≫ S.f)
  have hc : m ≫ S.f ≫ c = 0 := (Category.assoc _ _ _).symm.trans (cokernel.condition (m ≫ S.f))
  let q : cokernel (m ≫ S.f) ⟶ S.X₃ := cokernel.desc _ S.g (by simp)
  have hcq : c ≫ q = S.g := cokernel.π_desc _ _ _
  have hq : Epi q := epi_of_epi_fac hcq
  have h₁ : Epi (F.map c) :=
    hX (S := ShortComplex.mk (m ≫ S.f) c (cokernel.condition _))
      { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _)
        mono_f := inferInstanceAs (Mono (m ≫ S.f))
        epi_g := inferInstanceAs (Epi (cokernel.π _)) } (factorThruImage (biprod.inl ≫ p))
      inferInstance
  have h₂ : Epi (F.map q) := by
    let T := ShortComplex.mk (S.f ≫ c) q (by rw [Category.assoc, hcq, S.zero])
    have hT : T.Exact := by
      rw [ShortComplex.exact_iff_exact_up_to_refinements]
      intro Z x hx
      obtain ⟨Z', π, hπ, y, hy⟩ := surjective_up_to_refinements_of_epi c x
      have hy' : y ≫ S.g = 0 := by
        rw [← hcq, ← Category.assoc, ← hy, Category.assoc]
        exact (congrArg (π ≫ ·) hx).trans comp_zero
      refine ⟨Z', π, hπ, hS.exact.lift y hy', hy.trans ?_⟩
      show y ≫ c = hS.exact.lift y hy' ≫ S.f ≫ c
      rw [← Category.assoc, hS.exact.lift_f]
    let t : S.X₁ ⟶ Limits.kernel q := kernel.lift q (S.f ≫ c) T.zero
    have ht : Epi t := (ShortComplex.exact_iff_epi_kernel_lift T).1 hT
    have h0 : biprod.inl ≫ p ≫ t = 0 := by
      rw [← cancel_mono (kernel.ι q)]
      simp only [t, Category.assoc, kernel.lift_ι, zero_comp]
      refine (Category.assoc _ _ _).symm.trans ((image.fac_assoc (biprod.inl ≫ p) _).symm.trans ?_)
      exact (congrArg (_ ≫ ·) hc).trans comp_zero
    refine hY (S := ShortComplex.mk (kernel.ι q) q (kernel.condition _))
      { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel _)
        mono_f := inferInstanceAs (Mono (kernel.ι q))
        epi_g := hq } (biprod.inr ≫ p ≫ t) ?_
    have h : biprod.snd ≫ biprod.inr ≫ p ≫ t = p ≫ t := by
      apply biprod.hom_ext' <;> simp [h0]
    exact epi_of_epi_fac h
  rw [← hcq, F.map_comp]
  infer_instance

/-- If `F` is right exact on the short exact sequences that start in a quotient of an injective
object, then `adaptedQuotients F` is adapted to the right derived functor of `F`. -/
theorem isAcyclicClass_adaptedQuotients [Abelian A]
    (h : ∀ I : B, Injective I → F.adaptedQuotients I) :
    F.IsAcyclicClass F.adaptedQuotients where
  of_isZero hX := h _ hX.injective
  of_injective X hX := h X hX
  of_iso e hX := hX.of_epi e.hom
  biprod := adaptedQuotients.biprod
  epi_map hS h := h hS (𝟙 _) inferInstance
  of_shortExact {S} hS _ h := by
    have := hS.epi_g
    exact h.of_epi S.g

end CategoryTheory.Functor

namespace CategoryTheory.Adjunction

/-- Let a triangulated functor be fully faithful with a right adjoint. The triangulated subcategory
that the images of objects generate consists of the images of the one that the objects generate. -/
theorem triangEnvelope_map {C D : Type*} [Category* C] [Category* D] [HasZeroObject C]
    [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    [CategoryTheory.IsTriangulated C] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [CategoryTheory.IsTriangulated D]
    {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) [L.Full] [L.Faithful] [L.CommShift ℤ] [L.IsTriangulated]
    (P : ObjectProperty C) [P.Nonempty] :
    (P.map L).triangEnvelope = P.triangEnvelope.map L := by
  have : (P.triangEnvelope.map L).IsStableUnderRetracts := ⟨by
    rintro Y Z r ⟨X, hX, ⟨e⟩⟩
    have hY : L.essImage Y := by
      rw [← adj.isIso_counit_app_iff_mem_essImage]
      have : IsIso (adj.counit.app Z) :=
        adj.isIso_counit_app_iff_mem_essImage.2 ⟨X, ⟨e⟩⟩
      exact (MorphismProperty.isomorphisms _).of_retract
        (NatTrans.retractArrowApp adj.counit r) this
    obtain ⟨X', ⟨e'⟩⟩ := hY
    let r' : Retract (L.obj X') (L.obj X) := (Retract.ofIso e').trans (r.trans (.ofIso e.symm))
    have hr : L.preimage r'.i ≫ L.preimage r'.r = 𝟙 X' := L.map_injective (by simp)
    exact ⟨X', P.triangEnvelope.prop_of_retract ⟨_, _, hr⟩ hX, ⟨e'⟩⟩⟩
  have : P.triangEnvelope.IsTriangulated := inferInstance
  have : (P.map L).Nonempty := inferInstance
  have : ((P.map L).triangEnvelope.inverseImage L).IsStableUnderRetracts :=
    ⟨fun r h ↦ (P.map L).triangEnvelope.prop_of_retract (r.map L) h⟩
  refine le_antisymm ((ObjectProperty.triangEnvelope_le_iff _).2 ?_) ?_
  · rintro _ ⟨X, hX, ⟨e⟩⟩
    exact ⟨X, P.le_triangEnvelope _ hX, ⟨e⟩⟩
  · have h : P.triangEnvelope ≤ (P.map L).triangEnvelope.inverseImage L :=
      (ObjectProperty.triangEnvelope_le_iff _).2 fun X hX ↦
        (P.map L).le_triangEnvelope _ (P.prop_map_obj L hX)
    rintro _ ⟨X, hX, ⟨e⟩⟩
    exact (P.map L).triangEnvelope.prop_of_iso e (h _ hX)

open DerivedCategory

variable {A : Type u₁} [Category.{v₁} A] [Abelian A] [HasDerivedCategory.{w₁} A]
  {B : Type u₂} [Category.{v₂} B] [Abelian B] [HasDerivedCategory.{w₂} B] [EnoughInjectives B]
  {G : A ⥤ B} {F : B ⥤ A} [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [F.Additive] (adj : G ⊣ F)

include adj

section

variable [G.Full] [G.Faithful] (P : ObjectProperty B) [P.IsClosedUnderQuotients]
  (h1 : ∀ I : B, Injective I → P I) (h2 : ∀ X : A, P (G.obj X))
  (h3 : ∀ S : ShortComplex B, S.ShortExact → P S.X₁ → Epi (F.map S.g))

include h1 h2 h3

/-- Let `P` be a class of objects that contains the injective objects and the values of `G` and is
closed under quotients. If `F` is right exact on the short exact sequences that start in `P`, then
the unit of the derived adjunction is an isomorphism. -/
theorem isIso_derivedPlus_unit : IsIso adj.derivedPlus.unit := by
  have hP {X : B} (hX : P X) : F.adaptedQuotients X := fun S hS p _ ↦ h3 S hS (P.prop_of_epi p hX)
  have : PreservesLimitsOfSize.{0, 0} F := adj.rightAdjoint_preservesLimits
  have : PreservesFiniteLimits F := PreservesLimitsOfSize.preservesFiniteLimits.{0, 0} F
  have h (M : Plus A) : IsIso (adj.derivedPlus.unit.app M) := by
    obtain ⟨K, ⟨e⟩⟩ : ∃ K, Nonempty (Plus.Qh.obj K ≅ M) := ⟨_, ⟨Plus.Qh.objObjPreimageIso M⟩⟩
    obtain ⟨K, rfl⟩ := HomotopyCategory.Plus.quotient_obj_surjective K
    rw [← NatTrans.isIso_app_iff_of_iso _ e]
    have h₁ : IsIso (F.rightDerivedFunctorPlusUnit.app
        (G.mapHomotopyCategoryPlus.obj ((HomotopyCategory.Plus.quotient A).obj K))) :=
      (Functor.isAcyclicClass_adaptedQuotients fun I hI ↦
        hP (h1 I hI)).isIso_rightDerivedFunctorPlusUnit_app (G.mapCochainComplexPlus.obj K)
          fun n ↦ hP (h2 _)
    have h₂ : IsIso (adj.mapHomotopyPlus.unit.app ((HomotopyCategory.Plus.quotient A).obj K)) := by
      have (n : ℤ) : IsIso ((adj.mapComplexes.unit.app K.obj).f n) :=
        inferInstanceAs (IsIso (adj.unit.app (K.obj.X n)))
      have := HomologicalComplex.Hom.isIso_of_components (adj.mapComplexes.unit.app K.obj)
      have : IsIso ((HomotopyCategory.Plus.ι A).map (adj.mapHomotopyPlus.unit.app
          ((HomotopyCategory.Plus.quotient A).obj K))) :=
        Functor.map_isIso (HomotopyCategory.quotient A (.up ℤ)) (adj.mapComplexes.unit.app K.obj)
      exact isIso_of_fully_faithful (HomotopyCategory.Plus.ι A) _
    have h₄ : IsIso (adj.derivedPlus.unit.app _ ≫
        F.rightDerivedFunctorPlus.map (G.mapDerivedPlusFactors.hom.app _)) :=
      (congrArg IsIso (EtaleDuality.derivedPlus_unit_app_comp adj _)).mpr
        (IsIso.comp_isIso' (Functor.map_isIso _ _) h₁)
    exact (isIso_comp_right_iff _ (F.rightDerivedFunctorPlus.map
      (G.mapDerivedPlusFactors.hom.app _))).1 h₄
  exact NatIso.isIso_of_isIso_app _

/-- Let `P` be a class of objects that contains the injective objects and the values of `G` and is
closed under quotients. If `F` is right exact on the short exact sequences that start in `P`, then
`G` is fully faithful on bounded below derived categories. -/
theorem full_and_faithful_mapDerivedPlus : G.mapDerivedPlus.Full ∧ G.mapDerivedPlus.Faithful := by
  have := adj.isIso_derivedPlus_unit P h1 h2 h3
  exact ⟨adj.derivedPlus.fullyFaithfulLOfIsIsoUnit.full,
    adj.derivedPlus.fullyFaithfulLOfIsIsoUnit.faithful⟩

end

end CategoryTheory.Adjunction
