/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HigherFusion.FusionTwo.MaximalAlgebra
import Canon.Lemmas.FurtherNotions.HigherFusion.Witt.Anisotropic
import Canon.Lemmas.FurtherNotions.HigherFusion.Witt.Loops
import Canon.Lemmas.FurtherNotions.HigherFusion.Witt.Multifusion

/-!
# Witt equivalence over super vector spaces through local modules

Let `C` be a braided fusion category whose Müger centre is the category `sVec` of super vector
spaces, and `A` a connected étale algebra of `C`.

* `TensorCat.LocalMod.isFusion`: the local `A`-modules form a fusion category.
* `TensorCat.LocalMod.essImage_freeFunctor_eq_mugerCenter`: their Müger centre is `sVec`.
* `TensorCat.LocalMod.isSuperWittEquivalent`: they are Witt equivalent to `C` over `sVec`.
* `TensorCat.LocalMod.exists_forall_isCondensable_iso_unit`: for some `A` they have no connected
  étale algebra other than the unit object.
* `TensorCat.isSuperWittEquivalent_iff_exists_localMod`: two such categories are Witt equivalent
  over `sVec` exactly when they have connected étale algebras with braided equivalent categories of
  local modules (Davydov, Nikshych and Ostrik 2013, §5).
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe v u u₁

namespace TensorCat

/-- Super vector spaces embedded in the Müger centre centralize every object. -/
theorem centralize_superVec {k : Type v} [Field k] {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [BraidedCategory C] {e : (SuperVec k).1 ⥤ C}
    (he : e.essImage = mugerCenter C) (V : (SuperVec k).1) (X : C) : Centralize (e.obj V) X :=
  (mugerCenter_iff C).1 (he ▸ e.obj_mem_essImage V) X

variable {k : Type v} [Field k] [IsAlgClosed k] [CharZero k]

/-- A braided functor from super vector spaces to the Drinfeld centre of a fusion category is
full. -/
theorem full_of_superVec_center {D : Type u₁} [Category.{v} D] [Preadditive D] [Linear k D]
    [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D] [IsFusion k D]
    (G : (SuperVec k).1 ⥤ DrinfeldCenter D) [G.Braided] [G.Additive] [G.Linear k] : G.Full := by
  have := SuperVec.isFusion k
  have hS : ∀ X : (SuperVec k).1, mugerCenter (SuperVec k).1 X := fun X =>
    (mugerCenter_iff (SuperVec k).1).2 fun Y => SymmetricCategory.symmetry X Y
  have : (G ⋙ DrinfeldCenter.forget D).Full :=
    full_of_hom_fermionLine_eq_zero (𝟭 (SuperVec k).1)
      (by ext X; exact ⟨fun _ => hS X, fun _ => Functor.obj_mem_essImage (𝟭 _) X⟩) hS _
      (hom_forget_fermionLine_eq_zero G)
  exact Functor.Full.of_comp_faithful G (DrinfeldCenter.forget D)

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [IsFusion k C]

namespace LocalMod

variable {A : C} [MonObj A] [IsCommMonObj A]

section Embedding

variable {e : (SuperVec k).1 ⥤ C} [e.Braided] [e.Additive] [e.Linear k]

/-- The two ways from super vector spaces to the Drinfeld centre of the `A`-modules, through free
local modules and through the objects of the category, agree. -/
noncomputable def centralIso (he : e.essImage = mugerCenter C) (hA : IsSeparableAlgebra A) :
    freeFunctor e (fun V => centralize_superVec he V A) ⋙ centerLift hA ≅ e ⋙ ProjMod.central A :=
  DrinfeldCenter.natIsoOfCentralizerEssImage (ProjMod.central A)
    ProjMod.exists_retract_forget_central (fun _ => centralizer_centerLift hA _)
    (fun V => by
      rintro W ⟨X, ⟨i⟩⟩
      exact ((centralize_superVec he V X).map (ProjMod.central A)).of_iso_right i)
    (freeFunctorToProjModIso e (fun V => centralize_superVec he V A) hA)

/-- An object of the Drinfeld centre of the `A`-modules that centralizes the objects of the category
and the local modules comes from super vector spaces. -/
theorem exists_of_centralizer (he : e.essImage = mugerCenter C) (hA : IsCondensable k A)
    {W : DrinfeldCenter (ProjMod A)} (h₁ : centralizer (ProjMod.central A).essImage W)
    (h₂ : ∀ N : LocalMod A, Centralize W ((centerLift hA.2.1).obj N)) :
    ∃ V : (SuperVec k).1, Nonempty ((ProjMod.central A).obj (e.obj V) ≅ W) := by
  have : IsFusion k (ProjMod A) := ProjMod.isFusion k hA
  obtain ⟨hZ, hZM⟩ := ProjMod.isFusion_drinfeldCenter k hA
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := DrinfeldCenter (ProjMod A))
  have : Simple (𝟙_ (DrinfeldCenter (ProjMod A))) := IsFusion.simple_unit k _
  have : IsIdempotentComplete C :=
    SemisimpleAbelian.isIdempotentComplete_of_isLocallyFinite (k := k)
  have := IsLocallyFinite.hasFiniteBiproducts k C
  have : HasBinaryBiproducts C := hasBinaryBiproducts_of_finite_biproducts C
  have := full_of_superVec_center (e ⋙ ProjMod.central A)
  have : (ProjMod.central A).Full := full_of_essImage_eq_mugerCenter k (ProjMod.central A) e he
  have : (ProjMod.central A).Faithful := ProjMod.central_faithful_of_finrank_eq_one hA.2.2
  have : IsThickMonoidal (ProjMod.central A).essImage := isThickMonoidal_essImage _
  obtain ⟨c, ⟨i⟩⟩ : (ProjMod.central A).essImage W := by
    rw [← centralizer_centralizer_eq_of_mugerCenter_simple_iso_unit k
      ((hasTrivialMugerCenter_iff_forall_simple k).1 hZM) (ProjMod.central A).essImage]
    intro Z hZ'
    obtain ⟨N, ⟨j⟩⟩ := (toCentralizer_essSurj hA.2.1).mem_essImage ⟨Z, hZ'⟩
    exact (h₂ N).of_iso_right ((centralizer (ProjMod.central A).essImage).ι.mapIso j)
  obtain ⟨V, ⟨j⟩⟩ : e.essImage c := by
    rw [he, mugerCenter_iff]
    exact fun X => Centralize.of_map (ProjMod.central A)
      ((h₁ _ ((ProjMod.central A).obj_mem_essImage X)).of_iso_left i.symm)
  exact ⟨V, ⟨(ProjMod.central A).mapIso j ≪≫ i⟩⟩

/-- Super vector spaces embed in the local modules as free modules. -/
theorem full_and_faithful_freeFunctor [e.Faithful] (he : e.essImage = mugerCenter C)
    (hA : IsCondensable k A) :
    (freeFunctor e (fun V => centralize_superVec he V A)).Full ∧
      (freeFunctor e (fun V => centralize_superVec he V A)).Faithful := by
  have : IsFusion k (ProjMod A) := ProjMod.isFusion k hA
  have := full_of_superVec_center (e ⋙ ProjMod.central A)
  have : (ProjMod.central A).Faithful := ProjMod.central_faithful_of_finrank_eq_one hA.2.2
  have : (centerLift hA.2.1).Faithful :=
    ⟨fun h => (toCentralizer hA.2.1).map_injective (ObjectProperty.hom_ext _ h)⟩
  have h₁ : (freeFunctor e (fun V => centralize_superVec he V A) ⋙ centerLift hA.2.1).Full :=
    Functor.Full.of_iso (centralIso he hA.2.1).symm
  have h₂ : (freeFunctor e (fun V => centralize_superVec he V A) ⋙ centerLift hA.2.1).Faithful :=
    Functor.Faithful.of_iso (centralIso he hA.2.1).symm
  exact ⟨Functor.Full.of_comp_faithful _ (centerLift hA.2.1),
    Functor.Faithful.of_comp _ (centerLift hA.2.1)⟩

end Embedding

variable [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The local modules over a connected étale algebra of a braided fusion category form a fusion
category. -/
theorem isFusion (hA : IsCondensable k A) : IsFusion k (LocalMod A) := by
  have : IsIdempotentComplete C :=
    SemisimpleAbelian.isIdempotentComplete_of_isLocallyFinite (k := k)
  obtain ⟨hZ, -⟩ := ProjMod.isFusion_drinfeldCenter k hA
  have hK : IsFusion k (centralizer (ProjMod.central A).essImage).FullSubcategory :=
    IsThickMonoidal.isFusion_fullSubcategory k _
  exact IsTensorEquivalent.isFusion (IsTensorEquivalent.symm
    ⟨toCentralizer hA.2.1, inferInstance, IsTensorFunctor.of_isEquivalence _, inferInstance⟩)

section SuperVec

variable {e : (SuperVec k).1 ⥤ C} [e.Braided] [e.Additive] [e.Linear k]

/-- **The Müger centre of local modules.**  When the Müger centre of a braided fusion category
consists of super vector spaces, so does that of the local modules over a connected étale
algebra. -/
theorem essImage_freeFunctor_eq_mugerCenter (he : e.essImage = mugerCenter C)
    (hA : IsCondensable k A) :
    (freeFunctor e (fun V => centralize_superVec he V A)).essImage = mugerCenter (LocalMod A) := by
  let R : RevBraided (LocalMod A) ⥤ DrinfeldCenter (ProjMod A) := centerLift hA.2.1
  let _ : R.Braided := centerLiftBraided hA.2.1
  have : R.Faithful :=
    ⟨fun h => (toCentralizer hA.2.1).map_injective (ObjectProperty.hom_ext _ h)⟩
  ext N
  constructor
  · rintro ⟨V, ⟨i⟩⟩
    refine (mugerCenter (LocalMod A)).prop_of_iso i ((mugerCenter_iff _).2 fun M =>
      (RevBraided.centralize_iff _ M).1 (Centralize.of_map R ?_))
    exact (centralizer_centerLift hA.2.1 M _ ⟨e.obj V, ⟨((centralIso he hA.2.1).app V).symm⟩⟩).symm
  · intro hN
    obtain ⟨V, ⟨i⟩⟩ := exists_of_centralizer he hA (centralizer_centerLift hA.2.1 N) fun M =>
      Centralize.map R ((RevBraided.centralize_iff N M).2 ((mugerCenter_iff _).1 hN M))
    exact ⟨V, ⟨(toCentralizer hA.2.1).preimageIso
      (ObjectProperty.isoMk _ ((centralIso he hA.2.1).app V ≪≫ i))⟩⟩

/-- **Condensation keeps the super Witt class**: a braided fusion category over super vector spaces
is Witt equivalent to the local modules over each of its connected étale algebras. -/
theorem isSuperWittEquivalent [e.Full] [e.Faithful] (he : e.essImage = mugerCenter C)
    (hA : IsCondensable k A) [IsFusion k (LocalMod A)]
    [(freeFunctor e (fun V => centralize_superVec he V A)).Full]
    [(freeFunctor e (fun V => centralize_superVec he V A)).Faithful] :
    IsSuperWittEquivalent k e (freeFunctor e (fun V => centralize_superVec he V A)) := by
  have : IsFusion k (ProjMod A) := ProjMod.isFusion k hA
  have := full_of_superVec_center (e ⋙ ProjMod.central A)
  have : (ProjMod.central A).Faithful := ProjMod.central_faithful_of_finrank_eq_one hA.2.2
  let R : RevBraided (LocalMod A) ⥤ DrinfeldCenter (ProjMod A) := centerLift hA.2.1
  let _ : R.Braided := centerLiftBraided hA.2.1
  have : R.Additive := centerLift_additive hA.2.1
  have : R.Linear k := centerLift_linear k hA.2.1
  refine isSuperWittEquivalent_of_multifusion k he (essImage_freeFunctor_eq_mugerCenter he hA)
    (ProjMod.central A) R (fun c N => ?_) (centralIso he hA.2.1) fun W hW => ?_
  · exact (centralizer_centerLift hA.2.1 N _ ((ProjMod.central A).obj_mem_essImage c)).symm
  · obtain ⟨V, ⟨i⟩⟩ := exists_of_centralizer he hA (fun Z hZ => hW Z (Or.inl hZ)) fun N =>
      hW _ (Or.inr (R.obj_mem_essImage N))
    exact ⟨e.obj V, he ▸ e.obj_mem_essImage V, ⟨i⟩⟩

attribute [local instance] SuperBraidedFusionCat.category SuperBraidedFusionCat.preadditive
  SuperBraidedFusionCat.linear SuperBraidedFusionCat.monoidalCategory
  SuperBraidedFusionCat.braidedCategory SuperBraidedFusionCat.isFusion

open SuperBraidedFusionCat in
/-- The local modules over a connected étale algebra have the super Witt class of the category. -/
theorem exists_superClass_eq [e.Full] [e.Faithful] (he : e.essImage = mugerCenter C)
    (hA : IsCondensable k A) {C₀ : SuperBraidedFusionCat.{v, v} k}
    (hC : IsBraidedEquivalent k C₀.Obj C) :
    ∃ M : SuperBraidedFusionCat.{v, v} k, IsBraidedEquivalent k M.Obj (LocalMod A) ∧
      superClass C₀ = superClass M := by
  have := isFusion hA
  obtain ⟨_, _⟩ := full_and_faithful_freeFunctor he hA
  have h := essImage_freeFunctor_eq_mugerCenter he hA
  obtain ⟨M, hM⟩ := exists_isBraidedEquivalent_superBraidedFusionCat h
  exact ⟨M, hM, (isSuperWittEquivalent_iff_superClass_eq he h hC hM).1
    (isSuperWittEquivalent he hA)⟩

end SuperVec

open scoped CategoryTheory.Obj in
/-- **Condensing twice.**  A connected étale algebra `B` of the local modules over a connected étale
algebra `A` gives a connected étale algebra of the category with at least the dimension
`FPdim A * FPdim B`. -/
theorem exists_isCondensable_mul_le (hA : IsCondensable k A) [IsFusion k (LocalMod A)]
    {B : LocalMod A} [iB : MonObj B] (hB : IsCondensable k B) :
    ∃ (E : C) (_ : MonObj E), IsCondensable k E ∧ FPdim A * FPdim B ≤ FPdim E := by
  have : IsFusion k (ProjMod A) := ProjMod.isFusion k hA
  obtain ⟨hZ, -⟩ := ProjMod.isFusion_drinfeldCenter k hA
  let R : RevBraided (LocalMod A) ⥤ DrinfeldCenter (ProjMod A) := centerLift hA.2.1
  let _ : R.Braided := centerLiftBraided hA.2.1
  have : R.Additive := centerLift_additive hA.2.1
  have : R.Linear k := centerLift_linear k hA.2.1
  have : R.Faithful :=
    ⟨fun h => (toCentralizer hA.2.1).map_injective (ObjectProperty.hom_ext _ h)⟩
  have : R.Full := ⟨fun {M N} f => by
    obtain ⟨g, hg⟩ := (toCentralizer hA.2.1).map_surjective (ObjectProperty.homMk f)
    exact ⟨g, congrArg (fun φ : (toCentralizer hA.2.1).obj M ⟶ (toCentralizer hA.2.1).obj N =>
      φ.hom) hg⟩⟩
  -- the image `L` of `B` in the centre of the `A`-modules centralizes the image of `C`
  let B' : RevBraided (LocalMod A) := B
  let _ : MonObj B' := iB
  have hL : IsCondensable k (R.obj B') := isCondensable_map B' k R
    ⟨⟨(Iso.inv_comp_eq _).2 hB.1.mul_comm.symm⟩, hB.2.1, hB.2.2⟩
  have := hL.1
  have hG (c : C) : Centralize ((ProjMod.central A).obj c) (R.obj B') :=
    (centralizer_centerLift hA.2.1 B _ ((ProjMod.central A).obj_mem_essImage c)).symm
  -- so `C` acts centrally on a component of the `L`-modules
  obtain ⟨U, r, _, hr⟩ := CentralMod.exists_component k (R.obj B') hL
  obtain ⟨E, _, hE, hle⟩ := exists_condensable_FPdimCat_le k
    (CentralMod.central (ProjMod.central A) hG ⋙ componentCenter r)
  refine ⟨E, inferInstance, hE, ?_⟩
  have hl : FPdim (R.obj B') = FPdim B := by
    let _ := IsLocallyFinite.toAbelian k (LocalMod A)
    let _ := IsLocallyFinite.toAbelian k (DrinfeldCenter (ProjMod A))
    let R' : LocalMod A ⥤ DrinfeldCenter (ProjMod A) := centerLift hA.2.1
    have := preservesFiniteLimits_of_isSemisimple k R'
    have := preservesFiniteColimits_of_isSemisimple k R'
    exact FrobeniusPerron.FPdim_map_obj k k R' B
  rw [← ProjMod.FPdimCat_mul_FPdim k (A := A), ← hr, hl, mul_assoc, mul_comm (FPdim B)] at hle
  exact le_of_mul_le_mul_left hle (FPdimCat_pos k _)

/-- **A completely anisotropic category of local modules.**  The local modules over a connected
étale algebra of largest dimension have no connected étale algebra other than the unit object. -/
theorem exists_forall_isCondensable_iso_unit :
    ∃ (A : C) (_ : MonObj A) (_ : IsCommMonObj A), IsCondensable k A ∧
      ∀ (B : LocalMod A) [MonObj B], IsCondensable k B → Nonempty (B ≅ 𝟙_ (LocalMod A)) := by
  obtain ⟨A, _, hA, hmax⟩ := HigherFusion.exists_isCondensable_maximal k (C := C)
  have := hA.1
  have := isFusion hA
  have : IsFusion k (ProjMod A) := ProjMod.isFusion k hA
  refine ⟨A, inferInstance, inferInstance, hA, fun B _ hB => ?_⟩
  obtain ⟨E, _, hE, hle⟩ := exists_isCondensable_mul_le hA hB
  have h0 : 0 < FPdim A := (mul_pos_iff_of_pos_left (FPdimCat_pos k (ProjMod A))).1
    ((FPdimCat_pos k C).trans_eq (ProjMod.FPdimCat_mul_FPdim k (A := A)).symm)
  obtain ⟨i, -⟩ := exists_isMonHom_iso_unit_of_FPdim_lt_two k hB.2.2
    ((le_of_mul_le_mul_left ((hle.trans (hmax E hE)).trans_eq (mul_one _).symm) h0).trans_lt
      one_lt_two)
  exact ⟨i⟩

end LocalMod

attribute [local instance] SuperBraidedFusionCat.category SuperBraidedFusionCat.preadditive
  SuperBraidedFusionCat.linear SuperBraidedFusionCat.monoidalCategory
  SuperBraidedFusionCat.braidedCategory

variable [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  {e : (SuperVec k).1 ⥤ C} [e.Braided] [e.Additive] [e.Linear k] [e.Full] [e.Faithful]
  {D : Type u₁} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D] [MonoidalPreadditive D] [MonoidalLinear k D] [IsFusion k D]
  [HasCoequalizers D] [∀ X : D, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : D, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  {e' : (SuperVec k).1 ⥤ D} [e'.Braided] [e'.Additive] [e'.Linear k] [e'.Full] [e'.Faithful]

open SuperBraidedFusionCat in
/-- **Witt equivalence over super vector spaces through local modules.**  Two braided fusion
categories with Müger centre `sVec` are Witt equivalent over `sVec` exactly when they have connected
étale algebras with braided equivalent categories of local modules. -/
theorem isSuperWittEquivalent_iff_exists_localMod (he : e.essImage = mugerCenter C)
    (he' : e'.essImage = mugerCenter D) :
    IsSuperWittEquivalent k e e' ↔
      ∃ (A : C) (_ : MonObj A) (_ : IsCommMonObj A) (B : D) (_ : MonObj B) (_ : IsCommMonObj B),
        IsCondensable k A ∧ IsCondensable k B ∧
          IsBraidedEquivalent k (LocalMod A) (LocalMod B) := by
  obtain ⟨C₀, hC⟩ := exists_isBraidedEquivalent_superBraidedFusionCat he
  obtain ⟨D₀, hD⟩ := exists_isBraidedEquivalent_superBraidedFusionCat he'
  rw [isSuperWittEquivalent_iff_superClass_eq he he' hC hD]
  constructor
  · intro h
    obtain ⟨A, _, _, hA, hA'⟩ := LocalMod.exists_forall_isCondensable_iso_unit (k := k) (C := C)
    obtain ⟨B, _, _, hB, hB'⟩ := LocalMod.exists_forall_isCondensable_iso_unit (k := k) (C := D)
    obtain ⟨M, hM, h₁⟩ := LocalMod.exists_superClass_eq he hA hC
    obtain ⟨N, hN, h₂⟩ := LocalMod.exists_superClass_eq he' hB hD
    exact ⟨A, inferInstance, inferInstance, B, inferInstance, inferInstance, hA, hB,
      (hM.symm.trans (isBraidedEquivalent_of_superClass_eq (h₁.symm.trans (h.trans h₂))
        (fun E _ hE => hM.forall_isCondensable_iso_unit hA' E hE)
        fun E _ hE => hN.forall_isCondensable_iso_unit hB' E hE)).trans hN⟩
  · rintro ⟨A, _, _, B, _, _, hA, hB, h⟩
    obtain ⟨M, hM, h₁⟩ := LocalMod.exists_superClass_eq he hA hC
    obtain ⟨N, hN, h₂⟩ := LocalMod.exists_superClass_eq he' hB hD
    exact h₁.trans ((superClass_eq_of_isBraidedEquivalent ((hM.trans h).trans hN.symm)).trans
      h₂.symm)

end TensorCat
