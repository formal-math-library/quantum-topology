import Canon.Lemmas.LanglandsSpectral.RK1.Laumon.TensorInverse
import Canon.Lemmas.LanglandsStatement.RankOne.PointLineBundle
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Proofs.ProductWeights
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Proofs.TwistedKernel

/-!
# One weight of sheaves on a product with `pt/𝔾ₘ`

Tensoring with the pullback of an invertible class on `pt/𝔾ₘ` and pushing to `D` has a fully
faithful left adjoint, and it takes pushforward along the section of a point of `pt/𝔾ₘ` to the
identity, as the class is trivial at the point.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry*, I.3.

## Main results

* `LanglandsSpectral.RK1.nonempty_iso_pullback_prodSnd_pushforward`: the unit is invertible.
* `LanglandsSpectral.RK1.exists_twisted_section`: the adjoint and the section.
-/

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory
open InfinityCat InfinityCat.Operators InfinityCat.SymmetricMonoidalInfinityCategory
open InfinityFoundations DerivedGeometry SatakeTheory.RankOne.DerivedGeometry DerivedGeometry.Prestack
  SatakeTheory.RankOne.DerivedGeometry.Prestack

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral.RK1

attribute [local instance] InfinityCat.TwoCells.homCategoryQCat

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  (hq : IsCoCartesianFamily (moduleFamilyProj k)) {Z D : Prestack k}
  {η : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ Z.obj}
  (hη : IsClassifyingStack k (AddMonoidAlgebra k ℤ) η) (hD : IsPerfectArtinStack D)
  {G : underlyingQCat (qcohMonoidal hq (Prestack.prod Z D)) ⟶ underlyingQCat (qcohMonoidal hq D)}
  (adj : InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hq D)
    (D := qcohMonoidal hq (Prestack.prod Z D)) (isSymMonFunctor_pullback hq
        (Prestack.prod.snd Z D))) G)

include hq hη hD adj in
/-- **Pullback to the product and pushforward is the identity** on homotopy categories. -/
theorem nonempty_iso_pullback_prodSnd_pushforward :
    Nonempty (HoCat.functor (underlyingFunctor (C := qcohMonoidal hq D)
      (D := qcohMonoidal hq (Prestack.prod Z D))
      (isSymMonFunctor_pullback hq (Prestack.prod.snd Z D))) ⋙ HoCat.functor G ≅ 𝟭 _) := by
  let Y := Prestack.prod Z D
  let CY := qcohMonoidal hq Y
  let CD := qcohMonoidal hq D
  have := isEquivalence_underlyingToColours CY
  have := isEquivalence_underlyingToColours CD
  have hY := isPerfectArtinStack_prod_of_perfect (isPerfectArtinStack_classifyingStack hη) hD
  obtain ⟨Γ, ⟨adjC⟩, ⟨er⟩⟩ := exists_adjunction_homotopyColours (C := CD) (D := CY)
    (isSymMonFunctor_pullback hq (Prestack.prod.snd Z D)) adj
  let F := pullbackColourMap hq (Prestack.prod.snd Z D)
  let adjF : F ⊣ Γ := adjC
  have := isIso_colourUnit_prodSnd hq hη adj adjF
  have hpf := satisfiesProjectionFormula_pullback hq (fun R => isSymmetricMonoidal_modProj R)
    exists_isPresentable_moduleCategory (fun R => isStableCategory_moduleCategory R)
    (fun R K hK => isCompatibleWithColimitsOfShape_modProj R K hK) exists_adjunction_baseChange
    (Prestack.prod.snd Z D) hY hD adj
  have : ∀ A, IsIso (adjF.unit.app A) := fun A =>
    have := isIso_projectionMap _ adj hpf adjF A (𝟙_ _)
    CategoryTheory.Adjunction.isIso_unit_app_of_isIso_projectionMap adjF A
  have : IsIso adjF.unit := NatIso.isIso_of_isIso_app _
  let UY := underlyingToColours CY
  let UD := underlyingToColours CD
  let P := underlyingFunctor (C := CD) (D := CY)
    (isSymMonFunctor_pullback hq (Prestack.prod.snd Z D))
  let i : HoCat.functor P ⋙ UY ≅ UD ⋙ F :=
    (underlyingToColoursIso (C := CD) (D := CY)
      (isSymMonFunctor_pullback hq (Prestack.prod.snd Z D))).symm
  refine ⟨((Functor.FullyFaithful.ofFullyFaithful UD).whiskeringRight _).preimageIso ?_⟩
  exact Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ er.symm ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight i _ ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft UD (asIso adjF.unit).symm ≪≫ UD.rightUnitor ≪≫ UD.leftUnitor.symm

/-- A coreflection followed by an equivalence is one, and right adjoint to a retraction of its
left adjoint it takes to the identity. -/
theorem exists_coreflection_twist {C D : SSet.QCat.{u}} {P₀ : D ⟶ C} {G : C ⟶ D}
    (a₀ : Bicategory.Adjunction P₀ G) (hj : Nonempty (HoCat.functor P₀ ⋙ HoCat.functor G ≅ 𝟭 _))
    {tN tM : C ⟶ C} (h₁ : AreNaturallyEquivalent (tN ≫ tM).hom (𝟙 C : C ⟶ C).hom)
    (h₂ : AreNaturallyEquivalent (tM ≫ tN).hom (𝟙 C : C ⟶ C).hom) :
    Nonempty (Bicategory.Adjunction (P₀ ≫ tN) (tM ≫ G)) ∧
      Nonempty (HoCat.functor (P₀ ≫ tN) ⋙ HoCat.functor (tM ≫ G) ≅ 𝟭 _) ∧
      ∀ {S : C ⟶ D} {P : D ⟶ C}, InfinityCat.Adjunction S P →
        AreNaturallyEquivalent ((P₀ ≫ tN) ≫ S).hom (𝟙 D : D ⟶ D).hom →
        AreNaturallyEquivalent (P ≫ tM ≫ G).hom (𝟙 D : D ⟶ D).hom := by
  have : Quasicategory C.obj := C.property
  have : Quasicategory D.obj := D.property
  obtain ⟨i₁⟩ := nonempty_iso_of_areNaturallyEquivalent h₁
  obtain ⟨i₂⟩ := nonempty_iso_of_areNaturallyEquivalent h₂
  let E := Bicategory.Equivalence.mkOfAdjointifyCounit i₁.symm i₂
  let b₀ : Bicategory.Adjunction tN tM :=
    ⟨E.unit.hom, E.counit.hom, E.left_triangle_hom, E.right_triangle_hom⟩
  let a := a₀.comp b₀
  refine ⟨⟨a⟩, ?_, fun {S} {P} adjP hl => ?_⟩
  · obtain ⟨j⟩ := hj
    have h : AreNaturallyEquivalent ((P₀ ≫ tN) ≫ tM ≫ G).hom (P₀ ≫ G).hom := by
      have := (h₁.comp_left P₀.hom).comp_right G.hom
      change AreNaturallyEquivalent ((P₀.hom ≫ tN.hom ≫ tM.hom) ≫ G.hom)
        ((P₀.hom ≫ 𝟙 C.obj) ≫ G.hom) at this
      change AreNaturallyEquivalent ((P₀.hom ≫ tN.hom) ≫ tM.hom ≫ G.hom) (P₀.hom ≫ G.hom)
      simpa only [Category.assoc, Category.comp_id, Category.id_comp] using this
    obtain ⟨θ⟩ := nonempty_iso_of_areNaturallyEquivalent h
    exact ⟨eqToIso (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _)).symm ≪≫
      InfinityCat.TwoCells.toHo.mapIso θ ≪≫
        eqToIso (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _)) ≪≫ j⟩
  obtain ⟨b⟩ := (InfinityCat.Adjunction.nonempty_iff_bicategory _ _).1 ⟨adjP⟩
  obtain ⟨i⟩ := nonempty_iso_of_areNaturallyEquivalent hl
  obtain ⟨c⟩ := (a.comp b).nonempty_of_isoLeft i
  let r := Bicategory.conjugateIsoEquiv c (Bicategory.Adjunction.id _) (Iso.refl _)
  exact areNaturallyEquivalent_of_isIso r.hom (hm := r.isIso_hom)

include hq in
/-- A sheaf of class one and a unit. -/
theorem nonempty_iso_unit_of_sheafClass_eq_one {Y : Prestack k}
    {x : (QCoh Y : SSet.{u + 1}) _⦋0⦌} (hx : sheafClass x = 1) :
    Nonempty (objColour (C := qcohMonoidal hq Y) x ≅ 𝟙_ _) :=
  CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 hx

include hq in
/-- Tensoring with sheaves of inverse classes, one after the other, is the identity. -/
theorem areNaturallyEquivalent_tensor_of_mul_eq_one {Y : Prestack k}
    {x y : (QCoh Y : SSet.{u + 1}) _⦋0⦌} (hxy : sheafClass x * sheafClass y = 1)
    {T : (QCoh Y : SSet.{u + 1}) ⊗ (QCoh Y : SSet.{u + 1}) ⟶ (QCoh Y : SSet.{u + 1})}
    (hT : (qcohMonoidal hq Y).IsTensorProduct T) :
    AreNaturallyEquivalent ((lift (𝟙 _) (SSet.const x) ≫ T) ≫ lift (𝟙 _) (SSet.const y) ≫ T)
      (𝟙 (QCoh Y : SSet.{u + 1})) := by
  obtain ⟨e⟩ := CategoryTheory.toSkeleton_eq_toSkeleton_iff.1
    ((CategoryTheory.Skeleton.toSkeleton_tensorObj _ _).trans hxy)
  exact LanglandsSpectral.RankOne.areNaturallyEquivalent_tensor_const_comp
    (C := qcohMonoidal hq Y) hT e

/-- Tensoring with a unit object is the identity. -/
theorem areNaturallyEquivalent_tensor_unit {C : SymmetricMonoidalInfinityCategory.{u}}
    {T : (underlying C.proj : SSet.{u}) ⊗ (underlying C.proj : SSet.{u}) ⟶
      (underlying C.proj : SSet.{u})} (hT : C.IsTensorProduct T)
    {x : (underlying C.proj : SSet.{u}) _⦋0⦌} (i : objColour x ≅ 𝟙_ _) :
    AreNaturallyEquivalent (lift (𝟙 _) (SSet.const x) ≫ T) (𝟙 (underlying C.proj : SSet.{u})) := by
  have : Quasicategory (underlying C.proj : SSet.{u}) := C.underlyingQCat.property
  exact (areNaturallyEquivalent_tensor_const_mul hT ((i ⊗ᵢ Iso.refl _) ≪≫ λ_ _)).symm.trans
    (LanglandsSpectral.RankOne.areNaturallyEquivalent_tensor_const_comp hT ((i ⊗ᵢ i) ≪≫ λ_ _))

include hq in
/-- Tensoring with a sheaf of class one is the identity. -/
theorem areNaturallyEquivalent_tensor_of_eq_one {Y : Prestack k}
    {x : (QCoh Y : SSet.{u + 1}) _⦋0⦌} (hx : sheafClass x = 1)
    {T : (QCoh Y : SSet.{u + 1}) ⊗ (QCoh Y : SSet.{u + 1}) ⟶ (QCoh Y : SSet.{u + 1})}
    (hT : (qcohMonoidal hq Y).IsTensorProduct T) :
    AreNaturallyEquivalent (lift (𝟙 _) (SSet.const x) ≫ T) (𝟙 (QCoh Y : SSet.{u + 1})) :=
  areNaturallyEquivalent_tensor_unit (C := qcohMonoidal hq Y) hT
    (nonempty_iso_unit_of_sheafClass_eq_one hq hx).some

include hq hη hD adj in
/-- **One weight**: the twisted pushforward `w` has a fully faithful left adjoint, and takes
pushforward along the section of a point to the identity. -/
theorem exists_twisted_section
    {T : (QCoh (Prestack.prod Z D) : SSet.{u + 1}) ⊗ (QCoh (Prestack.prod Z D) : SSet.{u + 1}) ⟶
      (QCoh (Prestack.prod Z D) : SSet.{u + 1})}
    (hT : (qcohMonoidal hq (Prestack.prod Z D)).IsTensorProduct T) (v : (SheafClasses Z)ˣ)
    {M : (QCoh (Prestack.prod Z D) : SSet.{u + 1}) _⦋0⦌}
    (hM : sheafClass M = pullbackClass (Prestack.prod.fst Z D) (Units.val v))
    (π : Prestack.point k ⟶ Z) (hπ : pullbackClass π (Units.val v) = 1) :
    ∃ (l : underlyingQCat (qcohMonoidal hq D) ⟶ underlyingQCat
        (qcohMonoidal hq (Prestack.prod Z D)))
      (w : underlyingQCat (qcohMonoidal hq (Prestack.prod Z D)) ⟶
          underlyingQCat (qcohMonoidal hq D)),
      w.hom = (lift (𝟙 _) (SSet.const M) ≫ T) ≫ G.hom ∧
      Nonempty (Bicategory.Adjunction l w) ∧
      Nonempty (HoCat.functor l ⋙ HoCat.functor w ≅ 𝟭 _) ∧
      ∀ P : underlyingQCat (qcohMonoidal hq D) ⟶
          underlyingQCat (qcohMonoidal hq (Prestack.prod Z D)),
        InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hq (Prestack.prod Z D))
          (D := qcohMonoidal hq D) (isSymMonFunctor_pullback hq
            (Prestack.prod.lift (toPoint D ≫ π) (𝟙 D)))) P →
        AreNaturallyEquivalent (P.hom ≫ w.hom) (𝟙 (QCoh D : SSet.{u + 1})) := by
  have hQ : ∀ U : Prestack k, Quasicategory (QCoh U : SSet.{u + 1}) :=
    fun U => (underlyingQCat (qcohMonoidal hq U)).property
  let Y := Prestack.prod Z D
  let pr := Prestack.prod.snd Z D
  let s : D ⟶ Y := Prestack.prod.lift (toPoint D ≫ π) (𝟙 D)
  obtain ⟨N, hN⟩ := exists_sheafClass_eq (pullbackClass (Prestack.prod.fst Z D) (Units.val v⁻¹))
  have hNM : sheafClass N * sheafClass M = 1 := by
    rw [hN, hM, ← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
  let tM : underlyingQCat (qcohMonoidal hq Y) ⟶ underlyingQCat (qcohMonoidal hq Y) :=
    ObjectProperty.homMk (lift (𝟙 _) (SSet.const M) ≫ T)
  let tN : underlyingQCat (qcohMonoidal hq Y) ⟶ underlyingQCat (qcohMonoidal hq Y) :=
    ObjectProperty.homMk (lift (𝟙 _) (SSet.const N) ≫ T)
  have hMN : sheafClass M * sheafClass N = 1 := (mul_comm _ _).trans hNM
  obtain ⟨a₀⟩ := (InfinityCat.Adjunction.nonempty_iff_bicategory _ _).1 ⟨adj⟩
  let P₀ := underlyingFunctor (C := qcohMonoidal hq D) (D := qcohMonoidal hq Y)
    (isSymMonFunctor_pullback hq pr)
  obtain ⟨ha, hu, hs⟩ := exists_coreflection_twist a₀
    (nonempty_iso_pullback_prodSnd_pushforward hq hη hD adj) (tN := tN) (tM := tM)
    (areNaturallyEquivalent_tensor_of_mul_eq_one hq hNM hT)
    (areNaturallyEquivalent_tensor_of_mul_eq_one hq hMN hT)
  refine ⟨P₀ ≫ tN, tM ≫ G, rfl, ha, hu, fun P adjP => hs adjP ?_⟩
  obtain ⟨TD, hTD⟩ := Operators.exists_tensorProduct (qcohMonoidal hq D)
  let N' := (underlyingPullback s).app (op ⦋0⦌) N
  have hN' : sheafClass N' = 1 := by
    rw [← pullbackClass_sheafClass, hN, pullbackClass_pullbackClass, Prestack.prod.lift_fst,
      ← pullbackClass_pullbackClass]
    have : pullbackClass π (Units.val v⁻¹) = 1 := by
      have h := congrArg (fun c => c * pullbackClass π (Units.val v⁻¹)) hπ
      simp only [one_mul, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one] at h
      exact h.symm
    rw [this, map_one]
  have h₁ := (areNaturallyEquivalent_pullback_tensor_const hq s N hT hTD).symm.comp_left
    (underlyingPullback pr)
  have h₂ := (areNaturallyEquivalent_tensor_of_eq_one hq hN' hTD).comp_left
    (underlyingPullback pr ≫ underlyingPullback s)
  have h₃ : underlyingPullback pr ≫ underlyingPullback s = 𝟙 (QCoh D : SSet.{u + 1}) := by
    rw [← underlyingPullback_comp, Prestack.prod.lift_snd, underlyingPullback_id]
  rw [Category.comp_id, h₃] at h₂
  rw [← Category.assoc (underlyingPullback pr) (underlyingPullback s), h₃] at h₁
  have key : AreNaturallyEquivalent (underlyingPullback pr ≫
      (lift (𝟙 _) (SSet.const N) ≫ T) ≫ underlyingPullback s) (𝟙 (QCoh D : SSet.{u + 1})) :=
    h₁.trans h₂
  rw [← Category.assoc] at key
  exact key

end SatakeTheory.RankOne.LanglandsSpectral.RK1

end
