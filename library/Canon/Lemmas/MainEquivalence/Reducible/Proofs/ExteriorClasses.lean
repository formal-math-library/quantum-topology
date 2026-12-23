import Canon.Lemmas.CategoryTheory.TensorInverse
import Canon.Lemmas.LanglandsSpectral.RK1.DerivedPointClass.Proofs.ClassData
import Canon.Lemmas.LanglandsSpectral.RK1.Proofs.ProductDetect
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.SheafPullback
import Canon.Lemmas.SatakeTheory.Existence.Representations.DegreeZero
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.CharacterRepresentations
import Canon.Lemmas.SatakeTheory.Unique.Proofs.CentralPullback
import Canon.Lemmas.SatakeTheory.Unique.Proofs.WeightClasses
import Canon.MainEquivalence.RightInvariants

/-!
# Exterior products of representations as sheaves

The sheaf of an exterior product of representations, on the product of the classifying stacks, is
the exterior product of the sheaves.  Characters of the multiplicative group are invertible sheaves.

## Main results

* `MainEquivalence.isRepresentationClass_externalTensor`: exterior products.
* `MainEquivalence.isUnit_of_isRepresentationClass`: characters.
* `MainEquivalence.faithful_pullbackColourMap_fst`: inverse images along projections.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory DerivedGeometry DerivedGeometry.Prestack InfinityCat
  LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory SatakeTheory.CoarseFunctor

namespace MainEquivalence

section Graph

variable {k A H : Type u} [Field k] [CommRing A] [HopfAlgebra k A] [CommRing H] [HopfAlgebra k H]
  (π : H →ₐc[k] A) (g : GroupLike k A)

/-- The first part of the inclusion of a graph. -/
theorem graphHom_comp_includeLeft :
    (graphHom π g).comp (FDComod.includeLeftBialgHom k H (AddMonoidAlgebra k ℤ)) = π :=
  BialgHom.ext fun h => by
    change π h * groupLikeHom g⁻¹ 1 = π h
    rw [map_one, mul_one]

/-- The second part of the inclusion of a graph. -/
theorem graphHom_comp_includeRight :
    (graphHom π g).comp (FDComod.includeRightBialgHom k H (AddMonoidAlgebra k ℤ)) =
      groupLikeHom g⁻¹ :=
  BialgHom.ext fun h => by
    change π 1 * groupLikeHom g⁻¹ h = groupLikeHom g⁻¹ h
    rw [map_one, one_mul]

end Graph

/-- Products with an invertible object are faithful. -/
theorem faithful_tensorLeft_of_isUnit {C : Type*} [Category* C] [MonoidalCategory C] {X : C}
    (h : IsUnit (toSkeleton X)) : (tensorLeft X).Faithful := by
  obtain ⟨_, ⟨e₁⟩, ⟨e₂⟩⟩ := (isUnit_toSkeleton_iff X).1 h
  have := isEquivalence_tensorLeft_of_tensorIso e₁ e₂
  infer_instance

variable {k : Type u} [Field k] [CharZero k]

section Classes

variable {H L : Type u} [CommRing H] [HopfAlgebra k H] [CommRing L] [HopfAlgebra k L]
  {BG BL : Prestack k} {η : classifyingPoints k H ⟶ BG.obj} {ηL : classifyingPoints k L ⟶ BL.obj}

/-- **Exterior products of representations** have exterior products of classes. -/
theorem isRepresentationClass_externalTensor (hη : IsClassifyingStack k H η)
    (hηL : IsClassifyingStack k L ηL) {V : FDComod.{u, u} k H} {W : FDComod.{u, u} k L}
    {c : SheafClasses BG} (hc : IsRepresentationClass η (degreeZero V) c) {d : SheafClasses BL}
    (hd : IsRepresentationClass ηL (degreeZero W) d) :
    IsRepresentationClass (productClassifyingMap η ηL) (degreeZero (FDComod.externalTensor V W))
      (pullbackClass (prod.fst BG BL) c * pullbackClass (prod.snd BG BL) d) := by
  have hΓ := isClassifyingStack_productClassifyingMap hη hηL
  obtain ⟨χ, hχ, -, hmul⟩ := exists_isRepresentationClass hΓ
  have h₁ := (hc.pullbackClass (isInducedClassifyingMap_fst (ηZ := ηL) hη)).unique hΓ
    (hχ (degreeZero (FDComod.corestrictObj _ V)))
  have h₂ := (hd.pullbackClass (isInducedClassifyingMap_snd (η := η) hηL)).unique hΓ
    (hχ (degreeZero (FDComod.corestrictObj _ W)))
  rw [h₁, h₂, ← hmul _ _ (degreeZero (FDComod.externalTensor V W))
    (nonempty_tensorPoint_iso rfl rfl rfl (LinearEquiv.refl k _) fun x y => rfl)]
  exact hχ _

/-- **Exterior products of sheaves** of representations. -/
theorem isRepresentationClass_tensorObj [SSet.Quasicategory (DGAlgebra k)]
    {hm : IsCoCartesianFamily (moduleFamilyProj k)} (hη : IsClassifyingStack k H η)
    (hηL : IsClassifyingStack k L ηL) {V : FDComod.{u, u} k H} {W : FDComod.{u, u} k L}
    {E : ColoursQCoh hm BG} (hE : IsRepresentationClass η (degreeZero V) (toSkeleton E))
    {F : ColoursQCoh hm BL} (hF : IsRepresentationClass ηL (degreeZero W) (toSkeleton F)) :
    IsRepresentationClass (productClassifyingMap η ηL) (degreeZero (FDComod.externalTensor V W))
      (toSkeleton ((pullbackColourMap hm (prod.snd BG BL)).obj F ⊗
        (pullbackColourMap hm (prod.fst BG BL)).obj E)) := by
  rw [Skeleton.toSkeleton_tensorObj, RK1.toSkeleton_pullbackColourMap,
    RK1.toSkeleton_pullbackColourMap, mul_comm]
  exact isRepresentationClass_externalTensor hη hηL hE hF

/-- **Characters are invertible.** -/
theorem isUnit_of_isRepresentationClass {θ : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ BL.obj}
    (hθ : IsClassifyingStack k (AddMonoidAlgebra k ℤ) θ) {n : ℤ} {c : SheafClasses BL}
    (hc : IsRepresentationClass θ (degreeZero (characterComodule (AddMonoidAlgebra.single n (1 : k))
      (AddMonoidAlgebra.isGroupLikeElem_single_one _))) c) : IsUnit c := by
  obtain ⟨E, hE⟩ := exists_weightClass hθ
  rw [hc.unique hθ (hE n _ (isWeightLine_characterComodule _))]
  exact (Group.isUnit _).map E

end Classes

/-- **Inverse images along projections** are faithful. -/
theorem faithful_pullbackColourMap_fst [SSet.Quasicategory (DGAlgebra k)]
    {hm : IsCoCartesianFamily (moduleFamilyProj k)} {Y Z : Prestack k} (b : point k ⟶ Z) :
    (pullbackColourMap hm (prod.fst Y Z)).Faithful := by
  let s := prod.lift (𝟙 Y) (toPoint Y ≫ b)
  have := isEquivalence_pullbackColourMap_id (hm := hm) Y
  have : (pullbackColourMap hm (prod.fst Y Z) ⋙ pullbackColourMap hm s).Faithful :=
    Functor.Faithful.of_iso (pullbackColourMapOfEq hm (prod.lift_fst _ _ : s ≫ _ = 𝟙 Y))
  exact Functor.Faithful.of_comp _ (pullbackColourMap hm s)

end MainEquivalence

end
