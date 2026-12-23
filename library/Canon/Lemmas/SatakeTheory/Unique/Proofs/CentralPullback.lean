import Canon.DerivedGeometry.PrestackProduct
import Canon.Lemmas.DerivedGeometry.Representation.CharacterLine
import Canon.Lemmas.InfinityCat.UniversalMapFactor
import Canon.Lemmas.LanglandsTheory.RepresentationExistence.Proofs.PowerStack
import Canon.Lemmas.SatakeTheory.Unique.CentreProduct
import Canon.Lemmas.SatakeTheory.Unique.Proofs.ClassifyingSheaves
import Canon.Lemmas.SatakeTheory.Unique.Proofs.DegreeZeroTensor
import Canon.Lemmas.SatakeTheory.Unique.Proofs.RepresentationSheaf

/-!
# Sheaves of representations along the action of the centre

For classifying stacks of a group `G` and of its centre `Z` the product is the classifying stack of
`G × Z`, with projections and action induced by the homomorphisms.  So the sheaf of a representation
on which `Z` acts by a character is pulled back along the action to its product with the sheaf of
the character.

## Main definitions

* `SatakeTheory.centralActionMap m`: the action as a map of the product.

## Main results

* `SatakeTheory.pullbackClass_centralActionMap`: the pullback.
-/

noncomputable section

universe u

open CategoryTheory Limits SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
  LanglandsStatement LanglandsTheory
open scoped TensorProduct Simplicial

namespace SatakeTheory

variable {k H Hz : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing Hz]
  [HopfAlgebra k Hz] {i : H →ₐc[k] Hz} {hi : IsCentreInclusion i} {BG BZ : Prestack k}
  {η : classifyingPoints k H ⟶ BG.obj} {ηZ : classifyingPoints k Hz ⟶ BZ.obj}

/-- An action on pairs as a map of the product of prestacks. -/
def centralActionMap (m : Over.mk (pullback.fst BG.proj BZ.proj ≫ BG.proj) ⟶ BG.obj) :
    Prestack.prod BG BZ ⟶ BG :=
  ObjectProperty.homMk (Over.homMk m.left ((Over.w m).trans pullback.condition))

/-- The pairs of trivial torsors as the classifying map of the product. -/
def productClassifyingMap (η : classifyingPoints k H ⟶ BG.obj)
    (ηZ : classifyingPoints k Hz ⟶ BZ.obj) :
    classifyingPoints k (H ⊗[k] Hz) ⟶ (Prestack.prod BG BZ).obj :=
  baseProd.lift (classifyingPointsMap (FDComod.includeLeftBialgHom k H Hz) ≫ η)
    (classifyingPointsMap (FDComod.includeRightBialgHom k H Hz) ≫ ηZ)

/-- **The product of the classifying stacks is that of the product.** -/
theorem isClassifyingStack_productClassifyingMap [CharZero k] (hη : IsClassifyingStack k H η)
    (hηZ : IsClassifyingStack k Hz ηZ) :
    IsClassifyingStack k (H ⊗[k] Hz) (productClassifyingMap η ηZ) :=
  isClassifyingStack_lift hη hηZ (bijective_pointsPair_tensor Hz)

/-- The first projection is induced by the first inclusion. -/
theorem isInducedClassifyingMap_fst (hη : IsClassifyingStack k H η) :
    IsInducedClassifyingMap (FDComod.includeLeftBialgHom k H Hz) (productClassifyingMap η ηZ) η
      (Prestack.prod.fst BG BZ) := by
  have := hη.1.innerFibration
  have e : (productClassifyingMap η ηZ).left ≫ (Prestack.prod.fst BG BZ).hom.left =
      (classifyingPointsMap (FDComod.includeLeftBialgHom k H Hz)).left ≫ η.left :=
    pullback.lift_fst _ _ _
  unfold IsInducedClassifyingMap
  rw [e]
  exact CatTransfer.areNaturallyEquivalentOver_rfl _

/-- The second projection is induced by the second inclusion. -/
theorem isInducedClassifyingMap_snd (hηZ : IsClassifyingStack k Hz ηZ) :
    IsInducedClassifyingMap (FDComod.includeRightBialgHom k H Hz) (productClassifyingMap η ηZ) ηZ
      (Prestack.prod.snd BG BZ) := by
  have := hηZ.1.innerFibration
  have e : (productClassifyingMap η ηZ).left ≫ (Prestack.prod.snd BG BZ).hom.left =
      (classifyingPointsMap (FDComod.includeRightBialgHom k H Hz)).left ≫ ηZ.left :=
    pullback.lift_snd _ _ _
  unfold IsInducedClassifyingMap
  rw [e]
  exact CatTransfer.areNaturallyEquivalentOver_rfl _

/-- **The action of the centre is induced by multiplication.** -/
theorem isInducedClassifyingMap_centralActionMap (hη : IsClassifyingStack k H η)
    {m : Over.mk (pullback.fst BG.proj BZ.proj ≫ BG.proj) ⟶ BG.obj}
    (hm : IsCentralAction η ηZ hi m) :
    IsInducedClassifyingMap (centreComul hi) (productClassifyingMap η ηZ) η
      (centralActionMap m) := by
  have := animatedAlgebras.quasicategory k
  let t := (ClassicalPrestack.animatedPointsMap (classifyingTensor k H Hz)).left
  have e₀ : t ≫ classifyingPair η ηZ = (productClassifyingMap η ηZ).left := by
    refine pullback.hom_ext ?_ ?_
    · refine (Category.assoc _ _ _).trans ((congrArg (t ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
      exact (pullback.lift_fst _ _ _).symm
    · refine (Category.assoc _ _ _).trans ((congrArg (t ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
      exact (pullback.lift_snd _ _ _).symm
  have key := CatTransfer.areNaturallyEquivalentOver_comp_left t hm.2.2
  have e₁ : t ≫ (ClassicalPrestack.animatedPointsMap
      (classifyingMap (centreMultiplication hi))).left =
        (classifyingPointsMap (centreComul hi)).left :=
    congrArg (fun f => f.left) (classifyingTensor_centreMultiplication hi)
  rw [← Category.assoc, ← Category.assoc, e₀, e₁] at key
  exact key

variable {M : ComoduleComplex k H} {g : Hz} (hg : IsGroupLikeElem k g)

/-- When the centre acts by a character the coaction along multiplication is the coaction times the
character. -/
theorem lTensor_centreComul (hi : IsCentreInclusion i)
    (hMg : ∀ v, (i : H →ₗ[k] Hz).lTensor M.toComod.carrier (M.toComod.coact v) = v ⊗ₜ[k] g)
    (x : M.toComod.carrier) :
    (centreComul hi : H →ₗ[k] H ⊗[k] Hz).lTensor M.toComod.carrier (M.toComod.coact x) =
      TensorProduct.assoc k _ _ _ (M.toComod.coact x ⊗ₜ[k] g) := by
  have e : (centreComul hi : H →ₗ[k] H ⊗[k] Hz) =
      (i : H →ₗ[k] Hz).lTensor H ∘ₗ CoalgebraStruct.comul :=
    LinearMap.ext (centreComul_apply hi)
  have h : ∀ z : M.toComod.carrier ⊗[k] H,
      ((i : H →ₗ[k] Hz).lTensor H).lTensor M.toComod.carrier
          (TensorProduct.assoc k _ _ _ (M.toComod.coact.rTensor H z)) =
        TensorProduct.assoc k _ _ _ (M.toComod.coact.rTensor Hz
          ((i : H →ₗ[k] Hz).lTensor M.toComod.carrier z)) := fun z => by
    induction z with
    | zero => simp only [map_zero]
    | add z z' hz hz' => simp only [map_add, hz, hz']
    | tmul v r =>
      rw [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul]
      induction M.toComod.coact v with
      | zero => simp only [TensorProduct.zero_tmul, map_zero]
      | add w w' hw hw' => simp only [TensorProduct.add_tmul, map_add, hw, hw']
      | tmul w s => rfl
  rw [e, LinearMap.lTensor_comp, LinearMap.comp_apply]
  refine (congrArg _ (M.toComod.coassoc_apply x).symm).trans ((h _).trans ?_)
  rw [hMg, LinearMap.rTensor_tmul]

/-- A representation on which the centre acts by a character is, over `G × Z` acting through the
multiplication, the external product with the character. -/
theorem nonempty_tensorPoint_iso_restrict_centreComul (hi : IsCentreInclusion i)
    [Module.Finite k M.toComod.carrier] (hM : M.deg 0 = ⊤)
    (hMg : ∀ v, (i : H →ₗ[k] Hz).lTensor M.toComod.carrier (M.toComod.coact v) = v ⊗ₜ[k] g) :
    Nonempty (ComoduleTuple.tensorPoint ![M.restrict (FDComod.includeLeftBialgHom k H Hz),
        (characterLine g hg 0).restrict (FDComod.includeRightBialgHom k H Hz)] ≅
      ComoduleTuple.point (M.restrict (centreComul hi))) := by
  have : Module.Finite k (M.restrict (FDComod.includeLeftBialgHom k H Hz)).toComod.carrier := ‹_›
  have : Module.Finite k ((characterLine g hg 0).restrict
    (FDComod.includeRightBialgHom k H Hz)).toComod.carrier := inferInstanceAs (Module.Finite k k)
  have hg₀ : (characterLine g hg 0).deg 0 = ⊤ :=
    (if_pos rfl : (if (0 : ℤ) = 0 then (⊤ : Submodule k k) else ⊥) = ⊤)
  refine nonempty_tensorPoint_iso hM hg₀ hM (TensorProduct.rid k M.toComod.carrier)
    fun (x : M.toComod.carrier) (y : k) => ?_
  have h : ∀ z : M.toComod.carrier ⊗[k] H,
      TensorProduct.map (TensorProduct.rid k M.toComod.carrier).toLinearMap
          (LinearMap.mul' k (H ⊗[k] Hz))
        (TensorProduct.tensorTensorTensorComm k _ _ _ _
          ((FDComod.includeLeftBialgHom k H Hz : H →ₗ[k] H ⊗[k] Hz).lTensor M.toComod.carrier z ⊗ₜ
            (y ⊗ₜ[k] ((1 : H) ⊗ₜ[k] g)))) =
        y • TensorProduct.assoc k _ _ _ (z ⊗ₜ[k] g) := fun z => by
    induction z with
    | zero => simp only [map_zero, TensorProduct.zero_tmul, smul_zero]
    | add z z' hz hz' => simp only [map_add, TensorProduct.add_tmul, smul_add, hz, hz']
    | tmul v r =>
      refine (show _ = (y • v) ⊗ₜ[k] ((r ⊗ₜ[k] (1 : Hz)) * ((1 : H) ⊗ₜ[k] g)) from rfl).trans ?_
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rfl
  refine Eq.trans ?_ (h (M.toComod.coact x)).symm
  rw [← lTensor_centreComul hi hMg x]
  exact (congrArg ((centreComul hi : H →ₗ[k] H ⊗[k] Hz).lTensor M.toComod.carrier)
    (map_smul M.toComod.coact y x)).trans (map_smul _ _ _)

/-- **Pullback along the action of the centre**: the sheaf of a representation on which the centre
acts by a character becomes its product with the sheaf of the character. -/
theorem pullbackClass_centralActionMap [CharZero k] (hη : IsClassifyingStack k H η)
    (hηZ : IsClassifyingStack k Hz ηZ)
    {m : Over.mk (pullback.fst BG.proj BZ.proj ≫ BG.proj) ⟶ BG.obj}
    (hm : IsCentralAction η ηZ hi m) [Module.Finite k M.toComod.carrier] (hM : M.deg 0 = ⊤)
    (hMg : ∀ v, (i : H →ₗ[k] Hz).lTensor M.toComod.carrier (M.toComod.coact v) = v ⊗ₜ[k] g)
    {c : SheafClasses BG} {l : SheafClasses BZ} (hc : IsRepresentationClass η M c)
    (hl : IsRepresentationClass ηZ (characterLine g hg 0) l) :
    pullbackClass (centralActionMap m) c =
      pullbackClass (Prestack.prod.fst BG BZ) c * pullbackClass (Prestack.prod.snd BG BZ) l := by
  have hP := isClassifyingStack_productClassifyingMap hη hηZ
  obtain ⟨r, hr, -, hmul⟩ := exists_isRepresentationClass hP
  rw [IsRepresentationClass.unique hP
      (hc.pullbackClass (isInducedClassifyingMap_centralActionMap hη hm)) (hr _),
    IsRepresentationClass.unique hP (hc.pullbackClass (isInducedClassifyingMap_fst hη)) (hr _),
    IsRepresentationClass.unique hP (hl.pullbackClass (isInducedClassifyingMap_snd hηZ)) (hr _)]
  exact hmul _ _ _ (nonempty_tensorPoint_iso_restrict_centreComul hg hi hM hMg)

end SatakeTheory

end
