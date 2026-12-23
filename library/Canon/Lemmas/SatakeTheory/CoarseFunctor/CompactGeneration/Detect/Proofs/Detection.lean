import Canon.Lemmas.MicrolocalSheaf.Assembly.DerivedStalk
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Bundles.GoodConnection
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Detect.Retract
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Joint.Proofs.DerivedInverseImage
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Spencer.FormArrows

/-!
# Detection of complexes of modules over the operators

Let a Lie–Rinehart algebra `L` over `S` act by derivations on an algebra `C` over `S`, and let it
kill the functions of an algebra `B` in `C`.  Let two complexes of modules over the operators of `S`
and `B` have isomorphic derived inverse images on `C`.  If the forms on `L` with values in the
tensor product of `C` with the first one are exact and modules over `B` embed in their base change
to `C`, then the second complex is zero.

## Main results

* `SatakeTheory.CoarseFunctor.Detect.isFormExact_of_iso`: exactness in the derived category.
* `SatakeTheory.CoarseFunctor.Detect.isZero_of_isFormExact`: the detection.
-/

universe u

noncomputable section

open CategoryTheory ClassicalLanglands DerivedGeometry DerivedGeometry.SmoothCrystals
open SatakeTheory.CoarseFunctor.Point SatakeTheory.CoarseFunctor.Joint
open scoped TensorProduct

attribute [local instance] SatakeTheory.CoarseFunctor.Point.tensorLieRingModule

namespace SatakeTheory.CoarseFunctor.Detect

section Functions

variable {A : Type u} [CommRing A] {L : Type u} [LieRing L] [Module A L] [LieRingModule L A]
  [LieRinehartRing A L] {N : Type u} [AddCommGroup N] [Module A N] [LieRingModule L N]
  [IsFlatConnection A L N]

/-- Forms with values in the tensor product with the functions. -/
theorem isFormExact_lTensor_functions (δ : Module.End A N) :
    IsFormExact L (δ.lTensor A) ↔ IsFormExact L δ := by
  have h : IsHorizontalMap L (δ.lTensor A) δ (TensorProduct.lid A N).toLinearMap := by
    refine ⟨fun x t => ?_, fun t => ?_⟩
    · induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul a n => simp [IsFlatConnection.lie_smul]
      | add s t hs ht => simp only [lie_add, map_add, hs, ht]
    · induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul a n => simp
      | add s t hs ht => simp only [map_add, hs, ht]
  exact ⟨fun hδ => hδ.of_retract h.symm h (TensorProduct.lid A N).apply_symm_apply,
    fun hδ => hδ.of_retract h h.symm (TensorProduct.lid A N).symm_apply_apply⟩

end Functions

variable {k S B C L : Type u} [CommRing k] [CommRing S] [CommRing B] [CommRing C] [Algebra k S]
  [Algebra k B] [Algebra k C] [Algebra S C] [Algebra B C] [IsScalarTower k S C]
  [IsScalarTower k B C] [LieRing L] [LieAlgebra k L] [Module S L] [Module.Finite S L]
  [Module.Projective S L] [LieRingModule L S] [LieRinehartRing S L] [LieRinehartAlgebra k S L]
  [LieRingModule L C] [IsFlatConnection S L C]

section Transport

open DerivedCategory

/-- Exactness of forms with values in a complex depends on its class in the derived category. -/
theorem isFormExact_of_iso {A D : Type u} [CommRing A] [Module A L] [Module.Finite A L]
    [Module.Projective A L] [LieRingModule L A] [LieRinehartRing A L] [Ring D]
    [HasDerivedCategory.{u} (ModuleCat.{u} D)] {ρ : FieldAction A L D}
    {K K' : CochainComplex (ModuleCat.{u} D) ℤ} (e : Q.obj K ≅ Q.obj K')
    (h : IsFormExact L (ρ.map (sumDiff K).hom)) : IsFormExact L (ρ.map (sumDiff K').hom) := by
  rw [← isFormExact_lTensor_functions] at h ⊢
  refine (Spencer.isFormExact_iff ρ A K').2 fun n a => ?_
  have h₀ := (Spencer.isFormExact_iff ρ A K).1 h n (a ≫ (shiftFunctor _ n).map e.inv)
  rw [← cancel_mono ((shiftFunctor _ n).map e.inv), h₀, Limits.zero_comp]

end Transport

variable [HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k S))]
  [HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k B))]
  [HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k C))]
  [∀ n, Module.Finite S (PrincipalParts k S n)] [∀ n, Module.Projective S (PrincipalParts k S n)]
  [∀ n, Module.Finite B (PrincipalParts k B n)] [∀ n, Module.Projective B (PrincipalParts k B n)]

open CochainComplex DerivedCategory in
/-- **Detection of complexes of modules over the operators.** -/
theorem isZero_of_isFormExact (hC : ∀ (x : L) (c c' : C), ⁅x, c * c'⁆ = ⁅x, c⁆ * c' + c * ⁅x, c'⁆)
    (hB : ∀ (x : L) (b : B), ⁅x, algebraMap B C b⁆ = 0)
    (hpure : ∀ (M : Type u) [AddCommGroup M] [Module B M] (m : M), (1 : C) ⊗ₜ[B] m = 0 → m = 0)
    {G : DerivedCategory (ModuleCat.{u} (differentialOperators k S)) ⥤
      DerivedCategory (ModuleCat.{u} (differentialOperators k C))}
    (hG : IsDerivedInverseImage k S C G)
    {G' : DerivedCategory (ModuleCat.{u} (differentialOperators k B)) ⥤
      DerivedCategory (ModuleCat.{u} (differentialOperators k C))}
    (hG' : IsDerivedInverseImage k B C G')
    {X : DerivedCategory (ModuleCat.{u} (differentialOperators k S))}
    {Y : DerivedCategory (ModuleCat.{u} (differentialOperators k B))} (e : G.obj X ≅ G'.obj Y)
    (h : ∀ K : CochainComplex (ModuleCat.{u} (differentialOperators k S)) ℤ,
      Nonempty (Q.obj K ≅ X) →
        IsFormExact L (((operatorAction k S L).map (sumDiff K).hom).lTensor C)) :
    Limits.IsZero Y := by
  obtain ⟨a⟩ := hG
  obtain ⟨b⟩ := hG'
  let K := (SemifreeResolution.functor (differentialOperators k S)).obj (Q.objPreimage X)
  let P := (SemifreeResolution.functor (differentialOperators k B)).obj (Q.objPreimage Y)
  have := SemifreeResolution.quasiIso_augmentation_app (differentialOperators k S) (Q.objPreimage X)
  have := SemifreeResolution.quasiIso_augmentation_app (differentialOperators k B) (Q.objPreimage Y)
  let eK : Q.obj K ≅ X :=
    asIso (Q.map ((SemifreeResolution.augmentation _).app (Q.objPreimage X))) ≪≫
      Q.objObjPreimageIso X
  let eP : Q.obj P ≅ Y :=
    asIso (Q.map ((SemifreeResolution.augmentation _).app (Q.objPreimage Y))) ≪≫
      Q.objObjPreimageIso Y
  let e' : Q.obj (((inverseImage k S C).mapHomologicalComplex _).obj K) ≅
      Q.obj (((inverseImage k B C).mapHomologicalComplex _).obj P) :=
    (a.app (Q.objPreimage X)).symm ≪≫ G.mapIso (Q.objObjPreimageIso X) ≪≫ e ≪≫
      G'.mapIso (Q.objObjPreimageIso Y).symm ≪≫ b.app (Q.objPreimage Y)
  have hP : P.Acyclic := acyclic_of_isFormExact k S hC hB hpure P
    (isFormExact_of_iso e' (isFormExact_inverseImage k hC K (h K ⟨eK⟩)))
  exact ((isZero_Q_obj_iff_exactAt P).2 hP).of_iso eP.symm

end SatakeTheory.CoarseFunctor.Detect

end
