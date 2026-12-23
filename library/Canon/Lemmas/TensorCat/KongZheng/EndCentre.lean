/-
The centre of the category of bimodule endofunctors.
-/
import Canon.Lemmas.DrinfeldCenter.Transport
import Canon.Lemmas.TensorCat.DoubleCentralizer.Multifusion
import Canon.Lemmas.TensorCat.KongZheng.DualMultifusion
import Canon.Lemmas.TensorCat.KongZheng.EndEquivalence
import Canon.Lemmas.TensorCat.KongZheng.EndMultifusion
import Canon.Lemmas.TensorCat.KongZheng.Faithful
import Canon.Lemmas.TensorCat.KongZheng.IndecomposableTransfer
import Canon.Lemmas.TensorCat.KongZheng.ProductCentre.Centre
import Canon.Lemmas.TensorCat.KongZheng.ProductPresentation
import Canon.Lemmas.TensorCat.KongZheng.UniverseLift
import Canon.Lemmas.TensorCat.WittRelation.CenterMop
import Canon.TensorCat.BimoduleEndBimodule

/-!
# The centre of the category of bimodule endofunctors

Let `C` and `D` be indecomposable multifusion categories over an algebraically closed field of
characteristic zero and `M` a nonzero semisimple finite bimodule category between them. Then
`Fun_{C|D}(M, M)` is the opposite of the dual category of `C ⊠ Dᵐᵒᵖ` on `M`, so it is
multifusion and its centre is that of `C ⊠ Dᵐᵒᵖ`, a fusion category of dimension
`dim Z(C) · dim Z(D)`.

* `TensorCat.FinBimodCat.isMultifusion_oppositeEndCat`: the category is multifusion.
* `TensorCat.FinBimodCat.FPdimCat_center_oppositeEndCat`: its centre.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalOpposite

noncomputable section

universe w v u

namespace TensorCat

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]

omit [CharZero k] in
/-- A tensor equivalence respects the dimension of the centre. -/
theorem IsTensorEquivalent.FPdimCat_center_eq {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    {D : Type*} [Category D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    [MonoidalPreadditive D] [MonoidalLinear k D] [IsFusion k (DrinfeldCenter C)]
    (h : IsTensorEquivalent k C D) :
    ∃ _ : IsFusion k (DrinfeldCenter D),
      FPdimCat k (DrinfeldCenter D) = FPdimCat k (DrinfeldCenter C) := by
  have e := (DrinfeldCenter.isBraidedEquivalent_of_isTensorEquivalent
    (DrinfeldCenter.isInherited k C) (DrinfeldCenter.isInherited k D) h).isTensorEquivalent
  have hD := e.isFusion
  exact ⟨hD, (FPdimCat_eq_of_isTensorEquivalent k e).symm⟩

omit [CharZero k] in
/-- The centre of the monoidal opposite of a finite tensor category has the dimension of the
centre. -/
theorem FinTensorCat.FPdimCat_center_mop (D : FinTensorCat.{w, v, u} k)
    [IsFusion k (DrinfeldCenter D.carrier)] [IsFusion k (DrinfeldCenter D.mop.carrier)] :
    FPdimCat k (DrinfeldCenter D.mop.carrier) = FPdimCat k (DrinfeldCenter D.carrier) := by
  let F : DrinfeldCenter D.carrier ⥤ DrinfeldCenter D.mop.carrier :=
    DrinfeldCenter.toMop D.carrier
  let _ : F.Monoidal := DrinfeldCenter.revToMopMonoidal (C := D.carrier)
  have : F.IsEquivalence := (DrinfeldCenter.mopEquivalence D.carrier).isEquivalence_functor
  let _ := mopPreadditiveStructure D.carrier
  let _ := mopLinearStructure D.carrier k
  have := mopFunctor_additive D.carrier
  have := mopFunctor_linear D.carrier k
  have : F.Additive := ⟨fun {X Y f g} => DrinfeldCenter.hom_ext
    ((mopFunctor D.carrier).map_add
      (f := (DrinfeldCenter.forget D.carrier).map f)
      (g := (DrinfeldCenter.forget D.carrier).map g))⟩
  have : F.Linear k := ⟨fun {X Y} f r => DrinfeldCenter.hom_ext
    ((mopFunctor D.carrier).map_smul r ((DrinfeldCenter.forget D.carrier).map f))⟩
  exact (FPdimCat_eq_of_isTensorEquivalent k (isTensorEquivalent_of_functor F)).symm

namespace FinBimodCat

section Large

variable {C D : FinTensorCat.{w, v, v + 1} k} (M : FinBimodCat k C D) [IsSemisimple C.carrier]
  [IsSemisimple D.carrier] [IsSemisimple M.carrier]

/-- The centre of the category of bimodule endofunctors, in the universe of Deligne products. -/
theorem FPdimCat_center_oppositeEndCat_large
    (hC : MonoidalCategory.IsIndecomposable C.carrier)
    (hD : MonoidalCategory.IsIndecomposable D.carrier) (hM : ∃ n : M.carrier, ¬ IsZero n)
    [IsFusion k (DrinfeldCenter C.carrier)] [IsFusion k (DrinfeldCenter D.carrier)] :
    ∃ _ : IsFusion k (DrinfeldCenter M.oppositeEndCat),
      FPdimCat k (DrinfeldCenter M.oppositeEndCat) =
        FPdimCat k (DrinfeldCenter C.carrier) * FPdimCat k (DrinfeldCenter D.carrier) := by
  obtain ⟨A, P, hA, h⟩ := M.exists_isTensorEquivalent_oppositeEndCat
  have := D.isSemisimple_mop
  have := C.isMultifusion_of_isSemisimple
  have := D.isMultifusion_of_isSemisimple
  have := D.mop.isMultifusion_of_isSemisimple
  have := A.isMultifusion_of_isSemisimple
  let _ := P.envelopingModuleAction M
  have := P.actionLinear_envelopingAction M
  have hT := P.isDeligneProduct
  have hDm : MonoidalCategory.IsIndecomposable D.mop.carrier := hD.mop
  -- the centre of `C ⊠ Dᵐᵒᵖ`
  have hA1 : IsFusion k (DrinfeldCenter A.carrier) := by
    obtain ⟨U, R, hU⟩ := exists_simple_retract_unit k hC.1
    obtain ⟨V, S, hV⟩ := exists_simple_retract_unit k hDm.1
    have : Simple (P.functor.obj (U, V)) := hT.simple_obj_multifusion
    exact Column.isFusion_center k (prodRetract P.functor R S)
      (hT.exists_mem_prodRetract R S (Column.exists_mem_of_isIndecomposable k R hC)
        (Column.exists_mem_of_isIndecomposable k S hDm))
  have hDm1 := isFusion_center_of_isIndecomposable k hDm
  have hdim := hT.FPdimCat_center_eq_mul_of_isIndecomposable hC hDm
  -- the dual category
  obtain ⟨m, hm⟩ := P.exists_faithful_obj M hC hD hM
  have := DoubleCentralizer.monoidalPreadditive_moduleEnd_mop k A.carrier M.carrier
  have := DoubleCentralizer.monoidalLinear_moduleEnd_mop k A.carrier M.carrier
  have e := (DoubleCentralizer.isBraidedEquivalent_center_moduleEnd_mop_of_faithful k A.carrier
    M.carrier m hm).isTensorEquivalent
  have hE := e.isFusion
  obtain ⟨h1, h2⟩ := h.FPdimCat_center_eq
  refine ⟨h1, ?_⟩
  rw [h2, ← FPdimCat_eq_of_isTensorEquivalent k e, hdim]
  congr 1
  exact D.FPdimCat_center_mop

end Large

section Small

variable {C D : FinTensorCat.{w, v, v} k} (M : FinBimodCat k C D) [IsSemisimple C.carrier]
  [IsSemisimple D.carrier] [IsSemisimple M.carrier]

omit [IsAlgClosed k] [CharZero k] [IsSemisimple C.carrier] [IsSemisimple D.carrier]
  [IsSemisimple M.carrier] in
/-- The bimodule endofunctors of a small bimodule category are those of its copy in the next
universe. -/
theorem isTensorEquivalent_oppositeEndCat_ulift :
    IsTensorEquivalent k M.oppositeEndCat M.ulift.oppositeEndCat :=
  let G : M.oppositeEndCat ⥤ M.ulift.oppositeEndCat := M.uliftEnd
  let _ : G.Monoidal := (inferInstance : M.uliftEnd.Monoidal)
  haveI : G.Additive := (inferInstance : M.uliftEnd.Additive)
  haveI : G.Linear k := (inferInstance : M.uliftEnd.Linear k)
  haveI : G.IsEquivalence := (inferInstance : M.uliftEnd.IsEquivalence)
  isTensorEquivalent_of_functor G

omit [IsAlgClosed k] [CharZero k] [IsSemisimple C.carrier] [IsSemisimple D.carrier] in
/-- The copy of a semisimple bimodule category is semisimple. -/
theorem isSemisimple_ulift : IsSemisimple M.ulift.carrier :=
  let F : M.carrier ⥤ M.ulift.carrier := { obj := fun m => ⟨m⟩, map := fun f => f }
  haveI : F.Faithful := ⟨fun h => h⟩
  haveI : F.Full := ⟨fun f => ⟨f, rfl⟩⟩
  haveI : F.EssSurj := ⟨fun X => ⟨X.down, ⟨Iso.refl X⟩⟩⟩
  haveI : F.IsEquivalence := { }
  IsSemisimple.of_isEquivalence F

/-- **The bimodule endofunctors of a semisimple bimodule category between multifusion
categories form a multifusion category.** -/
theorem isMultifusion_oppositeEndCat : IsMultifusion k M.oppositeEndCat :=
  haveI : IsSemisimple C.ulift.carrier := IsSemisimple.of_isEquivalence C.uliftUp
  haveI : IsSemisimple D.ulift.carrier := IsSemisimple.of_isEquivalence D.uliftUp
  haveI := M.isSemisimple_ulift
  M.isTensorEquivalent_oppositeEndCat_ulift.isMultifusion_iff.2
    M.ulift.isMultifusion_oppositeEndCat_large

/-- **The centre of the category of bimodule endofunctors** is a fusion category whose dimension
is the product of those of the two centres. -/
theorem FPdimCat_center_oppositeEndCat (hC : MonoidalCategory.IsIndecomposable C.carrier)
    (hD : MonoidalCategory.IsIndecomposable D.carrier) (hM : ∃ n : M.carrier, ¬ IsZero n)
    [IsFusion k (DrinfeldCenter C.carrier)] [IsFusion k (DrinfeldCenter D.carrier)] :
    ∃ _ : IsFusion k (DrinfeldCenter M.oppositeEndCat),
      FPdimCat k (DrinfeldCenter M.oppositeEndCat) =
        FPdimCat k (DrinfeldCenter C.carrier) * FPdimCat k (DrinfeldCenter D.carrier) := by
  have : IsSemisimple C.ulift.carrier := IsSemisimple.of_isEquivalence C.uliftUp
  have : IsSemisimple D.ulift.carrier := IsSemisimple.of_isEquivalence D.uliftUp
  have := M.isSemisimple_ulift
  obtain ⟨hC1, hC2⟩ := (isTensorEquivalent_of_functor (k := k) C.uliftUp).FPdimCat_center_eq
  obtain ⟨hD1, hD2⟩ := (isTensorEquivalent_of_functor (k := k) D.uliftUp).FPdimCat_center_eq
  obtain ⟨n, hn⟩ := hM
  have hn' : ∃ n : M.ulift.carrier, ¬ IsZero n :=
    ⟨⟨n⟩, fun h => hn ⟨fun Y => h.unique_to ⟨Y⟩, fun Y => h.unique_from ⟨Y⟩⟩⟩
  obtain ⟨hE, hE2⟩ := M.ulift.FPdimCat_center_oppositeEndCat_large
    (hC.of_equivalence C.uliftUp) (hD.of_equivalence D.uliftUp) hn'
  obtain ⟨h1, h2⟩ := M.isTensorEquivalent_oppositeEndCat_ulift.symm.FPdimCat_center_eq
  exact ⟨h1, by rw [h2, hE2, hC2, hD2]⟩

end Small

end FinBimodCat

end TensorCat
