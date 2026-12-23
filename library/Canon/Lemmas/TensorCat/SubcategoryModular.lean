/-
Modular subcategories and the S-matrix of the ambient category.
-/
import Canon.TensorCat.Modular
import Canon.TensorCat.RestrictTwist
import Canon.Lemmas.TensorCat.FullSubcategory
import Canon.Lemmas.SemisimpleAbelian.FullSubcategory
import Canon.Lemmas.TensorCat.ThickMonoidal
import Canon.Lemmas.TensorCat.EndScalar
import Canon.Lemmas.TensorCat.SimpleClass
import Canon.Lemmas.Pivotal.Ribbon

/-!
# Modular subcategories and the S-matrix of the ambient category

Let `P` be a class of objects of a braided monoidal category `C` with duals and an automorphism
`θ` of the identity functor, such that the full subcategory on `P` is monoidal and contains the
dual of each of its objects.  The subcategory is `P.FullSubcategory`, with the braiding of `C`,
the duals of `C` (`ObjectProperty.rightRigidFullSubcategory`) and the restriction
`TensorCat.restrictTwist P θ` of `θ`.

* `TensorCat.isTwist_restrictTwist`, `TensorCat.isRibbon_restrictTwist`: the restriction of a
  twist, of a ribbon structure, is one.
* `TensorCat.ribbonTrace_restrictTwist_hom`, `TensorCat.ribbonDim_restrictTwist_hom`,
  `TensorCat.sPairing_restrictTwist_hom`: traces, dimensions and traces of double braidings in
  the subcategory are those of `C`.
* `TensorCat.endScalar_fullSubcategory`: so are the scalars of endomorphisms.
* `TensorCat.isPremodular_restrictTwist`: a fusion subcategory of a pre-modular category that
  contains the duals of its objects is pre-modular.
* `TensorCat.SimpleClass.exists_equiv_fullSubcategory`: the classes of simple objects of the
  subcategory are the classes of simple objects of `C` that lie in it.
* `TensorCat.sMatrix_restrictTwist`: the S-matrix of the subcategory is the corresponding
  block of the S-matrix of `C`.
* `TensorCat.isModular_restrictTwist_iff_isUnit_det`: a fusion subcategory of a pre-modular
  category that contains the duals of its objects is a modular category if and only if its
  block of the S-matrix of `C` is invertible.

The file does not depend on the definition of a modular subcategory,
`TensorCat.IsModularSubcategory`; the criterion in its terms is
`TensorCat.isModularSubcategory_iff_isUnit_det`, in the file
`Canon.Lemmas.TensorCat.CentralizerModular`.
-/

open CategoryTheory MonoidalCategory

universe w v u

namespace TensorCat

section Trace

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  (P : ObjectProperty C) [P.IsMonoidal] (θ : 𝟭 C ≅ 𝟭 C)

/-- The restriction of a twist to a full monoidal subcategory is a twist. -/
theorem isTwist_restrictTwist (hθ : IsTwist θ) : IsTwist (restrictTwist P θ) := by
  intro X Y
  ext
  exact hθ X.obj Y.obj

variable [RightRigidCategory C] (h : ∀ X : C, P X → P Xᘁ)

/-- The restriction of a ribbon structure to a full monoidal subcategory that contains the
right dual of each of its objects is a ribbon structure, for the duals of the ambient
category. -/
theorem isRibbon_restrictTwist (hθ : IsRibbon θ) :
    letI := P.rightRigidFullSubcategory h
    IsRibbon (restrictTwist P θ) := by
  refine ⟨isTwist_restrictTwist P θ hθ.1, fun X => ?_⟩
  ext
  exact hθ.2 X.obj

/-- The trace of an endomorphism in a full monoidal subcategory with the duals of the ambient
category, for the restriction of `θ`, is its trace in the ambient category. -/
theorem ribbonTrace_restrictTwist_hom {X : P.FullSubcategory} (f : X ⟶ X) :
    letI := P.rightRigidFullSubcategory h
    (ribbonTrace (restrictTwist P θ) f).hom = ribbonTrace θ f.hom :=
  rfl

/-- The dimension of an object of a full monoidal subcategory with the duals of the ambient
category, for the restriction of `θ`, is its dimension in the ambient category. -/
theorem ribbonDim_restrictTwist_hom (X : P.FullSubcategory) :
    letI := P.rightRigidFullSubcategory h
    (ribbonDim (restrictTwist P θ) X).hom = ribbonDim θ X.obj :=
  rfl

/-- The trace of the double braiding of two objects of a full monoidal subcategory with the
duals of the ambient category, for the restriction of `θ`, is the one of the ambient
category. -/
theorem sPairing_restrictTwist_hom (X Y : P.FullSubcategory) :
    letI := P.rightRigidFullSubcategory h
    (sPairing (restrictTwist P θ) X Y).hom = sPairing θ X.obj Y.obj :=
  rfl

end Trace

section Scalar

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  (P : ObjectProperty C)

/-- The scalar of an endomorphism in a full subcategory is the scalar of the underlying
endomorphism. -/
theorem endScalar_fullSubcategory {X : P.FullSubcategory} (f : X ⟶ X) :
    endScalar k f = endScalar k f.hom := by
  have h : ∀ a : k, a • 𝟙 X = f ↔ a • 𝟙 X.obj = f.hom := fun a =>
    ⟨fun h => congrArg InducedCategory.Hom.hom h, fun h => P.hom_ext h⟩
  have hiff : (∃! a : k, a • 𝟙 X = f) ↔ ∃! a : k, a • 𝟙 X.obj = f.hom := existsUnique_congr h
  unfold endScalar
  by_cases hf : ∃! a : k, a • 𝟙 X = f
  · rw [dif_pos hf, dif_pos (hiff.mp hf)]
    exact (hiff.mp hf).choose_spec.2 _ ((h _).mp hf.choose_spec.1)
  · rw [dif_neg hf, dif_neg (fun h' => hf (hiff.mpr h'))]

variable [P.IsStableUnderRetracts]

/-- The classes of simple objects of a full subcategory of a locally finite semisimple
category that is stable under retracts correspond to the classes of simple objects of the
ambient category whose representative lies in the subcategory; the representatives of
corresponding classes are isomorphic. -/
theorem SimpleClass.exists_equiv_fullSubcategory [IsLocallyFinite k C] [IsSemisimple C] :
    ∃ e : SimpleClass P.FullSubcategory ≃ {a : SimpleClass C // P a.out},
      ∀ a, Nonempty (a.out.obj ≅ (e a).1.out) := by
  have hs : ∀ a : SimpleClass P.FullSubcategory, Simple a.out.obj := fun a =>
    (SemisimpleAbelian.simple_fullSubcategory_iff k P a.out).1 inferInstance
  have hs' : ∀ b : {a : SimpleClass C // P a.out},
      Simple (⟨b.1.out, b.2⟩ : P.FullSubcategory) := fun b =>
    (SemisimpleAbelian.simple_fullSubcategory_iff k P ⟨b.1.out, b.2⟩).2
      (inferInstanceAs (Simple b.1.out))
  have hi : ∀ a : SimpleClass P.FullSubcategory,
      Nonempty ((@SimpleClass.mk C _ _ a.out.obj (hs a)).out ≅ a.out.obj) := fun a =>
    @SimpleClass.nonempty_out_mk_iso C _ _ a.out.obj (hs a)
  have hP : ∀ a : SimpleClass P.FullSubcategory,
      P (@SimpleClass.mk C _ _ a.out.obj (hs a)).out := fun a =>
    P.prop_of_iso (hi a).some.symm a.out.property
  refine ⟨
    { toFun := fun a => ⟨@SimpleClass.mk C _ _ a.out.obj (hs a), hP a⟩
      invFun := fun b => @SimpleClass.mk _ _ _ (⟨b.1.out, b.2⟩ : P.FullSubcategory) (hs' b)
      left_inv := fun a => ?_
      right_inv := fun b => ?_ }, fun a => ⟨(hi a).some.symm⟩⟩
  · obtain ⟨φ⟩ := @SimpleClass.nonempty_out_mk_iso _ _ _
      (⟨(@SimpleClass.mk C _ _ a.out.obj (hs a)).out, hP a⟩ : P.FullSubcategory)
      (hs' ⟨_, hP a⟩)
    exact SimpleClass.eq_of_nonempty_out_iso ⟨φ ≪≫ P.isoMk (hi a).some⟩
  · obtain ⟨φ⟩ := @SimpleClass.nonempty_out_mk_iso _ _ _
      (⟨b.1.out, b.2⟩ : P.FullSubcategory) (hs' b)
    exact Subtype.ext (SimpleClass.eq_of_nonempty_out_iso ⟨(hi _).some ≪≫ P.ι.mapIso φ⟩)

end Scalar

section Premodular

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C)
  (P : ObjectProperty C)

/-- The entry of the S-matrix of a full monoidal subcategory with the duals of the ambient
category, for the restriction of `θ`, at two classes of simple objects of the subcategory is
the entry of the S-matrix of the ambient category at any two classes with representatives
isomorphic to theirs. -/
theorem sMatrix_restrictTwist [P.IsMonoidal] (h : ∀ X : C, P X → P Xᘁ)
    (a b : SimpleClass P.FullSubcategory) (a' b' : SimpleClass C)
    (ea : a.out.obj ≅ a'.out) (eb : b.out.obj ≅ b'.out) :
    letI := P.rightRigidFullSubcategory h
    sMatrix k (restrictTwist P θ) a b = sMatrix k θ a' b' := by
  let _ := P.rightRigidFullSubcategory h
  change endScalar k (sPairing (restrictTwist P θ) a.out b.out) =
    endScalar k (sPairing θ a'.out b'.out)
  rw [endScalar_fullSubcategory, sPairing_restrictTwist_hom, sPairing_congr θ ea eb]

variable [IsThickMonoidal P]

/-- A fusion subcategory of a pre-modular category that contains the dual of each of its
objects is a pre-modular category, for the restriction of the ribbon structure. -/
theorem isPremodular_restrictTwist (h : ∀ X : C, P X → P Xᘁ) (hC : IsPremodular k θ) :
    letI := P.rightRigidFullSubcategory h
    IsPremodular k (restrictTwist P θ) := by
  let _ := P.rightRigidFullSubcategory h
  obtain ⟨hF, hθ⟩ := hC
  have := IsLocallyFinite.hasFiniteBiproducts k C
  exact ⟨SemisimpleAbelian.isFusion_fullSubcategory k P
    ⟨BraidedCategory.rigidCategoryOfRightRigidCategory⟩, isRibbon_restrictTwist P θ h hθ⟩

/-- A fusion subcategory of a pre-modular category that contains the dual of each of its
objects is a modular category, for the restriction of the ribbon structure, if and only if
the block of the S-matrix of the ambient category on the classes of its simple objects is
invertible. -/
theorem isModular_restrictTwist_iff_isUnit_det [DecidableEq (SimpleClass C)]
    (h : ∀ X : C, P X → P Xᘁ) (hC : IsPremodular k θ) (K : Finset (SimpleClass C))
    (hK : ∀ a, a ∈ K ↔ P a.out) :
    letI := P.rightRigidFullSubcategory h
    IsModular k (restrictTwist P θ) ↔
      IsUnit (Matrix.of fun a b : K => sMatrix k θ a b).det := by
  classical
  let _ := P.rightRigidFullSubcategory h
  have hpre := isPremodular_restrictTwist k θ P h hC
  have hF := hC.1
  obtain ⟨e, he⟩ := SimpleClass.exists_equiv_fullSubcategory k P
  let e' : SimpleClass P.FullSubcategory ≃ K := e.trans (Equiv.subtypeEquivRight hK).symm
  have hfin : Finite (SimpleClass P.FullSubcategory) := Finite.of_equiv K e'.symm
  let _ : Fintype (SimpleClass P.FullSubcategory) := Fintype.ofFinite _
  have hS : sMatrix k (restrictTwist P θ) =
      (Matrix.of fun a b : K => sMatrix k θ a b).submatrix e' e' := by
    ext a b
    exact sMatrix_restrictTwist k θ P h a b _ _ (he a).some (he b).some
  have hmod : IsModular k (restrictTwist P θ) ↔ IsUnit (sMatrix k (restrictTwist P θ)).det := by
    rw [isUnit_iff_ne_zero, ← Matrix.nondegenerate_iff_det_ne_zero]
    exact ⟨fun h => h.2.2, fun h => ⟨hpre, hfin, h⟩⟩
  rw [hmod, hS, Matrix.det_submatrix_equiv_self]

end Premodular

end TensorCat
