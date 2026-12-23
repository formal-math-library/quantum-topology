/-
Tests for the functor of modules from finite-dimensional algebras to finite linear categories:
its values are the finite-dimensional right modules (those of the opposite algebra in Mathlib),
its values on bimodules and on their maps on pure tensors, the comparisons with identities and
composites, full faithfulness on maps of bimodules, essential surjectivity on objects and on
1-cells (the Eilenberg-Watts theorem), that a tensor product of algebras goes to a Deligne
tensor product of their values, and that infinite-dimensional modules are excluded.
-/
import Canon.Morita.Rep
import Canon.Lemmas.Morita.EilenbergWatts
import Canon.Lemmas.TensorCat.Finite.DeligneExistence
import Canon.Lemmas.TensorCat.Finite.Morita
import Canon.Lemmas.TensorCat.FiniteModules.Basic
import Canon.Lemmas.TensorCat.RelativeDeligneUnit
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.TensorProduct.Opposite

noncomputable section

namespace CategoryTheory.MoritaAlg.RepSanity

open Bicategory MulOpposite Morita Morita.FinAlg

universe u

variable {k : Type u} [Field k] {A B C : FinAlg k}

/-- An object of a value of the functor, as a right module. -/
abbrev asModule (N : ((rep k).obj A).carrier) : RightMod A :=
  N

/-- The regular right module of an algebra. -/
def freeMod (A : FinAlg k) : RightMod A :=
  ⟨BimoduleCat.of
    { lsmul := Algebra.lsmul k k A.toAlg2.carrier
      rsmul := (Bimodule.regular k A.toAlg2.carrier).rsmul
      lsmul_rsmul := fun c _ _ => (LinearMap.map_smul _ c _).symm }, A.finite⟩

/-- The right module underlying a bimodule. -/
def underlying (M : A ⟶ B) : RightMod B :=
  ⟨BimoduleCat.of
    { lsmul := Algebra.lsmul k k M.obj.carrier
      rsmul := M.obj.str.rsmul
      lsmul_rsmul := fun c _ _ => (LinearMap.map_smul _ c _).symm }, M.property⟩

/-- The value at an algebra is equivalent, linearly, to the category of finitely generated
modules over the opposite algebra. -/
theorem exists_equivalence_fgModuleCat (A : FinAlg k) :
    ∃ E : FGModuleCat.{u} (A.toAlg2.carrier)ᵐᵒᵖ ⥤ (rep k).obj A, E.IsEquivalence ∧
      ∀ (X Y : FGModuleCat.{u} (A.toAlg2.carrier)ᵐᵒᵖ) (f g : X ⟶ Y),
        E.map (f + g) = E.map f + E.map g :=
  ⟨fromModuleFunctor A, isEquivalence_fromModuleFunctor A, fun _ _ _ _ =>
    ObjectProperty.hom_ext _ (BimoduleCat.Hom.ext (LinearMap.ext fun _ => rfl))⟩

/-- Every finite linear category is linearly equivalent to a value of the functor: the functor
is essentially surjective on objects. -/
theorem exists_equivalence_rep (C : TensorCat.LinCat.{u, u, u + 1} k) :
    ∃ (A : FinAlg k) (E : C.carrier ⥤ (rep k).obj A), E.IsEquivalence ∧
      ∀ (X Y : C.carrier) (f g : X ⟶ Y), E.map (f + g) = E.map f + E.map g := by
  obtain ⟨R, _, _, _, e, he, -⟩ :=
    TensorCat.IsFiniteAbelian.exists_equivalence_fgModuleCat (k := k) (C := C.carrier)
  let f : (Rᵐᵒᵖ)ᵐᵒᵖ ≃+* R := (RingEquiv.opOp R).symm
  let r := ModuleCat.restrictScalarsEquivalenceOfRingEquiv.{u} f
  have h : (ModuleCat.isFG.{u} (Rᵐᵒᵖ)ᵐᵒᵖ).inverseImage r.functor = ModuleCat.isFG.{u} R := by
    funext M
    apply propext
    have : RingHomSurjective f.toRingHom := ⟨f.surjective⟩
    exact LinearMap.finite_iff_of_bijective (σ := f.toRingHom)
      (M := (ModuleCat.restrictScalars f.toRingHom).obj M) (P := M)
      { toFun := fun x => x, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      Function.bijective_id
  have : (ModuleCat.isFG.{u} (Rᵐᵒᵖ)ᵐᵒᵖ).IsClosedUnderIsomorphisms :=
    ⟨fun {X Y} i (hX : Module.Finite _ X) => Module.Finite.equiv i.toLinearEquiv⟩
  let g := r.congrFullSubcategory h
  let B : FinAlg k := ⟨Alg2.of k Rᵐᵒᵖ⟩
  have : (fromModuleFunctor B :
    FGModuleCat.{u} (Rᵐᵒᵖ)ᵐᵒᵖ ⥤ RightMod B).IsEquivalence := isEquivalence_fromModuleFunctor B
  have : g.functor.IsEquivalence := g.isEquivalence_functor
  refine ⟨B, e.functor ⋙ g.functor ⋙ (fromModuleFunctor B :
    FGModuleCat.{u} (Rᵐᵒᵖ)ᵐᵒᵖ ⥤ RightMod B), ?_, fun X Y p q => ?_⟩
  · exact @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ inferInstance
      (@Functor.isEquivalence_trans _ _ _ _ _ _ _ _ (by assumption) (by assumption))
  refine ObjectProperty.hom_ext _ (BimoduleCat.Hom.ext (LinearMap.ext fun x => ?_))
  have h₁ : e.functor.map (p + q) = e.functor.map p + e.functor.map q := e.functor.map_add
  change (e.functor.map (p + q)).hom.hom x = (e.functor.map p).hom.hom x +
    (e.functor.map q).hom.hom x
  rw [h₁]
  rfl

/-- No object of a value has the space of finitely supported sequences as its vector space. -/
theorem not_exists_finsupp (A : FinAlg k) :
    ¬ ∃ N : (rep k).obj A, Nonempty ((asModule N).obj.carrier ≃ₗ[k] (ℕ →₀ k)) := by
  rintro ⟨N, ⟨e⟩⟩
  have hN : Module.Finite k (asModule N).obj.carrier := (asModule N).property
  have : Module.Finite k (ℕ →₀ k) := Module.Finite.equiv e
  exact not_finite_iff_infinite.2 (inferInstance : Infinite ℕ)
    (Module.Finite.finite_basis (Finsupp.basisSingleOne (R := k)))

/-- A bimodule takes the regular right module to its own underlying right module. -/
theorem map_obj_freeMod (M : A ⟶ B) :
    Nonempty (((rep k).map M).functor.obj (freeMod A) ≅ underlying M) :=
  ⟨ObjectProperty.isoMk _ (BimoduleCat.isoMk (Bimodule.Tensor.lid M.obj.str)
    ⟨fun c x => (congrArg (Bimodule.Tensor.lid M.obj.str).toLinearMap (lsmul_unit _ c x)).trans
      ((Bimodule.Tensor.lid M.obj.str).toLinearMap.map_smul c x),
      (Bimodule.Tensor.lid_isHom M.obj.str).2⟩)⟩

/-- The functor of a bimodule acts on a map of modules in the left factor. -/
theorem map_map_tmul (M : A ⟶ B) {N N' : RightMod A} (g : N ⟶ N') (n : N.obj.carrier)
    (m : M.obj.carrier) :
    (((rep k).map M).functor.map g).hom (Bimodule.tmul N.obj.str M.obj.str n m) =
      Bimodule.tmul N'.obj.str M.obj.str (g.hom n) m :=
  rfl

/-- A map of bimodules acts in the right factor. -/
theorem map₂_tmul {M M' : A ⟶ B} (f : M ⟶ M') (N : RightMod A) (n : N.obj.carrier)
    (m : M.obj.carrier) :
    (((rep k).map₂ f).natTrans.app N).hom (Bimodule.tmul N.obj.str M.obj.str n m) =
      Bimodule.tmul N.obj.str M'.obj.str n (f.hom m) :=
  rfl

/-- Different maps of bimodules give different natural transformations. -/
theorem map₂_injective {M M' : A ⟶ B} (f g : M ⟶ M') (h : (rep k).map₂ f = (rep k).map₂ g) :
    f = g := by
  refine ObjectProperty.hom_ext _ (BimoduleCat.Hom.ext (LinearMap.ext fun m => ?_))
  have h₁ := congrArg (fun η : (rep k).map M ⟶ (rep k).map M' =>
    Bimodule.Tensor.lid M'.obj.str ((η.natTrans.app (freeMod A)).hom
      (Bimodule.tmul (freeMod A).obj.str M.obj.str (1 : A.toAlg2.carrier) m))) h
  have h₂ : M'.obj.str.lsmul (1 : A.toAlg2.carrier) (f.hom m) =
      M'.obj.str.lsmul (1 : A.toAlg2.carrier) (g.hom m) := h₁
  simpa using h₂

/-- The functor is full and faithful on 2-morphisms: every natural transformation between the
functors of two bimodules comes from exactly one map of bimodules. -/
theorem bijective_map₂ (M M' : A ⟶ B) :
    Function.Bijective (fun f : M ⟶ M' => (rep k).map₂ f) := by
  refine ⟨fun f g => map₂_injective f g, fun η => ?_⟩
  let L := Bimodule.Tensor.lid M'.obj.str
  let ν := η.natTrans.app (freeMod A)
  let φ : M.obj.carrier →ₗ[k] M'.obj.carrier := L.toLinearMap ∘ₗ ν.hom.toLinearMap ∘ₗ
    Bimodule.tmul (freeMod A).obj.str M.obj.str (1 : A.toAlg2.carrier)
  -- maps out of the free module are left multiplications
  let mulLeft (a : A.toAlg2.carrier) : freeMod A ⟶ freeMod A :=
    ObjectProperty.homMk (BimoduleCat.Hom.mk'
      (LinearMap.mulLeft k (A := A.toAlg2.carrier) a)
      ⟨fun c (x : A.toAlg2.carrier) => (LinearMap.mulLeft k a).map_smul c x,
        fun b (x : A.toAlg2.carrier) => (mul_assoc a x b.unop).symm⟩)
  have hl (a : A.toAlg2.carrier) (z : (((rep k).map M').functor.obj (freeMod A)).obj.carrier) :
      L ((((rep k).map M').functor.map (mulLeft a)).hom z) = M'.obj.str.lsmul a (L z) := by
    induction z using Bimodule.Tensor.induction_on with
    | zero =>
      erw [map_zero, map_zero]
    | tmul x m =>
      show M'.obj.str.lsmul (a * (show A.toAlg2.carrier from x)) m = M'.obj.str.lsmul a
        (M'.obj.str.lsmul (show A.toAlg2.carrier from x) m)
      rw [map_mul, Module.End.mul_apply]
    | add z w hz hw =>
      erw [map_add, map_add, hz, hw, map_add, map_add]
  have hφ : Bimodule.IsHom M.obj.str M'.obj.str φ := by
    refine ⟨fun a m => ?_, fun b m => ?_⟩
    · have h := congrArg (fun f => L (f.hom
        (Bimodule.tmul (freeMod A).obj.str M.obj.str (1 : A.toAlg2.carrier) m)))
        (η.natTrans.naturality (mulLeft a))
      have h₁ : Bimodule.tmul (freeMod A).obj.str M.obj.str (a * 1 : A.toAlg2.carrier) m =
          Bimodule.tmul (freeMod A).obj.str M.obj.str (1 : A.toAlg2.carrier)
            (M.obj.str.lsmul a m) := by
        refine Eq.trans ?_ (Bimodule.tmul_rsmul a _ m)
        exact congrArg (fun x => Bimodule.tmul (freeMod A).obj.str M.obj.str x m)
          ((mul_one a).trans (one_mul a).symm)
      exact (congrArg (fun z => L (ν.hom z)) h₁.symm).trans (h.trans (hl a _))
    · exact (congrArg L (ν.hom.2.2 b
        (Bimodule.tmul (freeMod A).obj.str M.obj.str (1 : A.toAlg2.carrier) m))).trans
        ((Bimodule.Tensor.lid_isHom M'.obj.str).2 b _)
  refine ⟨ObjectProperty.homMk (BimoduleCat.Hom.mk' φ hφ), TensorCat.LinCat.Hom₂.ext
    (NatTrans.ext (funext fun N => ObjectProperty.hom_ext _ (BimoduleCat.Hom.ext
      (Bimodule.Tensor.ext (LinearMap.ext₂ fun n m => ?_)))))⟩
  -- the map from the free module with value `n` at one
  let g : freeMod A ⟶ asModule N :=
    ObjectProperty.homMk (BimoduleCat.Hom.mk'
      ((N.obj.str.rsmul.toLinearMap.comp (opLinearEquiv k).toLinearMap).flip n)
      ⟨fun c (x : A.toAlg2.carrier) => (LinearMap.map_smul _ c x).trans (lsmul_unit _ c _).symm,
        fun b (x : A.toAlg2.carrier) => by
        show N.obj.str.rsmul (op (x * b.unop)) n = N.obj.str.rsmul b (N.obj.str.rsmul (op x) n)
        rw [op_mul, op_unop, map_mul, Module.End.mul_apply]⟩)
  have hn : g.hom (1 : A.toAlg2.carrier) = n :=
    show N.obj.str.rsmul (op 1) n = n by simp
  have h := congrArg (fun f => f.hom
    (Bimodule.tmul (freeMod A).obj.str M.obj.str (1 : A.toAlg2.carrier) m))
    (η.natTrans.naturality g)
  have hz : ν.hom (Bimodule.tmul (freeMod A).obj.str M.obj.str (1 : A.toAlg2.carrier) m) =
      Bimodule.tmul (freeMod A).obj.str M'.obj.str (1 : A.toAlg2.carrier) (φ m) :=
    L.injective (show φ m = M'.obj.str.lsmul (1 : A.toAlg2.carrier) (φ m) by simp)
  refine Eq.trans ?_ ((congrArg (((rep k).map M').functor.map g).hom hz).symm.trans
    (h.symm.trans ?_))
  · exact congrArg (fun x => Bimodule.tmul N.obj.str M'.obj.str x (φ m)) hn.symm
  · exact congrArg (fun x => (η.natTrans.app N).hom (Bimodule.tmul N.obj.str M.obj.str x m)) hn

/-- The functor is essentially surjective on 1-morphisms: every right exact linear functor between
two of its values is the value of a bimodule. -/
theorem exists_iso_map (F : (rep k).obj A ⟶ (rep k).obj B) :
    ∃ M : A ⟶ B, Nonempty ((rep k).map M ≅ F) := by
  obtain ⟨M, ⟨e⟩⟩ := exists_iso_postcomp (A := A) (B := B) F.functor F.isRightExactLinear
  exact ⟨M, ⟨TensorCat.LinCat.Hom.isoMk e⟩⟩

open scoped TensorProduct in
/-- The value at a tensor product of two algebras is a Deligne tensor product of their values. -/
theorem exists_isDeligneTensorProduct_tensor (A B : FinAlg k) :
    ∃ (C : FinAlg k)
      (_ : C.toAlg2.carrier ≃ₐ[k] A.toAlg2.carrier ⊗[k] B.toAlg2.carrier)
      (T : ((rep k).obj A).carrier ⥤ ((rep k).obj B).carrier ⥤ ((rep k).obj C).carrier),
      TensorCat.IsDeligneTensorProduct k T := by
  let C : FinAlg k := ⟨Alg2.of k (A.toAlg2.carrier ⊗[k] B.toAlg2.carrier)⟩
  let R := A.toAlg2.carrierᵐᵒᵖ ⊗[k] B.toAlg2.carrierᵐᵒᵖ
  let φ : R ≃ₐ[k] C.toAlg2.carrierᵐᵒᵖ :=
    Algebra.TensorProduct.opAlgEquiv k k A.toAlg2.carrier B.toAlg2.carrier
  let f : C.toAlg2.carrierᵐᵒᵖ ≃+* R := φ.symm.toRingEquiv
  let r := ModuleCat.restrictScalarsEquivalenceOfRingEquiv.{u} f
  have h : (ModuleCat.isFG.{u} C.toAlg2.carrierᵐᵒᵖ).inverseImage r.functor =
      ModuleCat.isFG.{u} R := by
    funext M
    apply propext
    have : RingHomSurjective f.toRingHom := ⟨f.surjective⟩
    exact LinearMap.finite_iff_of_bijective (σ := f.toRingHom)
      (M := (ModuleCat.restrictScalars f.toRingHom).obj M) (P := M)
      { toFun := fun x => x, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      Function.bijective_id
  have : (ModuleCat.isFG.{u} C.toAlg2.carrierᵐᵒᵖ).IsClosedUnderIsomorphisms :=
    ⟨fun {X Y} i (hX : Module.Finite _ X) => Module.Finite.equiv i.toLinearEquiv⟩
  let g := r.congrFullSubcategory h
  have : g.functor.Additive :=
    ⟨fun {X Y a b} => ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext fun _ => rfl))⟩
  have : g.functor.Linear k :=
    ⟨fun {X Y} a c => ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext fun x => by
      change algebraMap k R c • a.hom.hom x =
        f (algebraMap k C.toAlg2.carrierᵐᵒᵖ c) • a.hom.hom x
      exact congrArg (· • a.hom.hom x) (φ.symm.commutes c).symm))⟩
  have hfrom : ∀ D : FinAlg k, (fromModuleFunctor D).IsEquivalence ∧
      TensorCat.IsRightExactLinear k (fromModuleFunctor D) := fun D => by
    have := isEquivalence_fromModuleFunctor D
    let e := (fromModuleFunctor D).asEquivalence
    have : e.functor.Additive :=
      ⟨fun {X Y a b} =>
        ObjectProperty.hom_ext _ (BimoduleCat.Hom.ext (LinearMap.ext fun _ => rfl))⟩
    have : e.functor.Linear k :=
      ⟨fun {X Y} a c =>
        ObjectProperty.hom_ext _ (BimoduleCat.Hom.ext (LinearMap.ext fun _ => rfl))⟩
    exact ⟨inferInstance, TensorCat.isRightExactLinear_of_equivalence k e⟩
  obtain ⟨_, hA⟩ := hfrom A
  obtain ⟨_, hB⟩ := hfrom B
  obtain ⟨_, hC⟩ := hfrom C
  have : Module.Finite k R := Module.Finite.tensorProduct k _ _
  have hT := ((TensorCat.FiniteModules.isDeligneTensorProduct_tensorFunctor.{u, u} k
      A.toAlg2.carrierᵐᵒᵖ B.toAlg2.carrierᵐᵒᵖ).postcomp_of_isEquivalence g.functor
        (TensorCat.isRightExactLinear_of_equivalence k g)).postcomp_of_isEquivalence
      (fromModuleFunctor C) hC
  let iA := (fromModuleFunctor A).inv
  let iB := (fromModuleFunctor B).inv
  have hiA := TensorCat.IsRightExactLinear.inverse (fromModuleFunctor A).asEquivalence hA
  have hiB := TensorCat.IsRightExactLinear.inverse (fromModuleFunctor B).asEquivalence hB
  exact ⟨C, AlgEquiv.refl, _, hT.precomp_of_isEquivalence iA hiA iB hiB⟩

/-- The comparison with an identity multiplies the module by the algebra element. -/
theorem mapId_tmul (N : RightMod A) (n : N.obj.carrier) (a : A.toAlg2.carrier) :
    (((rep k).mapId A).hom.natTrans.app N).hom
        (Bimodule.tmul N.obj.str (𝟙 A : A ⟶ A).obj.str n a) = N.obj.str.rsmul (op a) n :=
  rfl

/-- The comparison with a composite moves the brackets, the first bimodule acting first. -/
theorem mapComp_tmul (M : A ⟶ B) (M' : B ⟶ C) (N : RightMod A) (n : N.obj.carrier)
    (m : M.obj.carrier) (m' : M'.obj.carrier) :
    (((rep k).mapComp M M').hom.natTrans.app N).hom
        (Bimodule.tmul N.obj.str (M ≫ M').obj.str n (Bimodule.tmul M.obj.str M'.obj.str m m')) =
      Bimodule.tmul ((postcomp M).obj N).obj.str M'.obj.str
        (Bimodule.tmul N.obj.str M.obj.str n m) m' :=
  rfl

/-- Over a field that is not algebraically closed, here the rationals and the field with two
elements, the value at the field has an object of dimension one. -/
theorem exists_finrank_one :
    (∃ N : (rep ℚ).obj (unit ℚ), Module.finrank ℚ (asModule N).obj.carrier = 1) ∧
    (haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
     ∃ N : (rep (ZMod 2)).obj (unit (ZMod 2)),
      Module.finrank (ZMod 2) (asModule N).obj.carrier = 1) :=
  ⟨⟨freeMod (unit ℚ), Module.finrank_self ℚ⟩,
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    ⟨freeMod (unit (ZMod 2)), Module.finrank_self (ZMod 2)⟩⟩

end CategoryTheory.MoritaAlg.RepSanity

end
