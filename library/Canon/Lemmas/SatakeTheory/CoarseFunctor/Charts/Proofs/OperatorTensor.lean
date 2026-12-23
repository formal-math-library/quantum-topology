import Canon.Lemmas.ClassicalLanglands.InvariantAlong.Slice
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Charts.Proofs.SpecSections
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.FlatTensor
import Canon.Lemmas.SatakeCategory.CoordinateVectorFields

/-!
# Products of modules over the operators of a smooth algebra

The tensor product over the functions of two modules over the differential operators of a smooth
algebra is such a module by the Leibniz rule.  It is the one of the D-modules on the spectrum.

## Main definitions and results

* `SatakeTheory.IsOperatorProduct`: such products.
* `SatakeTheory.isOperatorProduct_specProduct`: D-modules on the spectrum.
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry DerivedGeometry DerivedGeometry.SmoothCrystals
  TensorProduct
open LanglandsSatake (sectionTensor tensorSectionLift bijective_tensorSectionLift)

noncomputable section

/-- Tensor products over isomorphic rings. -/
theorem TensorProduct.exists_addEquiv_of_smul {A R M N : Type*} [CommRing A] [CommRing R]
    [AddCommGroup M] [Module A M] [Module R M] [AddCommGroup N] [Module A N] [Module R N]
    (f : A ≃+* R) (hM : ∀ (a : A) (m : M), a • m = f a • m)
    (hN : ∀ (a : A) (n : N), a • n = f a • n) :
    ∃ e : M ⊗[R] N ≃+ M ⊗[A] N, ∀ m n, e (m ⊗ₜ n) = m ⊗ₜ n := by
  have h₁ : CompatibleSMul R A M N := ⟨fun a m n => by rw [hM, hN, smul_tmul]⟩
  have h₂ : CompatibleSMul A R M N := ⟨fun r m n => by
    obtain ⟨a, rfl⟩ := f.surjective r
    rw [← hM, ← hN, smul_tmul]⟩
  have h₃ : SMulCommClass A R M := ⟨fun a r m => by rw [hM, hM, smul_comm]⟩
  exact ⟨(equivOfCompatibleSMul A R ℤ M N).toAddEquiv, fun _ _ => rfl⟩

namespace SatakeTheory

open SmoothCrystalsLight
open CoarseFunctor (quasicoherentTensor)

attribute [local instance] smooth_hom isSeparated_hom sectionsAlgebra functionsModule

variable {k : Type u} [Field k] {R : Type u} [CommRing R] [Algebra k R]

/-- **Products of two modules over the operators** of an algebra: the tensor product over the
functions, on which derivations act by the Leibniz rule. -/
structure IsOperatorProduct {M N T : ModuleCat.{u} (differentialOperators k R)}
    (τ : M →+ N →+ T) : Prop where
  map_smul_left (r : R) (m : M) (n : N) : τ (r • m) n = r • τ m n
  map_smul_right (r : R) (m : M) (n : N) : τ m (r • n) = r • τ m n
  leibniz {P : differentialOperators k R} (hP : ∀ a b : R, (P : Module.End k R) (a * b) =
    a * (P : Module.End k R) b + b * (P : Module.End k R) a) (m : M) (n : N) :
      P • τ m n = τ (P • m) n + τ m (P • n)
  exists_equiv : ∃ e : M ⊗[R] N ≃+ T, ∀ m n, e (m ⊗ₜ n) = τ m n

variable [Algebra.Smooth k R]

omit [Algebra.Smooth k R] in
/-- Products of isomorphic modules. -/
theorem IsOperatorProduct.congr {M N T M' N' T' : ModuleCat.{u} (differentialOperators k R)}
    {τ : M →+ N →+ T} (h : IsOperatorProduct τ) (a : M' ≅ M) (b : N' ≅ N) (t : T ≅ T')
    {τ' : M' →+ N' →+ T'} (hτ : ∀ m n, τ' m n = t.hom (τ (a.hom m) (b.hom n))) :
    IsOperatorProduct τ' where
  map_smul_left r m n := by
    rw [hτ, hτ]
    refine (congrArg (fun x => t.hom (τ x (b.hom n))) ((functionsMap a.hom).map_smul r m)).trans ?_
    exact (congrArg t.hom (h.map_smul_left r (a.hom m) (b.hom n))).trans
      ((functionsMap t.hom).map_smul r _)
  map_smul_right r m n := by
    rw [hτ, hτ]
    refine (congrArg (fun x => t.hom (τ (a.hom m) x)) ((functionsMap b.hom).map_smul r n)).trans ?_
    exact (congrArg t.hom (h.map_smul_right r (a.hom m) (b.hom n))).trans
      ((functionsMap t.hom).map_smul r _)
  leibniz {P} hP m n := by
    rw [hτ, hτ, hτ, ← map_add, map_smul a.hom.hom, map_smul b.hom.hom, ← h.leibniz hP]
    exact (t.hom.hom.map_smul P _).symm
  exists_equiv := by
    obtain ⟨e, he⟩ := h.exists_equiv
    let l {A B : ModuleCat.{u} (differentialOperators k R)} (e : A ≅ B) : A ≃ₗ[R] B :=
      { e.toLinearEquiv.toAddEquiv with map_smul' := (functionsMap e.hom).map_smul }
    exact ⟨((TensorProduct.congr (l a) (l b)).toAddEquiv.trans e).trans (l t).toAddEquiv,
      fun m n => (congrArg t.hom (he (a.hom m) (b.hom n))).trans (hτ m n).symm⟩

/-- An operator on the algebra as an operator on the opens of the spectrum. -/
def specOperator (P : differentialOperators k R) :
    differentialOperatorsOn (smoothSpec k R).obj ⊤ :=
  (openOperatorsEquiv (isAffineOpen_smoothSpec k R)).symm
    (differentialOperatorsEquiv (smoothSpecFunctions k R).symm P)

/-- The value of an operator on a function on the spectrum. -/
theorem specOperator_apply (P : differentialOperators k R)
    (a : Γ((smoothSpec k R).obj.left, ⊤)) :
    (specOperator P).1 ⟨⊤, le_rfl⟩ a =
      (smoothSpecFunctions k R).symm ((P : Module.End k R) (smoothSpecFunctions k R a)) :=
  congrArg (fun Q : differentialOperators k Γ((smoothSpec k R).obj.left, ⊤) =>
    (Q : Module.End k _) a) ((openOperatorsEquiv (isAffineOpen_smoothSpec k R)).apply_symm_apply
      (differentialOperatorsEquiv (smoothSpecFunctions k R).symm P))

theorem specOperator_mulOperator (r : R) :
    specOperator (mulOperator r : differentialOperators k R) =
      mulOn (smoothSpec k R).obj ⊤ ((smoothSpecFunctions k R).symm r) := by
  refine (openOperatorsEquiv (isAffineOpen_smoothSpec k R)).symm_apply_eq.2 ?_
  rw [openOperatorsEquiv_mulOn]
  refine Subtype.ext (LinearMap.ext fun a => ?_)
  change (smoothSpecFunctions k R).symm (r * smoothSpecFunctions k R a) = _ * a
  rw [map_mul, AlgEquiv.symm_apply_apply]

/-- **Derivations of the algebra are vector fields** on the spectrum. -/
theorem isVectorField_specOperator [CharZero k] {n : ℕ} (c : CoordinateSystem k R (Fin n))
    {P : differentialOperators k R} (hP : ∀ a b : R, (P : Module.End k R) (a * b) =
      a * (P : Module.End k R) b + b * (P : Module.End k R) a) :
    IsVectorField (specOperator P) := by
  have hU := isAffineOpen_smoothSpec k R
  obtain ⟨cA⟩ := c.nonempty_of_algEquiv (smoothSpecFunctions k R).symm
  let f := smoothSpecFunctions k R
  let d : Derivation k Γ((smoothSpec k R).obj.left, ⊤) Γ((smoothSpec k R).obj.left, ⊤) :=
    Derivation.mk' (differentialOperatorsEquiv f.symm P : Module.End k _) fun a b => by
      change f.symm ((P : Module.End k R) (f (a * b))) =
        a * f.symm ((P : Module.End k R) (f b)) + b * f.symm ((P : Module.End k R) (f a))
      rw [map_mul f, hP, map_add, map_mul, map_mul, f.symm_apply_apply, f.symm_apply_apply]
  have h : specOperator P = ∑ l, mulOn (smoothSpec k R).obj ⊤ (d (cA.coord l)) *
      (differentialFrameOn (smoothSpec k R).obj hU cA).op l := by
    refine (openOperatorsEquiv hU).symm_apply_eq.2 (Subtype.ext (LinearMap.ext fun a => ?_))
    refine (Derivation.congr_fun (cA.derivation_eq_sum d) a).trans ?_
    rw [map_sum, AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply]
    refine (congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := k)
      (A := Γ((smoothSpec k R).obj.left, ⊤)) (M := Γ((smoothSpec k R).obj.left, ⊤))) _ _) a).trans
        ((Finset.sum_apply _ _ _).trans (Finset.sum_congr rfl fun l _ => ?_))
    exact congrArg (d (cA.coord l) * ·)
      (differentialFrameOn_op_apply (smoothSpec k R).obj hU cA l a).symm
  rw [h]
  exact IsVectorField.sum _ fun l _ => IsVectorField.mulOn_mul (fun W =>
    isVectorField_restrictOperators_op hU cA (le_refl _) l ⟨W.1, W.2⟩) _

variable [CharZero k] (M N : DModule (smoothSpec k R).obj)

/-- The sections over the spectrum as sections of the sheaf. -/
def specSection : (specSections k R).obj M →+ DSections M.obj ⊤ :=
  AddMonoidHom.id _

omit [CharZero k] in
theorem specSection_smul (P : differentialOperators k R) (m : (specSections k R).obj M) :
    specSection M (P • m) = operatorSMul M.obj (specOperator P) (specSection M m) :=
  rfl

omit [CharZero k] in
theorem specSection_functions_smul (r : R) (m : (specSections k R).obj M) :
    specSection M (r • m) = functionSMul M.obj ((smoothSpecFunctions k R).symm r)
      (specSection M m) :=
  congrArg (fun P => operatorSMul M.obj P (specSection M m)) (specOperator_mulOperator r)

/-- Products of sections of two D-modules on the spectrum. -/
def specProduct : (specSections k R).obj M →+ (specSections k R).obj N →+
    (specSections k R).obj ((quasicoherentTensor (smoothSpec k R).obj).obj (M, N)) :=
  sectionTensor M.obj N.obj ⊤

variable {M N}

/-- Products of sections are natural. -/
theorem specProduct_map {M' N' : DModule (smoothSpec k R).obj} (φ : M ⟶ M') (ψ : N ⟶ N')
    (m : (specSections k R).obj M) (n : (specSections k R).obj N) :
    (specSections k R).map ((quasicoherentTensor (smoothSpec k R).obj).map
        ((φ, ψ) : (M, N) ⟶ (M', N'))) (specProduct M N m n) =
      specProduct M' N' ((specSections k R).map φ m) ((specSections k R).map ψ n) := by
  let T := LanglandsSatake.tensorModules (smoothSpec k R).obj
  have h₁ := LanglandsSatake.tensorModules_map_sectionTensor φ.hom (𝟙 N.obj)
    (specSection M m) (specSection N n)
  have h₂ := LanglandsSatake.tensorModules_map_sectionTensor (𝟙 M'.obj) ψ.hom
    (specSection M' ((specSections k R).map φ m)) (specSection N n)
  exact (congrArg ((T.map ((𝟙 M'.obj, ψ.hom) : (M'.obj, N.obj) ⟶ (M'.obj, N'.obj))).val.app
    (op ⊤)) h₁).trans h₂

theorem specProduct_smul_left (r : R) (m : (specSections k R).obj M)
    (n : (specSections k R).obj N) : specProduct M N (r • m) n = r • specProduct M N m n :=
  ((congrArg (fun x => sectionTensor M.obj N.obj ⊤ x (specSection N n))
    (specSection_functions_smul M r m)).trans (LanglandsSatake.sectionTensor_functionSMul_left
      ((smoothSpecFunctions k R).symm r) (specSection M m) (specSection N n))).trans
    (specSection_functions_smul ((quasicoherentTensor (smoothSpec k R).obj).obj (M, N)) r
      (specProduct M N m n)).symm

theorem specProduct_smul_right (r : R) (m : (specSections k R).obj M)
    (n : (specSections k R).obj N) : specProduct M N m (r • n) = r • specProduct M N m n :=
  ((congrArg (fun x => sectionTensor M.obj N.obj ⊤ (specSection M m) x)
    (specSection_functions_smul N r n)).trans (LanglandsSatake.sectionTensor_functionSMul_right
      ((smoothSpecFunctions k R).symm r) (specSection M m) (specSection N n))).trans
    (specSection_functions_smul ((quasicoherentTensor (smoothSpec k R).obj).obj (M, N)) r
      (specProduct M N m n)).symm

/-- The sections of a tensor product are the tensor product of the sections. -/
theorem exists_equiv_specProduct :
    ∃ e : (specSections k R).obj M ⊗[R] (specSections k R).obj N ≃+
        (specSections k R).obj ((quasicoherentTensor (smoothSpec k R).obj).obj (M, N)),
      ∀ m n, e (m ⊗ₜ n) = specProduct M N m n := by
  let f := smoothSpecFunctions k R
  let M' := Γ((forgetAction (smoothSpec k R).obj).obj M.obj, ⊤)
  let N' := Γ((forgetAction (smoothSpec k R).obj).obj N.obj, ⊤)
  let : Module R M' := functionsModule ((specSections k R).obj M)
  let : Module R N' := functionsModule ((specSections k R).obj N)
  have h (L : DModule (smoothSpec k R).obj) (a : Γ((smoothSpec k R).obj.left, ⊤))
      (x : (specSections k R).obj L) :
      functionSMul L.obj a (specSection L x) = specSection L (f a • x) := by
    rw [specSection_functions_smul, AlgEquiv.symm_apply_apply]
  obtain ⟨e, he⟩ := TensorProduct.exists_addEquiv_of_smul (M := M') (N := N') f.toRingEquiv
    (h M) (h N)
  exact ⟨e.trans (AddEquiv.ofBijective (tensorSectionLift M.obj N.obj ⊤).toAddMonoidHom
    (bijective_tensorSectionLift M.property N.property (isAffineOpen_smoothSpec k R))),
      fun m n => congrArg (tensorSectionLift M.obj N.obj ⊤) (he m n)⟩

/-- **Tensor products of D-modules on the spectrum** are products of the modules of sections. -/
theorem isOperatorProduct_specProduct {n : ℕ} (c : CoordinateSystem k R (Fin n)) :
    IsOperatorProduct (specProduct M N) where
  map_smul_left := specProduct_smul_left
  map_smul_right := specProduct_smul_right
  leibniz hP m n := LanglandsSatake.operatorSMul_sectionTensor_of_isVectorField
    (isVectorField_specOperator c hP) (specSection M m) (specSection N n)
  exists_equiv := exists_equiv_specProduct

/-- The elements of a module as sections of its D-module. -/
def toSpecSections (A : ModuleCat.{u} (differentialOperators k R)) :
    A ≅ (specSections k R).obj ((specSections k R).inv.obj A) :=
  (specSections k R).asEquivalence.counitIso.symm.app A

end SatakeTheory

end
