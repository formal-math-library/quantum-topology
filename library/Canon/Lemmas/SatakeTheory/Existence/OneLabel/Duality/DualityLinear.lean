import Canon.Lemmas.ClassicalLanglands.SixOperations.DualityTriangulated

/-!
# Duality is linear

Over a field `k` of characteristic zero the dual of a multiple of a map of complexes of left
D-modules is the multiple of its dual: the constants act alike through both actions of the
differential operators on the resolution of `D_X ⊗ ω⁻¹`.

## Main results

* `DerivedCategory.map_smul_op_of_complexFunctor`: contravariant functors computed on complexes.
* `ClassicalLanglands.duality_map_smul_op`: duality.
-/

noncomputable section

universe w u

open CategoryTheory Limits TopologicalSpace Opposite

namespace DerivedCategory

variable {k C C' : Type*} [Ring k] [Category* C] [Abelian C] [Linear k C] [HasDerivedCategory C]
  [Category* C'] [Abelian C'] [Linear k C'] [HasDerivedCategory C']
  (D : (DerivedCategory C)ᵒᵖ ⥤ DerivedCategory C')
  (F : (CochainComplex C ℤ)ᵒᵖ ⥤ CochainComplex C' ℤ) (e : Q.op ⋙ D ≅ F ⋙ Q)

include e in
/-- A contravariant functor computed on complexes by one which keeps the multiples of the
identities is linear. -/
theorem map_smul_op_of_complexFunctor {r : k}
    (hF : ∀ K : CochainComplex C ℤ, F.map (r • 𝟙 K).op = r • 𝟙 (F.obj (op K)))
    {A B : DerivedCategory C} (f : A ⟶ B) : D.map (r • f).op = r • D.map f.op := by
  have hQ (K : CochainComplex C ℤ) : D.map (r • 𝟙 (Q.obj K)).op = r • 𝟙 (D.obj (op (Q.obj K))) := by
    have h := e.hom.naturality (r • 𝟙 K).op
    rw [Functor.comp_map, Functor.comp_map, hF, Functor.map_smul, Linear.comp_smul, Functor.op_map,
      Quiver.Hom.unop_op, Functor.map_smul, CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.map_id] at h
    rw [← cancel_mono (e.hom.app (op K)), Linear.smul_comp]
    exact h.trans (congrArg (r • ·) ((Category.comp_id _).trans (Category.id_comp _).symm))
  let a := Q.objObjPreimageIso A
  have h : r • f = a.inv ≫ (r • 𝟙 (Q.obj (Q.objPreimage A))) ≫ a.hom ≫ f := by
    rw [Linear.smul_comp, Category.id_comp, Linear.comp_smul, Iso.inv_hom_id_assoc]
  rw [h, op_comp, op_comp, D.map_comp, D.map_comp, hQ, Linear.comp_smul, Linear.smul_comp,
    Category.comp_id, ← D.map_comp, ← op_comp, Iso.inv_hom_id_assoc]

end DerivedCategory

namespace ClassicalLanglands

open AlgebraicGeometry DerivedGeometry CochainComplex SheafHomComplex

namespace SheafHomComplex

variable {T : TopCat.{u}} {R E S : Sheaf (Opens.grothendieckTopology T) RingCat.{u}}
  {φ : R ⟶ E} {ψ : S ⟶ E}
  (hcomm : ∀ U r s, φ.hom.app U r * ψ.hom.app U s = ψ.hom.app U s * φ.hom.app U r)
  (I : CochainComplex (SheafOfModules.{u} E) ℤ) {K : CochainComplex (SheafOfModules.{u} R) ℤ}
  {a : ∀ U, R.obj.obj U} {b : ∀ U, S.obj.obj U}

/-- Multiplication of the source by constants which act alike in both ways. -/
theorem comp_eq_comp_targetAction (ha : ∀ {U V} (i : U ⟶ V), R.obj.map i (a U) = a V)
    (hb : ∀ {U V} (i : U ⟶ V), S.obj.map i (b U) = b V)
    (hab : ∀ U, φ.hom.app U (a U) = ψ.hom.app U (b U)) {g : K ⟶ K}
    (hg : ∀ p U (s : (K.X p).val.obj U), (g.f p).val.app U s = a U • s) {n : ℤ} {U : Opens T}
    (z : Sections I K n φ U) :
    (HomComplex.Cochain.ofHom g).comp z (zero_add n) =
      z.comp (HomComplex.Cochain.ofHom (targetAction hcomm I U (b (op U)))) (add_zero n) := by
  refine HomComplex.Cochain.ext _ _ fun p q hpq => ?_
  rw [HomComplex.Cochain.zero_cochain_comp_v, HomComplex.Cochain.comp_zero_cochain_v,
    HomComplex.Cochain.ofHom_v, HomComplex.Cochain.ofHom_v]
  refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun W => ModuleCat.hom_ext
    (LinearMap.ext fun s => ?_))
  refine (congrArg ((z.v p q hpq).val.app W) (hg p W s)).trans
    ((((z.v p q hpq).val.app W).hom.map_smul (a W) s).trans ?_)
  refine congrArg (fun c : E.obj.obj (op (U ⊓ W.unop)) =>
    c • (show (I.X q).val.obj (op (U ⊓ W.unop)) from (z.v p q hpq).val.app W s)) ?_
  exact (congrArg (φ.hom.app _) (ha _)).trans ((hab _).trans (congrArg (ψ.hom.app _) (hb _).symm))

end SheafHomComplex

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))

/-- The constants are equal in both factors. -/
theorem firstFactor_constantOperator (U : (Opens X.left)ᵒᵖ) (r : k) :
    (firstFactor X).hom.app U (constantOperator X U r) =
      (secondFactor X).hom.app U (constantOperator X U r) := by
  refine congrArg ((toBiOperatorSheaf X).app U) ?_
  let A := differentialOperatorsOn X U.unop
  exact ((Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := A) (B := A)).commutes r).trans
    ((Algebra.TensorProduct.includeRight (R := k) (A := A) (B := A)).commutes r).symm

/-- The complex of maps keeps the multiples of the identity. -/
theorem dualComplexFunctor_map_smul (I : CochainComplex (SheafOfModules.{u} (biOperatorSheaf X)) ℤ)
    (r : k) (K : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ) :
    (dualComplexFunctor X I).map (r • 𝟙 K).op = r • 𝟙 ((dualComplexFunctor X I).obj (op K)) :=
  HomologicalComplex.hom_ext _ _ fun _ => SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun _ =>
    ModuleCat.hom_ext (LinearMap.ext fun z =>
      comp_eq_comp_targetAction (fun U => firstFactor_mul_secondFactor X U.unop) I
        (fun i => map_constantOperator i r) (fun i => map_constantOperator i r)
        (firstFactor_constantOperator X · r) (fun p U s => constantSmul_app r (𝟙 (K.X p)) U s) z))

variable [CharZero k] [Smooth X.hom]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

/-- **Duality is linear**: the dual of a multiple of a map is the multiple of its dual. -/
theorem duality_map_smul_op (r : k)
    {A B : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))} (f : A ⟶ B) :
    (duality X).map (r • f).op = r • (duality X).map f.op :=
  DerivedCategory.map_smul_op_of_complexFunctor (duality X) _ (dualityQIso X)
    (dualComplexFunctor_map_smul X (dualityResolution X) r) f

end ClassicalLanglands

end
