import Canon.Lemmas.DerivedGeometry.DeRhamLine.LineClauses
import Canon.Lemmas.DerivedGeometry.DeRhamLine.Proofs.LineComparison
import Canon.Models.SatakeTheory.ModulesOfComplexes

/-!
# The forgetful functor on D-modules on the line

The complex of Weyl modules of a module with connection on the line, with scalars restricted to
the polynomials, is the complex of the underlying semifree module.  So pullback of D-modules from
the de Rham prestack to the line, read on the derived infinity-category of Weyl modules, is the
forgetful functor.

## Main definitions and results

* `SatakeTheory.DeRhamLine.restrictedParts k`: the natural isomorphism of complexes;
* `SatakeTheory.DeRhamLine.lineForget q`: pullback to the line, as a module over `k[x]`;
* `SatakeTheory.DeRhamLine.natEquiv_lineForget`: on connections it forgets the connection;
* `SatakeTheory.DeRhamLine.isForgetfulFunctor_comp_lineForget`: on the derived infinity-category it
  is the forgetful functor.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat DerivedGeometry DerivedGeometry.DeRhamLine
  DerivedGeometry.Prestack CobordismGeneral.Localisation FurtherTheory.DeRhamLine

namespace SatakeTheory.DeRhamLine

section Restriction

variable (k : Type u) [Field k]

/-- Modules with connection on the line, without the connection. -/
def toSemifreeModule : ConnectionModule (lineDerivation k) ⥤
    SemifreeModuleCat (CommDGAlgCat.ofAlgebra k (MvPolynomial (Fin 1) k)).obj where
  obj M := M.toSemifree
  map f := InducedCategory.homMk ⟨f.toLinearMap, f.map_mem, f.map_d⟩
  map_id _ := rfl
  map_comp _ _ := rfl

variable {k} (M : ConnectionModule (lineDerivation k))

attribute [local instance] ConnectionModule.polynomialModule

/-- One degree of a module with connection, over the polynomials. -/
def restrictedPart (n : ℤ) :
    ((restrictPolynomials k 1).obj ((toWeylComplex k).obj M)).X n ⟶
      ((semifreeComplex k (MvPolynomial (Fin 1) k)).obj ((toSemifreeModule k).obj M)).X n :=
  ModuleCat.ofHom
    (X := ((restrictPolynomials k 1).obj ((toWeylComplex k).obj M)).X n)
    (Y := ((semifreeComplex k (MvPolynomial (Fin 1) k)).obj ((toSemifreeModule k).obj M)).X n)
    { toFun := fun x => ⟨(show M.piece n from x).1, (show M.piece n from x).2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun p x => Subtype.ext
        (congrArg Subtype.val ((M.pieceConnection n).ofPolynomial_smul_section p x)) }

/-- A module with connection, over the polynomials, as the underlying semifree module. -/
def restrictedPartsHom :
    (restrictPolynomials k 1).obj ((toWeylComplex k).obj M) ⟶
      (semifreeComplex k (MvPolynomial (Fin 1) k)).obj ((toSemifreeModule k).obj M) where
  f := restrictedPart M
  comm' i j h := by
    obtain rfl : j + 1 = i := h
    have h₁ : ((toWeylComplex k).obj M).d (j + 1) j = M.weylBoundary j :=
      ChainComplex.of_d M.weylPiece M.weylBoundary j
    have h₂ : ((semifreeComplex k _).obj ((toSemifreeModule k).obj M)).d (j + 1) j =
        partBoundary M.toSemifree.toDGModule j :=
      ChainComplex.of_d (fun n => ModuleCat.of _ (part M.toSemifree.toDGModule n))
        (partBoundary M.toSemifree.toDGModule) j
    refine (congrArg (restrictedPart M (j + 1) ≫ ·) h₂).trans ?_
    refine Eq.trans ?_ (congrArg (fun φ => (ModuleCat.restrictScalars.{u}
      (WeylAlgebra.ofPolynomial (R := k) (σ := Fin 1)).toRingHom).map φ ≫
        restrictedPart M j) h₁).symm
    rfl

variable (k) in
/-- **The complex of a module with connection, over the polynomials, is that of the underlying
semifree module.** -/
def restrictedParts :
    toWeylComplex k ⋙ restrictPolynomials k 1 ⟶
      toSemifreeModule k ⋙ semifreeComplex k (MvPolynomial (Fin 1) k) where
  app := restrictedPartsHom
  naturality _ _ _ := HomologicalComplex.Hom.ext (funext fun _ => rfl)

/-- It is bijective in every degree. -/
theorem quasiIso_restrictedParts : QuasiIso ((restrictedParts k).app M) :=
  quasiIso_of_bijective _ fun _ =>
    ⟨fun _ _ h => Subtype.ext (congrArg Subtype.val h), fun y => ⟨⟨y.1, y.2⟩, rfl⟩⟩

/-- **A functor on localised complexes of Weyl modules that forgets the connection restricts
scalars to the polynomials.** -/
theorem natEquiv_restrict {B D : SSet.{u + 1}} [Quasicategory B] [Quasicategory D]
    {L : nerve (ChainComplex (ModuleCat.{u} (WeylAlgebra k (Fin 1))) ℤ) ⟶ B}
    (hL : IsLocalizationAt (nerveEdges (weylQuasiIsos k)) L)
    {T : nerve (ChainComplex (ModuleCat.{u} (MvPolynomial (Fin 1) k)) ℤ) ⟶ D}
    (hT : ∀ e, nerveEdges (HomologicalComplex.quasiIso (ModuleCat.{u} (MvPolynomial (Fin 1) k))
      (ComplexShape.down ℤ)) e → D.IsInvertibleEdge (T.app _ e)) {P : B ⟶ D}
    (hP : NatEquiv (nerveMap (toWeylComplex k) ≫ L ≫ P)
      (nerveMap (toSemifreeModule k) ≫ nerveMap (semifreeComplex k _) ≫ T)) :
    NatEquiv (L ≫ P) (nerveMap (restrictPolynomials k 1) ≫ T) := by
  obtain ⟨P', hP'⟩ := exists_extension hL ‹Quasicategory D› (nerveMap (restrictPolynomials k 1) ≫ T)
    fun e (he : QuasiIso _) => hT _ (quasiIso_restrictScalars_map
      (WeylAlgebra.ofPolynomial (R := k) (σ := Fin 1)).toRingHom
        (show ComposableArrows _ 1 from e).hom)
  have h₁ : NatEquiv (nerveMap (toWeylComplex k) ≫ nerveMap (restrictPolynomials k 1) ≫ T)
      (nerveMap (toSemifreeModule k) ≫ nerveMap (semifreeComplex k _) ≫ T) := by
    have h := natEquiv_nerveMap_comp_of_app hT (restrictedParts k) quasiIso_restrictedParts
    rwa [InfinityCat.nerveMap_comp_comp, InfinityCat.nerveMap_comp_comp] at h
  have h₂ : NatEquiv P P' := natEquiv_of_comp (isLocalizationAt_toWeylComplex_comp hL)
    ‹Quasicategory D› (by
      rw [Category.assoc, Category.assoc]
      exact natEquiv_trans hP (natEquiv_trans (natEquiv_symm h₁)
        (natEquiv_comp_left (nerveMap (toWeylComplex k)) (natEquiv_symm hP'))))
  exact natEquiv_trans (natEquiv_comp_left L h₂) hP'

end Restriction

section Sheaves

variable {k : Type u} [Field k]

/-- Single modules with connection, without the connection, are single semifree modules. -/
theorem single_forget :
    ConnectionModule.single (lineDerivation k) ⋙ ConnectionTuples.forget (lineDerivation k) =
      toSemifreeModule k ⋙ semifreeSingle (polynomialDGAlgebra k 1).1 :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => heq_of_eq
    (Subtype.ext (ModuleTuple.Hom.ext rfl rfl fun _ _ => rfl))

variable [CharZero k]

/-- D-modules on the line, pulled back to the line, as modules over `k[x]`. -/
abbrev lineForget (q : linePrestack k ⟶ deRham (linePrestack k)) :
    (DMod (linePrestack k) : SSet.{u + 1}) ⟶ moduleCategory (polynomialDGAlgebra k 1) :=
  underlyingPullback q ≫ underlyingEvaluation (linePrestack k)
    (Spec.dgIdentityPoint (algebraVertex (polynomialDGAlgebra k 1)))

variable {q : linePrestack k ⟶ deRham (linePrestack k)}
  {Λ : nerve (ConnectionTuples (lineDerivation k)) ⟶ DModTensor (linePrestack k)}
  {L : nerve (ChainComplex (ModuleCat.{u} (WeylAlgebra k (Fin 1))) ℤ) ⟶ DMod (linePrestack k)}

/-- **On connections, pullback to the line forgets the connection.** -/
theorem natEquiv_lineForget
    (hΛ : AreNaturallyEquivalentOver (modProj _)
      (Λ ≫ pullback q ≫ evaluation (linePrestack k)
        (Spec.dgIdentityPoint (algebraVertex (polynomialDGAlgebra k 1))))
      (nerveMap (ConnectionTuples.forget (lineDerivation k)) ≫
        constantForms (polynomialDGAlgebra k 1)))
    (hL : AreNaturallyEquivalentOver (qcohProj (deRham (linePrestack k)))
      (nerveMap (toWeylComplex k) ≫ L ≫ (DMod (linePrestack k)).ι)
      (nerveMap (ConnectionModule.single (lineDerivation k)) ≫ Λ)) :
    AreNaturallyEquivalent (nerveMap (toWeylComplex k) ≫ L ≫ lineForget q)
      (nerveMap (toSemifreeModule k) ≫ semifreeToModules (polynomialDGAlgebra k 1)) := by
  let R := polynomialDGAlgebra k 1
  let y := Spec.dgIdentityPoint (algebraVertex R)
  let ev : (QCohTensor (deRham (linePrestack k)) : SSet.{u + 1}) ⟶ Mod (algebraVertex R) :=
    pullback q ≫ evaluation (linePrestack k) y
  have hι : lineForget q ≫ (InfinityCat.underlying (modProj (algebraVertex R))).ι =
      (DMod (linePrestack k)).ι ≫ ev :=
    (Category.assoc _ _ _).trans ((congrArg (underlyingPullback q ≫ ·)
      (Subcomplex.lift_ι _ _)).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ evaluation (linePrestack k) y) (Subcomplex.lift_ι _ _)).trans
          (Category.assoc _ _ _))))
  have hev : ev ≫ modProj (algebraVertex R) = qcohProj (deRham (linePrestack k)) :=
    (Category.assoc _ _ _).trans ((congrArg (pullback q ≫ ·)
      (evaluation_proj (linePrestack k) y)).trans (pullback_proj q))
  have hq : IsCoCartesianFibration (modProj (algebraVertex R)) :=
    (isSymmetricMonoidal_modProj R).isCoCartesianFibration
  have := hq.1
  have h₁ : AreNaturallyEquivalentOver (modProj (algebraVertex R))
      (nerveMap (toWeylComplex k) ≫ L ≫ (DMod (linePrestack k)).ι ≫ ev)
      (nerveMap (ConnectionModule.single (lineDerivation k)) ≫ Λ ≫ ev) := by
    simpa only [Category.assoc] using
      CatTransfer.areNaturallyEquivalentOver_comp_right (r := modProj (algebraVertex R)) ev hev hL
  have h₂ : AreNaturallyEquivalentOver (modProj (algebraVertex R))
      (nerveMap (ConnectionModule.single (lineDerivation k)) ≫ Λ ≫ ev)
      ((nerveMap (toSemifreeModule k) ≫ semifreeToModules R) ≫
        (InfinityCat.underlying (modProj (algebraVertex R))).ι) := by
    have e : nerveMap (ConnectionModule.single (lineDerivation k)) ≫
        nerveMap (ConnectionTuples.forget (lineDerivation k)) ≫ constantForms R =
          (nerveMap (toSemifreeModule k) ≫ semifreeToModules R) ≫
            (InfinityCat.underlying (modProj (algebraVertex R))).ι :=
      (congrArg (fun F => nerveMap F ≫ constantForms R) single_forget).trans
        ((congrArg (nerveMap (toSemifreeModule k) ≫ ·) (semifreeSingle_constantForms R)).trans
          (Category.assoc _ _ _).symm)
    exact e ▸ CatTransfer.areNaturallyEquivalentOver_comp_left
      (nerveMap (ConnectionModule.single (lineDerivation k))) hΛ
  refine AreNaturallyEquivalentOver.of_comp_fibre_ι ?_
  have e : (nerveMap (toWeylComplex k) ≫ L ≫ lineForget q) ≫
      (InfinityCat.underlying (modProj (algebraVertex R))).ι =
        nerveMap (toWeylComplex k) ≫ L ≫ (DMod (linePrestack k)).ι ≫ ev :=
    (Category.assoc _ _ _).trans (congrArg (nerveMap (toWeylComplex k) ≫ ·)
      ((Category.assoc _ _ _).trans (congrArg (L ≫ ·) hι)))
  exact e ▸ CatTransfer.areNaturallyEquivalentOver_trans hq h₁ h₂

/-- **On the derived infinity-category of Weyl modules, pullback to the line is the forgetful
functor.** -/
theorem isForgetfulFunctor_comp_lineForget
    (hΛ : AreNaturallyEquivalentOver (modProj _)
      (Λ ≫ pullback q ≫ evaluation (linePrestack k)
        (Spec.dgIdentityPoint (algebraVertex (polynomialDGAlgebra k 1))))
      (nerveMap (ConnectionTuples.forget (lineDerivation k)) ≫
        constantForms (polynomialDGAlgebra k 1)))
    (hL : InfinityCat.IsLocalization L {e | QuasiIso (show ComposableArrows
      (ChainComplex (ModuleCat.{u} (WeylAlgebra k (Fin 1))) ℤ) 1 from e).hom})
    (hLs : AreNaturallyEquivalentOver (qcohProj (deRham (linePrestack k)))
      (nerveMap (toWeylComplex k) ≫ L ≫ (DMod (linePrestack k)).ι)
      (nerveMap (ConnectionModule.single (lineDerivation k)) ≫ Λ))
    {E : derivedInfinityCategory (ModuleCat.{u} (WeylAlgebra k (Fin 1))) ⟶ DMod (linePrestack k)}
    (hE : AreNaturallyEquivalent (derivedOfFibrant (ModuleCat.{u} (WeylAlgebra k (Fin 1))) ≫ E)
      (nerveMap (IsFibrantComplex (ModuleCat.{u} (WeylAlgebra k (Fin 1)))).ι ≫ L)) :
    IsForgetfulFunctor (E ≫ lineForget q) := by
  obtain ⟨T, hT⟩ := exists_isModuleOfComplex k 1
  have := hL.1
  have := hT.1.1
  refine ⟨T, hT, areNaturallyEquivalent_of_natEquiv ?_⟩
  have h₁ : NatEquiv (L ≫ lineForget q) (nerveMap (restrictPolynomials k 1) ≫ T) :=
    natEquiv_restrict (isLocalizationAt_mem_of_isLocalization hL)
      (isLocalizationAt_mem_of_isLocalization hT.1).1
      (natEquiv_trans (natEquiv_of_areNaturallyEquivalent (natEquiv_lineForget hΛ hLs))
        (natEquiv_comp_left (nerveMap (toSemifreeModule k)) (natEquiv_symm hT.natEquiv)))
  have h₂ : NatEquiv (derivedOfFibrant _ ≫ E ≫ lineForget q)
      (nerveMap (IsFibrantComplex (ModuleCat.{u} (WeylAlgebra k (Fin 1)))).ι ≫ L ≫ lineForget q) :=
    natEquiv_comp_right (natEquiv_of_areNaturallyEquivalent hE) (lineForget q)
  have h₃ := natEquiv_trans h₂ (natEquiv_comp_left
    (nerveMap (IsFibrantComplex (ModuleCat.{u} (WeylAlgebra k (Fin 1)))).ι) h₁)
  rw [← InfinityCat.nerveMap_comp_comp] at h₃
  exact h₃

end Sheaves

end SatakeTheory.DeRhamLine

end
