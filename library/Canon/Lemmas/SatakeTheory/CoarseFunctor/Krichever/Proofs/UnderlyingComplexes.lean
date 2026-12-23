import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.RepresentationSheaves
import Canon.Lemmas.InfinityCat.Operators.VerticalIso
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.ComplexColours
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.OriginValues
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.SliceValues

/-!
# Sheaves of representations on the slice under the trivial torsor

The pullback of the sheaf of a complex of representations to the slice of the classifying stack
under the trivial torsor is determined by its value at the trivial torsor over the field, which is
the value of the complex.  So it does not depend on the action: it is that of the underlying complex
of vector spaces, as a monoidal functor.

## Main results

* `SatakeTheory.CoarseFunctor.exists_originIso`: the values of the sheaves are those of the complexes.
* `SatakeTheory.CoarseFunctor.exists_forgetColours_iso`: the sheaves do not depend on the actions.
-/

universe u u' v' w' t'

open CategoryTheory Simplicial Opposite SSet InfinityCat InfinityCat.Operators MonoidalCategory
  CartesianMonoidalCategory InfinityCat.HomotopyAction DerivedGeometry DerivedGeometry.ComoduleTuple
  DerivedGeometry.PerfectStacks DerivedGeometry.TrivialTorsors
  InfinityCat.SymmetricMonoidalInfinityCategory
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory.CoarseFunctor

/-- Symmetric monoidal equivalences are equivalences of monoidal homotopy categories. -/
theorem isEquivalence_ofSymMon {C D : SymmetricMonoidalInfinityCategory.{u}} {f : C.total ⟶ D.total}
    (hf : IsSymmetricMonoidalFunctor C D f) (he : InfinityCat.IsEquivalence f) :
    (colourFunctor (isOperatorCategory_homotopyIndex C) (isOperatorCategory_homotopyIndex D)
      (ofSymMon hf)).IsEquivalence := by
  have := C.isSymmetricMonoidal.isCoCartesianFibration.1
  have := D.isSymmetricMonoidal.isCoCartesianFibration.1
  have hu := (he.isEquivalenceOver C.isSymmetricMonoidal.isCoCartesianFibration
    D.isSymmetricMonoidal.isCoCartesianFibration hf.1).isEquivalence_underlyingMap
  have : (HoCat.functor (underlyingFunctor hf)).IsEquivalence := isEquivalence_hoFunctor_map hu
  have := isEquivalence_underlyingToColours C
  have := isEquivalence_underlyingToColours D
  have : (underlyingToColours C ⋙ colourFunctor (isOperatorCategory_homotopyIndex C)
      (isOperatorCategory_homotopyIndex D) (ofSymMon hf)).IsEquivalence :=
    Functor.isEquivalence_of_iso (underlyingToColoursIso hf).symm
  exact Functor.isEquivalence_of_comp_left (underlyingToColours C) _

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- The monoidal functor of a symmetric monoidal functor out of complexes of representations. -/
abbrev complexColours {D : SymmetricMonoidalInfinityCategory.{u + 1}}
    {l : nerve (ComoduleTuple k H) ⟶ D.total}
    (hl : IsSymMonFunctor (ComoduleTuple.proj k H) D.proj l) :
    ComplexColours k H ⥤ Colours (isOperatorCategory_homotopyIndex D) :=
  colourFunctor (isOperatorCategory_toFinPtd k H) (isOperatorCategory_homotopyIndex D)
    (representationOperatorMap hl)

variable [CharZero k]

variable (k) in
/-- The symmetric monoidal category of modules over the resolved field. -/
abbrev groundModules : SymmetricMonoidalInfinityCategory.{u + 1} :=
  ⟨_, _, isSymmetricMonoidal_modProj (resolvedGround k)⟩

variable (k) in
/-- Complexes over the resolved field, in the homotopy category of modules. -/
abbrev complexModules : SemifreeOperators (resolvedGround k).1 ⥤
    ((truncation 2).obj (groundModules k).total).HomotopyCategory :=
  nerveToHo ⋙ toBaseHo (constantForms (resolvedGround k))

theorem complexModules_comp_homotopyIndex :
    complexModules k ⋙ homotopyIndex (groundModules k).proj =
      SemifreeOperators.toFinPtd (resolvedGround k).1 :=
  (Functor.assoc _ _ _).trans ((congrArg (nerveToHo ⋙ ·)
    ((mapHomotopyCategory_comp_indexFunctor (projNerve (groundModules k)) _).trans
      (congrArg (fun g => indexFunctor (D := FinPtd.{u + 1}) g)
        (constantForms_comp_toNFin (resolvedGround k))))).trans
    (nerveToHo_comp_indexFunctor fun _ _ => rfl))

theorem complexModules_eq {C : Type (u + 1)} [Category.{u} C]
    (W : C ⥤ SemifreeOperators (resolvedGround k).1) : W ⋙ complexModules k =
      nerveToHo ⋙ toBaseHo (nerveMap W ≫ constantForms (resolvedGround k)) := by
  rw [toBaseHo_comp, ← Functor.assoc, ← Functor.assoc]
  exact congrArg (· ⋙ toBaseHo (constantForms (resolvedGround k))) (nerveToHo_comp_nerveMap W).symm

/-- The value of a complex with trivial coactions lies over the same finite set. -/
theorem map_trivialValue (X : ComoduleTuple k H) :
    ∃ h, (homotopyIndex (groundModules k).proj).map
      ((complexModules k).map (trivialValue X).hom) = eqToHom h := by
  have hc := complexModules_comp_homotopyIndex (k := k)
  refine ⟨(Functor.congr_obj hc _).trans (Functor.congr_obj hc ((originOperators k H).obj X)).symm,
    (Functor.congr_hom hc (trivialValue X).hom).trans ?_⟩
  exact (congrArg (eqToHom _ ≫ ·) (Category.id_comp _)).trans (eqToHom_trans _ _)

section Forget

variable {E : Type u'} [Category.{v'} E] {P : E ⥤ FinPtd.{u + 1}} (hP : IsOperatorCategory P)
  {E' : Type w'} [Category.{t'} E'] {P' : E' ⥤ FinPtd.{u + 1}} (hP' : IsOperatorCategory P')
  {R : OperatorMap (toFinPtd k H) P} {R' : OperatorMap P P'}
  (S : OperatorMap P' (homotopyIndex (groundModules k).proj))
  [(colourFunctor hP' (isOperatorCategory_homotopyIndex (groundModules k)) S).Full]
  [(colourFunctor hP' (isOperatorCategory_homotopyIndex (groundModules k)) S).Faithful]

/-- **Monoidal functors with the values at the trivial torsor** do not depend on the coactions. -/
theorem exists_trivialTuples_iso
    (ν : (R.comp R').functor ⋙ S.functor ≅ originOperators k H ⋙ complexModules k)
    (hν : ∀ X, ∃ h, (homotopyIndex (groundModules k).proj).map (ν.hom.app X) = eqToHom h) :
    ∃ e : forgetColours k H ⋙ restrictColours (Bialgebra.unitBialgHom k H) ⋙
        colourFunctor (isOperatorCategory_toFinPtd k H) hP R ⋙ colourFunctor hP hP' R' ≅
          colourFunctor (isOperatorCategory_toFinPtd k H) hP R ⋙ colourFunctor hP hP' R',
      NatTrans.IsMonoidal e.hom ∧ ∀ X : ComplexColours k H,
        ((colourFunctor hP' (isOperatorCategory_homotopyIndex (groundModules k)) S).map
            (e.hom.app X)).1 ≫ ν.hom.app X.1 =
          ν.hom.app ((trivialTuples k H).obj X.1) ≫
            (complexModules k).map (trivialValue X.1).hom := by
  let a := restrictOperators (Bialgebra.counitBialgHom k H)
  let b := restrictOperators (Bialgebra.unitBialgHom k H)
  let Q := R.comp R'
  let τ : (a.comp (b.comp Q)).functor ⋙ S.functor ≅ Q.functor ⋙ S.functor :=
    Functor.isoWhiskerLeft (trivialTuples k H) ν ≪≫
      Functor.isoWhiskerRight (trivialValueIso k H) (complexModules k) ≪≫ ν.symm
  obtain ⟨e, he, h⟩ := exists_colourFunctor_iso (isOperatorCategory_toFinPtd k H) hP'
    (isOperatorCategory_homotopyIndex (groundModules k)) (R := a.comp (b.comp Q)) (R' := Q) S τ
      fun X => exists_map_comp_eq (hν _) (exists_map_comp_eq (map_trivialValue X)
        (exists_map_inv_eq (e := ν.app X) (hν X)))
  let c := colourFunctorComp (isOperatorCategory_toFinPtd k H) hP hP' R R'
  let c₁ := colourFunctorComp (isOperatorCategory_toFinPtd k k) (isOperatorCategory_toFinPtd k H)
    hP' b Q
  let c₂ := colourFunctorComp (isOperatorCategory_toFinPtd k H) (isOperatorCategory_toFinPtd k k)
    hP' a (b.comp Q)
  have : NatTrans.IsMonoidal c.hom := inferInstance
  have : NatTrans.IsMonoidal c₁.hom := inferInstance
  have : NatTrans.IsMonoidal c₂.hom := inferInstance
  let d := Functor.isoWhiskerLeft (forgetColours k H) (Functor.isoWhiskerLeft (restrictColours
    (Bialgebra.unitBialgHom k H)) c.symm ≪≫ c₁.symm) ≪≫ c₂.symm
  have h₀ (X) : (d ≪≫ e ≪≫ c).hom.app X = e.hom.app X :=
    (congrArg (· ≫ e.hom.app X ≫ 𝟙 _) ((congrArg (· ≫ 𝟙 _) (Category.id_comp _)).trans
      (Category.id_comp _))).trans ((Category.id_comp _).trans (Category.comp_id _))
  refine ⟨d ≪≫ e ≪≫ c, inferInstanceAs (NatTrans.IsMonoidal ((Functor.whiskerLeft _
    (Functor.whiskerLeft _ c.inv ≫ c₁.inv) ≫ c₂.inv) ≫ e.hom ≫ c.hom)), fun X => ?_⟩
  refine (congrArg (· ≫ ν.hom.app X.1) ((congrArg (fun f => ((colourFunctor hP'
    (isOperatorCategory_homotopyIndex (groundModules k)) S).map f).1) (h₀ X)).trans (h X))).trans ?_
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (ν.inv_hom_id_app X.1)).trans (Category.comp_id _))))

end Forget

section Slice

variable [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}
  {Z P : Prestack k} {G : (sections k H : SSet.{u + 1}) ⟶ (Prestack.qcohMonoidal hm Z).total}
  (hl : IsSymMonFunctor (proj k H) (Prestack.qcohMonoidal hm Z).proj (toSections k H ≫ G))
  (p : P ⟶ Z) {E : (Prestack.qcohMonoidal hm P).total ⟶ (groundModules k).total}
  (hE : IsSymmetricMonoidalFunctor (Prestack.qcohMonoidal hm P) (groundModules k) E)
  {F : (sections k H : SSet.{u + 1}) ⟶ (sections k H : SSet.{u + 1})}
  (hF : G ≫ Prestack.pullback p ≫ E = F ≫ sectionsValue k H)
  {Θ : (sections k H : SSet.{u + 1}) ⊗ Δ[1] ⟶ (sections k H : SSet.{u + 1})}
  (h₀ : ι₀ ≫ Θ = F) (h₁ : ι₁ ≫ Θ = 𝟙 _)

/-- The sheaves of complexes on the slice, as a map of categories of operators. -/
abbrev sliceOperators :
    OperatorMap (toFinPtd k H) (homotopyIndex (Prestack.qcohMonoidal hm P).proj) :=
  (representationOperatorMap hl).comp (ofSymMon (C := Prestack.qcohMonoidal hm Z)
    (D := Prestack.qcohMonoidal hm P) (Prestack.isSymMonFunctor_pullback hm p))

include hF in
/-- **The values of the sheaves of complexes** are those of the complexes. -/
theorem exists_originIso (hΘ : Θ ≫ sectionsProj k H = fst _ _ ≫ F ≫ sectionsProj k H)
    (hinv : ∀ c, IsInvertibleEdge (MapEdge.component Θ h₀ h₁ c)) :
    ∃ ν : (sliceOperators hl p).functor ⋙ (ofSymMon hE).functor ≅
        originOperators k H ⋙ complexModules k,
      (∀ X, ∃ h, (homotopyIndex (groundModules k).proj).map (ν.hom.app X) = eqToHom h) ∧
        ∀ X, Arrow.mk (ν.hom.app X) = Arrow.mk (HomotopyCategory.homMk ((MapEdge.component Θ h₀ h₁
          ((toSections k H).app _ (nerveEquiv.symm X))).map (sectionsValue k H)).toTruncated) := by
  let Φ : nerve (ComoduleTuple k H) ⊗ Δ[1] ⟶ (groundModules k).total :=
    toSections k H ▷ Δ[1] ≫ Θ ≫ sectionsValue k H
  have h₀' : ι₀ ≫ Φ = (toSections k H ≫ G) ≫ Prestack.pullback p ≫ E := by
    rw [ι₀_comp_assoc, reassoc_of% h₀, Category.assoc, hF]
  have h₁' : ι₁ ≫ Φ = nerveMap (originOperators k H) ≫ constantForms (resolvedGround k) := by
    rw [ι₁_comp_assoc, reassoc_of% h₁, nerveMap_originOperators]
  have hc (v : (nerve (ComoduleTuple k H)) _⦋0⦌) : (MapEdge.component Φ h₀' h₁' v).edge =
      ((MapEdge.component Θ h₀ h₁ ((toSections k H).app _ v)).map (sectionsValue k H)).edge := by
    change yonedaEquiv (lift (const v) (𝟙 Δ[1]) ≫ toSections k H ▷ Δ[1] ≫ Θ ≫ sectionsValue k H) = _
    rw [lift_whiskerRight_assoc, const_comp]
    rfl
  have e : (sliceOperators hl p).functor ⋙ (ofSymMon hE).functor =
      nerveToHo ⋙ toBaseHo ((toSections k H ≫ G) ≫ Prestack.pullback p ≫ E) := by
    rw [toBaseHo_comp, toBaseHo_comp]
    rfl
  have hΦ : Φ ≫ (groundModules k).proj = fst _ _ ≫
      ((toSections k H ≫ G) ≫ Prestack.pullback p ≫ E) ≫ (groundModules k).proj := by
    have h : (toSections k H ≫ G) ≫ Prestack.pullback p ≫ E =
        toSections k H ≫ F ≫ sectionsValue k H := by
      rw [Category.assoc, hF]
    have hv : sectionsValue k H ≫ (groundModules k).proj = sectionsProj k H :=
      sectionsValue_proj k H
    rw [h]
    simp only [Φ, Category.assoc, hv, hΘ, whiskerRight_fst_assoc]
  obtain ⟨ν, hν, ha⟩ := exists_nerveIso (D := groundModules k) h₀' h₁' hΦ (fun v =>
    isInvertibleEdge_of_edge_eq (hc v).symm ((hinv _).map _)) e (complexModules_eq _)
  exact ⟨ν, hν, fun X => (ha X).trans (HomotopyCategory.congr_arrowMk_homMk _ _ (hc _))⟩

/-- The values of sheaves on the slice, as a monoidal functor. -/
abbrev valueColours : Colours (isOperatorCategory_homotopyIndex (Prestack.qcohMonoidal hm P)) ⥤
    Colours (isOperatorCategory_homotopyIndex (groundModules k)) :=
  colourFunctor _ _ (ofSymMon hE)

/-- **Sheaves of complexes of representations on the slice** do not depend on the actions, as a
monoidal functor; on the values the isomorphism is that of the complexes. -/
theorem exists_forgetColours_iso (he : InfinityCat.IsEquivalence E)
    (ν : (sliceOperators hl p).functor ⋙ (ofSymMon hE).functor ≅
      originOperators k H ⋙ complexModules k)
    (hν : ∀ X, ∃ h, (homotopyIndex (groundModules k).proj).map (ν.hom.app X) = eqToHom h) :
    ∃ e : forgetColours k H ⋙ restrictColours (Bialgebra.unitBialgHom k H) ⋙ complexColours hl ⋙
        Prestack.pullbackColourMap hm p ≅ complexColours hl ⋙ Prestack.pullbackColourMap hm p,
      NatTrans.IsMonoidal e.hom ∧ ∀ X : ComplexColours k H,
        ((valueColours hE).map (e.hom.app X)).1 ≫ ν.hom.app X.1 =
          ν.hom.app ((trivialTuples k H).obj X.1) ≫
            (complexModules k).map (trivialValue X.1).hom := by
  have := isEquivalence_ofSymMon hE he
  exact exists_trivialTuples_iso (isOperatorCategory_homotopyIndex _)
    (isOperatorCategory_homotopyIndex _) (ofSymMon hE) ν hν

end Slice

end SatakeTheory.CoarseFunctor

end
