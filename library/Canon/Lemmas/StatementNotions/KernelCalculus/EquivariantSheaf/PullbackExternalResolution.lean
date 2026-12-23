/-
Derived pullback of external products.
-/
import Canon.Lemmas.Algebra.Homology.TwoSidedBar.Composite
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.PullbackExternalUnderived
import Canon.Lemmas.StatementNotions.KernelCalculus.Homology.TotalisationQuasiIsoTotal
import Canon.Lemmas.StatementNotions.KernelCalculus.Homology.TwoSidedBar.CoverComplex

/-!
# Bar complexes on external products of resolutions

On the external product of the resolutions by powers of the free cover of two complexes, bounded
or not, the totalised bar complex of a product of morphisms maps quasi-isomorphically to the
termwise pullback.

## Main results

* `KernelCalculus.AlgebraicGeometry.GradedRingDiagram.free_tot_externalObj`
* `KernelCalculus.AlgebraicGeometry.GradedRingDiagram.totalisesToQuasiIso_externalTotal`
-/

open CategoryTheory KernelCalculus.CategoryTheory CategoryTheory.Linear
  CategoryTheory.Linear.RightModule Limits ComplexShape

open DirectSum TensorProduct HomologicalComplex₂ KernelCalculus.HomologicalComplex₂

noncomputable section

namespace KernelCalculus

/-- Transport of bifunctors of complexes with one complex fixed. -/
theorem CategoryTheory.Functor.exists_bifunctorRowsIso {C₁ C₂ D C₁' C₂' D' : Type*} [Category* C₁]
    [Category* C₂] [Category* D] [Category* C₁'] [Category* C₂'] [Category* D'] [Preadditive C₁]
    [Preadditive C₂] [Preadditive D] [Preadditive C₁'] [Preadditive C₂'] [Preadditive D']
    {F : C₁ ⥤ C₂ ⥤ D} [F.Additive] [∀ X, (F.obj X).Additive]
    {F' : C₁' ⥤ C₂' ⥤ D'} [F'.Additive] [∀ X, (F'.obj X).Additive]
    {G₁ : C₁ ⥤ C₁'} [G₁.Additive] {G₂ : C₂ ⥤ C₂'} [G₂.Additive] {H : D ⥤ D'} [H.Additive]
    [∀ L : HomologicalComplex₂ D (up ℤ) (up ℤ), L.HasTotal (up ℤ)]
    [∀ L : HomologicalComplex₂ D' (up ℤ) (up ℤ), L.HasTotal (up ℤ)]
    [∀ J : Type, PreservesColimitsOfShape (Discrete J) H]
    (e : G₁ ⋙ F' ⋙ (Functor.whiskeringLeft _ _ _).obj G₂ ≅ F ⋙
      (Functor.whiskeringRight _ _ _).obj H)
    (L : CochainComplex C₂ ℤ) :
    ∃ L' : CochainComplex C₂' ℤ, Nonempty
      (totalisation (Functor.bifunctorRows F L) ⋙ H.mapHomologicalComplex (up ℤ) ≅
        G₁.mapHomologicalComplex (up ℤ) ⋙ totalisation (Functor.bifunctorRows F' L')) :=
  ⟨_, ⟨Functor.bifunctorRowsTransportIso e L⟩⟩

end KernelCalculus

namespace KernelCalculus.HomologicalComplex₂

universe v u v' u'

variable {A A₁ A₁' A₂ : Type*} [Category* A] [Abelian A] [Category* A₁] [Abelian A₁]
  [Category* A₁'] [Abelian A₁'] [Category* A₂] [Abelian A₂] {B : Type u'} [Category.{v'} B]
  [Abelian B]
  [∀ K : HomologicalComplex₂ A₁ (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  [∀ K : HomologicalComplex₂ A₂ (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  [∀ K : HomologicalComplex₂ B (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  [∀ K : HomologicalComplex₂ (CochainComplex B ℤ) (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  [∀ K : HomologicalComplex₂ (CochainComplex A₂ ℤ) (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  [∀ J : Type, HasColimitsOfShape (Discrete J) A₂] [∀ J : Type, HasColimitsOfShape (Discrete J) B]
  {R : Type u} [Ring R]
  [∀ L : HomologicalComplex₂ (ModuleCat.{v} R) (up ℤ) (up ℤ), L.HasTotal (up ℤ)] {σ : Type*}
  {G : σ → B ⥤ ModuleCat.{v} R} [∀ i, (G i).Additive] [∀ i, PreservesFiniteLimits (G i)]
  [∀ i, PreservesFiniteColimits (G i)]
  [∀ (i : σ) (J : Type), PreservesColimitsOfShape (Discrete J) (G i)]
  {Φ : A₂ ⥤ CochainComplex B ℤ} [Φ.Additive]
  [∀ J : Type, PreservesColimitsOfShape (Discrete J) Φ]
  {T : A₂ ⥤ B} [T.Additive] [∀ J : Type, PreservesColimitsOfShape (Discrete J) T]

/-- An augmentation at a bifunctor of a totalised resolution bounded above and a complex. -/
theorem totalisesToQuasiIso_mapBifunctor_of_le (hG : JointlyReflectIsomorphisms G)
    (τ : Φ ⟶ T ⋙ HomologicalComplex.single B (up ℤ) 0) (C : A ⥤ CochainComplex A₁ ℤ)
    [C.Additive] (K : CochainComplex A ℤ) (F : A₁ ⥤ A₁' ⥤ A₂) [F.Additive]
    [∀ X, (F.obj X).Additive]
    [∀ (J : Type) (Y : A₁'), PreservesColimitsOfShape (Discrete J) (F.flip.obj Y)]
    (L : CochainComplex A₁' ℤ)
    [((C ⋙ totalisation (F.bifunctorRows L)) ⋙ totalisation Φ).PreservesMonomorphisms]
    [((C ⋙ totalisation (F.bifunctorRows L)) ⋙
      T.mapHomologicalComplex (up ℤ)).PreservesMonomorphisms] (b : ℤ)
    (h₀ : ∀ M p, b < p → IsZero ((C.obj M).X p))
    (h : ∀ M p, p ≤ b → TotalisesToQuasiIso τ
      (((F.obj ((C.obj M).X p)).mapHomologicalComplex (up ℤ)).obj L)) :
    TotalisesToQuasiIso τ (((F.mapBifunctorHomologicalComplex (up ℤ) (up ℤ) ⋙
      (Functor.whiskeringRight _ _ _).obj
        (totalFunctor A₂ (up ℤ) (up ℤ) (up ℤ))).obj ((totalisation C).obj K)).obj L) :=
  totalisesToQuasiIso_mapBifunctor hG τ C K F L fun M =>
    totalisesToQuasiIso_total_of_le hG τ _ b
      (fun p hp => Functor.map_isZero (F.bifunctorRows L) (h₀ M p hp)) (h M)

end KernelCalculus.HomologicalComplex₂

namespace KernelCalculus.AlgebraicGeometry.GradedRingDiagram

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.GradedRingDiagram

open External PullbackExternal

variable {P Q P' Q' : Type} [Preorder P] [Preorder Q] [Preorder P'] [Preorder Q']
  {X : GradedRingDiagram P} {Y : GradedRingDiagram Q} {X' : GradedRingDiagram P'}
  {Y' : GradedRingDiagram Q'}

/-- External products of modules free on opens are free on products of opens. -/
theorem free_tot_externalObj (M : X.Modules) (N : Y.Modules) (U : P × Q)
    [Module.Free (X.ring U.1) (Tot M U.1)] [Module.Free (Y.ring U.2) (Tot N U.2)] :
    Module.Free ((X.prod Y).ring U) (Tot (obj M N) U) := by
  let bM := Module.Free.chooseBasis (X.ring U.1) (Tot M U.1)
  let bN := Module.Free.chooseBasis (Y.ring U.2) (Tot N U.2)
  let E : Tot (obj M N) U ≃+ (_ × _ →₀ (X.prod Y).ring U) :=
    ((totEquivPairTot M N U).trans ((TensorProduct.congr (bM.repr.restrictScalars ℂ)
      (bN.repr.restrictScalars ℂ)).trans
        (finsuppTensorFinsupp ℂ ℂ (X.ring U.1) (Y.ring U.2) _ _))).toAddEquiv
  have hE (x : Tot M U.1) (y : Tot N U.2) (i) (j) :
      E (sectionTmul M N U x y) (i, j) = tmulFn (bM.repr x i) (bN.repr y j) := by
    show finsuppTensorFinsupp ℂ ℂ (X.ring U.1) (Y.ring U.2) _ _ (TensorProduct.congr
      (bM.repr.restrictScalars ℂ) (bN.repr.restrictScalars ℂ)
        (totEquivPairTot M N U (sectionTmul M N U x y))) (i, j) = _
    rw [totEquivPairTot_sectionTmul, TensorProduct.congr_tmul, finsuppTensorFinsupp_apply]
    rfl
  refine Module.Free.of_equiv (E.toLinearEquiv fun f t => ?_).symm
  induction t using sections_induction with
  | hadd t t' ht ht' => rw [smul_add, map_add, map_add, smul_add, ht, ht']
  | htmul x y =>
    induction f using TensorProduct.induction_on with
    | zero =>
      exact ((congrArg E (zero_smul ((X.prod Y).ring U) _)).trans (map_zero E)).trans
        (zero_smul ((X.prod Y).ring U) _).symm
    | add a b ha hb =>
      refine (congrArg E (add_smul (R := (X.prod Y).ring U) a b _)).trans ?_
      exact (map_add E _ _).trans ((congrArg₂ (· + ·) ha hb).trans
        (add_smul (R := (X.prod Y).ring U) a b _).symm)
    | tmul a b =>
      refine Finsupp.ext fun ij => ?_
      show E ((show (X.prod Y).ring U from a ⊗ₜ[ℂ] b) • sectionTmul M N U x y) ij =
        tmulFn a b • E (sectionTmul M N U x y) ij
      rw [smul_sectionTmul, hE, hE, map_smul, map_smul]
      exact (Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).symm

/-- The terms of the resolution are free on opens. -/
theorem free_tot_coverComplex (M : X.Modules) :
    ∀ p, p ≤ 0 → ∀ U, Module.Free (X.ring U) (Tot (((coverComplex ℂ X.Site).obj M).X p) U)
  | Int.negSucc n, _ => fun U =>
    free_tot_freeCover (AugmentedResolution.power (freeCover ℂ X.Site) M (n + 1)) U
  | Int.ofNat 0, _ => fun U => free_tot_freeCover M U
  | Int.ofNat (n + 1), h => absurd h (by rw [Int.ofNat_eq_natCast]; omega)

theorem isZero_coverComplex_X (M : X.Modules) :
    ∀ p, 0 < p → IsZero (((coverComplex ℂ X.Site).obj M).X p)
  | Int.negSucc n, h => absurd h (by omega)
  | Int.ofNat 0, h => absurd h (by simp)
  | Int.ofNat (_ + 1), _ => isZero_zero _

instance (M : X.Modules) :
    (((externalProduct X Y).obj M).mapHomologicalComplex (up ℤ)).PreservesMonomorphisms where
  preserves {_ _} f _ := @HomologicalComplex.mono_of_mono_f _ _ _ _ _ _ _ _ fun p =>
    inferInstanceAs (Mono (((externalProduct X Y).obj M).map (f.f p)))

theorem jointlyReflect_valueAt :
    JointlyReflectIsomorphisms fun A : X.Site => RightModule.valueAt ℂ A :=
  jointlyReflectIsomorphisms_valueAt

variable (φ : Map X X') (ψ : Map Y Y')

/-- The augmentation of the bar complex of a product of morphisms. -/
@[reducible] def prodAug : bar (Map.prodMap φ ψ).bimodule ⟶
    tensorWith (Map.prodMap φ ψ).bimodule ⋙ HomologicalComplex.single _ (up ℤ) 0 :=
  barToTensor _

/-- Pullback of external products with a module, termwise. -/
def externalRightMapIso (F : X'.Modules) :
    ((externalProduct X' Y').obj F).mapHomologicalComplex (up ℤ) ⋙
        (tensorWith (Map.prodMap φ ψ).bimodule).mapHomologicalComplex (up ℤ) ≅
      (tensorWith ψ.bimodule).mapHomologicalComplex (up ℤ) ⋙
        ((externalProduct X Y).obj (pullModule φ F)).mapHomologicalComplex (up ℤ) :=
  Functor.mapHomologicalComplexCompIso (externalRightIso φ ψ F) (up ℤ) ≪≫
    (Functor.mapHomologicalComplexCompIso (Iso.refl _) (up ℤ)).symm

/-- At the external product of a free module with a resolution. -/
theorem totalisesToQuasiIso_external_coverComplex (F : X'.Modules)
    (hF : ∀ U, Module.Free (X'.ring U) (Tot F U)) (N : Y'.Modules) :
    TotalisesToQuasiIso (prodAug φ ψ) (((((externalProduct X' Y').obj F).mapHomologicalComplex
      (up ℤ)).obj
      ((coverComplex ℂ Y'.Site).obj N))) := by
  refine totalisesToQuasiIso_of_le jointlyReflect_valueAt (prodAug φ ψ)
    ((((externalProduct X' Y').obj F).mapHomologicalComplex (up ℤ)).obj
      ((coverComplex ℂ Y'.Site).obj N)) 0
    (fun p hp =>
      Functor.map_isZero ((externalProduct X' Y').obj F) (isZero_coverComplex_X N p hp))
    fun p hp => ?_
  refine quasiIso_barToTensor_of_exactAt _ fun i hi => exactAt_bar_of_flat _ (fun U => ?_) hi
  have := hF ((Map.prodMap φ ψ).base U).1
  have := free_tot_coverComplex N p hp ((Map.prodMap φ ψ).base U).2
  have h := free_tot_externalObj F (((coverComplex ℂ Y'.Site).obj N).X p)
    ((Map.prodMap φ ψ).base U)
  exact @Module.Flat.of_free _ _ _ _ _ h

/-- At the external product of a free module with the resolution of a complex. -/
theorem totalisesToQuasiIso_external_totalisation (F : X'.Modules)
    (hF : ∀ U, Module.Free (X'.ring U) (Tot F U)) (L : CochainComplex Y'.Modules ℤ) :
    TotalisesToQuasiIso (prodAug φ ψ) (((((externalProduct X' Y').obj F).mapHomologicalComplex
      (up ℤ)).obj
      ((totalisation (coverComplex ℂ Y'.Site)).obj L))) :=
  have : ((coverComplex ℂ Y'.Site ⋙
      ((externalProduct X' Y').obj F).mapHomologicalComplex (up ℤ)) ⋙
      (tensorWith (Map.prodMap φ ψ).bimodule).mapHomologicalComplex
        (up ℤ)).PreservesMonomorphisms :=
    Functor.PreservesMonomorphisms.of_iso (F := bar ψ.bimodule ⋙
        ((externalProduct X Y).obj (pullModule φ F)).mapHomologicalComplex (up ℤ))
      (Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft _ (externalRightMapIso φ ψ F) ≪≫
        (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (coverBarIso ψ.bimodule) _).symm
  totalisesToQuasiIso_map_totalisation jointlyReflect_valueAt (prodAug φ ψ)
    (coverComplex ℂ Y'.Site) L _ (totalisesToQuasiIso_external_coverComplex φ ψ F hF)

/-- Pullback of external products with a complex. -/
theorem exists_externalLeftMapIso (L : CochainComplex Y'.Modules ℤ) :
    ∃ L' : CochainComplex Y.Modules ℤ, Nonempty
      (totalisation ((externalProduct X' Y').bifunctorRows L) ⋙
          (tensorWith (Map.prodMap φ ψ).bimodule).mapHomologicalComplex (up ℤ) ≅
        (tensorWith φ.bimodule).mapHomologicalComplex (up ℤ) ⋙
          totalisation ((externalProduct X Y).bifunctorRows L')) :=
  Functor.exists_bifunctorRowsIso (tensorExternalIso φ ψ).symm L

/-- **On external products of resolutions of complexes the totalised bar complex of a product of
morphisms maps quasi-isomorphically to the termwise pullback.** -/
theorem totalisesToQuasiIso_externalTotal (K : CochainComplex X'.Modules ℤ)
    (L : CochainComplex Y'.Modules ℤ) :
    TotalisesToQuasiIso (prodAug φ ψ) ((((externalTotal X' Y').obj
      ((totalisation (coverComplex ℂ X'.Site)).obj K)).obj
        ((totalisation (coverComplex ℂ Y'.Site)).obj L))) :=
  let L' := (totalisation (coverComplex ℂ Y'.Site)).obj L
  have := preservesMonomorphisms_totalisation_of_jointlyReflect
    (jointlyReflect_valueAt (X := X'.prod Y')) ((externalProduct X' Y').bifunctorRows L')
  have ⟨L'', ⟨e⟩⟩ := exists_externalLeftMapIso φ ψ L'
  have := preservesMonomorphisms_totalisation_of_jointlyReflect
    (jointlyReflect_valueAt (X := X.prod Y)) ((externalProduct X Y).bifunctorRows L'')
  have : ((coverComplex ℂ X'.Site ⋙ totalisation ((externalProduct X' Y').bifunctorRows L')) ⋙
      (tensorWith (Map.prodMap φ ψ).bimodule).mapHomologicalComplex
        (up ℤ)).PreservesMonomorphisms :=
    Functor.PreservesMonomorphisms.of_iso (F := bar φ.bimodule ⋙ totalisation
        ((externalProduct X Y).bifunctorRows L''))
      (Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft _ e ≪≫
        (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (coverBarIso φ.bimodule) _).symm
  totalisesToQuasiIso_mapBifunctor_of_le jointlyReflect_valueAt (prodAug φ ψ)
    (coverComplex ℂ X'.Site) K (externalProduct X' Y') L' 0 isZero_coverComplex_X
    fun M p hp => totalisesToQuasiIso_external_totalisation φ ψ _ (free_tot_coverComplex M p hp) L

end KernelCalculus.AlgebraicGeometry.GradedRingDiagram

end
