/-
Augmentations of totalised bar complexes and functors applied to their entries.
-/
import Canon.Lemmas.Algebra.Homology.DerivedCategory.SquareZero.SquaresLift
import Canon.Lemmas.Algebra.Homology.TwoSidedBar.ReindexTensor
import Canon.Lemmas.StatementNotions.KernelCalculus.Homology.TwoSidedBar.CompositeTensor

/-!
# Augmentations under a change of the variables

If a functor applied to the entries of complexes `Φ M` corresponds to a change of `M`, and an
augmentation of `Φ` respects this in degree zero, then so does the totalised augmentation.  The
augmentation of a bar complex respects a change of the linear categories, and maps of systems given
by two squares are those of the two squares one after the other.

## Main results

* `KernelCalculus.FloerLinks.totalAugmentation_transport`
* `KernelCalculus.FloerLinks.sumReindex_comp_tensorProj`
* `KernelCalculus.FloerLinks.totalOn_map_comp_systemTrans`
-/

universe v u v' u' w

open CategoryTheory Category Limits ComplexShape HomologicalComplex₂
  KernelCalculus.HomologicalComplex₂

noncomputable section

namespace KernelCalculus.FloerLinks

section Augmentation

variable {A : Type u'} [Category.{v'} A] [Abelian A] {B : Type u} [Category.{v} B] [Abelian B]
  [∀ K : HomologicalComplex₂ B (up ℤ) (up ℤ), K.HasTotal (up ℤ)]

set_option backward.isDefEq.respectTransparency false in
/-- A totalised augmentation on a summand: the augmentation in degree zero, nothing elsewhere. -/
theorem ι_totalAugmentation {Φ : A ⥤ CochainComplex B ℤ} [Φ.Additive] {F : A ⥤ B} [F.Additive]
    (τ : Φ ⟶ F ⋙ HomologicalComplex.single B (up ℤ) 0) (N : CochainComplex A ℤ)
    (p q n : ℤ) (h : p + q = n) :
    ιTotal ((Φ.mapHomologicalComplex (up ℤ)).obj N) (up ℤ) p q n h ≫
        ((totalAugmentation τ).app N).f n =
      (τ.app (N.X p)).f q ≫ ofRowDesc ((F.mapHomologicalComplex (up ℤ)).obj N) p q n h := by
  simp [totalAugmentation, totalisationMap, totalisationSingleIso, totalOfRowIso, totalOfRowIsoX]
  erw [ι_totalDesc]

set_option backward.isDefEq.respectTransparency false in
/-- **An augmentation that respects a change of the variable in degree zero does so after
totalisation.** -/
theorem totalAugmentation_transport {Φ : A ⥤ CochainComplex B ℤ} [Φ.Additive] {F : A ⥤ B}
    [F.Additive] (τ : Φ ⟶ F ⋙ HomologicalComplex.single B (up ℤ) 0) (R : A ⥤ A) [R.Additive]
    (H : B ⥤ B) [H.Additive] [∀ J : Type, PreservesColimitsOfShape (Discrete J) H]
    (σ : R ⋙ Φ ≅ Φ ⋙ H.mapHomologicalComplex (up ℤ)) (tw : R ⋙ F ⟶ F ⋙ H)
    (hσ : ∀ M, (σ.hom.app M).f 0 ≫
        H.map ((τ.app M).f 0 ≫ (HomologicalComplex.singleObjXSelf (up ℤ) 0 (F.obj M)).hom) =
      ((τ.app (R.obj M)).f 0 ≫
        (HomologicalComplex.singleObjXSelf (up ℤ) 0 (F.obj (R.obj M))).hom) ≫ tw.app M)
    (N : CochainComplex A ℤ) (n : ℤ) :
    ((((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight
        (Functor.mapHomologicalComplexCompIso σ (up ℤ)) _ ≪≫
          totalisationMapIso H Φ).hom.app N)).f n ≫
        H.map (((totalAugmentation τ).app N).f n) =
      ((totalAugmentation τ).app ((R.mapHomologicalComplex (up ℤ)).obj N)).f n ≫
        tw.app (N.X n) := by
  refine total.hom_ext _ fun p q h => ?_
  change p + q = n at h
  rw [reassoc_of% (ι_totalAugmentation τ ((R.mapHomologicalComplex (up ℤ)).obj N) p q n h)]
  simp [totalisationMapIso, mapTotalIso]
  refine (congrArg (_ ≫ ·) (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
    (ι_totalMapComparison_f H ((Φ.mapHomologicalComplex (up ℤ)).obj N) p q n h))).trans
      (H.map_comp _ _).symm)).trans ?_
  rw [ι_totalAugmentation τ N p q n h]
  by_cases hq : q = 0
  · subst hq
    obtain rfl : p = n := by omega
    simp [ofRowDesc_zero]
    have h0 := hσ (N.X p)
    simp at h0
    exact h0
  · simp [ofRowDesc, hq]

end Augmentation

section Bar

open _root_.KernelCalculus.CategoryTheory.Linear _root_.CategoryTheory.Linear
  _root_.KernelCalculus.CategoryTheory.Linear.RightModule _root_.CategoryTheory.Linear.RightModule
  TensorProduct

variable {k : Type v} [CommRing k] {C : Type v} [SmallCategory C] [Preadditive C] [Linear k C]
  {C' : Type v} [SmallCategory C'] [Preadditive C'] [Linear k C']
  {D : Type v} [SmallCategory D] [Preadditive D] [Linear k D]
  {D' : Type v} [SmallCategory D'] [Preadditive D'] [Linear k D']
  (e : C ⥤ C') [e.Additive] [e.Linear k] (f : D ⥤ D') [f.Additive] [f.Linear k]
  {K : PreBimodule k C D} {K' : PreBimodule k C' D'} [IsLinearBimodule K] [IsLinearBimodule K']
  (κ : K ⟶ e.op ⋙ K' ⋙ restrict f)

set_option maxHeartbeats 800000 in
/-- **The projections of sums onto tensor products respect a change of the categories.** -/
theorem sumReindex_comp_tensorProj (M : RightModule k C') :
    (sumReindex e f κ).app M ≫ (restrict f).map ((tensorProj K').app M) =
      (tensorProj K).app ((restrict e).obj M) ≫ (tensorReindex e f κ).app M :=
  familySum_hom_ext fun A B x y => by
    let z := incl (fun A => K.obj (Opposite.op A)) ((restrict e).obj M) A B (x ⊗ₜ[k] y)
    have h₁ : ((sumReindex e f κ).app M).hom.app B z =
        incl (fun A => K'.obj (Opposite.op A)) M (e.obj A) (f.obj B)
          (x ⊗ₜ[k] (κ.app (Opposite.op A)).hom.app B y) :=
      familySumReindex_app_incl (K := fun A => K.obj (Opposite.op A))
        (K' := fun A => K'.obj (Opposite.op A)) e f (fun A => κ.app (Opposite.op A)) M A B x y
    have h₂ := tensorReindex_tensorMk e f κ M A B x y
    refine Eq.trans ?_ h₂.symm
    exact congrArg (((tensorProj K').app M).hom.app (f.obj B)) h₁

set_option backward.isDefEq.respectTransparency false in
/-- The augmentation of a bar complex respects a change of the categories in degree zero. -/
theorem barReindex_comp_barToTensor (M : RightModule k C') :
    ((barReindex e f κ).app M).f 0 ≫ (restrict f).map (((barToTensor K').app M).f 0 ≫
        (HomologicalComplex.singleObjXSelf (up ℤ) 0 ((tensorWith K').obj M)).hom) =
      (((barToTensor K).app ((restrict e).obj M)).f 0 ≫
        (HomologicalComplex.singleObjXSelf (up ℤ) 0 ((tensorWith K).obj
          ((restrict e).obj M))).hom) ≫ (tensorReindex e f κ).app M := by
  simp [barToTensor, HomologicalComplex.mkHomToSingle_f]
  show ((bimoduleSum K).map (𝟙 _) ≫ (sumReindex e f κ).app M) ≫
    (restrict f).map ((tensorProj K').app M) = _
  rw [CategoryTheory.Functor.map_id]
  exact ((congrArg (· ≫ _) (id_comp _)).trans (sumReindex_comp_tensorProj e f κ M)).trans rfl

end Bar

section Systems

open CategoryTheory.AlternatingCech

variable {ι : Type w} [LinearOrder ι] {U : Finset (Finset ι)} (hU : IsUpperFamily U)
  {E : Type*} [Category* E] [Preadditive E] {Z : Type*} [Category* Z] [Preadditive Z]
  {A : Type*} [Category* A] [Abelian A] {F : E ⥤ Z} [F.Additive]
  {S : Z ⥤ Finset ι ⥤ A} [S.Additive] {T : E ⥤ E} [T.Additive] {T₁ : Z ⥤ Z} [T₁.Additive]
  {H : A ⥤ A} [H.Additive] (t : T ⋙ F ≅ F ⋙ T₁)
  (r : T₁ ⋙ S ≅ S ⋙ (Functor.whiskeringRight (Finset ι) A A).obj H)

/-- Projections move along a square of maps. -/
private theorem cancelSystems {V : Type*} [Category* V] {o₁ o₂ o₃ o₄ o₅ o₆ o₇ o₈ : V}
    {a : o₁ ⟶ o₂} {b : o₂ ⟶ o₃} {c : o₃ ⟶ o₄} {P : o₂ ⟶ o₅} {R : o₅ ⟶ o₄} {P' : o₁ ⟶ o₆}
    {g : o₆ ⟶ o₅} {q : o₁ ⟶ o₇} {d : o₇ ⟶ o₈} {e : o₈ ⟶ o₄} {P'' : o₇ ⟶ o₆} {C : o₆ ⟶ o₄}
    (h₁ : b ≫ c = P ≫ R) (h₂ : a ≫ P = P' ≫ g) (h₃ : d ≫ e = P'' ≫ C) (h₄ : q ≫ P'' = P')
    (h₅ : g ≫ R = C) : (a ≫ b) ≫ c = (q ≫ d) ≫ e := by
  rw [Category.assoc, h₁, reassoc_of% h₂, h₅, Category.assoc, h₃, reassoc_of% h₄]

/-- **Maps of systems given by two squares are given by the squares one after the other.** -/
theorem totalOn_map_comp_systemTrans (K : CochainComplex E ℤ) (n : ℤ) :
    (((totalOn S hU).map ((Functor.mapHomologicalComplexCompIso t (up ℤ)).hom.app K)).f n ≫
        systemTransHom hU r.hom ((F.mapHomologicalComplex (up ℤ)).obj K) n) ≫
        H.map (precompHom S U F K n) =
      precompHom S U F ((T.mapHomologicalComplex (up ℤ)).obj K) n ≫
        systemTransHom hU (composeSquares t r).hom K n := by
  refine map_proj_hom_ext hU fun s p => ?_
  refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((H.map_comp _ _).symm.trans
    (congrArg H.map (precompHom_proj S F K n s p))))).trans ?_
  refine cancelSystems
    (systemTransHom_proj hU r.hom ((F.mapHomologicalComplex (up ℤ)).obj K) n s p)
    (mapObj_proj ((system S).map ((Functor.mapHomologicalComplexCompIso t (up ℤ)).hom.app K))
      n s p)
    (systemTransHom_proj hU (composeSquares t r).hom K n s p)
    (precompHom_proj S F ((T.mapHomologicalComplex (up ℤ)).obj K) n s p) ?_
  rw [composeSquares_hom_app]
  rfl

end Systems

end KernelCalculus.FloerLinks

end
