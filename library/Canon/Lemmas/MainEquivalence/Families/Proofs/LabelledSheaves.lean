import Canon.Lemmas.MainEquivalence.Families.Proofs.BundleRead
import Canon.Lemmas.MainEquivalence.StepActions.Proofs.PointTuples
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.KeptLifts

/-!
# Families of sheaves on automorphic spaces, read on bundles with points

Let the objects of a family over operators of Hecke actions be sheaves on the automorphic spaces.
Over the operators without Hecke colours with `n` labels they are read as tuples of crystals on
bundles with a root and `n` points of the curve, naturally in the labels.

## Main definitions and results

* `SatakeTheory.MainEquivalence.readBundles`: the readings, on homotopy categories.
* `SatakeTheory.MainEquivalence.relabelObjects_readBundles`: they are natural in the labels.
* `SatakeTheory.MainEquivalence.isUniversalArrow_readBundles`: cocartesian arrows to modules are read
  as universal arrows.
-/

noncomputable section

universe w u

open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory CartesianMonoidalCategory
  SSet InfinityCat ClassicalLanglands LanglandsStatement LanglandsSpectral DerivedGeometry
  LanglandsTheory LanglandsTheory.Hecke SatakeTheory.CoarseFunctor InfinityCat.Operators
open SatakeTheory.ModuleFibre
open Simplicial
open SSet.Truncated (HomotopyCategory)
open CategoryTheory.Functor (BaseChange)
open InfinityCat.SegalFibration (mapHo mapHo_comp mapHo_comp_indexFunctor)

namespace SatakeTheory.MainEquivalence

section Universal

variable {D S : Type w} [Category.{0} D] [Category.{0} S] {Q : SSet.{w}}

/-- A map that keeps one coCartesian edge over an arrow out of each object sends cocartesian arrows
over it to universal arrows. -/
theorem isUniversalArrow_mapHo_over {p : Q ⟶ nerve S} (hp : IsCoCartesianFibration p)
    {C : SymmetricMonoidalInfinityCategory.{w}} {g : Q ⟶ C.total} {R T : S} {f : R ⟶ T}
    (hg : ∀ a : Q _⦋0⦌, nerveEquiv (p.app _ a) = R → ∃ e, Q.δ 1 e = a ∧ p.app _ e =
      ComposableArrows.mk₁ f ∧ IsCoCartesianEdge p e ∧ IsCoCartesianEdge C.proj (g.app _ e))
    {a b : ((truncation 2).obj Q).HomotopyCategory} {φ : a ⟶ b}
    (hφ : (indexFunctor p).IsStronglyCocartesian f φ) :
    IsUniversalArrow (homotopyIndex C.proj) ((mapHo g).map φ) := by
  obtain ⟨a, rfl⟩ := HomotopyCategory.mk_surjective a
  have := hp.1
  have : Quasicategory Q := quasicategory_of_innerFibration p
  obtain ⟨e, he₁, hpe, he, hge⟩ := hg a (IsHomLift.domain_eq (indexFunctor p) f φ)
  let e' : Edge a (Q.δ 0 e) := Edge.mk e he₁ rfl
  have := IsCoCartesianEdge.isStronglyCocartesian_homMk (e := e') he f hpe
  let i := Functor.IsCocartesian.codomainUniqueUpToIso (indexFunctor p) f
    (HomotopyCategory.homMk e'.toTruncated) φ
  have hi : HomotopyCategory.homMk e'.toTruncated ≫ i.hom = φ :=
    Functor.IsCocartesian.fac (indexFunctor p) f _ φ
  have hi' : IsIso ((mapHo g).map i.hom) := ((mapHo g).mapIso i).isIso_hom
  rw [← hi, (mapHo g).map_comp]
  exact (isUniversalArrow_edgeClass C (e := e'.map g) hge).comp
    (@isUniversalArrow_of_isIso _ _ (homotopyIndex C.proj) _ _ _ hi')

/-- **Maps out of a base change** that keep the coCartesian edges over an arrow send cocartesian
arrows over it to universal arrows. -/
theorem isUniversalArrow_baseChangeHo_over {κ : D ⥤ S} {p : Q ⟶ nerve S}
    (hp : IsCoCartesianFibration p) {C : SymmetricMonoidalInfinityCategory.{w}}
    {g : pullback (nerveMap κ) p ⟶ C.total} {x y : BaseChange κ (indexFunctor p)} {f : x ⟶ y}
    (hg : ∀ e, IsCoCartesianEdge p ((pullback.snd (nerveMap κ) p).app _ e) →
      (pullback.fst (nerveMap κ) p).app _ e = ComposableArrows.mk₁ f.base →
        IsCoCartesianEdge C.proj (g.app _ e))
    (hf : (indexFunctor p).IsStronglyCocartesian (κ.map f.base) f.total) :
    IsUniversalArrow (homotopyIndex C.proj) ((baseChangeHo κ hp ⋙ mapHo g).map f) := by
  have sq := (IsPullback.of_hasPullback (nerveMap κ) p).flip
  refine isUniversalArrow_mapHo_over (hp.of_isPullback sq) (fun a ha => ?_)
    ((isPullbackFunctor_baseChange κ hp).isStronglyCocartesian_ofBaseChange hf)
  have hx : (nerve D).δ 1 (ComposableArrows.mk₁ f.base) = nerveEquiv.symm x.base :=
    ComposableArrows.ext₀ rfl
  have hd : (nerve D).δ 1 (ComposableArrows.mk₁ f.base) =
      (pullback.fst (nerveMap κ) p).app _ a :=
    hx.trans ((Equiv.eq_symm_apply nerveEquiv).2 ha).symm
  have hw : p.app _ ((pullback.snd (nerveMap κ) p).app _ a) =
      (nerveMap κ).app _ ((pullback.fst (nerveMap κ) p).app _ a) :=
    congrArg (fun φ => φ.app _ a) sq.w
  obtain ⟨e₀, h₁, h₂, he₀⟩ := hp.2 ((pullback.snd (nerveMap κ) p).app _ a)
    ((nerveMap κ).app _ (ComposableArrows.mk₁ f.base)) ((δ_naturality_apply _ 1 _).symm.trans
      ((congrArg ((nerveMap κ).app _) hd).trans hw.symm))
  obtain ⟨e, he, he'⟩ := exists_app_of_isPullback sq e₀ (ComposableArrows.mk₁ f.base) h₂
  have hc : IsCoCartesianEdge p ((pullback.snd (nerveMap κ) p).app _ e) := he ▸ he₀
  refine ⟨e, app_ext_of_isPullback sq ?_ ?_, he', .of_isPullback sq hc, hg e hc he'⟩
  · rw [δ_naturality_apply, he, h₁]
  · rw [δ_naturality_apply, he']
    exact hd

end Universal

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))}

variable [Algebra.FiniteType k H] [IsAlgClosed k] [CharZero k] [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} [ConnectedSpace (PrimeSpectrum H)]
  [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]
  (hH : HopfAlgebra.IsReductive k H) {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {Q : SSet.{u + 1}} {q : Q ⟶ nerve HeckeActionOperad.{u + 1}} (hq : IsCoCartesianFibration q)
  {F : Q ⟶ globalHeckeSheaves χ hχ} (hF : F ≫ globalProjection χ hχ = q) (n : ℕ)

include hF in
/-- Objects of a family over operators with labels as sheaves on the automorphic spaces. -/
def sheavesWithLabels : pullback (nerveMap (BaseSlots.forget.{u} (Fin n))) q ⟶
    pullback (nerveMap (BaseSlots.forget.{u} (Fin n))) (globalProjection χ hχ) :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ F)
    (pullback.condition.trans ((congrArg (_ ≫ ·) hF).symm.trans (Category.assoc _ _ _).symm))

omit [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] [Flat (hopfGroup k H).hom]
  [LocallyOfFinitePresentation (hopfGroup k H).hom] in
theorem sheavesWithLabels_fst_app {d : SimplexCategoryᵒᵖ}
    (e : (pullback (nerveMap (BaseSlots.forget.{u} (Fin n))) q).obj d) :
    (pullback.fst _ (globalProjection χ hχ)).app d ((sheavesWithLabels hF n).app d e) =
      (pullback.fst _ q).app d e := by
  have h : sheavesWithLabels hF n ≫ pullback.fst _ _ = pullback.fst _ _ := pullback.lift_fst _ _ _
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h d) e

omit [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] [Flat (hopfGroup k H).hom]
  [LocallyOfFinitePresentation (hopfGroup k H).hom] in
theorem sheavesWithLabels_snd_app {d : SimplexCategoryᵒᵖ}
    (e : (pullback (nerveMap (BaseSlots.forget.{u} (Fin n))) q).obj d) :
    (pullback.snd _ (globalProjection χ hχ)).app d ((sheavesWithLabels hF n).app d e) =
      F.app d ((pullback.snd _ q).app d e) := by
  have h : sheavesWithLabels hF n ≫ pullback.snd _ _ = pullback.snd _ _ ≫ F :=
    pullback.lift_snd _ _ _
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h d) e

/-- **Their readings** on bundles with points, on homotopy categories. -/
def readBundles : BaseChange (BaseSlots.forget.{u} (Fin n)) (indexFunctor q) ⥤
    ((truncation 2).obj (constantFamily (Prestack.dgPoints.algebra (rootedTuples L n).deRham)
      (moduleFamilyProj k))).HomotopyCategory :=
  baseChangeHo _ hq ⋙ mapHo (sheavesWithLabels hF n ≫ bundleReading hH χ hχ n)

theorem readBundles_comp [Quasicategory (DGAlgebra k)]
    (hm : IsCoCartesianFamily (moduleFamilyProj k)) : readBundles hH hq hF n ⋙
      homotopyIndex (valueTuples hm (rootedTuples L n).deRham).proj =
    BaseChange.toBase _ _ ⋙ BaseSlots.forget (Fin n) ⋙ HeckeActionOperad.toFinPtd := by
  have h : (sheavesWithLabels hF n ≫ bundleReading hH χ hχ n) ≫ constantFamily.proj _ _ =
      pullback.fst _ _ ≫ nerveMap (BaseSlots.forget (Fin n) ⋙ HeckeActionOperad.toFinPtd) :=
    (Category.assoc _ _ _).trans ((congrArg (sheavesWithLabels hF n ≫ ·)
      (correspondenceFamily.span_proj _ _ _ _ _)).trans ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ nerveMap _) (pullback.lift_fst _ _ _))))
  refine (congrArg (baseChangeHo _ hq ⋙ ·) ((mapHo_comp_indexFunctor _ _).trans
    ((congrArg indexFunctor h).trans (indexFunctor_comp_nerveMap _ _)))).trans ?_
  exact congrArg (· ⋙ BaseSlots.forget (Fin n) ⋙ HeckeActionOperad.toFinPtd)
    (baseChangeHo_comp_index (BaseSlots.forget (Fin n)) hq)

variable {n}

/-- Objects of a family over operators with labels, at other labels. -/
@[reducible]
def relabelFamily (q : Q ⟶ nerve HeckeActionOperad.{u + 1}) {m n : ℕ} (r : Fin m → Fin n) :
    pullback (nerveMap (BaseSlots.forget.{u} (Fin m))) q ⟶
      pullback (nerveMap (BaseSlots.forget.{u} (Fin n))) q :=
  pullback.lift (pullback.fst _ _ ≫ nerveMap (BaseSlots.relabel r)) (pullback.snd _ _)
    ((Category.assoc _ _ _).trans pullback.condition)

omit [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] [Flat (hopfGroup k H).hom]
  [LocallyOfFinitePresentation (hopfGroup k H).hom] in
theorem relabelFamily_sheavesWithLabels {m : ℕ} (r : Fin m → Fin n) :
    relabelFamily q r ≫ sheavesWithLabels hF n =
      sheavesWithLabels hF m ≫ relabelSheaves χ hχ r := by
  refine pullback.hom_ext ?_ ?_
  · simp only [sheavesWithLabels, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
  · simp only [sheavesWithLabels, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc]

/-- **The readings are natural in the labels.** -/
theorem relabelObjects_readBundles {m : ℕ} (r : Fin m → Fin n) :
    BaseSlots.relabelObjects (indexFunctor q) r ⋙ readBundles hH hq hF n =
      readBundles hH hq hF m ⋙ mapHo (constantFamily.pullback _ (moduleFamilyProj k)
        (relabelPoints L r) (relabelPoints_algebra L r)) := by
  have h : BaseSlots.relabelObjects (indexFunctor q) r ⋙ baseChangeHo _ hq =
      baseChangeHo _ hq ⋙ mapHo (relabelFamily q r) := by
    have h₀ : relabelFamily q r ≫ pullback.fst _ _ =
        pullback.fst _ _ ≫ nerveMap (BaseSlots.relabel r) := pullback.lift_fst _ _ _
    have h₁ : mapHo (relabelFamily q r) ⋙ indexFunctor (pullback.fst _ _) =
        indexFunctor (pullback.fst (nerveMap (BaseSlots.forget.{u} (Fin m))) q) ⋙
          BaseSlots.relabel r := by
      rw [mapHo_comp_indexFunctor, h₀, indexFunctor_comp_nerveMap]
    have h₂ : mapHo (relabelFamily q r) ⋙ mapHo (pullback.snd _ _) =
        mapHo (pullback.snd (nerveMap (BaseSlots.forget.{u} (Fin m))) q) :=
      (mapHo_comp _ _).symm.trans (congrArg mapHo (pullback.lift_snd _ _ _))
    refine comp_baseChangeHo _ hq ?_ ?_
    · rw [Functor.assoc, h₁, ← Functor.assoc, baseChangeHo_comp_index]
      rfl
    · rw [Functor.assoc, h₂, baseChangeHo_comp_mapHo]
      rfl
  have e : relabelFamily q r ≫ sheavesWithLabels hF n ≫ bundleReading hH χ hχ n =
      (sheavesWithLabels hF m ≫ bundleReading hH χ hχ m) ≫ constantFamily.pullback _
        (moduleFamilyProj k) (relabelPoints L r) (relabelPoints_algebra L r) := by
    rw [← Category.assoc, relabelFamily_sheavesWithLabels, Category.assoc,
      relabelSheaves_bundleReading, Category.assoc]
  have e' := (mapHo_comp _ _).symm.trans ((congrArg mapHo e).trans (mapHo_comp _ _))
  exact (congrArg (· ⋙ mapHo (sheavesWithLabels hF n ≫ bundleReading hH χ hχ n)) h).trans
    (congrArg (baseChangeHo (BaseSlots.forget.{u} (Fin m)) hq ⋙ ·) e')

variable (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hu : ∀ e, IsCoCartesianEdge q e → IsUniversalGlobalEdge χ hχ (F.app _ e))

include hG hu in
/-- **Cocartesian arrows to modules are read as universal arrows.** -/
theorem isUniversalArrow_readBundles [Quasicategory (DGAlgebra k)]
    (hm : IsCoCartesianFamily (moduleFamilyProj k))
    {x y : BaseChange (BaseSlots.forget.{u} (Fin n)) (indexFunctor q)} {f : x ⟶ y}
    (hy : ∀ r, r = ModuleOperation.modulePosition y.base.obj.operator)
    (hf : (indexFunctor q).IsStronglyCocartesian ((BaseSlots.forget (Fin n)).map f.base)
      f.total) :
    IsUniversalArrow (homotopyIndex (valueTuples hm (rootedTuples L n).deRham).proj)
      ((readBundles hH hq hF n).map f) := by
  refine isUniversalArrow_baseChangeHo_over hq
    (C := valueTuples hm (rootedTuples L n).deRham) (fun e he h => ?_) hf
  refine isCoCartesianEdge_bundleReading hH χ hχ hG
    (e := (sheavesWithLabels hF n).app _ e) ?_ (f := f.base)
      ((sheavesWithLabels_fst_app hF n e).trans h) hy
  rw [sheavesWithLabels_snd_app]
  exact hu _ he

end SatakeTheory.MainEquivalence

end
