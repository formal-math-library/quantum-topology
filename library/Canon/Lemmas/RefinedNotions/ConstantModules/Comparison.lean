import Canon.Lemmas.ChainFactorization.RestrictionEquivalence
import Canon.Lemmas.InfinityCat.IsofibrationEquivalence
import Canon.Lemmas.InfinityCat.NerveHoFunctor
import Canon.Lemmas.InfinityCat.Operators.Homotopy
import Canon.Lemmas.InfinityCat.RelativeLocalization.OperatorSegal
import Canon.Lemmas.InfinityCat.RelativeLocalization.PowerRecognition

/-!
# Comparison of localised categories of operators

Let a functor between two categories of operators over `Fin_*` keep coCartesian arrows, and let it
become an equivalence when the fibres over one position are localised.  Then a symmetric monoidal
localisation of the first category is, up to natural equivalence, the restriction of one of the
second: both categories have the same symmetric monoidal localisation, since equivalences of
symmetric monoidal infinity-categories are seen over one position (Lurie, *Higher algebra*,
Remark 2.1.3.8).

## Main results

* `RefinedNotions.ConstantModules.isInvertibleEdge_of_components`: invertibility is componentwise;
* `RefinedNotions.ConstantModules.exists_comparison`: the comparison.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
  InfinityCat InfinityCat.Operators InfinityCat.RelativeLocalization CobordismGeneral.Localisation

noncomputable section

namespace RefinedNotions.ConstantModules

variable {D D' : Type (u + 1)} [Category.{u} D] [Category.{u} D'] {P : D ⥤ FinPtd.{u + 1}}
  {P' : D' ⥤ FinPtd.{u + 1}} {W : MorphismProperty D} {W' : MorphismProperty D'}
  {Q : SSet.{u + 1}} {q : Q ⟶ NFin.{u + 1}}

/-- **Invertibility is componentwise**: a symmetric monoidal map inverts a morphism of tuples of
one length if it inverts its components. -/
theorem isInvertibleEdge_of_components (hP : IsOperatorCategory P) (hq : IsSymmetricMonoidal q)
    {F : nerve D ⟶ Q} (hF : IsSymMonFunctor (operatorProj P) q F) {n : ℕ}
    {a b : P.Fiber (FinPtd.of n)} (f : a ⟶ b)
    (h : ∀ i, Q.IsInvertibleEdge (F.app _ (ComposableArrows.mk₁ (componentHom hP f i).1))) :
    Q.IsInvertibleEdge (F.app _ (ComposableArrows.mk₁ f.1)) := by
  let C : SymmetricMonoidalInfinityCategory.{u + 1} := ⟨Q, q, hq⟩
  have : Quasicategory Q := quasicategory_total C
  let O := homotopyIndex q
  have hO : IsOperatorCategory O := isOperatorCategory_homotopyIndex C
  let φ := nerveHoFunctor F
  have hlift : ∀ {m m' : FinPtd.{u + 1}} (r : m ⟶ m') {x y : D} (g : x ⟶ y) [P.IsHomLift r g],
      O.IsHomLift r (φ.map g) := by
    intro m m' r x y g _
    refine isHomLift_homMk (projNerve C) ((nerve.edgeMk g).map F) r ?_
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hF.1 _) _).trans ?_
    have h₀ := IsHomLift.domain_eq P r g
    have h₁ := IsHomLift.codomain_eq P r g
    have h₂ := IsHomLift.fac' P r g
    exact ComposableArrows.ext₁ h₀ h₁ h₂
  have hφ : ∀ {m m' : FinPtd.{u + 1}} (r : m ⟶ m') {x y : D} (g : x ⟶ y),
      P.IsStronglyCocartesian r g → O.IsStronglyCocartesian r (φ.map g) := fun r x y g hg =>
    (isUniversalArrow_edgeClass C (e := (nerve.edgeMk g).map F)
      (hF.2 _ (isCoCartesianEdge_operatorProj g hg))).isStronglyCocartesian
        (have := hg.toIsHomLift; hlift r g)
  have hb : IsOperatorTuple O fun i => φ.map (memberHom hP b i) := fun i =>
    hφ _ _ (isOperatorTuple_memberHom hP b i)
  have := f.2
  have hfO := hlift (𝟙 (FinPtd.of n)) f.1
  have hu : IsUniversalArrow O (φ.map f.1) := by
    refine hb.isUniversalArrow_of_components hO
      (IsHomLift.codomain_eq O (𝟙 (FinPtd.of n)) (φ.map f.1)) _ fun i => ?_
    have : IsIso (φ.map (componentHom hP f i).1) := (isInvertibleEdge_iff_isIso_homMk
      ((nerve.edgeMk (componentHom hP f i).1).map F)).1 (h i)
    rw [← φ.map_comp, ← memberHom_componentHom hP f i, φ.map_comp]
    exact (isUniversalArrow_of_isStronglyCocartesian
      (hφ _ _ (isOperatorTuple_memberHom hP a i))).comp (isUniversalArrow_of_isIso _)
  have := hu.isStronglyCocartesian hfO
  have := Functor.IsStronglyCocartesian.isIso_of_base_isIso O (𝟙 (FinPtd.of n)) (φ.map f.1)
  exact (isInvertibleEdge_iff_isIso_homMk ((nerve.edgeMk f.1).map F)).2 this

/-- The functor on the fibres over one position that a functor over pointed finite sets gives. -/
def fibreFunctor (Ψ : D ⥤ D') (hΨ : Ψ ⋙ P' = P) :
    P.Fiber (FinPtd.of 1) ⥤ P'.Fiber (FinPtd.of 1) :=
  Functor.Fiber.inducedFunctor (F := Functor.Fiber.fiberInclusion ⋙ Ψ)
    (by rw [Functor.assoc, hΨ]; exact Functor.Fiber.fiberInclusion_comp_eq_const)

/-- A functor over pointed finite sets that keeps universal arrows is symmetric monoidal. -/
theorem isSymMonFunctor_nerveMap {Ψ : D ⥤ D'} (hΨ : Ψ ⋙ P' = P)
    (hΨc : ∀ ⦃a b : D⦄ (f : a ⟶ b), IsUniversalArrow P f → IsUniversalArrow P' (Ψ.map f)) :
    IsSymMonFunctor (operatorProj P) (operatorProj P') (nerveMap Ψ) := by
  subst hΨ
  refine ⟨rfl, fun e he => ?_⟩
  obtain ⟨a, b, φ, rfl⟩ := ComposableArrows.mk₁_surjective e
  have h := (hΨc φ (isUniversalArrow_of_isStronglyCocartesian
    (isStronglyCocartesian_of_isCoCartesianEdge φ he))).isStronglyCocartesian
      (IsHomLift.map P' (Ψ.map φ))
  refine (congrArg (IsCoCartesianEdge (operatorProj P')) ?_).mpr
    (isCoCartesianEdge_operatorProj (Ψ.map φ) h)
  exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- **Comparison of localised categories of operators**: a symmetric monoidal localisation of the
first category extends to one of the second, which localises the fibre over one position. -/
theorem exists_comparison (hP : IsOperatorCategory P) (hP' : IsOperatorCategory P')
    (hW : IsStableVertical P W) (hW' : IsStableVertical P' W')
    (hWc : ∀ {n : ℕ} {a b : P.Fiber (FinPtd.of n)} (f : a ⟶ b),
      (∀ i, W (componentHom hP f i).1) → W f.1)
    (hWc' : ∀ {n : ℕ} {a b : P'.Fiber (FinPtd.of n)} (f : a ⟶ b),
      (∀ i, W' (componentHom hP' f i).1) → W' f.1)
    (Ψ : D ⥤ D') (hΨ : Ψ ⋙ P' = P)
    (hΨc : ∀ ⦃a b : D⦄ (f : a ⟶ b), IsUniversalArrow P f → IsUniversalArrow P' (Ψ.map f))
    (hΨ₁ : ∀ (B : SSet.{u + 1}) [Quasicategory B] (l : nerve (P'.Fiber (FinPtd.of 1)) ⟶ B),
      IsLocalizationAt (nerveEdges (W'.inverseImage Functor.Fiber.fiberInclusion)) l →
        IsLocalizationAt (nerveEdges (W.inverseImage Functor.Fiber.fiberInclusion))
          (nerveMap (fibreFunctor Ψ hΨ) ≫ l))
    (hq : IsSymmetricMonoidal q) {Λ : nerve D ⟶ Q}
    (hΛ : IsSymMonFunctor (operatorProj P) q Λ) (hloc : IsLocalizationAt (nerveEdges W) Λ) :
    ∃ (T : nerve D' ⟶ Q) (l : nerve (P'.Fiber (FinPtd.of 1)) ⟶ (underlying q : SSet.{u + 1})),
      IsSymMonFunctor (operatorProj P') q T ∧ IsLocalizationAt (nerveEdges W') T ∧
        l ≫ (underlying q).ι = nerveMap Functor.Fiber.fiberInclusion ≫ T ∧
        IsLocalizationAt (nerveEdges (W'.inverseImage Functor.Fiber.fiberInclusion)) l ∧
        AreNaturallyEquivalent (nerveMap Ψ ≫ T) Λ := by
  obtain ⟨E', L', q', hE', hq', hL'q, hL', hfib'⟩ :=
    exists_isSymmetricMonoidal_localization hP' hW' hWc'
  obtain ⟨l', hl'ι, hl'⟩ := hfib' 1
  obtain ⟨E, L, q₀, hE, hq₀, hLq, hL, hfib⟩ := exists_isSymmetricMonoidal_localization hP hW hWc
  obtain ⟨l₀, hl₀ι, hl₀⟩ := hfib 1
  have := hq'.isCoCartesianFibration.1
  have := quasicategory_fibre q' (NFin.pt.{u + 1} 1)
  have hΨm := isSymMonFunctor_nerveMap hΨ hΨc
  have hF : IsSymMonFunctor (operatorProj P) q' (nerveMap Ψ ≫ L') :=
    ⟨(Category.assoc _ _ _).trans ((congrArg (nerveMap Ψ ≫ ·) hL'q.1).trans hΨm.1),
      fun e he => hL'q.2 _ (hΨm.2 e he)⟩
  have hloc₁ := hΨ₁ _ l' hl'
  have hι : (nerveMap (fibreFunctor Ψ hΨ) ≫ l') ≫ (fibre q' (NFin.pt 1)).ι =
      nerveMap Functor.Fiber.fiberInclusion ≫ nerveMap Ψ ≫ L' := by
    rw [Category.assoc, hl'ι]
    rfl
  have hinv : ∀ e, nerveEdges W e → E'.IsInvertibleEdge ((nerveMap Ψ ≫ L').app _ e) :=
    fun e he => by
      obtain ⟨a, b, f, rfl⟩ := ComposableArrows.mk₁_surjective e
      have hv := hW.vertical f he
      let a' : P.Fiber (FinPtd.of (P.obj a).card) := ⟨a, rfl⟩
      let b' : P.Fiber (FinPtd.of (P.obj a).card) :=
        ⟨b, @IsHomLift.codomain_eq _ _ _ _ P _ _ _ _ (𝟙 (P.obj a)) f hv⟩
      let f' : a' ⟶ b' := ⟨f, hv⟩
      refine isInvertibleEdge_of_components hP hq' hF f' fun i => ?_
      have h := LocalizationExistence.isInvertibleEdge_app (fibre q' (NFin.pt 1)).ι
        (hloc₁.1 (ComposableArrows.mk₁ (componentHom hP f' i))
          (componentHom_mem hP hW f' he i))
      have e' := congrArg (fun G : nerve (P.Fiber (FinPtd.of.{u + 1} 1)) ⟶ E' =>
        G.app (op ⦋1⦌) (ComposableArrows.mk₁ (componentHom hP f' i))) hι
      refine (congrArg E'.IsInvertibleEdge (e'.trans ?_)).mp h
      refine congrArg ((nerveMap Ψ ≫ L').app (op ⦋1⦌)) ?_
      exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  obtain ⟨S, hSq, hS⟩ : ∃ S : E ⟶ E', S ≫ q' = q₀ ∧
      AreNaturallyEquivalentOver q' (L ≫ S) (nerveMap Ψ ≫ L') :=
    exists_extension_over_of_isLocalizationAt hq'.isCoCartesianFibration hL hinv
      (hLq.1.trans hF.1.symm)
  have hSm : IsSymMonFunctor q₀ q' S := isSymMonFunctor_of_extension hP.exists_lift
    hq₀.isCoCartesianFibration hq'.isCoCartesianFibration hLq hL hF hSq hS
  have := hq₀.isCoCartesianFibration.1
  have := quasicategory_fibre q₀ (NFin.pt.{u + 1} 1)
  let m : nerve (P.Fiber (FinPtd.of.{u + 1} 1)) ⟶
      (fibre (operatorProj P) (NFin.pt.{u + 1} 1) : SSet.{u + 1}) :=
    Subcomplex.lift (nerveMap Functor.Fiber.fiberInclusion)
      (range_le_fibre _ _ _ (nerveMap_fibre_comp_operatorProj (𝟭 (P.Fiber (FinPtd.of 1)))))
  have hmι : m ≫ (fibre (operatorProj P) (NFin.pt.{u + 1} 1)).ι =
      nerveMap Functor.Fiber.fiberInclusion := Subcomplex.lift_ι _ _
  have hLS : (L ≫ S) ≫ q' = operatorProj P :=
    (Category.assoc _ _ _).trans ((congrArg (L ≫ ·) hSq).trans hLq.1)
  have hm₀ : m ≫ fibreMap (L ≫ S) hLS (NFin.pt 1) = l₀ ≫ fibreMap S hSq (NFin.pt 1) := by
    rw [← cancel_mono (fibre q' (NFin.pt 1)).ι, Category.assoc, Category.assoc,
      Straightening.fibreMap_ι, Straightening.fibreMap_ι, reassoc_of% hmι, reassoc_of% hl₀ι]
  have hm₁ : m ≫ fibreMap (nerveMap Ψ ≫ L') hF.1 (NFin.pt 1) =
      nerveMap (fibreFunctor Ψ hΨ) ≫ l' := by
    rw [← cancel_mono (fibre q' (NFin.pt 1)).ι, hι, Category.assoc, Straightening.fibreMap_ι,
      reassoc_of% hmι]
  obtain ⟨S₁, hS₁, hlS⟩ := exists_isEquivalence_of_isLocalizationAt hl₀ hloc₁
  have hfib : AreNaturallyEquivalent (l₀ ≫ fibreMap S hSq (NFin.pt 1))
      (nerveMap (fibreFunctor Ψ hΨ) ≫ l') :=
    hm₀ ▸ hm₁ ▸ (hS.fibreMap (hF := hLS) (hG := hF.1) (NFin.pt 1)).comp_left m
  have hS₁' : IsEquivalence (fibreMap S hSq (NFin.pt 1)) := hS₁.of_areNaturallyEquivalent
    (areNaturallyEquivalent_of_natEquiv (natEquiv_symm (natEquiv_of_comp hl₀ inferInstance
      (natEquiv_trans (natEquiv_of_areNaturallyEquivalent hfib) (natEquiv_symm hlS)))))
  have hFloc : IsLocalizationAt (nerveEdges W) (nerveMap Ψ ≫ L') :=
    isLocalizationAt_of_natEquiv inferInstance inferInstance
      (isLocalizationAt_comp_of_isEquivalence hL (hSm.isEquivalence_of_underlying hq₀ hq' hS₁'))
      (natEquiv_of_areNaturallyEquivalent hS.areNaturallyEquivalent)
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have := hq.isCoCartesianFibration.1
  have : Quasicategory Q := quasicategory_of_innerFibration q
  obtain ⟨U, hU, hUq, hUo⟩ : ∃ U : E' ⟶ Q, InfinityCat.IsEquivalence U ∧ U ≫ q = q' ∧
      AreNaturallyEquivalentOver q ((nerveMap Ψ ≫ L') ≫ U) Λ :=
    exists_equivalence_over_of_isLocalizationAt hq.isCoCartesianFibration hFloc hloc
      (hF.1.trans hΛ.1.symm)
  have hUm : IsSymMonFunctor q' q U :=
    isSymMonFunctor_of_isEquivalence hU hUq
  have hU₁ : IsEquivalence (fibreMap U hUq (NFin.pt 1)) :=
    (hU.isEquivalenceOver_of_isIsofibration
      (isIsofibration_of_isCoCartesianFibration hq'.isCoCartesianFibration)
      (isIsofibration_of_isCoCartesianFibration hq.isCoCartesianFibration)
      hUq).isEquivalence_fibreMap _
  refine ⟨L' ≫ U, l' ≫ fibreMap U hUq (NFin.pt 1),
    ⟨(Category.assoc _ _ _).trans ((congrArg (L' ≫ ·) hUq).trans hL'q.1),
      fun e he => hUm.2 _ (hL'q.2 e he)⟩, isLocalizationAt_comp_of_isEquivalence hL' hU, ?_,
    isLocalizationAt_comp_of_isEquivalence hl' hU₁, ?_⟩
  · rw [Category.assoc, Straightening.fibreMap_ι, reassoc_of% hl'ι]
  · rw [← Category.assoc]
    exact hUo.areNaturallyEquivalent

end RefinedNotions.ConstantModules
