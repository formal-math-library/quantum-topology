import Canon.Lemmas.LanglandsTheory.Tori.Proofs.CoefficientInvariance
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.TuplePoint
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.BundleObjects
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.ModuleSheaves
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.TupleTransform

/-!
# The vacuum coefficient of the transform of a torus

The transform of a class without labels sends sheaves on local systems to half-twisted crystals on
bundles.  If the class is trivial at the trivial bundle, the coefficient of a torus turns it into
global sections.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.4 and 1.6.

## Main results

* `SatakeTheory.Tori.exists_coefficient_of_tupleTransform`: the transform with values in crystals on
  bundles, and its coefficient.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry SSet Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory InfinityCat DerivedGeometry ClassicalLanglands LanglandsStatement
  LanglandsTheory DerivedGeometry.Prestack InfinityCat.SymmetricMonoidalInfinityCategory
  LanglandsTheory.ModuleLabels

namespace SatakeTheory.Tori

/-- A functor on the source of an equivalence, read on its target through an inverse. -/
theorem areNaturallyEquivalent_comp_inverse {A Y Z C : SSet.{u}} {q : Y ⟶ Z} {R : Z ⟶ Y}
    (h : AreNaturallyEquivalent (R ≫ q) (𝟙 Z)) {c : Z ⟶ C} {b : Y ⟶ C} (hb : q ≫ c = b)
    (a : A ⟶ Z) : AreNaturallyEquivalent ((a ≫ R) ≫ b) (a ≫ c) := by
  have e := (h.comp_right c).comp_left a
  simpa only [Category.assoc, Category.id_comp, hb] using e

/-- A functor followed by a transform, read at a point. -/
theorem areNaturallyEquivalent_comp_point {A B Z C K U V : SSet.{u}} [Quasicategory K] {r : A ⟶ B}
    {D : B ⟶ Z} {w : Z ⟶ C} {p : C ⟶ K} {a : A ⟶ U} {b : U ⟶ V} {c : V ⟶ C} {g : A ⟶ K}
    (h : AreNaturallyEquivalent (r ≫ D ≫ w) (a ≫ b ≫ c))
    (h' : AreNaturallyEquivalent (a ≫ b ≫ c ≫ p) g) :
    AreNaturallyEquivalent ((r ≫ D) ≫ w ≫ p) g := by
  have e := h.comp_right p
  simp only [Category.assoc] at e ⊢
  exact e.trans h'

/-- Half-twisted crystals on the first factor of a product are untwisted as on this factor, and have
the same fibre at a point. -/
theorem halfTwistedFst_prodSection {k : Type u} [Field k] [CharZero k] {B : ClassicalPrestack k}
    {L : StackLine B} (t : StackLine.Iso (StackLine.trivial B) L)
    {X : Over (Spec (CommRingCat.of k))} {ι : Type u} {Y : Prestack k}
    {p : Y ⟶ (B.prod (pointsStack X ι)).deRham} {q : Y ⟶ B.deRham} (hp : p ≫ bundlePart X B ι = q) :
    ModuleFibre.halfTwistedFst L (pointsStack X ι) ≫ ((halfTwistedProd L (pointsStack X ι)).ι ≫
        ClassicalPrestack.dmodPullback (prodSection (pointsStack X ι) t)) ≫ underlyingPullback p =
      ((halfTwisted L).ι ≫ underlyingPullback (ClassicalPrestack.deRhamMap (sqrtSection t))) ≫
        underlyingPullback q := by
  have h : ModuleFibre.halfTwistedFst L (pointsStack X ι) ≫ (halfTwistedProd L _).ι =
    (halfTwisted L).ι ≫ _ := Subcomplex.lift_ι _ _
  have h' : ClassicalPrestack.dmodPullback
      (ClassicalPrestack.fiberProductFst (squareRootGerbe L).toFinal (pointsStack X ι).toFinal) ≫
        ClassicalPrestack.dmodPullback (prodSection (pointsStack X ι) t) =
      ClassicalPrestack.dmodPullback (sqrtSection t) ≫
        ClassicalPrestack.dmodPullback
          (ClassicalPrestack.fiberProductFst B.toFinal (pointsStack X ι).toFinal) := by
    rw [← dmodPullback_comp_eq, ← dmodPullback_comp_eq]
    rfl
  subst hp
  rw [Category.assoc, reassoc_of% h, reassoc_of% h', Prestack.underlyingPullback_comp,
    Category.assoc]
  rfl

attribute [local instance] flat_hopfGroup locallyOfFinitePresentation_hopfGroup

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {BG : Prestack k}
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}

/-- **The coefficient of the transform is global sections**: without labels the transform has values
in half-twisted crystals on bundles, and for a class that is trivial at the trivial bundle the
coefficient of a torus turns it into global sections. -/
theorem exists_coefficient_of_tupleTransform
    (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
    (t : StackLine.Iso (StackLine.trivial (bunStack X (hopfGroup k H))) L)
    [Quasicategory (DGAlgebra k)] {hq : IsCoCartesianFamily (moduleFamilyProj k)}
    (hW : IsPerfectArtinStack (localSystems X BG))
    {cl : SheafClasses (prod (localSystems X BG) (bunStack X (hopfGroup k H)).deRham)}
    (hcl : ∀ s : point k ⟶ (ClassicalPrestack.base k).deRham,
      pullbackClass (prod.lift (𝟙 (localSystems X BG)) (toPoint (localSystems X BG) ≫
        s ≫ ClassicalPrestack.deRhamMap (trivialBundle X (hopfGroup k H)))) cl = 1)
    {D' : (QCoh (localSystemsWithTuples X BG (ULift.{u} (Fin 0))) : SSet.{u + 1}) ⟶
      (halfTwistedProd L (pointsStack X (ULift.{u} (Fin 0))) : SSet.{u + 1})}
    (h : IsTupleTransform (ULift.{u} (Fin 0)) hq t cl D') (hD' : IsEquivalence D')
    (hT : Function.Injective P.torus) {θ : X.left.Modules} {F : SchemeTorsor P.torusGroup X}
    (hF : IsRhoTorsor P θ F) {V : StackLine (bunUnipotentStack P X F)}
    (i : StackLine.Iso (V.tensor V) (L.pullback (bunUnipotentToBunGroup P X F)))
    {coeff : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (point k)}
    (hcoeff : IsPullbackToPoint ((halfTwisted L).ι ≫ underlyingPullback
      (ClassicalPrestack.deRhamMap (rootSection (bunUnipotentToBunGroup P X F) i))) coeff)
    {Γ : underlyingQCat (qcohMonoidal hq (localSystems X BG)) ⟶
      underlyingQCat (qcohMonoidal hq (point k))}
    (adj : InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hq (point k))
      (D := qcohMonoidal hq (localSystems X BG))
      (isSymMonFunctor_pullback hq (toPoint (localSystems X BG)))) Γ) :
    ∃ d : (QCoh (localSystems X BG) : SSet.{u + 1}) ⟶ (halfTwisted L : SSet.{u + 1}),
      IsEquivalence d ∧ AreNaturallyEquivalent (d ≫ globalAutomorphicFamily.fromBunSheaves χ hχ)
        (underlyingPullback (forgetTuple X BG (ULift.{u} (Fin 0))) ≫ D' ≫
          ModuleFibre.crystalsToFibre hG 0) ∧
      AreNaturallyEquivalent (d ≫ coeff) Γ.hom := by
  let B := bunStack X (hopfGroup k H)
  let ι := ULift.{u} (Fin 0)
  let r := underlyingPullback (forgetTuple X BG ι)
  have hr : IsEquivalence r := (isEquivalence_fromTupleSheaves X BG 0).of_comp_right
    (fromSheaves_eq X BG ▸ SpectralFibre.isEquivalence_fromSheaves X BG)
  obtain ⟨hQ₁, hQ₂, R, h₁, h₂⟩ := ModuleFibre.isEquivalence_halfTwistedFst hG
  have hR : IsEquivalence R := ⟨hQ₂, hQ₁, _, h₂.symm, h₁.symm⟩
  have := quasicategory_qcoh (point k)
  refine ⟨(r ≫ D') ≫ R, (hr.comp hD').comp hR, ?_, ?_⟩
  · exact (congrArg (AreNaturallyEquivalent _) (Category.assoc _ _ _)).mp
      (areNaturallyEquivalent_comp_inverse h₂ (ModuleFibre.halfTwistedFst_crystalsToFibre hG) _)
  -- the coefficient is the value at the trivial bundle
  obtain ⟨s⟩ := nonempty_pointToBase k
  let p₁ := s ≫ ClassicalPrestack.deRhamMap (trivialBundle X (hopfGroup k H))
  let u₀ := (halfTwisted L).ι ≫ underlyingPullback (ClassicalPrestack.deRhamMap (sqrtSection t))
  have hc : AreNaturallyEquivalent coeff (u₀ ≫ underlyingPullback p₁) := by
    have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
    have := isEquivalence_bunUnipotentStack (P := P) (C := X) (F := F) hT
    refine areNaturallyEquivalent_of_isPullbackToPoint
      (ClassicalPrestack.trivialFibrations_deRham_proj _ fun R => ?_) hcoeff ?_
    · obtain ⟨a, ha⟩ := exists_point_of_injective hT R
      exact ⟨a, ha⟩
    · have := quasicategory_qcoh (bunUnipotentStack P X F).deRham
      have e := (areNaturallyEquivalent_rootSection_trivialBundle hT hF t i s).symm
      rw [Prestack.underlyingPullback_comp, ← Category.assoc] at e
      exact e
  -- bundles with the empty tuple
  obtain ⟨x⟩ := nonempty_tuplePoint X ι
  have := isIso_lift_bundlePart X B ι
  let p₂ : point k ⟶ (B.prod (pointsStack X ι)).deRham :=
    prod.lift p₁ x ≫ inv (prod.lift (bundlePart X B ι) (tuplePart B ι))
  have hp : p₂ ≫ bundlePart X B ι = p₁ := (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    ((IsIso.inv_comp_eq _).2 (prod.lift_fst _ _).symm)).trans (prod.lift_fst _ _))
  -- the value at the trivial bundle of the transform
  have h₃ := h.comp_pullback (forgetTuple X BG ι)
  rw [show prod.map (𝟙 (localSystems X BG)) (tuplePart B ι) ≫ forgetTuple X BG ι = prod.fst _ _
    from (prod.map_fst _ _).trans (Category.comp_id _)] at h₃
  obtain ⟨S, adjS, T, hT', K, hK, e⟩ := h₃
  have hK' : pullbackClass (prod.lift (𝟙 _) (toPoint (localSystems X BG) ≫ p₂))
      (sheafClass K) = 1 := by
    rw [hK, pullbackClass_pullbackClass]
    refine Eq.trans (congrArg (fun g => pullbackClass g cl) ?_) (hcl s)
    refine prod.hom_ext ?_ ?_
    · rw [Category.assoc, prod.map_fst, Category.comp_id, prod.lift_fst, prod.lift_fst]
    · rw [Category.assoc, prod.map_snd, ← Category.assoc, prod.lift_snd, prod.lift_snd,
        Category.assoc, hp]
  exact (hc.comp_left _).trans ((areNaturallyEquivalent_comp_inverse h₂
    (halfTwistedFst_prodSection t hp) (r ≫ D')).trans (areNaturallyEquivalent_comp_point e
      (areNaturallyEquivalent_kernel_pullback_point hq hW p₂ adjS hT' hK' adj)))

end SatakeTheory.Tori
