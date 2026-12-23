import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Proofs.DegreeParts
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Proofs.InputsOfModels
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.Proofs.Assembly

/-!
# The Fourier transform in rank one from inputs on the models

Models `J` and `O` of the local systems rigidified at a point with multiplicative bundles
restricting to their universal bundles give a perfect stack of local systems and a Poincaré
bundle.  If moreover, over each degree `d`, every Poincaré bundle has the weight `d` after a
conservative pullback and the functor of its restriction to the trivial torsor in `pt/𝔾ₘ` is an
equivalence, the statement in rank one follows.

See more: Gaitsgory–Raskin, Proof of the geometric Langlands conjecture I, p. 13.

## Main results

* `LanglandsSpectral.RK1.nonempty_rationalPoint`: a curve has a rational point.
* `LanglandsSpectral.RK1.fourierTransform_rankOne_of_models`: the statement from the models.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry SatakeTheory.RankOne.AlgebraicGeometry Simplicial
  Opposite DerivedGeometry SatakeTheory.RankOne.DerivedGeometry InfinityCat
  SatakeTheory.RankOne.InfinityCat
open DGQuotient SquareZeroIdeals MonoidalCategory CartesianMonoidalCategory LanglandsStatement
  SatakeTheory.RankOne.LanglandsStatement
open SatakeTheory.RankOne.DerivedGeometry.Prestack (sheafClass pullbackClass)
open ClassicalLanglands SatakeTheory.RankOne.LanglandsStatement.RankOne
open InfinityCat.SymmetricMonoidalInfinityCategory
open SSet (overFibreMap leftFibrations)

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral.RK1

open SatakeTheory.RankOne

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  (X : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom]

omit [CharZero k] in
/-- A smooth projective curve over an algebraically closed field has a rational point. -/
theorem nonempty_rationalPoint : Nonempty (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) := by
  obtain ⟨C⟩ := _root_.AlgebraicGeometry.DetCohomology.nonempty_twoChartCover X.hom
  obtain ⟨g₀⟩ : Nonempty (C.toTwoChartCurve.A →ₐ[k] k) :=
    have := C.toTwoChartCurve.infinite_point
    inferInstance
  let e : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶
      (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k)) :=
    Over.homMk (𝟙 (Spec (CommRingCat.of k))) (by simp; exact Category.id_comp _)
  exact ⟨e ≫ (C.exists_rationalPoint_ofPoint_eq (Sum.inl (g₀.comp C.toTwoChartCurve.i₁))).choose⟩

attribute [local instance] DivisionRing.toRatAlgebra

/-- **The Fourier transform in rank one from the models.** -/
theorem fourierTransform_rankOne_of_models
    (hmodels : ∀ (Z : Prestack k) (η : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ Z.obj),
      IsClassifyingStack k (AddMonoidAlgebra k ℤ) η →
      ∀ (p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)
        (e : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶ Z.obj),
      e.left.app (op ⦋0⦌) ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
          (nerveEquiv.symm (CommAlgCat.of k k))) =
        η.left.app (op ⦋0⦌) (trivialTorsor k (AddMonoidAlgebra k ℤ)) →
      ∃ (J O : Prestack k)
        (a : J.obj ⟶ pathFibreProduct (mappingFibration.evalSection (pointSection p) Z.obj) e)
        (b : O.obj ⟶ pathFibreProduct (mappingFibration.evalSection (pointSection p) Z.obj) e),
        Prestack.IsPerfectArtinStack J ∧ Prestack.IsPerfectArtinStack O ∧
        IsPostnikovLocal J.obj ∧ IsPostnikovLocal O.obj ∧
        (∀ B : CommDGAlgCat.{u} k, (∀ i ≠ 0, B.obj.deg i = ⊥) →
          HigherCat.IsWeakEquivalence (overFibreMap a (resolvedPoint B))) ∧
        (∀ B : CommDGAlgCat.{u} k, (∀ i ≠ 0, B.obj.deg i = ⊥) →
          ∀ z : Δ[0] ⟶ algebraFibre J.obj B,
            HigherCat.IsWeakEquivalence (toUnit (HigherCat.hoPullback z z))) ∧
        (∀ B : CommDGAlgCat.{u} k, (∀ i ≠ 0, B.obj.deg i = ⊥) →
          HigherCat.IsWeakEquivalence (toUnit (algebraFibre O.obj B))) ∧
        (∀ (T : Type u) [CommRing T] [Algebra k T] (N : Type u) [AddCommGroup N] [Module k N]
          [Module T N] [Module Tᵐᵒᵖ N] [IsCentralScalar T N] [IsScalarTower k T N] (n : ℕ) x x' y,
          Transports (W := J.obj) (resolvedClass
            (commQuotientMap (splitSquareZero k T N (n + 1 : ℕ)).isDGIdeal_ann)) x y →
          Transports (resolvedClass
            (commQuotientMap (splitSquareZero k T N (n + 1 : ℕ)).isDGIdeal_ann)) x' y →
          SSet.π₀.mk x = SSet.π₀.mk x') ∧
        (∀ (T : Type u) [CommRing T] [Algebra k T] (N : Type u) [AddCommGroup N] [Module k N]
          [Module T N] [Module Tᵐᵒᵖ N] [IsCentralScalar T N] [IsScalarTower k T N] (n : ℕ),
          Function.Injective (SSet.mapπ₀
              (overFibreMap b (resolvedPoint (squareZeroShift k T N (n + 1 : ℕ))))) ∧
            ∀ r o, Transports (resolvedClass
                (commQuotientMap (splitSquareZero k T N (n + 1 : ℕ)).isDGIdeal_ann)) r
                ((overFibreMap b _).app _ o) →
              ∃ o', SSet.π₀.mk ((overFibreMap b
                (resolvedPoint (squareZeroShift k T N (n + 1 : ℕ)))).app _ o') = SSet.π₀.mk r) ∧
        ∀ L, Prestack.IsGeneratingLineBundle Z L →
        ∀ f, HasPointValues (X := X) f → ∀ m, HasTensorValues (X := X) m →
          (∃ T, Prestack.IsLineBundle _ T ∧ IsMultiplicativeBundle m T ∧
            pullbackClass (Y := Prestack.prod J (schemeDeRham X))
                (Prestack.prod.map (𝟙 J)
                  (ClassicalPrestack.deRhamMap f : schemeDeRham X ⟶ _)) (sheafClass T) =
              pullbackClass (Prestack.prod.map
                  (ObjectProperty.homMk (a ≫ pathFibreProduct.fst _ e) : J ⟶ localSystems X Z)
                  (𝟙 (schemeDeRham X))) (sheafClass (universalBundle L))) ∧
          (∃ T, Prestack.IsLineBundle _ T ∧ IsMultiplicativeBundle m T ∧
            pullbackClass (Y := Prestack.prod O (schemeDeRham X))
                (Prestack.prod.map (𝟙 O)
                  (ClassicalPrestack.deRhamMap f : schemeDeRham X ⟶ _)) (sheafClass T) =
              pullbackClass (Prestack.prod.map
                  (ObjectProperty.homMk (b ≫ pathFibreProduct.fst _ e) : O ⟶ localSystems X Z)
                  (𝟙 (schemeDeRham X))) (sheafClass (universalBundle L))) ∧
          ∀ g : (Prestack.SheafClasses Z)ˣ, Units.val g = sheafClass L →
          ∀ Ψ : Prestack.prod (Prestack.prod J O) Z ⟶ localSystems X Z,
            pullbackClass (Prestack.prod.map Ψ (𝟙 (schemeDeRham X)))
                (sheafClass (universalBundle L)) =
              pullbackClass (Prestack.prod.map
                  (Prestack.prod.fst (Prestack.prod J O) Z ≫ Prestack.prod.fst J O ≫
                    (ObjectProperty.homMk (a ≫ pathFibreProduct.fst _ e) : J ⟶ localSystems X Z))
                  (𝟙 (schemeDeRham X))) (sheafClass (universalBundle L)) *
                pullbackClass (Prestack.prod.map
                  (Prestack.prod.fst (Prestack.prod J O) Z ≫ Prestack.prod.snd J O ≫
                    (ObjectProperty.homMk (b ≫ pathFibreProduct.fst _ e) : O ⟶ localSystems X Z))
                  (𝟙 (schemeDeRham X))) (sheafClass (universalBundle L)) *
                pullbackClass
                  (Prestack.prod.fst (Prestack.prod (Prestack.prod J O) Z) (schemeDeRham X) ≫
                    Prestack.prod.snd (Prestack.prod J O) Z) (sheafClass L) →
          ∀ P, HasPoincareLaws L f m P → ∀ d : ℤ,
            (∃ (A' : Prestack k) (c : A' ⟶ (degreePiece X d).deRham),
              InfinityCat.IsConservative (Prestack.underlyingPullback c) ∧
              ∃ K₁ : (Prestack.QCoh (Prestack.prod (Prestack.prod J O) A') : SSet.{u + 1}) _⦋0⦌,
                Prestack.IsLineBundle _ K₁ ∧
                pullbackClass (Prestack.prod.map
                    (Prestack.prod.lift (Prestack.prod.snd Z (Prestack.prod J O))
                      (Prestack.prod.fst Z (Prestack.prod J O)) ≫ Ψ)
                    (c ≫ ClassicalPrestack.deRhamMap (degreePieceι X d))) (sheafClass P) =
                  pullbackClass (Prestack.prod.fst (Prestack.prod Z (Prestack.prod J O)) A' ≫
                      Prestack.prod.fst Z (Prestack.prod J O)) (Units.val (g ^ d)) *
                    pullbackClass (Prestack.prod.map (Prestack.prod.snd Z (Prestack.prod J O))
                      (𝟙 A')) (sheafClass K₁)) ∧
            ∀ K₀ : (Prestack.QCoh (Prestack.prod (Prestack.prod J O) (degreePiece X d).deRham) :
              SSet.{u + 1}) _⦋0⦌, Prestack.IsLineBundle _ K₀ →
              sheafClass K₀ = pullbackClass (Prestack.prod.map
                  (Prestack.prod.lift (𝟙 (Prestack.prod J O))
                    (Prestack.toPoint (Prestack.prod J O) ≫
                      (ObjectProperty.homMk e : Prestack.point k ⟶ Z)) ≫ Ψ)
                  (ClassicalPrestack.deRhamMap (degreePieceι X d))) (sheafClass P) →
              ∀ [SSet.Quasicategory (DGAlgebra k)] (hq : IsCoCartesianFamily (moduleFamilyProj k))
                {S : underlyingQCat (Prestack.qcohMonoidal hq
                    (Prestack.prod (Prestack.prod J O) (degreePiece X d).deRham)) ⟶
                  underlyingQCat (Prestack.qcohMonoidal hq (degreePiece X d).deRham)}
                (_ : InfinityCat.Adjunction (underlyingFunctor
                  (C := Prestack.qcohMonoidal hq (degreePiece X d).deRham)
                  (D := Prestack.qcohMonoidal hq
                    (Prestack.prod (Prestack.prod J O) (degreePiece X d).deRham))
                  (Prestack.isSymMonFunctor_pullback hq
                    (Prestack.prod.snd (Prestack.prod J O) (degreePiece X d).deRham))) S)
                {T : (Prestack.QCoh (Prestack.prod (Prestack.prod J O) (degreePiece X d).deRham) :
                      SSet.{u + 1}) ⊗
                    (Prestack.QCoh (Prestack.prod (Prestack.prod J O) (degreePiece X d).deRham) :
                      SSet.{u + 1}) ⟶
                  (Prestack.QCoh (Prestack.prod (Prestack.prod J O) (degreePiece X d).deRham) :
                    SSet.{u + 1})}
                (_ : (Prestack.qcohMonoidal hq (Prestack.prod (Prestack.prod J O)
                  (degreePiece X d).deRham)).IsTensorProduct T),
                InfinityCat.IsEquivalence (X := (Prestack.QCoh (Prestack.prod J O) : SSet.{u + 1}))
                  (Y := (Prestack.QCoh (degreePiece X d).deRham : SSet.{u + 1}))
                  (Prestack.underlyingPullback
                      (Prestack.prod.fst (Prestack.prod J O) (degreePiece X d).deRham) ≫
                    (lift (𝟙 _) (SSet.const K₀) ≫ T) ≫ S.hom)) :
    (∃ (Z : Prestack k) (η : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ Z.obj),
      IsClassifyingStack k (AddMonoidAlgebra k ℤ) η ∧
        ∃ L, Prestack.IsGeneratingLineBundle Z L) ∧
    (∃ a, HasPointValues (X := X) a) ∧ (∃ m, HasTensorValues (X := X) m) ∧
    ∀ (Z : Prestack k) (η : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ Z.obj),
      IsClassifyingStack k (AddMonoidAlgebra k ℤ) η →
    ∀ L, Prestack.IsGeneratingLineBundle Z L →
    ∀ a, HasPointValues (X := X) a → ∀ m, HasTensorValues (X := X) m →
      (∃ F, HasPoincareKernel L a m F) ∧
      ∀ F, HasPoincareKernel L a m F →
        ∃ hF : IsLinearFunctor (associativeMonoidal (Prestack.pointMonoidal k))
            (Prestack.tensoredQCohAlgebra (localSystems X Z))
            (Prestack.tensoredQCohAlgebra (picardPrestack X).deRham) F,
          InfinityCat.IsEquivalence hF.underlying ∧
          ∀ σ : Prestack.point k ⟶ localSystems X Z,
            (∃ s, Prestack.IsSkyscraper σ s) ∧
            ∀ s, Prestack.IsSkyscraper σ s →
              (∃ d, Prestack.IsImageOf F s d) ∧
              ∀ d, Prestack.IsImageOf F s d → Prestack.IsLineBundle _ d ∧
                Nonempty (SSet.hoObj ((Prestack.underlyingPullback
                  (ClassicalPrestack.deRhamMap a : schemeDeRham X ⟶ _)).app _ d) ≅
                    SSet.hoObj (bundleOfPoint L σ)) := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  have : SSet.InnerFibration (moduleFamilyProj k) := innerFibration_moduleFamilyProj k
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  obtain ⟨p⟩ := nonempty_rationalPoint X
  refine fourierTransform_rankOne_of_inputs k X ?_ (exists_isPresentable_qcoh_picardPrestack_deRham
      X)
    ?_ ?_
  · intro Z η hη
    obtain ⟨e, hv, h⟩ := exists_localSystems_model hη p
    obtain ⟨J, O, a, b, hJ, hO, hlJ, hlO, ha, hJd, hOd, hJπ, hb, -⟩ := hmodels Z η hη p e hv
    obtain ⟨Ψ, hΨ, -, -⟩ := h hlJ hlO a b ha hJd hOd hJπ hb
    exact isPerfectArtinStack_localSystems_of_split (isPerfectArtinStack_classifyingStack hη) hJ hO
      (Ψ := Ψ.hom) hΨ
  · intro Z η hη L hL f hf m hm
    obtain ⟨e, hv, h⟩ := exists_localSystems_model hη p
    obtain ⟨J, O, a, b, -, -, hlJ, hlO, ha, hJd, hOd, hJπ, hb, hbd⟩ := hmodels Z η hη p e hv
    obtain ⟨Ψ, hΨ, -, hU⟩ := h hlJ hlO a b ha hJd hOd hJπ hb
    obtain ⟨hT₁, hT₂, -⟩ := hbd L hL f hf m hm
    exact exists_hasPoincareLaws_of_product hL.1 hf hm _ _ Ψ hΨ (hU L hL.1) hT₁ hT₂
  · intro Z η hη L hL f hf m hm F hF
    obtain ⟨e, hv, h⟩ := exists_localSystems_model hη p
    obtain ⟨J, O, a, b, hJ, hO, hlJ, hlO, ha, hJd, hOd, hJπ, hb, hbd⟩ := hmodels Z η hη p e hv
    obtain ⟨Ψ, hΨ, -, hU⟩ := h hlJ hlO a b ha hJd hOd hJπ hb
    obtain ⟨-, -, hdeg⟩ := hbd L hL f hf m hm
    obtain ⟨g, hg, -⟩ := hL.1.exists_sheafClass_zpow
    let D₀ := Prestack.prod J O
    have hD₀ := isPerfectArtinStack_prod_of_perfect hJ hO
    let τ : Prestack.prod Z D₀ ≅ Prestack.prod D₀ Z :=
      { hom := Prestack.prod.lift (Prestack.prod.snd Z D₀) (Prestack.prod.fst Z D₀)
        inv := Prestack.prod.lift (Prestack.prod.snd D₀ Z) (Prestack.prod.fst D₀ Z)
        hom_inv_id := Prestack.prod.hom_ext (by simp only [Category.assoc, Category.id_comp,
          Prestack.prod.lift_fst, Prestack.prod.lift_snd])
          (by simp only [Category.assoc, Category.id_comp, Prestack.prod.lift_fst,
            Prestack.prod.lift_snd])
        inv_hom_id := Prestack.prod.hom_ext (by simp only [Category.assoc, Category.id_comp,
          Prestack.prod.lift_fst, Prestack.prod.lift_snd])
          (by simp only [Category.assoc, Category.id_comp, Prestack.prod.lift_fst,
            Prestack.prod.lift_snd]) }
    have hτ : InfinityCat.IsEquivalence (Prestack.underlyingPullback τ.hom) := by
      have : IsIso (Prestack.underlyingPullback τ.hom) := ⟨Prestack.underlyingPullback τ.inv,
        by rw [← Prestack.underlyingPullback_comp, τ.inv_hom_id, Prestack.underlyingPullback_id],
        by rw [← Prestack.underlyingPullback_comp, τ.hom_inv_id, Prestack.underlyingPullback_id]⟩
      have := (underlyingQCat (Prestack.qcohMonoidal hq (Prestack.prod D₀ Z))).property
      exact isEquivalence_of_isIso _
    have hΨe : InfinityCat.IsEquivalence (Prestack.underlyingPullback Ψ) := by
      have := animatedAlgebras.quasicategory k
      have := quasicategory_of_leftFibrations (Prestack.prod D₀ Z).property
      have := quasicategory_of_leftFibrations (localSystems X Z).property
      exact Prestack.isEquivalence_underlyingPullback_of_isEquivalence Ψ hΨ.isEquivalence
    refine isEquivalence_fourierTransform_of_degreeParts hq X hη hL hg hD₀
      (isPerfectArtinStack_localSystems_of_split (isPerfectArtinStack_classifyingStack hη) hJ hO
        (Ψ := Ψ.hom) hΨ) (τ.hom ≫ Ψ)
      (Prestack.underlyingPullback_comp τ.hom Ψ ▸ hΨe.comp hτ) (Equiv.refl ℤ)
      (ObjectProperty.homMk e) (fun P hP d => ?_) hF hF.isLinearFunctor
    obtain ⟨⟨A', c, hc, K₁, hK₁, hc₁⟩, hKe⟩ := hdeg g hg Ψ (hU L hL.1) P hP d
    refine ⟨⟨A', c, hc, K₁, hK₁, hc₁⟩, fun K₀ hK₀ hKc => hKe K₀ hK₀ ?_ hq⟩
    have hs : Prestack.prod.lift (Prestack.toPoint D₀ ≫ (ObjectProperty.homMk e :
          Prestack.point k ⟶ Z)) (𝟙 D₀) ≫ τ.hom =
        Prestack.prod.lift (𝟙 D₀) (Prestack.toPoint D₀ ≫ ObjectProperty.homMk e) := by
      refine Prestack.prod.hom_ext ?_ ?_ <;>
        simp only [τ, Category.assoc, Prestack.prod.lift_fst, Prestack.prod.lift_snd]
    rw [hKc, ← Category.assoc, hs]

end SatakeTheory.RankOne.LanglandsSpectral.RK1
